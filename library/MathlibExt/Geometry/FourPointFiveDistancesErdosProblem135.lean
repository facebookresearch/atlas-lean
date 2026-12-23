/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Metric
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.NumberTheory.Real.Irrational
import MathlibExt.NumberTheory.JacobiTwoSquareDivisors
import MathlibExt.NumberTheory.PrimeCounting.LandauRamanujan

/-!
# Point sets whose four-point subsets span five distances (Erdős Problem 135)

Erdős Problem 135: let `A ⊆ ℝ²` be a set of `n` points such that any `4` of them determine at least
`5` distinct distances. Must `A` determine `≫ n²` distances? We prove that it need not: for every
`c > 0` there are arbitrarily large such sets that determine fewer than `c n²` distances.

Source: T. F. Bloom, Erdős Problems, Problem #135, https://www.erdosproblems.com/135 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006736 (`EP-135`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`≫ n²` is read as `≥ c n²` for some `c > 0` and all large `n` (a single point determines no
distance, so small `n` must be excluded). Points are in `EuclideanSpace ℝ (Fin 2)`, and distances
are counted by MathlibExt's `distinctDistances`. formal-conjectures has no statement.

The proof uses random parabolas over prime fields, a method credited to the paper of T. Tao cited at
`fourPointsFiveDistancesQuadratic_refuted` (not read; unverified). The sharper bound
`O(n²/√(log n))` quoted there is not proved here.
-/

namespace MathlibExt.Geometry.FourPointFiveDistancesErdosProblem135Wanted

/-! ### Lattice points on circles -/

/-- The squared length of an integer vector. -/
private def normSq (u : ℤ × ℤ) : ℤ := u.1 ^ 2 + u.2 ^ 2

/-- The integer points with coordinates in `[-M, M]`. -/
private def square (M : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M

private lemma mem_square {M : ℕ} {u : ℤ × ℤ} :
    u ∈ square M ↔ u.1.natAbs ≤ M ∧ u.2.natAbs ≤ M :=
  Finset.mem_product.trans (and_congr (Finset.mem_Icc.trans (by omega))
    (Finset.mem_Icc.trans (by omega)))

private lemma succ_pow_four_le (a : ℕ) : (a + 1) ^ 4 ≤ 41 * 2 ^ a := by
  rcases Nat.lt_or_ge a 6 with h | h
  · interval_cases a <;> norm_num
  · induction a, h using Nat.le_induction with
    | base => norm_num
    | succ a ha ih =>
      have h1 : (a + 2) ^ 4 ≤ 2 * (a + 1) ^ 4 := by
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
        ring_nf
        nlinarith [Nat.zero_le b, Nat.zero_le (b ^ 2), Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 4)]
      calc (a + 1 + 1) ^ 4 ≤ 2 * (a + 1) ^ 4 := h1
        _ ≤ 2 * (41 * 2 ^ a) := Nat.mul_le_mul_left 2 ih
        _ = 41 * 2 ^ (a + 1) := by ring

/-- The number of divisors of `m` is at most a constant times `m ^ (1 / 4)`. -/
private lemma card_divisors_pow_four_le {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card ^ 4 ≤ 41 ^ 16 * m := by
  have key : ∀ q ∈ m.primeFactors, (m.factorization q + 1) ^ 4 ≤
      (if q ∈ Finset.range 16 then 41 else 1) * q ^ m.factorization q := by
    intro q hq
    have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
    by_cases h : q ∈ Finset.range 16
    · rw [ite_eq_left h]
      exact (succ_pow_four_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 _))
    · rw [ite_eq_right h, one_mul]
      have hq16 : 2 ^ 4 ≤ q := by simpa using h
      calc (m.factorization q + 1) ^ 4 ≤ (2 ^ m.factorization q) ^ 4 :=
            Nat.pow_le_pow_left (Nat.lt_two_pow_self) 4
        _ = (2 ^ 4) ^ m.factorization q := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ _ := Nat.pow_le_pow_left hq16 _
  rw [Nat.card_divisors hm, ← Finset.prod_pow]
  refine (Finset.prod_le_prod key).trans ?_
  rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm, Finset.prod_ite_mem,
    Finset.prod_const]
  refine Nat.mul_le_mul_right m (Nat.pow_le_pow_right (n := 41) (by norm_num) ?_)
  simpa using Finset.card_le_card (Finset.inter_subset_right (s₁ := m.primeFactors)
    (s₂ := Finset.range 16))

/-- A constant in the bound for the number of lattice points on circles. -/
private def circleConst : ℕ := 32 * 41 ^ 8

/-- A circle about the origin through a nonzero point of `[-N, N]²` has at most
`√(C N)` lattice points. -/
private lemma card_circle_le {N : ℕ} (M : ℕ) {u : ℤ × ℤ} (hu : u ≠ 0) (huN : u ∈ square N) :
    ((square M).filter fun v => normSq v = normSq u).card ^ 2 ≤ circleConst * N := by
  have hpos : 0 < normSq u := by
    unfold normSq
    rcases (not_and_or.mp (fun h => hu (Prod.ext h.1 h.2)) : ¬ u.1 = 0 ∨ ¬ u.2 = 0) with h | h
    · have := sq_pos_of_ne_zero h
      positivity
    · have := sq_pos_of_ne_zero h
      positivity
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos.le
  have hm0 : 0 < m := by omega
  have hmN : m ≤ 2 * N ^ 2 := by
    obtain ⟨h1, h2⟩ := mem_square.mp huN
    have h1' : u.1 ^ 2 ≤ (N : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
    have h2' : u.2 ^ 2 ≤ (N : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
    have : (m : ℤ) ≤ 2 * (N : ℤ) ^ 2 := by
      rw [← hm]
      unfold normSq
      linarith
    exact_mod_cast this
  have hr : ((square M).filter fun v => normSq v = normSq u).card ≤ 4 * m.divisors.card := by
    have : Finite {v : ℤ × ℤ // v.1 ^ 2 + v.2 ^ 2 = (m : ℤ)} := Finite.of_fintype _
    have h1 : ((square M).filter fun v => normSq v = normSq u).card ≤
        Nat.card {v : ℤ × ℤ // v.1 ^ 2 + v.2 ^ 2 = (m : ℤ)} := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_le_card_of_injective
        (fun v => ⟨v.1, by rw [← hm]; exact (Finset.mem_filter.mp v.2).2⟩) ?_
      intro v w h
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
    have h2 := MetaMathlibExt.card_sq_add_sq_eq m hm0
    have h3 : (m.divisors.filter (fun d : ℕ => d % 4 = 1)).card ≤ m.divisors.card :=
      Finset.card_filter_le _ _
    omega
  have h4 : (((square M).filter fun v => normSq v = normSq u).card ^ 2) ^ 2 ≤
      (circleConst * N) ^ 2 := by
    calc _ = ((square M).filter fun v => normSq v = normSq u).card ^ 4 := by rw [← pow_mul]
      _ ≤ (4 * m.divisors.card) ^ 4 := Nat.pow_le_pow_left hr 4
      _ = 256 * m.divisors.card ^ 4 := by ring
      _ ≤ 256 * (41 ^ 16 * (2 * N ^ 2)) :=
        Nat.mul_le_mul_left _ ((card_divisors_pow_four_le hm0.ne').trans
          (Nat.mul_le_mul_left _ hmN))
      _ ≤ _ := by
        unfold circleConst
        have : 256 * (41 ^ 16 * (2 * N ^ 2)) = (256 * 2 * 41 ^ 16) * N ^ 2 := by ring
        rw [this, mul_pow]
        exact Nat.mul_le_mul_right _ (by norm_num)
  exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h4

/-! ### Lattice points on lines -/

/-- The largest absolute value of a coordinate. -/
private def supAbs (u : ℤ × ℤ) : ℕ := max u.1.natAbs u.2.natAbs

private lemma supAbs_pos {u : ℤ × ℤ} (hu : u ≠ 0) : 0 < supAbs u :=
  lt_max_iff.mpr (or_iff_not_imp_left.mpr fun h₁ => Int.natAbs_pos.mpr fun h₂ =>
    hu (Prod.ext (by simpa using h₁) h₂))

private lemma supAbs_le {M : ℕ} {u : ℤ × ℤ} (hu : u ∈ square M) : supAbs u ≤ M :=
  max_le (mem_square.mp hu).1 (mem_square.mp hu).2

/-- The inverse of the largest absolute coordinate of the primitive vector in the direction
of `u`. -/
private noncomputable def weight (u : ℤ × ℤ) : ℝ := (Int.gcd u.1 u.2 : ℝ) / supAbs u

private lemma weight_nonneg (u : ℤ × ℤ) : 0 ≤ weight u :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Integers in `[-M, M]` lying in one residue class modulo `q ≤ M`. -/
private lemma card_mul_le_of_dvd_sub (S : Finset ℤ) {M q : ℕ} (hq : 0 < q) (hqM : q ≤ M)
    (hS : ∀ x ∈ S, x.natAbs ≤ M) (hd : ∀ x ∈ S, ∀ y ∈ S, (q : ℤ) ∣ x - y) :
    S.card * q ≤ 3 * M := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hcard : S.card ≤ (Finset.Icc 0 (2 * M / q : ℤ)).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x + M) / q) (fun x hx => ?_)
      fun x hx y hy h => ?_
    · have := hS x hx
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        ⟨Int.ediv_nonneg (by omega) hq'.le, Int.ediv_le_ediv hq' (by omega)⟩)
    · obtain ⟨k, hk⟩ := hd x hx y hy
      have hx' : x + M = y + M + q * k := by linear_combination hk
      simp only [hx', Int.add_mul_ediv_left _ _ hq'.ne'] at h
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
  have h₀ : 0 ≤ (2 * M / q : ℤ) := by positivity
  have h₁ : (2 * M / q : ℤ) * q ≤ 2 * M := Int.ediv_mul_le _ hq'.ne'
  have h₂ : (S.card : ℤ) ≤ 2 * M / q + 1 := by
    rw [Int.card_Icc] at hcard
    omega
  have h₃ : (S.card : ℤ) * q ≤ 3 * M := by
    calc (S.card : ℤ) * q ≤ (2 * M / q + 1) * q := by gcongr
      _ = 2 * M / q * q + q := by ring
      _ ≤ 2 * M + M := by gcongr
      _ = 3 * M := by ring
  exact_mod_cast h₃

/-- The line count when the second coefficient does not vanish. -/
private lemma card_le_of_line {M : ℕ} {a b : ℤ} (c : ℤ) (hb : b ≠ 0) (hbM : b.natAbs ≤ M)
    (T : Finset (ℤ × ℤ)) (hT : ∀ v ∈ T, v.1.natAbs ≤ M ∧ a * v.1 + b * v.2 = c) :
    (T.card : ℝ) ≤ 3 * M * ((Int.gcd a b : ℝ) / b.natAbs) := by
  have hg : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_right a hb
  have hg0 : (Int.gcd a b : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  obtain ⟨a', b', hcop, ha, hb'⟩ := Int.exists_gcd_one hg
  have hbq : b.natAbs = b'.natAbs * Int.gcd a b := by
    conv_lhs => rw [hb', Int.natAbs_mul, Int.natAbs_natCast]
  have hq0 : 0 < b'.natAbs := Int.natAbs_pos.mpr (by rintro rfl; exact hb (hb'.trans (zero_mul _)))
  have hqM : b'.natAbs ≤ M :=
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) ⟨_, hbq⟩).trans hbM
  have hinj : Set.InjOn (fun v : ℤ × ℤ => v.1) T := by
    intro v hv w hw hvw
    have h1 := (hT v hv).2
    have h2 := (hT w hw).2
    simp only at hvw
    refine Prod.ext hvw (mul_left_cancel₀ hb ?_)
    rw [hvw] at h1
    linarith
  have h1 : (T.image fun v => v.1).card * b'.natAbs ≤ 3 * M := by
    refine card_mul_le_of_dvd_sub _ hq0 hqM ?_ ?_
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (hT v hv).1
    · intro x hx y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      have h2 : a * (v.1 - w.1) = b * (w.2 - v.2) := by
        linear_combination (hT v hv).2 - (hT w hw).2
      have h3 : a' * (v.1 - w.1) = b' * (w.2 - v.2) := by
        refine mul_left_cancel₀ hg0 ?_
        calc (Int.gcd a b : ℤ) * (a' * (v.1 - w.1)) = a' * Int.gcd a b * (v.1 - w.1) := by ring
          _ = b' * Int.gcd a b * (w.2 - v.2) := by rw [← ha, ← hb', h2]
          _ = _ := by ring
      rw [Int.natAbs_dvd]
      refine Int.dvd_of_dvd_mul_right_of_gcd_one ⟨_, h3⟩ ?_
      rw [Int.gcd_comm]
      exact hcop
  rw [Finset.card_image_of_injOn hinj] at h1
  have hg' : (0 : ℝ) < Int.gcd a b := by exact_mod_cast hg
  have hq' : (0 : ℝ) < b'.natAbs := by exact_mod_cast hq0
  have h2 : (T.card : ℝ) * b'.natAbs ≤ 3 * M := by exact_mod_cast h1
  rw [hbq, Nat.cast_mul, div_mul_cancel_right₀ hg'.ne', ← div_eq_mul_inv, le_div_iff₀ hq']
  exact h2

/-- The number of integer points of `[-M, M]²` on the line `u · v = c`. -/
private lemma card_line_le {M : ℕ} {u : ℤ × ℤ} (hu : u ≠ 0) (huM : u ∈ square M) (c : ℤ) :
    (((square M).filter fun v => u.1 * v.1 + u.2 * v.2 = c).card : ℝ) ≤ 3 * M * weight u := by
  obtain ⟨h1, h2⟩ := mem_square.mp huM
  have hpos := supAbs_pos hu
  rcases le_total u.1.natAbs u.2.natAbs with h | h
  · have hs : supAbs u = u.2.natAbs := max_eq_right h
    have hu2 : u.2 ≠ 0 := Int.natAbs_pos.mp (hs ▸ hpos)
    rw [weight, hs]
    refine card_le_of_line c hu2 h2 _ fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
    exact ⟨(mem_square.mp hv1).1, hv2⟩
  · have hs : supAbs u = u.1.natAbs := max_eq_left h
    have hu1 : u.1 ≠ 0 := Int.natAbs_pos.mp (hs ▸ hpos)
    rw [weight, hs, Int.gcd_comm, ← Finset.card_image_of_injective _ Prod.swap_injective]
    refine card_le_of_line c hu1 h1 _ fun v hv => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
    exact ⟨(mem_square.mp hw1).2, by rw [← hw2]; simp only [Prod.fst_swap, Prod.snd_swap]; ring⟩

/-- The inverse cubes of the sup norms of the integer vectors are summable. -/
private lemma exists_sum_supAbs_le : ∃ C : ℝ, 0 < C ∧ ∀ S : Finset (ℤ × ℤ),
    ∑ e ∈ S, ((supAbs e : ℝ) ^ 3)⁻¹ ≤ C := by
  have h := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr
    (EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num))
  have h' : Summable fun e : ℤ × ℤ => ((supAbs e : ℝ) ^ 3)⁻¹ := by
    refine h.congr fun e => ?_
    rw [Function.comp_apply, finTwoArrowEquiv_symm_apply, EisensteinSeries.norm_eq_max_natAbs,
      Real.rpow_neg (by positivity)]
    norm_num [supAbs]
  refine ⟨(∑' e : ℤ × ℤ, ((supAbs e : ℝ) ^ 3)⁻¹) + 1, ?_, fun S => ?_⟩
  · have : 0 ≤ ∑' e : ℤ × ℤ, ((supAbs e : ℝ) ^ 3)⁻¹ := tsum_nonneg fun e => by positivity
    linarith
  · have := h'.sum_le_tsum S fun e _ => by positivity
    linarith

/-- The primitive vector in the direction of `u`. -/
private def prim (u : ℤ × ℤ) : ℤ × ℤ := (u.1 / Int.gcd u.1 u.2, u.2 / Int.gcd u.1 u.2)

private lemma eq_gcd_mul_prim (u : ℤ × ℤ) :
    u = (Int.gcd u.1 u.2 * (prim u).1, Int.gcd u.1 u.2 * (prim u).2) :=
  Prod.ext (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)).symm

private lemma supAbs_eq (u : ℤ × ℤ) : supAbs u = Int.gcd u.1 u.2 * supAbs (prim u) := by
  conv_lhs => rw [eq_gcd_mul_prim u]
  simp only [supAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_max_mul_left _ _ _

/-- The squares of the weights of the nonzero vectors of `[-N, N]²` add up to `O(N)`. -/
private lemma exists_sum_weight_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    ∑ u ∈ (square N).erase 0, weight u ^ 2 ≤ C * N := by
  classical
  obtain ⟨C, hC, h⟩ := exists_sum_supAbs_le
  refine ⟨C, hC, fun N => ?_⟩
  set U := (square N).erase 0
  have hUpos : ∀ u ∈ U, 0 < Int.gcd u.1 u.2 ∧ 0 < supAbs (prim u) := by
    intro u hu
    have := supAbs_pos (Finset.mem_erase.mp hu).1
    rw [supAbs_eq] at this
    exact ⟨Nat.pos_of_mul_pos_right this, Nat.pos_of_mul_pos_left this⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := U.image prim)
    (fun u hu => Finset.mem_image_of_mem prim hu)]
  calc ∑ e ∈ U.image prim, ∑ u ∈ U with prim u = e, weight u ^ 2
      ≤ ∑ e ∈ U.image prim, (N : ℝ) * ((supAbs e : ℝ) ^ 3)⁻¹ := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp he
        have he0 := (hUpos u₀ hu₀).2
        have he0' : (0 : ℝ) < supAbs (prim u₀) := by exact_mod_cast he0
        have h1 : ∀ u ∈ U.filter (fun u => prim u = prim u₀),
            weight u ^ 2 = ((supAbs (prim u₀) : ℝ) ^ 2)⁻¹ := by
          intro u hu
          obtain ⟨huU, hue⟩ := Finset.mem_filter.mp hu
          have hg : (0 : ℝ) < Int.gcd u.1 u.2 := by exact_mod_cast (hUpos u huU).1
          rw [weight, supAbs_eq, hue, Nat.cast_mul, div_mul_cancel_left₀ hg.ne', inv_pow]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        have h2 : (U.filter fun u => prim u = prim u₀).card ≤ N / supAbs (prim u₀) := by
          have h3 : (Finset.Icc 1 (N / supAbs (prim u₀))).card = N / supAbs (prim u₀) := by simp
          rw [← h3]
          refine Finset.card_le_card_of_injOn (fun u => Int.gcd u.1 u.2) ?_ ?_
          · intro u hu
            obtain ⟨huU, hue⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
            refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨(hUpos u huU).1, ?_⟩)
            rw [Nat.le_div_iff_mul_le he0, ← hue, ← supAbs_eq]
            exact supAbs_le (Finset.mem_erase.mp huU).2
          · intro u hu w hw huw
            have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
            have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
            simp only at huw
            rw [eq_gcd_mul_prim u, eq_gcd_mul_prim w, hu', hw', huw]
        have h4 : ((U.filter fun u => prim u = prim u₀).card : ℝ) ≤ N / supAbs (prim u₀) :=
          (Nat.cast_le.mpr h2).trans Nat.cast_div_le
        calc _ ≤ (N / supAbs (prim u₀) : ℝ) * ((supAbs (prim u₀) : ℝ) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = _ := by field_simp
    _ = N * ∑ e ∈ U.image prim, ((supAbs e : ℝ) ^ 3)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ N * C := mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg N)
    _ = C * N := mul_comm _ _

/-! ### Two points confined by a base pair of grid points -/

/-- The integer points of `[0, N)²`. -/
private def grid (N : ℕ) : Finset (ℤ × ℤ) := Finset.Ico 0 (N : ℤ) ×ˢ Finset.Ico 0 (N : ℤ)

private lemma mem_grid {N : ℕ} {a : ℤ × ℤ} :
    a ∈ grid N ↔ (0 ≤ a.1 ∧ a.1 < N) ∧ 0 ≤ a.2 ∧ a.2 < N := by
  simp only [grid, Finset.mem_product, Finset.mem_Ico]

private lemma card_grid (N : ℕ) : (grid N).card = N ^ 2 := by
  simp [grid, Finset.card_product, sq]

private lemma sub_mem_square {N M : ℕ} {a b : ℤ × ℤ} (hNM : N ≤ M) (ha : a ∈ grid N)
    (hb : b ∈ grid N) : b - a ∈ square M := by
  rw [mem_grid] at ha hb
  rw [mem_square, Prod.fst_sub, Prod.snd_sub]
  omega

/-- The points of `[-2 N, 2 N]²` on the circle about the origin through `y - x`, on two lines
orthogonal to `y - x`, or on the line through the origin and `y - x`. -/
private def thin (N : ℕ) (x y : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (square (2 * N)).filter fun v =>
    normSq v = normSq (y - x) ∨
    (y - x).1 * v.1 + (y - x).2 * v.2 = (normSq y - normSq x) / 2 ∨
    (y - x).1 * v.1 + (y - x).2 * v.2 = (y - x).1 * (x + y).1 + (y - x).2 * (x + y).2 ∨
    (y - x).2 * v.1 + -(y - x).1 * v.2 = 0

private lemma card_thin_le {N : ℕ} {x y : ℤ × ℤ} (hx : x ∈ grid N) (hy : y ∈ grid N)
    (hxy : x ≠ y) :
    ((thin N x y).card : ℝ) ≤ √(circleConst * N) + 18 * N * weight (y - x) := by
  have hu : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have huN : y - x ∈ square (2 * N) := sub_mem_square (by omega) hx hy
  have h₁ : (((square (2 * N)).filter fun v => normSq v = normSq (y - x)).card : ℝ) ≤
      √(circleConst * N) :=
    Real.le_sqrt_of_sq_le
      (by exact_mod_cast card_circle_le (2 * N) hu (sub_mem_square le_rfl hx hy))
  have h₂ := card_line_le hu huN ((normSq y - normSq x) / 2)
  have h₃ := card_line_le hu huN ((y - x).1 * (x + y).1 + (y - x).2 * (x + y).2)
  have h₄ : (((square (2 * N)).filter fun v =>
      (y - x).2 * v.1 + -(y - x).1 * v.2 = 0).card : ℝ) ≤ 3 * (2 * N : ℕ) * weight (y - x) := by
    have hw : weight ((y - x).2, -(y - x).1) = weight (y - x) := by
      simp only [weight, supAbs, Int.gcd_neg, Int.natAbs_neg]
      rw [Int.gcd_comm, max_comm]
    rw [← hw]
    refine card_line_le (u := ((y - x).2, -(y - x).1)) (fun h => hu ?_) ?_ 0
    · exact Prod.ext (neg_eq_zero.mp (congrArg Prod.snd h)) (congrArg Prod.fst h)
    · rw [mem_square] at huN ⊢
      simpa only [Int.natAbs_neg] using huN.symm
  have hunion : ∀ {S T : Finset (ℤ × ℤ)} {r t : ℝ}, (S.card : ℝ) ≤ r → (T.card : ℝ) ≤ t →
      ((S ∪ T).card : ℝ) ≤ r + t := fun {S T} _ _ hS hT =>
    (show ((S ∪ T).card : ℝ) ≤ S.card + T.card by
      exact_mod_cast Finset.card_union_le S T).trans (add_le_add hS hT)
  rw [thin, Finset.filter_or, Finset.filter_or, Finset.filter_or]
  refine (hunion h₁ (hunion h₂ (hunion h₃ h₄))).trans (le_of_eq ?_)
  push_cast
  ring

/-- The base pairs of distinct points of `[0, N)²`, each with two points of its thin set. -/
private def thinPairs (N : ℕ) : Finset (Σ _ : (ℤ × ℤ) × (ℤ × ℤ), (ℤ × ℤ) × (ℤ × ℤ)) :=
  (grid N).offDiag.sigma fun p => thin N p.1 p.2 ×ˢ thin N p.1 p.2

private lemma exists_card_thinPairs_le : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    ((thinPairs N).card : ℝ) ≤ C * N ^ 5 := by
  obtain ⟨C, hC, hw⟩ := exists_sum_weight_sq_le
  refine ⟨18 * circleConst + 648 * C, by positivity, fun N => ?_⟩
  -- the bound for the size of a thin set, squared
  set F : ℤ × ℤ → ℝ := fun u => 2 * (circleConst * N) + 648 * N ^ 2 * weight u ^ 2 with hF
  have hthin : ∀ p ∈ (grid N).offDiag, ((thin N p.1 p.2 ×ˢ thin N p.1 p.2).card : ℝ) ≤
      F (p.2 - p.1) := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_offDiag.mp hp
    have h₁ := card_thin_le hp1 hp2 hp3
    have h₂ : √((circleConst : ℝ) * N) ^ 2 = circleConst * N := Real.sq_sqrt (by positivity)
    calc ((thin N p.1 p.2 ×ˢ thin N p.1 p.2).card : ℝ) = ((thin N p.1 p.2).card : ℝ) ^ 2 := by
          rw [Finset.card_product, Nat.cast_mul, sq]
      _ ≤ (√(circleConst * N) + 18 * N * weight (p.2 - p.1)) ^ 2 := by gcongr
      _ ≤ 2 * (√(circleConst * N) ^ 2 + (18 * N * weight (p.2 - p.1)) ^ 2) := add_sq_le
      _ = F (p.2 - p.1) := by rw [h₂, hF]; ring
  have hdiff : ∑ p ∈ (grid N).offDiag, F (p.2 - p.1) ≤
      ∑ q ∈ grid N ×ˢ (square N).erase 0, F q.2 := by
    have hinj : Set.InjOn (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (p.1, p.2 - p.1)) (grid N).offDiag := by
      rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [sub_left_inj.mp h]
    rw [← Finset.sum_image (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => F q.2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => by positivity
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_product.mpr ⟨hp1, Finset.mem_erase.mpr
      ⟨sub_ne_zero.mpr hp3.symm, sub_mem_square le_rfl hp1 hp2⟩⟩
  have hcard : (((square N).erase 0).card : ℝ) * N ≤ 9 * N ^ 3 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have h₁ : ((square N).erase 0).card ≤ (2 * N + 1) * (2 * N + 1) := by
      refine Finset.card_erase_le.trans (le_of_eq ?_)
      simp only [square, Finset.card_product, Int.card_Icc]
      congr 1 <;> omega
    have h₂ : (2 * N + 1) * (2 * N + 1) ≤ 9 * N ^ 2 := by nlinarith
    calc (((square N).erase 0).card : ℝ) * N ≤ (9 * N ^ 2 : ℕ) * N := by
          gcongr
          exact h₁.trans h₂
      _ = _ := by push_cast; ring
  rw [thinPairs, Finset.card_sigma, Nat.cast_sum]
  calc ∑ p ∈ (grid N).offDiag, ((thin N p.1 p.2 ×ˢ thin N p.1 p.2).card : ℝ)
      ≤ ∑ q ∈ grid N ×ˢ (square N).erase 0, F q.2 := (Finset.sum_le_sum hthin).trans hdiff
    _ = N ^ 2 * (2 * circleConst * (((square N).erase 0).card * N) +
          648 * N ^ 2 * ∑ u ∈ (square N).erase 0, weight u ^ 2) := by
        rw [Finset.sum_product]
        simp only [hF, Finset.sum_const, card_grid, nsmul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        push_cast
        ring
    _ ≤ N ^ 2 * (2 * circleConst * (9 * N ^ 3) + 648 * N ^ 2 * (C * N)) := by
        gcongr
        exact hw N
    _ = _ := by ring

/-! ### The four-point patterns -/

/-- A quadruple of integer points. -/
private abbrev Quad := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

/-- The squared distance of two integer points. -/
private def sqDist (a b : ℤ × ℤ) : ℤ := normSq (b - a)

private lemma sqDist_comm (a b : ℤ × ℤ) : sqDist a b = sqDist b a :=
  congrArg₂ (· + ·) (sub_sq_comm b.1 a.1) (sub_sq_comm b.2 a.2)

/-- The labelled four-point patterns with two coincidences among the squared distances: a star,
a path, an isosceles trapezoid that is no parallelogram, a kite, and three further patterns
containing an isosceles triangle. -/
private def Pattern (a b c d : ℤ × ℤ) : Prop :=
  (sqDist a b = sqDist a c ∧ sqDist a b = sqDist a d) ∨
  (sqDist a b = sqDist b c ∧ sqDist b c = sqDist c d) ∨
  (sqDist a b = sqDist c d ∧ sqDist a c = sqDist b d ∧ a + d ≠ b + c) ∨
  (sqDist a b = sqDist a c ∧ sqDist b d = sqDist c d) ∨
  (sqDist a b = sqDist a c ∧ sqDist a d = sqDist b c) ∨
  (sqDist a b = sqDist a c ∧ sqDist a d = sqDist b d) ∨
  (sqDist a b = sqDist a c ∧ sqDist b c = sqDist b d)

open Classical in
/-- The quadruples of points of `[0, N)²` that form one of the patterns. -/
private noncomputable def patterns (N : ℕ) : Finset Quad :=
  (grid N ×ˢ grid N ×ˢ grid N ×ˢ grid N).filter fun q =>
    q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ Pattern q.1 q.2.1 q.2.2.1 q.2.2.2

private lemma mem_thin_of_normSq_eq {N : ℕ} {x y a b : ℤ × ℤ} (ha : a ∈ grid N) (hb : b ∈ grid N)
    (h : sqDist a b = sqDist x y) : b - a ∈ thin N x y :=
  Finset.mem_filter.mpr ⟨sub_mem_square (by omega) ha hb, Or.inl h⟩

private lemma mem_thin_of_equidistant {N : ℕ} {x y a : ℤ × ℤ} (ha : a ∈ grid N)
    (h : sqDist a x = sqDist a y) : a ∈ thin N x y := by
  refine Finset.mem_filter.mpr ⟨?_, Or.inr (Or.inl ?_)⟩
  · rw [mem_grid] at ha
    rw [mem_square]
    omega
  · refine (Int.ediv_eq_of_eq_mul_right two_ne_zero ?_).symm
    simp only [sqDist, normSq, Prod.fst_sub, Prod.snd_sub] at h ⊢
    linear_combination -h

/-- In an isosceles trapezoid that is no parallelogram, the sum of two opposite vertices and
their difference lie on lines given by the other two vertices. -/
private lemma mem_thin_of_trapezoid {N : ℕ} {a b c d : ℤ × ℤ} (ha : a ∈ grid N) (hd : d ∈ grid N)
    (h₁ : sqDist a b = sqDist c d) (h₂ : sqDist a c = sqDist b d) (h : a + d ≠ b + c) :
    a + d ∈ thin N b c ∧ d - a ∈ thin N b c := by
  have hs : a + d ∈ square (2 * N) := by
    rw [mem_grid] at ha hd
    rw [mem_square, Prod.fst_add, Prod.snd_add]
    omega
  refine ⟨Finset.mem_filter.mpr ⟨hs, Or.inr (Or.inr (Or.inl ?_))⟩,
    Finset.mem_filter.mpr ⟨sub_mem_square (by omega) ha hd, Or.inr (Or.inr (Or.inr ?_))⟩⟩ <;>
  clear hs ha hd <;>
  obtain ⟨a₁, a₂⟩ := a <;> obtain ⟨b₁, b₂⟩ := b <;> obtain ⟨c₁, c₂⟩ := c <;>
  obtain ⟨d₁, d₂⟩ := d <;>
  simp only [sqDist, normSq, Prod.mk_sub_mk, Prod.mk_add_mk, ne_eq, Prod.mk.injEq,
    not_and_or] at h₁ h₂ h ⊢
  · refine mul_left_cancel₀ two_ne_zero ?_
    linear_combination h₁ - h₂
  · have e₁ : 2 * ((a₁ + d₁ - (b₁ + c₁)) * (c₁ - b₁) + (a₂ + d₂ - (b₂ + c₂)) * (c₂ - b₂)) = 0 := by
      linear_combination h₁ - h₂
    have e₂ : 2 * ((a₁ + d₁ - (b₁ + c₁)) * (d₁ - a₁) + (a₂ + d₂ - (b₂ + c₂)) * (d₂ - a₂)) = 0 := by
      linear_combination -h₁ - h₂
    refine mul_left_cancel₀ two_ne_zero ?_
    rcases h with h | h <;> refine mul_left_cancel₀ (sub_ne_zero.mpr h) ?_
    · linear_combination (c₂ - b₂) * e₂ - (d₂ - a₂) * e₁
    · linear_combination (d₁ - a₁) * e₁ - (c₁ - b₁) * e₂

/-- **The grid counting lemma.** The grid `[0, N)²` contains `O(N⁵)` patterns. -/
private lemma exists_card_patterns_le : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    ((patterns N).card : ℝ) ≤ C * N ^ 5 := by
  classical
  obtain ⟨C, hC, h⟩ := exists_card_thinPairs_le
  refine ⟨7 * C, by positivity, fun N => ?_⟩
  -- a base pair and two confined points for each pattern
  let φ : Fin 7 → Quad → Σ _ : (ℤ × ℤ) × (ℤ × ℤ), (ℤ × ℤ) × (ℤ × ℤ) :=
    ![fun q => ⟨(q.1, q.2.1), q.2.2.1 - q.1, q.2.2.2 - q.1⟩,
      fun q => ⟨(q.2.1, q.2.2.1), q.1 - q.2.1, q.2.2.2 - q.2.2.1⟩,
      fun q => ⟨(q.2.1, q.2.2.1), q.1 + q.2.2.2, q.2.2.2 - q.1⟩,
      fun q => ⟨(q.2.1, q.2.2.1), q.1, q.2.2.2⟩,
      fun q => ⟨(q.2.1, q.2.2.1), q.1, q.2.2.2 - q.1⟩,
      fun q => ⟨(q.1, q.2.1), q.2.2.1 - q.1, q.2.2.2⟩,
      fun q => ⟨(q.2.1, q.2.2.1), q.1, q.2.2.2 - q.2.1⟩]
  have hφ : ∀ i, Function.Injective (φ i) := by
    intro i
    fin_cases i <;>
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ hq
      simp only [φ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Sigma.mk.injEq,
        Prod.mk.injEq, Prod.mk_sub_mk, Prod.mk_add_mk, heq_eq_eq] at hq ⊢
      omega
  have hmem : ∀ q ∈ patterns N, ∃ i, φ i q ∈ thinPairs N := by
    rintro ⟨a, b, c, d⟩ hq
    simp only [patterns, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨ha, hb, hc, hd⟩, hab, hbc, hq⟩ := hq
    have hab' : (a, b) ∈ (grid N).offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
    have hbc' : (b, c) ∈ (grid N).offDiag := Finset.mem_offDiag.mpr ⟨hb, hc, hbc⟩
    have mk : ∀ {p : (ℤ × ℤ) × (ℤ × ℤ)} {u v : ℤ × ℤ}, p ∈ (grid N).offDiag → u ∈ thin N p.1 p.2 →
        v ∈ thin N p.1 p.2 → (⟨p, u, v⟩ : Σ _ : (ℤ × ℤ) × (ℤ × ℤ), (ℤ × ℤ) × (ℤ × ℤ)) ∈
          thinPairs N := fun hp hu hv =>
      Finset.mem_sigma.mpr ⟨hp, Finset.mem_product.mpr ⟨hu, hv⟩⟩
    rcases hq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨0, mk hab' (mem_thin_of_normSq_eq ha hc h₁.symm)
        (mem_thin_of_normSq_eq ha hd h₂.symm)⟩
    · exact ⟨1, mk hbc' (mem_thin_of_normSq_eq hb ha ((sqDist_comm _ _).trans h₁))
        (mem_thin_of_normSq_eq hc hd h₂.symm)⟩
    · obtain ⟨h₄, h₅⟩ := mem_thin_of_trapezoid ha hd h₁ h₂ h₃
      exact ⟨2, mk hbc' h₄ h₅⟩
    · refine ⟨3, mk hbc' (mem_thin_of_equidistant ha h₁) (mem_thin_of_equidistant hd ?_)⟩
      rw [sqDist_comm d b, sqDist_comm d c, h₂]
    · exact ⟨4, mk hbc' (mem_thin_of_equidistant ha h₁) (mem_thin_of_normSq_eq ha hd h₂)⟩
    · refine ⟨5, mk hab' (mem_thin_of_normSq_eq ha hc h₁.symm) (mem_thin_of_equidistant hd ?_)⟩
      rw [sqDist_comm d a, sqDist_comm d b, h₂]
    · exact ⟨6, mk hbc' (mem_thin_of_equidistant ha h₁) (mem_thin_of_normSq_eq hb hd h₂.symm)⟩
  have hcard : (patterns N).card ≤ 7 * (thinPairs N).card := by
    have hsub : patterns N ⊆ Finset.univ.biUnion fun i =>
        (patterns N).filter fun q => φ i q ∈ thinPairs N := fun q hq => by
      obtain ⟨i, hi⟩ := hmem q hq
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hq, hi⟩⟩
    have h7 := Finset.card_biUnion_le_card_mul Finset.univ
      (fun i => (patterns N).filter fun q => φ i q ∈ thinPairs N) (thinPairs N).card fun i _ =>
        Finset.card_le_card_of_injOn (φ i)
          (fun q hq => (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2) (hφ i).injOn
    rw [Finset.card_univ, Fintype.card_fin] at h7
    exact (Finset.card_le_card hsub).trans h7
  calc ((patterns N).card : ℝ) ≤ ((7 * (thinPairs N).card : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = 7 * (thinPairs N).card := by push_cast; ring
    _ ≤ 7 * (C * N ^ 5) := by gcongr; exact h N
    _ = _ := by ring

/-! ### Four points with at most four distances -/

/-- No three distinct integer points form an equilateral triangle. -/
private lemma not_equilateral {a b c : ℤ × ℤ} (hab : a ≠ b) (h₁ : sqDist a b = sqDist a c)
    (h₂ : sqDist a b = sqDist b c) : False := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨c₁, c₂⟩ := c
  simp only [sqDist, normSq, Prod.mk_sub_mk] at h₁ h₂
  set m := (b₁ - a₁) ^ 2 + (b₂ - a₂) ^ 2 with hm
  have hm0 : 0 < m := by
    rcases (not_and_or.mp (fun h => hab (Prod.ext h.1 h.2)) : ¬ a₁ = b₁ ∨ ¬ a₂ = b₂) with h | h
    · have := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h))
      positivity
    · have := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h))
      positivity
  -- four times the squared determinant is three times a square
  have h3 : (2 * ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁))) ^ 2 = 3 * m ^ 2 := by
    have hdot : 2 * ((b₁ - a₁) * (c₁ - a₁) + (b₂ - a₂) * (c₂ - a₂)) = m := by
      linear_combination h₂ - hm - h₁
    have hid : (2 * ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁))) ^ 2 +
        (2 * ((b₁ - a₁) * (c₁ - a₁) + (b₂ - a₂) * (c₂ - a₂))) ^ 2 =
        4 * (((b₁ - a₁) ^ 2 + (b₂ - a₂) ^ 2) * ((c₁ - a₁) ^ 2 + (c₂ - a₂) ^ 2)) := by ring
    rw [hdot, ← hm, ← h₁] at hid
    linarith
  have h4 : Irrational (√(3 : ℕ)) := Nat.prime_three.irrational_sqrt
  refine h4 ⟨|2 * ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁))| / m, ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h5 : ((2 * ((b₁ - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁)) : ℤ) : ℝ) ^ 2 =
      3 * (m : ℝ) ^ 2 := by exact_mod_cast h3
  push_cast at h5 ⊢
  rw [div_mul_div_comm, abs_mul_abs_self, eq_div_iff (by positivity)]
  linear_combination -h5

private lemma five_le_card {V : Finset ℤ} {x₀ x₁ x₂ x₃ x₄ : ℤ} (h₀ : x₀ ∈ V) (h₁ : x₁ ∈ V)
    (h₂ : x₂ ∈ V) (h₃ : x₃ ∈ V) (h₄ : x₄ ∈ V) (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₀₃ : x₀ ≠ x₃)
    (h₀₄ : x₀ ≠ x₄) (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₁₄ : x₁ ≠ x₄) (h₂₃ : x₂ ≠ x₃)
    (h₂₄ : x₂ ≠ x₄) (h₃₄ : x₃ ≠ x₄) : 5 ≤ V.card := by
  have h : ({x₀, x₁, x₂, x₃, x₄} : Finset ℤ).card = 5 := by
    simp [*]
  rw [← h]
  exact Finset.card_le_card (by simp [Finset.insert_subset_iff, *])

/-- The squared distances between distinct points of a finite set of integer points. -/
private def sqDistSet (S : Finset (ℤ × ℤ)) : Finset ℤ := S.offDiag.image fun p => sqDist p.1 p.2

/-- Four distinct integer points, no parallelogram among them, that form none of the patterns
in any order determine at least five squared distances. -/
private lemma five_le_card_sqDistSet {S : Finset (ℤ × ℤ)} (hS : S.card = 4)
    (hpar : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a + d ≠ b + c)
    (hpat : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ Pattern a b c d) :
    5 ≤ (sqDistSet S).card := by
  have hmem : ∀ {a b}, a ∈ S → b ∈ S → a ≠ b → sqDist a b ∈ sqDistSet S := fun ha hb hab =>
    Finset.mem_image.mpr ⟨(_, _), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
  -- a coincidence between adjacent edges
  have hadj : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → sqDist a b = sqDist a c → 5 ≤ (sqDistSet S).card := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd h
    have h₁ := hpat a ha b hb c hc d hd hab hac had hbc hbd hcd
    have h₂ := hpat a ha c hc b hb d hd hac hab had hbc.symm hcd hbd
    have h₃ := hpat c hc a ha b hb d hd hac.symm hbc.symm hcd hab had hbd
    have h₄ := hpat b hb a ha c hc d hd hab.symm hbc hbd hac had hcd
    simp only [Pattern, not_or, not_and] at h₁ h₂ h₃ h₄
    rw [sqDist_comm c a] at h₃
    rw [sqDist_comm b a] at h₄
    rw [sqDist_comm c b] at h₂
    exact five_le_card (hmem ha hb hab) (hmem ha hd had) (hmem hb hc hbc) (hmem hb hd hbd)
      (hmem hc hd hcd) (h₁.1 h) (fun h' => not_equilateral hab h h') (h₃.2.1 h.symm)
      (fun h' => h₄.2.1 h (h.symm.trans h')) (h₁.2.2.2.2.1 h) (h₁.2.2.2.2.2.1 h)
      (h₂.2.2.2.2.2.1 h.symm) (h₁.2.2.2.2.2.2 h) (h₂.2.2.2.2.2.2 h.symm) (h₁.2.2.2.1 h)
  by_contra hlt
  replace hadj : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → sqDist a b ≠ sqDist a c := fun a ha b hb c hc d hd hab hac had hbc hbd hcd h =>
    hlt (hadj a ha b hb c hc d hd hab hac had hbc hbd hcd h)
  -- a coincidence between opposite edges
  have hopp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → sqDist a b = sqDist c d → sqDist a c ≠ sqDist b d := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd h h'
    exact hpat a ha b hb c hc d hd hab hac had hbc hbd hcd
      (Or.inr (Or.inr (Or.inl ⟨h, h', hpar a ha b hb c hc d hd hab hac⟩)))
  obtain ⟨a, T, haT, rfl, hT⟩ := Finset.card_eq_succ.mp hS
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp hT
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haT
  obtain ⟨hab, hac, had⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d := haT
  have ha : a ∈ insert a ({b, c, d} : Finset (ℤ × ℤ)) := by simp
  have hb : b ∈ insert a ({b, c, d} : Finset (ℤ × ℤ)) := by simp
  have hc : c ∈ insert a ({b, c, d} : Finset (ℤ × ℤ)) := by simp
  have hd : d ∈ insert a ({b, c, d} : Finset (ℤ × ℤ)) := by simp
  have n₁ := hadj a ha b hb c hc d hd hab hac had hbc hbd hcd
  have n₂ := hadj a ha b hb d hd c hc hab had hac hbd hbc hcd.symm
  have n₃ := hadj a ha c hc d hd b hb hac had hab hcd hbc.symm hbd.symm
  have n₄ := hadj b hb a ha c hc d hd hab.symm hbc hbd hac had hcd
  have n₅ := hadj b hb a ha d hd c hc hab.symm hbd hbc had hac hcd.symm
  have n₆ := hadj b hb c hc d hd a ha hbc hbd hab.symm hcd hac.symm had.symm
  have n₇ := hadj c hc a ha b hb d hd hac.symm hbc.symm hcd hab had hbd
  have n₈ := hadj c hc a ha d hd b hb hac.symm hcd hbc.symm had hab hbd.symm
  have n₉ := hadj c hc b hb d hd a ha hbc.symm hcd hac.symm hbd hab.symm had.symm
  have n₁₀ := hadj d hd a ha b hb c hc had.symm hbd.symm hcd.symm hab hac hbc
  have n₁₁ := hadj d hd a ha c hc b hb had.symm hcd.symm hbd.symm hac hab hbc.symm
  have n₁₂ := hadj d hd b hb c hc a ha hbd.symm hcd.symm had.symm hbc hab.symm hac.symm
  rw [sqDist_comm b a] at n₄ n₅
  rw [sqDist_comm c a] at n₇ n₈
  rw [sqDist_comm c b] at n₇ n₉
  rw [sqDist_comm d a] at n₁₀ n₁₁
  rw [sqDist_comm d b] at n₁₀ n₁₂
  rw [sqDist_comm d c] at n₁₁ n₁₂
  have o₁ := hopp a ha b hb c hc d hd hab hac had hbc hbd hcd
  have o₂ := hopp a ha b hb d hd c hc hab had hac hbd hbc hcd.symm
  have o₃ := hopp a ha c hc d hd b hb hac had hab hcd hbc.symm hbd.symm
  rw [sqDist_comm d c] at o₂
  rw [sqDist_comm d b, sqDist_comm c b] at o₃
  have mab := hmem ha hb hab
  have mac := hmem ha hc hac
  have mad := hmem ha hd had
  have mbc := hmem hb hc hbc
  have mbd := hmem hb hd hbd
  have mcd := hmem hc hd hcd
  apply hlt
  by_cases e₁ : sqDist a b = sqDist c d
  · exact five_le_card mab mac mad mbc mbd n₁ n₂ n₄ n₅ n₃ n₇ (o₁ e₁) (o₂ e₁) n₁₀ n₆
  by_cases e₂ : sqDist a c = sqDist b d
  · exact five_le_card mab mcd mac mad mbc e₁ n₁ n₂ n₄ n₈.symm n₁₁.symm n₉.symm n₃ n₇ (o₃ e₂)
  · exact five_le_card mab mcd mac mbd mad e₁ n₁ n₅ n₂ n₈.symm n₁₂.symm n₁₁.symm e₂ n₃ n₁₀.symm

/-! ### Curves over a finite field -/

section Curves

variable {K : Type*} [Field K]

/-- The point `P` lies on the curve `(x + l y)² = c x + d y + e` with parameters
`w = (l, c, d, e)`. -/
private def OnCurve (w : K × K × K × K) (P : K × K) : Prop :=
  (P.1 + w.1 * P.2) ^ 2 = w.2.1 * P.1 + w.2.2.1 * P.2 + w.2.2.2

private lemma OnCurve.eq_of_coord_eq {w : K × K × K × K} (hw : w.2.2.1 ≠ w.1 * w.2.1)
    {P Q : K × K} (hP : OnCurve w P) (hQ : OnCurve w Q)
    (h : P.1 + w.1 * P.2 = Q.1 + w.1 * Q.2) : P = Q := by
  unfold OnCurve at hP hQ
  have hy : P.2 = Q.2 := by
    have h0 : (w.2.2.1 - w.1 * w.2.1) * (P.2 - Q.2) = 0 := by
      linear_combination hQ - hP + (P.1 + w.1 * P.2 + (Q.1 + w.1 * Q.2) - w.2.1) * h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hw))
  exact Prod.ext (by rw [hy] at h; exact add_right_cancel h) hy

/-- A nondegenerate curve has no three collinear points. -/
private lemma OnCurve.not_collinear {w : K × K × K × K} (hw : w.2.2.1 ≠ w.1 * w.2.1)
    {P Q R : K × K} (hP : OnCurve w P) (hQ : OnCurve w Q) (hR : OnCurve w R)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R) :
    (Q.1 - P.1) * (R.2 - P.2) - (R.1 - P.1) * (Q.2 - P.2) ≠ 0 := by
  intro h
  have h0 : ((Q.1 + w.1 * Q.2) - (P.1 + w.1 * P.2)) *
      (((R.1 + w.1 * R.2) - (P.1 + w.1 * P.2)) * ((R.1 + w.1 * R.2) - (Q.1 + w.1 * Q.2))) = 0 := by
    unfold OnCurve at hP hQ hR
    linear_combination ((Q.1 + w.1 * Q.2) - (P.1 + w.1 * P.2)) * (hR - hP) -
      ((R.1 + w.1 * R.2) - (P.1 + w.1 * P.2)) * (hQ - hP) + (w.2.2.1 - w.1 * w.2.1) * h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact hPQ (hP.eq_of_coord_eq hw hQ (sub_eq_zero.mp h1).symm)
  rcases mul_eq_zero.mp h1 with h1 | h1
  · exact hPR (hP.eq_of_coord_eq hw hR (sub_eq_zero.mp h1).symm)
  · exact hQR (hQ.eq_of_coord_eq hw hR (sub_eq_zero.mp h1).symm)

/-- A nondegenerate curve contains no parallelogram. -/
private lemma OnCurve.not_parallelogram (h2 : (2 : K) ≠ 0) {w : K × K × K × K}
    (hw : w.2.2.1 ≠ w.1 * w.2.1) {P Q R S : K × K} (hP : OnCurve w P) (hQ : OnCurve w Q)
    (hR : OnCurve w R) (hS : OnCurve w S) (hPQ : P ≠ Q) (hPR : P ≠ R) : P + S ≠ Q + R := by
  intro h
  have hx : P.1 + S.1 = Q.1 + R.1 := congrArg Prod.fst h
  have hy : P.2 + S.2 = Q.2 + R.2 := congrArg Prod.snd h
  have h0 : 2 * (((P.1 + w.1 * P.2) - (Q.1 + w.1 * Q.2)) *
      ((P.1 + w.1 * P.2) - (R.1 + w.1 * R.2))) = 0 := by
    unfold OnCurve at hP hQ hR hS
    have hS1 : S.1 = Q.1 + R.1 - P.1 := by linear_combination hx
    have hS2 : S.2 = Q.2 + R.2 - P.2 := by linear_combination hy
    rw [hS1, hS2] at hS
    linear_combination hP + hS - hQ - hR
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2) with h1 | h1
  · exact hPQ (hP.eq_of_coord_eq hw hQ (sub_eq_zero.mp h1))
  · exact hPR (hP.eq_of_coord_eq hw hR (sub_eq_zero.mp h1))

/-- A quadratic equation with a nonzero coefficient has at most two solutions. -/
private lemma card_quadratic_le [Fintype K] [DecidableEq K] {a b c : K}
    (h : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    (Finset.univ.filter fun l : K => a * l ^ 2 + b * l + c = 0).card ≤ 2 := by
  by_contra! hlt
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  have h₁ : a * (x + y) + b = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hxy)
    linear_combination hx - hy
  have h₂ : a * (x + z) + b = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hxz)
    linear_combination hx - hz
  have ha : a = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hyz)
    linear_combination h₁ - h₂
  subst ha
  have hb : b = 0 := by linear_combination h₁
  subst hb
  exact h ⟨rfl, rfl, by linear_combination hx⟩

open Classical in
/-- Four points, no three of them collinear with the first, lie together on at most two of
the curves. -/
private lemma card_curves_through_four_le [Fintype K] (h2 : (2 : K) ≠ 0) {P Q R S : K × K}
    (h₁ : (Q.1 - P.1) * (R.2 - P.2) - (R.1 - P.1) * (Q.2 - P.2) ≠ 0)
    (h₂ : (S.1 - P.1) * (R.2 - P.2) - (R.1 - P.1) * (S.2 - P.2) ≠ 0)
    (h₃ : (Q.1 - P.1) * (S.2 - P.2) - (S.1 - P.1) * (Q.2 - P.2) ≠ 0) :
    (Finset.univ.filter fun w : K × K × K × K =>
      OnCurve w P ∧ OnCurve w Q ∧ OnCurve w R ∧ OnCurve w S).card ≤ 2 := by
  -- coordinates centred at `P`, and `S` in terms of `Q` and `R`
  obtain ⟨x₀, y₀⟩ := P
  obtain ⟨x, rfl⟩ : ∃ x, Q = (x₀ + x.1, y₀ + x.2) := ⟨(Q.1 - x₀, Q.2 - y₀), by ext <;> simp⟩
  obtain ⟨y, rfl⟩ : ∃ y, R = (x₀ + y.1, y₀ + y.2) := ⟨(R.1 - x₀, R.2 - y₀), by ext <;> simp⟩
  obtain ⟨z, rfl⟩ : ∃ z, S = (x₀ + z.1, y₀ + z.2) := ⟨(S.1 - x₀, S.2 - y₀), by ext <;> simp⟩
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  obtain ⟨z₁, z₂⟩ := z
  simp only [add_sub_cancel_left] at h₁ h₂ h₃
  obtain ⟨s, hs, t, ht, rfl, rfl⟩ : ∃ s : K, s ≠ 0 ∧ ∃ t : K, t ≠ 0 ∧
      z₁ = s * x₁ + t * y₁ ∧ z₂ = s * x₂ + t * y₂ := by
    refine ⟨_, div_ne_zero h₂ h₁, _, div_ne_zero h₃ h₁, ?_, ?_⟩ <;>
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h₁]
      ring
  -- the first parameter satisfies a quadratic equation, and determines the others
  refine le_trans (Finset.card_le_card_of_injOn (fun w => w.1) ?_ ?_) (card_quadratic_le
    (a := (s * x₂ + t * y₂) ^ 2 - s * x₂ ^ 2 - t * y₂ ^ 2)
    (b := 2 * ((s * x₁ + t * y₁) * (s * x₂ + t * y₂) - s * (x₁ * x₂) - t * (y₁ * y₂)))
    (c := (s * x₁ + t * y₁) ^ 2 - s * x₁ ^ 2 - t * y₁ ^ 2) ?_)
  · intro w hw
    obtain ⟨hP, hQ, hR, hS⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    simp only [OnCurve] at hP hQ hR hS
    linear_combination hS - hP - s * (hQ - hP) - t * (hR - hP)
  · rintro ⟨l, c, d, e⟩ hw ⟨l', c', d', e'⟩ hw' hww
    obtain ⟨hP, hQ, hR, -⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨hP', hQ', hR', -⟩ := (Finset.mem_filter.mp hw').2
    simp only [OnCurve] at hww hP hQ hR hP' hQ' hR'
    subst hww
    obtain rfl : c = c' := by
      refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right h₁)
      linear_combination -y₂ * (hQ - hP - (hQ' - hP')) + x₂ * (hR - hP - (hR' - hP'))
    obtain rfl : d = d' := by
      refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right h₁)
      linear_combination y₁ * (hQ - hP - (hQ' - hP')) - x₁ * (hR - hP - (hR' - hP'))
    obtain rfl : e = e' := by linear_combination hP' - hP
    rfl
  · rintro ⟨ha, hb, hc⟩
    refine mul_ne_zero h2 (mul_ne_zero (pow_ne_zero 2 h₁) (mul_ne_zero hs ht)) ?_
    linear_combination (-2 * (x₂ * y₂)) * hc + (x₁ * y₂ + y₁ * x₂) * hb - 2 * (x₁ * y₁) * ha

variable [Fintype K] [DecidableEq K]

open Classical in
/-- Every point lies on as many nondegenerate curves as there are triples `(l, c, d)` with
`d ≠ l c`. -/
private lemma card_curves_through (P : K × K) :
    ((Finset.univ.filter fun w : K × K × K × K => w.2.2.1 ≠ w.1 * w.2.1).filter
      fun w => OnCurve w P).card =
    (Finset.univ.filter fun v : K × K × K => v.2.2 ≠ v.1 * v.2.1).card := by
  refine Finset.card_nbij' (fun w => (w.1, w.2.1, w.2.2.1))
    (fun v => (v.1, v.2.1, v.2.2, (P.1 + v.1 * P.2) ^ 2 - v.2.1 * P.1 - v.2.2 * P.2)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hw ⊢
    exact hw.1
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hv ⊢
    refine ⟨hv, ?_⟩
    unfold OnCurve
    ring
  · rintro ⟨l, c, d, e⟩ hw
    have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
    unfold OnCurve at hw'
    simp only [Prod.mk.injEq, true_and]
    linear_combination hw'
  · rintro ⟨l, c, d⟩ _
    rfl

/-- There are `|K|` times as many nondegenerate curves as triples `(l, c, d)` with
`d ≠ l c`. -/
private lemma card_curves :
    (Finset.univ.filter fun w : K × K × K × K => w.2.2.1 ≠ w.1 * w.2.1).card =
    (Finset.univ.filter fun v : K × K × K => v.2.2 ≠ v.1 * v.2.1).card * Fintype.card K := by
  rw [← Finset.card_univ (α := K), ← Finset.card_product]
  refine Finset.card_nbij' (fun w => ((w.1, w.2.1, w.2.2.1), w.2.2.2))
    (fun v => (v.1.1, v.1.2.1, v.1.2.2, v.2)) ?_ ?_ ?_ ?_
  · intro w hw
    simpa using hw
  · intro v hv
    simpa using hv
  · intro w _
    rfl
  · intro v _
    rfl

/-- At least half of the triples `(l, c, d)` satisfy `d ≠ l c`. -/
private lemma card_cube_le :
    (Fintype.card K) ^ 3 ≤
      2 * (Finset.univ.filter fun v : K × K × K => v.2.2 ≠ v.1 * v.2.1).card := by
  have h1 : (Finset.univ.filter fun v : K × K × K => v.2.2 = v.1 * v.2.1).card ≤
      (Fintype.card K) ^ 2 := by
    have : (Fintype.card K) ^ 2 = (Finset.univ : Finset (K × K)).card := by
      rw [Finset.card_univ, Fintype.card_prod, sq]
    rw [this]
    refine Finset.card_le_card_of_injOn (fun v => (v.1, v.2.1)) (fun _ _ => Finset.mem_univ _) ?_
    rintro ⟨l, c, d⟩ hv ⟨l', c', d'⟩ hv' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv hv'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hv, hv']
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (K × K × K)))
    (fun v => v.2.2 = v.1 * v.2.1)
  have h3 : (Finset.univ : Finset (K × K × K)).card = (Fintype.card K) ^ 3 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
    ring
  have h4 : 2 * (Fintype.card K) ^ 2 ≤ (Fintype.card K) ^ 3 := by
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    calc 2 * (Fintype.card K) ^ 2 ≤ Fintype.card K * (Fintype.card K) ^ 2 :=
          Nat.mul_le_mul_right _ this
      _ = _ := by ring
  simp only [ne_eq]
  omega

end Curves

/-! ### A random curve modulo a prime -/

/-- Reduction of an integer point modulo `p`. -/
private def red (p : ℕ) (a : ℤ × ℤ) : ZMod p × ZMod p := (a.1, a.2)

private lemma red_injOn {p N : ℕ} (hN : N ≤ p) : Set.InjOn (red p) (grid N) := by
  intro a ha b hb h
  rw [Finset.mem_coe, mem_grid] at ha hb
  simp only [red, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext ?_ ?_
  · have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    omega
  · have := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; omega)
    omega

/-- **Large sets with five distances among any four points.** There is a constant `C` such that,
for every odd prime `p` and every `N ≤ p` with `C N³ ≤ p³`, the grid `[0, N)²` contains a set of at
least `N² / (2 p)` points in which any four points determine at least five squared distances. -/
private lemma exists_good_subset : ∃ C : ℝ, 0 < C ∧ ∀ p N : ℕ, p.Prime → p ≠ 2 → N ≤ p →
    C * N ^ 3 ≤ p ^ 3 → ∃ A ⊆ grid N, (N : ℝ) ^ 2 ≤ 2 * p * A.card ∧
      ∀ S ⊆ A, S.card = 4 → 5 ≤ (sqDistSet S).card := by
  classical
  obtain ⟨C, hC, hT⟩ := exists_card_patterns_le
  refine ⟨8 * C, by positivity, fun p N hp hp2 hNp hN => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
    exact Ring.two_ne_zero (by rw [ringChar.eq (ZMod p) p]; exact hp2)
  -- the nondegenerate curves, and the grid points and patterns on each
  set Ω : Finset (ZMod p × ZMod p × ZMod p × ZMod p) :=
    Finset.univ.filter fun w => w.2.2.1 ≠ w.1 * w.2.1
  set m := (Finset.univ.filter fun v : ZMod p × ZMod p × ZMod p => v.2.2 ≠ v.1 * v.2.1).card
  let A : ZMod p × ZMod p × ZMod p × ZMod p → Finset (ℤ × ℤ) := fun w =>
    (grid N).filter fun a => OnCurve w (red p a)
  let T : ZMod p × ZMod p × ZMod p × ZMod p → Finset Quad := fun w =>
    (patterns N).filter fun q => (OnCurve w (red p q.1) ∧ OnCurve w (red p q.2.1) ∧
      OnCurve w (red p q.2.2.1) ∧ OnCurve w (red p q.2.2.2)) ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2
  have hpatmem : ∀ {q}, q ∈ patterns N → (q.1 ∈ grid N ∧ q.2.1 ∈ grid N ∧ q.2.2.1 ∈ grid N ∧
      q.2.2.2 ∈ grid N) ∧ q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 := by
    intro q hq
    simp only [patterns, Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have hred : ∀ {a b : ℤ × ℤ}, a ∈ grid N → b ∈ grid N → a ≠ b → red p a ≠ red p b :=
    fun ha hb hab h => hab (red_injOn hNp ha hb h)
  have hA : ∑ w ∈ Ω, (A w).card = N ^ 2 * m := by
    simp only [A, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [← Finset.card_filter]
    rw [Finset.sum_congr rfl fun a _ => card_curves_through (red p a), Finset.sum_const, card_grid,
      smul_eq_mul]
  have hTsum : ∑ w ∈ Ω, (T w).card ≤ 2 * (patterns N).card := by
    simp only [T, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [← Finset.card_filter]
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨⟨ha, hb, hc, hd⟩, hab, hbc⟩ := hpatmem hq
    by_cases h : ∃ w ∈ Ω, (OnCurve w (red p q.1) ∧ OnCurve w (red p q.2.1) ∧
        OnCurve w (red p q.2.2.1) ∧ OnCurve w (red p q.2.2.2)) ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2
    · obtain ⟨w, hw, ⟨oa, ob, oc, od⟩, hac, had, hbd, hcd⟩ := h
      have hw' := (Finset.mem_filter.mp hw).2
      refine (Finset.card_le_card ?_).trans (card_curves_through_four_le h2
        (oa.not_collinear hw' ob oc (hred ha hb hab) (hred ha hc hac) (hred hb hc hbc))
        (oa.not_collinear hw' od oc (hred ha hd had) (hred ha hc hac) (hred hd hc hcd.symm))
        (oa.not_collinear hw' ob od (hred ha hb hab) (hred ha hd had) (hred hb hd hbd)))
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
    · rw [Finset.filter_eq_empty_iff.mpr fun w hw hw' => h ⟨w, hw, hw'⟩]
      simp
  -- one curve is at least as good as the average
  have hcard : Ω.card = m * p := by
    have := card_curves (K := ZMod p)
    rwa [ZMod.card] at this
  have hm3 : p ^ 3 ≤ 2 * m := by
    have := card_cube_le (K := ZMod p)
    rwa [ZMod.card] at this
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hm0 : 0 < m := by
    have : 0 < p ^ 3 := pow_pos hp.pos 3
    omega
  have hΩne : Ω.Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.mul_pos hm0 hp.pos
  obtain ⟨w, hw, hwle⟩ : ∃ w ∈ Ω, (N : ℝ) ^ 2 / (2 * p) ≤ ((A w).card : ℝ) - (T w).card := by
    refine Finset.exists_le_of_sum_le hΩne ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Finset.sum_sub_distrib, ← Nat.cast_sum,
      ← Nat.cast_sum, hA]
    have h3 : ((∑ w ∈ Ω, (T w).card : ℕ) : ℝ) ≤ 2 * (C * N ^ 5) := by
      calc ((∑ w ∈ Ω, (T w).card : ℕ) : ℝ) ≤ ((2 * (patterns N).card : ℕ) : ℝ) :=
            Nat.cast_le.mpr hTsum
        _ = 2 * (patterns N).card := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hT N) two_pos.le
    have h4 : 2 * (C * (N : ℝ) ^ 5) ≤ (N : ℝ) ^ 2 * m / 2 := by
      have h5 : (p : ℝ) ^ 3 ≤ 2 * m := by exact_mod_cast hm3
      have h6 : 8 * C * (N : ℝ) ^ 3 ≤ 2 * m := hN.trans h5
      calc 2 * (C * (N : ℝ) ^ 5) = (N : ℝ) ^ 2 * (8 * C * (N : ℝ) ^ 3) / 4 := by ring
        _ ≤ (N : ℝ) ^ 2 * (2 * m) / 4 := by gcongr
        _ = _ := by ring
    have h7 : ((m * p : ℕ) : ℝ) * ((N : ℝ) ^ 2 / (2 * p)) = (N : ℝ) ^ 2 * m / 2 := by
      push_cast
      field_simp
    rw [h7]
    push_cast at h3 ⊢
    linarith
  have hw' := (Finset.mem_filter.mp hw).2
  -- delete the first point of every pattern on the curve
  refine ⟨A w \ (T w).image fun q => q.1, Finset.sdiff_subset.trans (Finset.filter_subset _ _),
    ?_, ?_⟩
  · have h3 : (A w).card ≤ (A w \ (T w).image fun q => q.1).card + (T w).card := by
      have h4 := Finset.le_card_sdiff ((T w).image fun q => q.1) (A w)
      have h5 : ((T w).image fun q => q.1).card ≤ (T w).card := Finset.card_image_le
      omega
    have h4 : ((A w).card : ℝ) ≤ (A w \ (T w).image fun q => q.1).card + (T w).card := by
      exact_mod_cast h3
    have h5 : (N : ℝ) ^ 2 / (2 * p) ≤ (A w \ (T w).image fun q => q.1).card := by linarith
    rw [div_le_iff₀ (by positivity)] at h5
    linarith
  · intro S hS hS4
    have hS' : ∀ a ∈ S, a ∈ grid N ∧ OnCurve w (red p a) := fun a ha =>
      Finset.mem_filter.mp (Finset.mem_sdiff.mp (hS ha)).1
    refine five_le_card_sqDistSet hS4 ?_ ?_
    · intro a ha b hb c hc d hd hab hac h
      refine (hS' a ha).2.not_parallelogram h2 hw' (hS' b hb).2 (hS' c hc).2 (hS' d hd).2
        (hred (hS' a ha).1 (hS' b hb).1 hab) (hred (hS' a ha).1 (hS' c hc).1 hac) ?_
      have h3 := congrArg (red p) h
      simpa [red] using h3
    · intro a ha b hb c hc d hd hab hac had hbc hbd hcd h
      refine (Finset.mem_sdiff.mp (hS ha)).2 (Finset.mem_image.mpr ⟨(a, b, c, d), ?_, rfl⟩)
      refine Finset.mem_filter.mpr ⟨?_, ⟨(hS' a ha).2, (hS' b hb).2, (hS' c hc).2, (hS' d hd).2⟩,
        hac, had, hbd, hcd⟩
      simp only [patterns, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨(hS' a ha).1, (hS' b hb).1, (hS' c hc).1, (hS' d hd).1⟩, hab, hbc, h⟩

/-! ### Passage to the Euclidean plane -/

/-- The natural numbers up to `x` that are sums of two squares. -/
private def twoSquares (x : ℝ) : Set ℕ := {m : ℕ | (m : ℝ) ≤ x ∧ ∃ a b : ℕ, m = a ^ 2 + b ^ 2}

/-- The sums of two squares have density zero. -/
private lemma eventually_ncard_twoSquares_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((twoSquares (2 * (N : ℝ) ^ 2)).ncard : ℝ) ≤ ε * (N : ℝ) ^ 2 := by
  obtain ⟨c, hc, h⟩ := MetaMathlibExt.landau_ramanujan_asymptotic
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, ((twoSquares x).ncard : ℝ) ≤ ε / 2 * x := by
    have h2 : (fun x : ℝ => c * x / Real.sqrt (Real.log x)) =o[Filter.atTop] fun x : ℝ => x := by
      have h3 : Filter.Tendsto (fun x : ℝ => c * (Real.sqrt (Real.log x))⁻¹) Filter.atTop
          (nhds 0) := by
        have := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).inv_tendsto_atTop.const_mul c
        simpa using this
      have h4 := ((Asymptotics.isLittleO_one_iff ℝ).mpr h3).mul_isBigO
        (Asymptotics.isBigO_refl (fun x : ℝ => x) Filter.atTop)
      refine h4.congr (fun x => ?_) (fun x => by simp)
      ring
    have h5 := h.isBigO.trans_isLittleO h2
    filter_upwards [h5.bound (half_pos hε), Filter.eventually_ge_atTop 0] with x hx hx0
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hx0] at hx
  have h6 : Filter.Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop two_ne_zero |>.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      two_pos
  filter_upwards [h6.eventually h1] with N hN
  linarith

/-- An integer point as a point of the Euclidean plane. -/
private noncomputable def toPlane (a : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(a.1 : ℝ), (a.2 : ℝ)]

private lemma toPlane_injective : Function.Injective toPlane := fun a b h =>
  Prod.ext (by simpa [toPlane] using congr($h 0)) (by simpa [toPlane] using congr($h 1))

private lemma dist_toPlane (a b : ℤ × ℤ) : dist (toPlane a) (toPlane b) = √(sqDist a b : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [toPlane, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq,
    sq_abs, sqDist, normSq, Prod.fst_sub, Prod.snd_sub]
  push_cast
  congr 1
  ring

private lemma sqDist_nonneg (a b : ℤ × ℤ) : 0 ≤ sqDist a b :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma distinctDistances_image (S : Finset (ℤ × ℤ)) :
    distinctDistances (S.image toPlane) = (sqDistSet S).card := by
  classical
  have h : distanceSet (S.image toPlane) = (sqDistSet S).image fun z : ℤ => √(z : ℝ) := by
    ext r
    simp only [distanceSet, sqDistSet, Finset.mem_image, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hab⟩, rfl⟩
      exact ⟨_, ⟨(a, b), ⟨ha, hb, fun h => hab (congrArg toPlane h)⟩, rfl⟩,
        (dist_toPlane a b).symm⟩
    · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩, rfl⟩
      exact ⟨(toPlane a, toPlane b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, toPlane_injective.ne hab⟩,
        dist_toPlane a b⟩
  rw [distinctDistances, h]
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact_mod_cast (Real.sqrt_inj (by exact_mod_cast sqDist_nonneg _ _)
    (by exact_mod_cast sqDist_nonneg _ _)).mp hxy

/-- The squared distances of points of `[0, N)²` are sums of two squares up to `2 N²`. -/
private lemma card_sqDistSet_le {N : ℕ} {A : Finset (ℤ × ℤ)} (hA : A ⊆ grid N) :
    (sqDistSet A).card ≤ (twoSquares (2 * (N : ℝ) ^ 2)).ncard := by
  have hfin : (twoSquares (2 * (N : ℝ) ^ 2)).Finite :=
    (Set.finite_Iic (2 * N ^ 2)).subset fun m hm => by
      have := hm.1
      exact_mod_cast this
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_le_card_of_injOn Int.toNat ?_ ?_
  · intro z hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    obtain ⟨ha, hb, -⟩ := Finset.mem_offDiag.mp hab
    have ha' : (0 ≤ a.1 ∧ a.1 < N) ∧ 0 ≤ a.2 ∧ a.2 < N := mem_grid.mp (hA ha)
    have hb' : (0 ≤ b.1 ∧ b.1 < N) ∧ 0 ≤ b.2 ∧ b.2 < N := mem_grid.mp (hA hb)
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    have h1 : (b.1 - a.1) ^ 2 ≤ (N : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
    have h2 : (b.2 - a.2) ^ 2 ≤ (N : ℤ) ^ 2 := sq_le_sq' (by omega) (by omega)
    have h3 : sqDist a b = (((b.1 - a.1).natAbs ^ 2 + (b.2 - a.2).natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]
      rfl
    simp only [h3, Int.toNat_natCast]
    refine ⟨?_, _, _, rfl⟩
    have h4 : (((b.1 - a.1).natAbs ^ 2 + (b.2 - a.2).natAbs ^ 2 : ℕ) : ℤ) ≤ 2 * (N : ℤ) ^ 2 := by
      rw [← h3]
      unfold sqDist normSq
      rw [Prod.fst_sub, Prod.snd_sub]
      linarith
    exact_mod_cast h4
  · intro x hx y hy hxy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have h1 := sqDist_nonneg p.1 p.2
    have h2 := sqDist_nonneg q.1 q.2
    omega

@[expose] public section

open Filter

/-- Erdős Problem 135: there is `c > 0` such that for all large `n`, every set of `n` points in
the plane in which any `4` points determine at least `5` distinct distances determines at least
`c n²` distinct distances (`distinctDistances`, the number of distances between distinct
points). -/
def fourPointsFiveDistancesQuadratic : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n →
    (∀ S ⊆ A, S.card = 4 → 5 ≤ distinctDistances S) → c * (n : ℝ) ^ 2 ≤ distinctDistances A

/--
Resolved false: Tao constructed, for every large `n`, a set of `n` points in the plane in which any
four points determine at least five distinct distances but which determines only `O(n²/√(log n))`
distances; erdosproblems.com/135 lists the problem as disproved. Source: T. F. Bloom, Erdős
Problems, Problem #135, https://www.erdosproblems.com/135 (status DISPROVED (LEAN)); resolution: T.
Tao, Planar point sets with forbidden 4-point patterns and few distinct distances, arXiv:2409.01343
(2024), abstract: for any large n there is a set of n points in the plane with O(n²/√(log n))
distinct distances in which any four points determine at least five distinct distances,
https://arxiv.org/abs/2409.01343.
-/
theorem fourPointsFiveDistancesQuadratic_refuted : ¬ fourPointsFiveDistancesQuadratic := by
  classical
  rintro ⟨c, hc, hev⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  obtain ⟨C, hC, hgood⟩ := exists_good_subset
  -- the grid has side `N = ⌊p / L⌋` for a large prime `p`
  set L := ⌈C⌉₊ + 1
  have hL1 : 1 ≤ L := Nat.le_add_left 1 _
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hCL : C ≤ (L : ℝ) ^ 3 := by
    have h1 : C ≤ L := (Nat.le_ceil C).trans (by exact_mod_cast Nat.le_succ _)
    exact h1.trans (le_self_pow₀ (by exact_mod_cast hL1) (by norm_num))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_ncard_twoSquares_le (ε := c / (32 * L ^ 2)) (by positivity))
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (L * (N₀ + 4 * L * n₀ + 1) + 3)
  set N := p / L with hN
  have hNL : N * L ≤ p := Nat.div_mul_le_self p L
  have hNbig : N₀ + 4 * L * n₀ + 1 ≤ N := by
    rw [hN, Nat.le_div_iff_mul_le hL1, mul_comm]
    omega
  have hpNL : p < (N + 1) * L := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ p hL1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨A, hAgrid, hAcard, hA4⟩ := hgood p N hp (by omega)
    ((Nat.le_mul_of_pos_right N hL1).trans hNL) (by
      calc C * (N : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 * (N : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hCL (by positivity)
        _ = ((N * L : ℕ) : ℝ) ^ 3 := by push_cast; ring
        _ ≤ (p : ℝ) ^ 3 := by gcongr)
  -- the set is large
  have hAlarge : (N : ℝ) ≤ 4 * L * A.card := by
    have h1 : (p : ℝ) ≤ 2 * N * L := by
      have h2 : (p : ℝ) ≤ (N + 1) * L := by exact_mod_cast hpNL.le
      nlinarith
    have h3 : (N : ℝ) ^ 2 ≤ N * (4 * L * A.card) := by
      calc (N : ℝ) ^ 2 ≤ 2 * p * A.card := hAcard
        _ ≤ 2 * (2 * N * L) * A.card := by gcongr
        _ = _ := by ring
    rw [sq] at h3
    exact le_of_mul_le_mul_left h3 (by linarith)
  have hAn₀ : n₀ ≤ A.card := by
    have h1 : N ≤ 4 * L * A.card := by exact_mod_cast hAlarge
    have h2 : 4 * L * n₀ ≤ 4 * L * A.card := by omega
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hcard : (A.image toPlane).card = A.card := Finset.card_image_of_injective _ toPlane_injective
  -- the lower bound for its image contradicts the density of the sums of two squares
  have hlow := hn₀ A.card hAn₀ (A.image toPlane) hcard fun S hS hS4 => by
    obtain ⟨S', hS'A, rfl⟩ := Finset.subset_image_iff.mp hS
    rw [distinctDistances_image]
    exact hA4 S' (by exact_mod_cast hS'A)
      ((Finset.card_image_of_injective S' toPlane_injective).symm.trans hS4)
  rw [distinctDistances_image] at hlow
  have hup : ((sqDistSet A).card : ℝ) ≤ c / (32 * L ^ 2) * (N : ℝ) ^ 2 :=
    (Nat.cast_le.mpr (card_sqDistSet_le hAgrid)).trans (hN₀ N (by omega))
  have h1 : c / (32 * L ^ 2) * (N : ℝ) ^ 2 ≤ c / 2 * (A.card : ℝ) ^ 2 := by
    calc c / (32 * L ^ 2) * (N : ℝ) ^ 2 ≤ c / (32 * L ^ 2) * (4 * L * A.card) ^ 2 := by gcongr
      _ = _ := by field_simp; ring
  have h2 : (0 : ℝ) < A.card := by
    by_contra h
    have h3 : (A.card : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [h3] at hAlarge
    linarith
  have h3 : 0 < c * (A.card : ℝ) ^ 2 := by positivity
  linarith

end

end MathlibExt.Geometry.FourPointFiveDistancesErdosProblem135Wanted
