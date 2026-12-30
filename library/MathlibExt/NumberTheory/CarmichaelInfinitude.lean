/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
public import MathlibExt.NumberTheory.CarmichaelNumber
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import MathlibExt.NumberTheory.DirichletCharacter.PartialSumFourier
import MathlibExt.NumberTheory.LSeries.AbelContinuation
import MathlibExt.NumberTheory.TotientSigmaDistribution

/-!
# Infinitely many Carmichael numbers

`MathlibExt.NumberTheory.CarmichaelInfinitudeWanted.infinite_carmichael_numbers`
proves the Alford–Granville–Pomerance theorem.

Finite differences of logarithms of Dirichlet series give a weighted count of primes
congruent to one. Among two coprime moduli at least one gives a large enough count.
Applying this estimate twice produces primes whose predecessors divide a common
multiple. A character sum selects a nonempty subset whose product satisfies Korselt's
criterion and exceeds any prescribed bound.
-/

namespace MathlibExt.NumberTheory.CarmichaelInfinitudeWanted

open Finset Filter

/-- Multiplying the coefficients by a linear factor eliminates a whole fibre of the
evaluation map. The new sum still vanishes on all nonempty products from the remaining set. -/
private lemma support_bound {M E : ℕ} [NeZero M] (hE : 0 < E)
    (P : Finset ℕ) (hp : ∀ p ∈ P, (p : ZMod M) ^ E = 1)
    (f : DirichletCharacter ℂ M → ℂ) (hf : ∑ χ, f χ ≠ 0)
    (hz : ∀ T ⊆ P, T.Nonempty → ∑ χ, f χ * χ (∏ p ∈ T, (p : ZMod M)) = 0) :
    (1 + 1 / (E : ℝ)) ^ P.card ≤ (univ.filter fun χ => f χ ≠ 0).card := by
  classical
  induction P using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨χ, hχ, hne⟩ := exists_ne_zero_of_sum_ne_zero hf
    have h := card_pos.mpr (show (univ.filter fun a => f a ≠ 0).Nonempty from
      ⟨χ, mem_filter.mpr ⟨hχ, hne⟩⟩)
    rw [card_empty, pow_zero]
    exact_mod_cast h
  | @insert p P hnot ih =>
    let S := univ.filter fun χ => f χ ≠ 0
    let v := fun χ : DirichletCharacter ℂ M => χ p
    let R := Polynomial.nthRootsFinset E (1 : ℂ)
    have hR : R.Nonempty := ⟨1, (Polynomial.mem_nthRootsFinset hE _).mpr (one_pow _)⟩
    have hmaps : ∀ χ ∈ S, v χ ∈ R := by
      intro χ _
      simp [R, v, Polynomial.mem_nthRootsFinset hE, ← map_pow, hp p (mem_insert_self _ _)]
    have he : (0 : ℝ) < E := by exact_mod_cast hE
    have hr : (R.card : ℝ) ≤ E := by
      exact_mod_cast (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots E (1 : ℂ))
    obtain ⟨z, hzR, hzcard⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (b := (S.card : ℝ) / E) hmaps hR (by
        rw [nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans (by field_simp; exact le_rfl))
    have hz0 : z ≠ 0 := by
      have h := (Polynomial.mem_nthRootsFinset hE _).mp hzR
      exact fun h0 => by simp [h0, hE.ne'] at h
    let g := fun χ => f χ * (v χ - z)
    have hg (T : Finset ℕ) (hT : T ⊆ P) :
        ∑ χ, g χ * χ (∏ q ∈ T, (q : ZMod M)) =
          0 - (∑ χ, f χ * χ (∏ q ∈ T, (q : ZMod M))) * z := by
      have h := hz (insert p T) (insert_subset_insert p hT) (insert_nonempty _ _)
      rw [prod_insert (mt (@hT p) hnot)] at h
      rw [← h, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro χ _
      rw [map_mul]
      unfold g v
      ring
    have hgn : ∑ χ, g χ ≠ 0 := by
      have h := hg ∅ (empty_subset _)
      simp only [prod_empty, map_one, mul_one] at h
      rw [h, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hf hz0)
    have hih := ih (fun q hq => hp q (mem_insert_of_mem hq)) g hgn (by
      intro T hT ht
      rw [hg T hT, hz T (hT.trans (subset_insert _ _)) ht, zero_mul, sub_zero])
    have hsplit : ((S.filter fun χ => v χ = z).card : ℝ) +
        (univ.filter fun χ => g χ ≠ 0).card = S.card := by
      have heq : (univ.filter fun χ => g χ ≠ 0) = S.filter fun χ => ¬v χ = z := by
        ext χ
        simp [S, g, sub_ne_zero]
      rw [heq]
      exact_mod_cast card_filter_add_card_filter_not (s := S) (fun χ => v χ = z)
    rw [card_insert_of_notMem hnot, pow_succ]
    change _ ≤ (S.card : ℝ)
    have hle : ((univ.filter fun χ => g χ ≠ 0).card : ℝ) ≤ S.card := by
      linarith [show (0 : ℝ) ≤ (S.filter fun χ => v χ = z).card by positivity]
    rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
    exact (add_le_add hih (div_le_div_of_nonneg_right (hih.trans hle) he.le)).trans
      (by linarith)

/-- A set of at least `E * r` residues killed by `E` contains a nonempty product equal to
one if there are fewer than `2 ^ r` residues in the whole ring. -/
private lemma product_one {M E r : ℕ} (hM : 0 < M) (hr : M < 2 ^ r) (he : 0 < E)
    (P : Finset ℕ) (hc : E * r ≤ P.card) (hp : ∀ p ∈ P, (p : ZMod M) ^ E = 1) :
    ∃ T ⊆ P, T.Nonempty ∧ ∏ p ∈ T, (p : ZMod M) = 1 := by
  classical
  let instLocalAuto1 : NeZero M := ⟨hM.ne'⟩
  by_contra! h
  have hh := support_bound he P hp (fun _ => 1) (by simp) (by
    intro T ht hne
    simp only [one_mul, DirichletCharacter.sum_characters_eq, ite_eq_right (h T ht hne)])
  have hcard : Fintype.card (DirichletCharacter ℂ M) = M.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  simp only [ne_eq, one_ne_zero, not_false_eq_true, filter_true, card_univ, hcard] at hh
  have hE : (0 : ℝ) < E := by exact_mod_cast he
  have htwo : (2 : ℝ) ≤ (1 + 1 / (E : ℝ)) ^ E := by
    apply le_trans _ (one_add_mul_le_pow (by linarith [one_div_pos.mpr hE]) E)
    field_simp
    norm_num
  have hlt : (M.totient : ℝ) < 2 ^ r := by exact_mod_cast (Nat.totient_le M).trans_lt hr
  apply hlt.not_ge
  refine (pow_le_pow_left₀ (by norm_num) htwo r).trans ?_
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by simp [hE.le]) hc).trans hh


/-- A nonempty product of distinct primes is Carmichael if it is one modulo `M`,
each prime is one modulo `k`, and each predecessor properly divides `k * M`, with
`k` and `M` coprime. -/
private lemma carmichael_of_product_one {k M : ℕ} (hcop : k.Coprime M)
    {T : Finset ℕ} (hne : T.Nonempty)
    (hp : ∀ p ∈ T, Nat.Prime p ∧ k ∣ p - 1 ∧ p - 1 ∣ k * M ∧ p - 1 < k * M)
    (hprod : ∏ p ∈ T, (p : ZMod M) = 1) :
    Nat.IsCarmichaelNumber (∏ p ∈ T, p) := by
  let n := ∏ p ∈ T, p
  have hpr : ∀ p ∈ T, Nat.Prime p := fun p h => (hp p h).1
  obtain ⟨a, ha⟩ := hne
  have han : a ∣ n := dvd_prod_of_mem _ ha
  have hn : 1 < n := (hpr a ha).one_lt.trans_le
    (Nat.le_of_dvd (prod_pos fun p h => (hpr p h).pos) han)
  have hkn : n ≡ 1 [MOD k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_one, show n = ∏ p ∈ T, p from rfl, Nat.cast_prod]
    refine prod_eq_one fun p h => ?_
    simpa using (ZMod.natCast_eq_natCast_iff p 1 k).mpr
      ((Nat.modEq_iff_dvd' (hpr p h).pos).mpr (hp p h).2.1).symm
  have hMn : n ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [n, Nat.cast_prod, Nat.cast_one] using hprod
  have hd : k * M ∣ n - 1 := hcop.mul_dvd_of_dvd_of_dvd hkn.symm.dvd' hMn.symm.dvd'
  have hf : n.primeFactors = T := Nat.primeFactors_prod hpr
  apply (Nat.isCarmichaelNumber_iff_korselt n hn).mpr
  refine ⟨?_, ?_, ?_⟩
  · have hsq := Nat.squarefree_prod_primeFactors n
    rwa [hf] at hsq
  · intro p hpp hpn
    have ht : p ∈ T := hf ▸ Nat.mem_primeFactors.mpr ⟨hpp, hpn, by omega⟩
    exact (hp p ht).2.2.1.trans hd
  · intro hn'
    have he := (Nat.prime_dvd_prime_iff_eq (hpr a ha) hn').mp han
    have hlt := (hp a ha).2.2.2
    rw [he] at hlt
    exact hlt.not_ge (Nat.le_of_dvd (by omega : 0 < n - 1) hd)

/-- A prime family with a common multiplier and a bound on the orders modulo `M`
gives a Carmichael number larger than `B`. -/
private lemma from_primes {B M k E r : ℕ} (hM : 0 < M) (hr : M < 2 ^ r)
    (he : 0 < E) (hcop : k.Coprime M)
    (P : Finset ℕ) (hc : E * r ≤ P.card)
    (hp : ∀ p ∈ P, B < p ∧ Nat.Prime p ∧ k ∣ p - 1 ∧ p - 1 ∣ k * M ∧ p - 1 < k * M)
    (hpow : ∀ p ∈ P, (p : ZMod M) ^ E = 1) :
    ∃ n > B, Nat.IsCarmichaelNumber n := by
  obtain ⟨T, ht, hne, hprod⟩ := product_one hM hr he P hc hpow
  have h := carmichael_of_product_one hcop hne (fun p h => (hp p (ht h)).2) hprod
  obtain ⟨p, hpt⟩ := hne
  exact ⟨_, (hp p (ht hpt)).1.trans_le
    (Nat.le_of_dvd (zero_lt_one.trans h.1) (dvd_prod_of_mem _ hpt)), h⟩

private lemma exponent_bound (Q : Finset ℕ) {E p : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q - 1 ∣ E) (hp : p.Prime) (hlt : (∏ q ∈ Q, q) < p) :
    (p : ZMod (∏ q ∈ Q, q)) ^ E = 1 := by
  let M := ∏ q ∈ Q, q
  have hm : 0 < M := prod_pos fun q hq => (hQ q hq).1.pos
  have hcop := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ M from
    fun h => hlt.not_ge (Nat.le_of_dvd hm h))
  have hdiv : ArithmeticFunction.carmichael M ∣ E := by
    have hpair : Set.Pairwise (Q : Set ℕ) (Nat.Coprime.onFun fun q : ℕ => q) :=
      fun a ha b hb hab => (Nat.coprime_primes (hQ a ha).1 (hQ b hb).1).mpr hab
    unfold M
    rw [ArithmeticFunction.carmichael_finsetProd hpair]
    apply Finset.lcm_dvd
    intro q hq
    simpa only [Function.comp_apply, ArithmeticFunction.carmichael_of_prime (hQ q hq).1]
      using (hQ q hq).2
  rw [ArithmeticFunction.carmichael_eq_exponent hm.ne'] at hdiv
  have hu := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hdiv (ZMod.unitOfCoprime p hcop)
  exact congrArg Units.val hu

noncomputable section

open Complex MeasureTheory Metric Asymptotics
open MetaMathlibExt.card_totient_sigma_ge_div_isBigO
open scoped Topology

variable {q : ℕ} [NeZero q]

private abbrev series (χ : DirichletCharacter ℂ q) := abelContinuation (fun n : ℕ => χ n)

private lemma char_bound (χ : DirichletCharacter ℂ q) (hc : χ ≠ 1) (n : ℕ) :
    ‖abelPartialSum (fun j : ℕ => χ j) n‖ ≤ min (n : ℝ) q := by
  have eq : abelPartialSum (fun j : ℕ => χ j) n = χ.partialSum n := by
    induction n with
    | zero => simp [abelPartialSum]
    | succ n ih =>
      unfold abelPartialSum at ih ⊢
      rw [sum_Icc_succ_top (by omega), ih, Nat.cast_succ, ← χ.partialSum_sub hc]
      simp
  refine le_min ?_ ?_
  · unfold abelPartialSum
    exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => χ.norm_le_one _).trans (by simp))
  rw [eq, DirichletCharacter.partialSum]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => χ.norm_le_one _).trans (by
    simpa using (ZMod.val_lt (n : ZMod q)).le))

private lemma char_bigO (χ : DirichletCharacter ℂ q) (hc : χ ≠ 1) :
    (fun n => abelPartialSum (fun j : ℕ => χ j) n) =O[atTop] fun n => (n : ℝ) ^ (0 : ℝ) :=
  IsBigO.of_bound q (Eventually.of_forall fun n => by
    simpa using (char_bound χ hc n).trans (min_le_right _ _))

private lemma series_eq (χ : DirichletCharacter ℂ q) (hc : χ ≠ 1) {s : ℝ} (hs : 1 < s) :
    series χ s = LSeries (fun n : ℕ => χ n) s :=
  abelContinuation_eq_LSeries _ le_rfl (by simpa using zero_lt_one.trans hs)
    (χ.LSeriesSummable_of_one_lt_re (by simpa)) (char_bigO χ hc)

/-- Interpolate the two bounds for a character sum to estimate the Abel integral. -/
private lemma disc_bound {r : ℝ} (hr : 64 ≤ r) (hq : (q : ℝ) ≤ 2 ^ (2 * r))
    (χ : DirichletCharacter ℂ q) (hc : χ ≠ 1) (z : ℂ) (hz : dist z 1 ≤ r⁻¹) :
    DifferentiableAt ℂ (series χ) z ∧ ‖series χ z‖ ≤ r ^ 2 := by
  have hr0 : 0 < r := by linarith
  have ha : 0 < r⁻¹ := by positivity
  have hb : r⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr; linarith
  rw [dist_eq_norm] at hz
  have hre : 1 - r⁻¹ ≤ z.re := by
    have h := (abs_le.mp ((abs_re_le_norm (z - 1)).trans hz)).1
    rw [sub_re, one_re] at h
    linarith
  refine ⟨differentiableAt_abelContinuation _ (by linarith : 0 < z.re) (char_bigO χ hc), ?_⟩
  have hnorm : ‖z‖ ≤ 2 := by
    have := norm_sub_norm_le z (1 : ℂ)
    rw [norm_one] at this
    linarith
  have hp (x : ℝ) (hx : 1 < x) :
      ‖abelSummatory (fun j : ℕ => χ j) x * (x : ℂ) ^ (-(z + 1))‖ ≤
        16 * x ^ (-1 - r⁻¹) := by
    have hx0 : 0 < x := by linarith
    have hu : ‖abelSummatory (fun j : ℕ => χ j) x‖ ≤ 16 * x ^ (1 - 2 * r⁻¹) := by
      apply (char_bound χ hc ⌊x⌋₊).trans
      let u := min (⌊x⌋₊ : ℝ) (q : ℝ)
      have hu : 0 < u := lt_min (by exact_mod_cast Nat.floor_pos.mpr hx.le)
        (by exact_mod_cast NeZero.pos q)
      calc
        u = u ^ (2 * r⁻¹) * u ^ (1 - 2 * r⁻¹) := by
          rw [← Real.rpow_add hu, add_sub_cancel, Real.rpow_one]
        _ ≤ ((2 : ℝ) ^ (2 * r)) ^ (2 * r⁻¹) * x ^ (1 - 2 * r⁻¹) := by
          have h1 : u ≤ 2 ^ (2 * r) := (min_le_right _ _).trans hq
          have h2 : u ≤ x := (min_le_left _ _).trans (Nat.floor_le hx0.le)
          have h3 : 0 ≤ 1 - 2 * r⁻¹ := by linarith
          gcongr
        _ = _ := by
          rw [← Real.rpow_mul (by norm_num), show 2 * r * (2 * r⁻¹) = 4 by field_simp; ring]
          norm_num
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, neg_re, add_re, one_re]
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x ^ (-(z.re + 1)))).trans ?_
    rw [mul_assoc, ← Real.rpow_add hx0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
      (by norm_num)
  have hlt : -1 - r⁻¹ < -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).const_mul (16 : ℝ)
  have h := norm_integral_le_of_norm_le hi
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun x hx => hp x hx)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt zero_lt_one, Real.one_rpow] at h
  unfold series abelContinuation
  rw [norm_mul]
  refine (mul_le_mul hnorm h (norm_nonneg _) (by norm_num)).trans ?_
  rw [show -1 - r⁻¹ + 1 = -r⁻¹ by ring, neg_div_neg_eq, one_div, inv_inv]
  nlinarith

private def diff (h : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | m + 1, f => diff h m (fun x => f x - f (x + h))

private def BoundedOnDisc (F : ℂ → ℂ) (R A : ℝ) : Prop :=
  ∀ z : ℂ, dist z 1 ≤ R → DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ A

private lemma osc {F : ℂ → ℂ} {R A D : ℝ} (hf : BoundedOnDisc F R A) (hd : 0 < D)
    {z w : ℂ} (hz : dist z 1 ≤ R - D) (hw : dist w 1 ≤ R - D) :
    ‖F z - F w‖ ≤ A / D * dist z w := by
  have H (x : ℂ) (hx : x ∈ closedBall (1 : ℂ) (R - D)) : DifferentiableAt ℂ F x :=
    (hf _ ((mem_closedBall.mp hx).trans (by linarith))).1
  have J (x : ℂ) (hx : x ∈ closedBall (1 : ℂ) (R - D)) : ‖deriv F x‖ ≤ A / D := by
    have key (y : ℂ) (hy : y ∈ closedBall x D) : dist y 1 ≤ R :=
      (dist_triangle y x 1).trans (by linarith [mem_closedBall.mp hx, mem_closedBall.mp hy])
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball x hd.ne']
      exact fun y hy => (hf _ (key y hy)).1.differentiableWithinAt
    · exact fun y hy => (hf _ (key y (sphere_subset_closedBall hy))).2
  rw [dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le H J
    (mem_closedBall.mpr hw) (mem_closedBall.mpr hz)

private lemma diff_estimate {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : 1 < s) (m : ℕ)
    {F : ℂ → ℂ} {A : ℝ} (hf : BoundedOnDisc F (s - 1 + m * (17 * h)) A)
    (f : ℝ → ℝ) (c : ℝ)
    (he : ∀ x : ℝ, s ≤ x → x ≤ s + m * h → f x = (F x).re + c) :
    |diff h m f s - diff h m (fun _ => c) s| ≤ A / 16 ^ m := by
  induction m generalizing F A f c with
  | zero =>
    have hb := (hf s (by
      rw [dist_eq_norm, ← Complex.ofReal_one, ← ofReal_sub, norm_real,
        Real.norm_of_nonneg (by linarith)]
      simp)).2
    simp only [diff, he s le_rfl (by simp), add_sub_cancel_right, pow_zero, div_one]
    exact (abs_re_le_norm _).trans hb
  | succ m ih =>
    let G := fun z : ℂ => F z - F (z + h)
    have hg : BoundedOnDisc G (s - 1 + m * (17 * h)) (A / 16) := by
      intro z hz
      have hd : dist (z + h) z = h := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg hh.le]
      have hw := dist_triangle (z + h) z 1
      rw [hd] at hw
      have H := osc hf (by positivity : 0 < 16 * h) (z := z) (w := z + h)
        (by push_cast; linarith) (by push_cast; linarith)
      rw [dist_comm, hd, show A / (16 * h) * h = A / 16 by field_simp] at H
      exact ⟨(hf z (by push_cast; linarith)).1.sub
        ((hf _ (by push_cast; linarith : dist (z + h) 1 ≤ _)).1.comp z
          (differentiableAt_id.add_const _)), H⟩
    simp only [diff, sub_self]
    rw [pow_succ', ← div_div]
    apply ih hg _ 0
    intro x hx hx'
    rw [he x hx (by push_cast; linarith), he (x + h) (by linarith) (by push_cast; linarith)]
    simp [G]

private lemma diff_sum {ι : Type*} {h s : ℝ} (hh : 0 < h) (hs : 1 < s)
    (m : ℕ) (a : ι → ℝ → ℝ) (b : ℝ → ℝ)
    (ha : ∀ x, 1 < x → HasSum (fun i => a i x) (b x)) :
    HasSum (fun i => diff h m (a i) s) (diff h m b s) := by
  induction m generalizing a b with
  | zero => exact ha s hs
  | succ m ih =>
    exact ih (fun i x => a i x - a i (x + h)) _ fun x hx =>
      (ha x hx).sub (ha (x + h) (by linarith))

private lemma diff_zero (h : ℝ) (m : ℕ) : diff h m (fun _ => 0) = fun _ => 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [diff, ih]

private lemma diff_linear (m : ℕ) (h : ℝ) (f g : ℝ → ℝ) (s : ℝ) :
    diff h m (fun x => f x - g x) s = diff h m f s - diff h m g s := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [diff]
    rw [← ih]
    congr 2
    ext
    ring

private lemma diff_power (m : ℕ) (h c p s : ℝ) (hp : 0 < p) :
    diff h m (fun x => c * p ^ (-x)) s = c * p ^ (-s) * (1 - p ^ (-h)) ^ m := by
  induction m generalizing c with
  | zero => simp [diff]
  | succ m ih =>
    have e (x : ℝ) : c * p ^ (-x) - c * p ^ (-(x + h)) =
        c * (1 - p ^ (-h)) * p ^ (-x) := by
      rw [neg_add, Real.rpow_add hp]
      ring
    simp only [diff, e, ih, pow_succ]
    ring

private abbrev term (χ : DirichletCharacter ℂ q) (p : Nat.Primes) (z : ℂ) :=
  χ p.val * (p.val : ℂ) ^ (-z)

private abbrev logTerm (χ : DirichletCharacter ℂ q) (p : Nat.Primes) (z : ℂ) :=
  -Complex.log (1 - term χ p z)

private abbrev ψ (χ : DirichletCharacter ℂ q) (p : Nat.Primes) (x : ℝ) :=
  (χ p.val).re * (p.val : ℝ) ^ (-x)

private lemma sum_logTerm (χ : DirichletCharacter ℂ q) (hc : χ ≠ 1)
    (x : ℝ) (hx : 1 < x) :
    HasSum (fun p => (logTerm χ p x).re) (Real.log ‖series χ x‖) := by
  have h : 1 < (x : ℂ).re := hx
  have hs : Summable (fun p => logTerm χ p x) := χ.summable_neg_log_one_sub_mul_prime_cpow h
  rw [series_eq χ hc hx, ← χ.LSeries_eulerProduct_exp_log h, norm_exp, Real.log_exp]
  rw [re_tsum hs]
  exact (Summable.of_norm_bounded hs.norm fun p => by
    rw [Real.norm_eq_abs]
    exact abs_re_le_norm _).hasSum

omit [NeZero q] in
private lemma log_err (χ : DirichletCharacter ℂ q) (p : Nat.Primes) {R : ℝ} (hr : R ≤ 1 / 4) :
    BoundedOnDisc (fun z => logTerm χ p z - term χ p z) R
      (2 * (p.val : ℝ) ^ (-3 / 2 : ℝ)) := by
  intro z hz
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  have hp0 : (0 : ℝ) < p.val := by linarith
  have ht : ‖term χ p z‖ ≤ (p.val : ℝ) ^ (-3 / 4 : ℝ) := by
    unfold term
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, neg_re]
    rw [dist_eq_norm] at hz
    have hh := (abs_le.mp ((abs_re_le_norm (z - 1)).trans hz)).1
    rw [sub_re, one_re] at hh
    exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hh : ‖term χ p z‖ ≤ 3 / 4 := by
    apply ht.trans
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hp (by norm_num)).trans ?_
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hd : DifferentiableAt ℂ (term χ p) z := by
    have h : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    unfold term
    fun_prop (disch := left; assumption)
  have hl := Complex.mem_slitPlane_of_norm_lt_one (z := -term χ p z)
    (by rw [norm_neg]; linarith)
  rw [← sub_eq_add_neg] at hl
  refine ⟨(((differentiableAt_const (1 : ℂ)).sub hd).clog hl).neg.sub hd, ?_⟩
  have H := norm_log_one_sub_inv_sub_self_le (show ‖term χ p z‖ < 1 by linarith)
  rw [Complex.log_inv _ (slitPlane_arg_ne_pi hl)] at H
  refine H.trans ?_
  have hu : (1 - ‖term χ p z‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc
    _ ≤ ((p.val : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 * 4 / 2 := by
      gcongr
      exact inv_nonneg.mpr (by linarith)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hp0.le, show (-3 / 4 : ℝ) * (2 : ℕ) = -3 / 2 by norm_num]
      ring


private lemma log_disc {r : ℝ} (hr : 64 ≤ r) {F : ℂ → ℂ}
    (hf : BoundedOnDisc F r⁻¹ (r ^ 2))
    {w : ℂ} (hw : dist w 1 ≤ 1 / r ^ 40) (hl : 1 / r ^ 36 ≤ ‖F w‖) :
    ∃ G : ℂ → ℂ, BoundedOnDisc G (1 / r ^ 40) 1 ∧
      ∀ z : ℂ, dist z 1 ≤ 1 / r ^ 40 → Real.log ‖F z‖ = (G z).re + Real.log ‖F w‖ := by
  have hr0 : 0 < r := by linarith
  have h0 : 0 < ‖F w‖ := lt_of_lt_of_le (by positivity) hl
  have hw0 := norm_pos_iff.mp h0
  have hs : 1 / r ^ 40 ≤ r⁻¹ - r⁻¹ / 2 := by
    have h : r ^ 2 ≤ r ^ 40 := pow_le_pow_right₀ (by linarith) (by decide)
    apply le_trans (one_div_le_one_div_of_le (by positivity) h)
    field_simp
    linarith
  let u := fun z => F z / F w - 1
  have hu (z : ℂ) (hz : dist z 1 ≤ 1 / r ^ 40) : ‖u z‖ ≤ 1 / 2 := by
    have h := osc hf (by positivity : 0 < r⁻¹ / 2) (hz.trans hs) (hw.trans hs)
    have ht : dist z w ≤ 2 * (1 / r ^ 40) := by
      linarith [dist_triangle z 1 w, dist_comm (1 : ℂ) w]
    unfold u
    rw [div_sub_one hw0, norm_div, div_le_iff₀ h0]
    refine h.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (by norm_num))
    field_simp
    linarith
  refine ⟨fun z => Complex.log (1 + u z), ?_, ?_⟩
  · intro z hz
    have hd : DifferentiableAt ℂ u z :=
      ((hf _ (hz.trans (hs.trans (sub_le_self _ (by positivity))))).1.div_const _).sub_const _
    refine ⟨(hd.const_add _).clog (mem_slitPlane_of_norm_lt_one ((hu z hz).trans_lt
      (by norm_num))), (norm_log_one_add_half_le_self (hu z hz)).trans ?_⟩
    linarith [hu z hz]
  intro z hz
  have hn := mem_slitPlane_of_norm_lt_one ((hu z hz).trans_lt (by norm_num))
  unfold u at hn ⊢
  simp only [add_sub_cancel] at hn ⊢
  have hn0 : F z ≠ 0 := (div_ne_zero_iff.mp (slitPlane_ne_zero hn)).1
  rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hn0) h0.ne',
    sub_add_cancel]

omit [NeZero q] in
private lemma psi_sum (χ : DirichletCharacter ℂ q) {s : ℝ} (hs : 1 < s) :
    Summable (fun p => ψ χ p s) := by
  refine Summable.of_norm_bounded (Nat.Primes.summable_rpow.mpr
    (show -s < -1 by linarith)) fun p => ?_
  unfold ψ
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) ((abs_re_le_norm _).trans (χ.norm_le_one _))

private abbrev errSum := ∑' p : Nat.Primes, (p.val : ℝ) ^ (-3 / 2 : ℝ)

private abbrev weight (s h : ℝ) (m : ℕ) (p : Nat.Primes) :=
  (p.val : ℝ) ^ (-s) * (1 - (p.val : ℝ) ^ (-h)) ^ m

omit [NeZero q] in
private lemma psi_diff (χ : DirichletCharacter ℂ q) {s h : ℝ} (hs : 1 < s) (hh : 0 < h)
    (m : ℕ) : HasSum (fun p : Nat.Primes => (χ p.val).re * weight s h m p)
      (diff h m (fun x => ∑' p, ψ χ p x) s) := by
  have H := diff_sum hh hs m (ψ χ) _ (fun _ hx => (psi_sum χ hx).hasSum)
  convert H using 1
  ext p
  unfold ψ weight
  rw [diff_power _ _ _ _ _ (by exact_mod_cast p.prop.pos), mul_assoc]

private lemma weighted_bound (χ : DirichletCharacter ℂ q) (hc : χ ≠ 1)
    {s h : ℝ} (hs : 1 < s) (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    (hr : s - 1 + m * (17 * h) ≤ 1 / 4)
    {G : ℂ → ℂ} {c : ℝ} (hg : BoundedOnDisc G (s - 1 + m * (17 * h)) 1)
    (he : ∀ x : ℝ, s ≤ x → x ≤ s + m * h → Real.log ‖series χ x‖ = (G x).re + c) :
    |∑' p : Nat.Primes, (χ p.val).re * weight s h m p| ≤ (1 + 2 * errSum) / 16 ^ m := by
  have hl := diff_estimate hh hs m hg _ _ he
  have hz : diff h m (fun _ => c) = fun _ => 0 := by
    cases m with
    | zero => omega
    | succ m => simp [diff, diff_zero]
  rw [hz, sub_zero] at hl
  let e := fun (p : Nat.Primes) (x : ℝ) => (logTerm χ p x).re - ψ χ p x
  have he' (p : Nat.Primes) (x : ℝ) :
      e p x = (logTerm χ p x - term χ p x).re + 0 := by
    have ht : (p.val : ℂ) ^ (-(x : ℂ)) = ((p.val : ℝ) ^ (-x) : ℝ) := by
      rw [Complex.ofReal_cpow (by positivity), ofReal_neg, ofReal_natCast]
    simp only [e, ψ, sub_re, term, ht, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      add_zero]
  have H := diff_sum hh hs m e
    (fun x => Real.log ‖series χ x‖ - ∑' p, ψ χ p x)
    (fun x hx => (sum_logTerm χ hc x hx).sub (psi_sum χ hx).hasSum)
  have H' := ((Nat.Primes.summable_rpow.mpr
    (show (-3 / 2 : ℝ) < -1 by norm_num)).hasSum.mul_left 2).div_const (16 ^ m)
  have Hle (p : Nat.Primes) :
      ‖diff h m (e p) s‖ ≤ 2 * (p.val : ℝ) ^ (-3 / 2 : ℝ) / 16 ^ m := by
    have hb := diff_estimate hh hs m (log_err χ p hr) (e p) 0 (fun x _ _ => he' p x)
    simpa only [diff_zero, sub_zero, Real.norm_eq_abs] using hb
  have hsub := (norm_tsum_le_tsum_norm H.summable.norm).trans
    (H.summable.norm.tsum_le_tsum Hle H'.summable)
  rw [H.tsum_eq, Real.norm_eq_abs, diff_linear, H'.tsum_eq] at hsub
  change |_ - _| ≤ 2 * errSum / 16 ^ m at hsub
  rw [(psi_diff χ hs hh m).tsum_eq, add_div]
  exact (abs_le.mpr (by constructor <;> linarith [(abs_le.mp hl).1, (abs_le.mp hl).2,
    (abs_le.mp hsub).1, (abs_le.mp hsub).2]))

open DirichletCharacter

variable {d : ℕ} [NeZero d]

omit [NeZero q] in
/-- Characters from coprime levels have no nontrivial cancellation on their product level. -/
private lemma joint (hd : d.Coprime q) (f : DirichletCharacter ℂ d)
    (g : DirichletCharacter ℂ q) (hf : f ≠ 1) :
    ∃ u : DirichletCharacter ℂ (d * q), u ≠ 1 ∧ ∀ p : Nat.Primes,
      u p.val = f p.val * g p.val := by
  let a := dvd_mul_right d q
  let b := dvd_mul_left q d
  refine ⟨changeLevel a f * changeLevel b g, ?_, ?_⟩
  · intro h
    have e : changeLevel a f = changeLevel b g⁻¹ := by
      rw [map_inv]
      exact eq_inv_of_mul_eq_one_left h
    have h' := f.factorsThrough_gcd g⁻¹ e
    simp only [hd.gcd_eq_one, factorsThrough_one_iff] at h'
    exact hf h'
  intro p
  rw [MulChar.mul_apply]
  by_cases hp : Nat.Coprime p.val (d * q)
  · have hi : IsCoprime (p.val : ℤ) ((d * q : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hp
    congr 1
    · simpa using f.changeLevel_eq_cast_of_dvd' a hi
    · simpa using g.changeLevel_eq_cast_of_dvd' b hi
  have hn {m : ℕ} (h : ¬p.val.Coprime m) : ¬IsUnit (p.val : ZMod m) :=
    by simpa [ZMod.isUnit_iff_coprime] using h
  rw [MulChar.map_nonunit _ (hn hp), zero_mul]
  by_contra he
  apply hp
  exact Nat.coprime_mul_iff_right.mpr ⟨Classical.byContradiction fun h =>
    he (by rw [MulChar.map_nonunit f (hn h), zero_mul]), Classical.byContradiction fun h =>
    he (by rw [MulChar.map_nonunit g (hn h), mul_zero])⟩

private abbrev eulerErr := ∑' p : Nat.Primes, (p.val : ℝ) ^ (-2 : ℝ)

private abbrev mass (f : DirichletCharacter ℂ q) (s : ℝ) := ∑' p, ψ f p s

omit [NeZero q] in
private lemma mass_le (χ : DirichletCharacter ℂ q) {s : ℝ} (hs : 1 < s)
    {B : ℝ} (hb : ‖LSeries (fun n : ℕ => χ n) s‖ ≤ B) :
    mass χ s ≤ Real.log B + eulerErr := by
  have he := (abs_le.mp (prime_char_sum_approx χ hs)).2
  have hn : LSeries (fun n : ℕ => χ n) s ≠ 0 := by
    rw [← χ.LSeries_eulerProduct_exp_log (show 1 < (s : ℂ).re from hs)]
    exact Complex.exp_ne_zero _
  exact (sub_le_iff_le_add'.mp he).trans
    (add_le_add_left (Real.log_le_log (norm_pos_iff.mpr hn) hb) _)

private def Good (q : ℕ) (r : ℝ) : Prop :=
  ∀ f : DirichletCharacter ℂ q, f ≠ 1 → 1 / r ^ 36 ≤ ‖series f ((1 + 1 / r ^ 40 : ℝ) : ℂ)‖

private lemma either_good {r : ℝ} (hr : 64 ≤ r) (he : eulerErr < Real.log r)
    (hd : d.Coprime q) (hb : ((d * q : ℕ) : ℝ) ≤ 2 ^ (2 * r)) :
    Good d r ∨ Good q r := by
  by_contra! h
  unfold Good at h
  push Not at h
  obtain ⟨⟨f, hf, hf'⟩, g, hg, hg'⟩ := h
  obtain ⟨u, hu, huf⟩ := joint hd f g hf
  let s := 1 + 1 / r ^ 40
  have hr0 : 0 < r := by linarith
  have hs : 1 < s := by unfold s; rw [lt_add_iff_pos_right]; positivity
  let a : DirichletCharacter ℂ 1 := 1
  have hi : 0 ≤ 3 * mass a s + 2 * (mass f s + mass g s + mass u s) := by
    have H := ((psi_sum a hs).hasSum.mul_left (3 : ℝ)).add
      ((((psi_sum f hs).hasSum.add (psi_sum g hs).hasSum).add
        (psi_sum u hs).hasSum).mul_left 2)
    rw [← show _ = 3 * mass a s + 2 * (mass f s + mass g s + mass u s) from H.tsum_eq]
    apply tsum_nonneg
    intro p
    simp only [ψ, huf, show a p.val = 1 from MulChar.one_apply (isUnit_of_subsingleton _),
      one_re, ← add_mul, ← mul_assoc, mul_re]
    apply mul_nonneg _ (by positivity)
    have hnorm (z : ℂ) (hz : ‖z‖ ≤ 1) : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have h := pow_le_one₀ (norm_nonneg _) hz (n := 2)
      rw [Complex.sq_norm, Complex.normSq_apply] at h
      simpa only [sq] using h
    nlinarith [hnorm _ (f.norm_le_one p.val), hnorm _ (g.norm_le_one p.val),
      sq_nonneg (1 + (f p.val).re + (g p.val).re), sq_nonneg ((f p.val).im - (g p.val).im)]
  have hz : mass a s ≤ Real.log (r ^ 41) + eulerErr := by
    apply mass_le _ hs
    refine (norm_series_le_zeta_sum _ hs).trans ((zeta_sum_bounds hs).2.trans ?_)
    simp only [s, add_sub_cancel_left, one_div, inv_inv]
    rw [pow_succ]
    nlinarith [one_le_pow₀ (show 1 ≤ r by linarith) (n := 40)]
  rw [series_eq f hf hs] at hf'
  rw [series_eq g hg hs] at hg'
  have h1 := mass_le f hs hf'.le
  have h2 := mass_le g hs hg'.le
  have h3 : mass u s ≤ Real.log (r ^ 2) + eulerErr := by
    apply mass_le _ hs
    rw [← series_eq u hu hs]
    refine (disc_bound hr hb u hu _ ?_).2
    rw [dist_eq_norm, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg
      (by linarith : 0 ≤ s - 1)]
    simp only [s, add_sub_cancel_left, one_div]
    exact inv_anti₀ hr0 (le_self_pow₀ (by linarith) (by decide))
  simp only [one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat] at hz h1 h2 h3
  linarith [Real.log_pos (show 1 < r by linarith)]

private abbrev unitChar : DirichletCharacter ℂ 1 := 1

private lemma unit_psi (p : Nat.Primes) (x : ℝ) : ψ unitChar p x = (p.val : ℝ) ^ (-x) := by
  rw [ψ, show unitChar p.val = 1 from MulChar.one_apply (isUnit_of_subsingleton _),
    one_re, one_mul]

private lemma total_mass {r : ℝ} (hr : 64 ≤ r) {n : ℕ} (_hn : 1 ≤ n) :
    n * Real.log r - eulerErr ≤ mass unitChar (1 + 1 / r ^ n) ∧
      mass unitChar (1 + 1 / r ^ n) ≤ (n + 1 : ℝ) * Real.log r + eulerErr := by
  have hr0 : 0 < r := by linarith
  let s := 1 + 1 / r ^ n
  have hs : 1 < s := by unfold s; rw [lt_add_iff_pos_right]; positivity
  have hsc : 1 < (s : ℂ).re := hs
  have hn1 : 1 ≤ r ^ n := one_le_pow₀ (by linarith)
  constructor
  · have H : (s - 1)⁻¹ ≤ ‖LSeries (fun k : ℕ => unitChar k) s‖ := by
      have he : LSeries (fun k : ℕ => unitChar k) s =
          ((∑' k : ℕ, (k : ℝ) ^ (-s)) : ℝ) := by
        simp_rw [show ∀ k : ℕ, unitChar k = 1 from
          fun k => MulChar.one_apply (isUnit_of_subsingleton _)]
        rw [show (fun _ : ℕ => (1 : ℂ)) = (1 : ℕ → ℂ) from rfl,
          LSeries_one_eq_riemannZeta hsc, zeta_eq_tsum_one_div_nat_cpow hsc, ofReal_tsum]
        exact tsum_congr fun k => by
          rw [ofReal_cpow (by positivity), ofReal_neg, ofReal_natCast, cpow_neg, one_div]
      rw [he, norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => by positivity)]
      exact (zeta_sum_bounds hs).1
    have h := (abs_le.mp (prime_char_sum_approx unitChar hs)).1
    change -eulerErr ≤ mass unitChar s - _ at h
    have hb := Real.log_le_log (by positivity) H
    simp only [s, add_sub_cancel_left, one_div, inv_inv, Real.log_pow] at hb h ⊢
    linarith
  · rw [← Nat.cast_add_one, ← Real.log_pow]
    apply mass_le _ hs
    refine (norm_series_le_zeta_sum _ hs).trans ((zeta_sum_bounds hs).2.trans ?_)
    simp only [s, add_sub_cancel_left, one_div, inv_inv, pow_succ]
    nlinarith

private lemma loss_bound {m : ℕ} (hm : 2 ≤ m) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    1 ≤ (1 - y ^ m) ^ m + 2 * y := by
  by_cases h : y ≤ 1 / 2
  · have hm' : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have hpow : (m : ℝ) * y ^ m ≤ 2 * y := by
      calc
        _ = m * y ^ (m - 1) * y := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ 2 ^ m * (1 / 2 : ℝ) ^ (m - 1) * y := by gcongr
        _ = _ := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, pow_sub₀ _ (by norm_num) (by omega)]
          field_simp
    have H := one_add_mul_le_pow (show -2 ≤ -(y ^ m) by
      linarith [pow_le_one₀ hy hy' (n := m)]) m
    rw [← sub_eq_add_neg] at H
    linarith
  have := pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hy hy' (n := m))) m
  linarith

private abbrev base (r : ℝ) := 1 + 1 / r ^ 200
private abbrev gap (r : ℝ) := 1 / r ^ 44
private abbrev flank (r : ℝ) := 1 + 1 / r ^ 45

private lemma damp {p : Nat.Primes} {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (p.val : ℝ) ^ (-a) ∧ (p.val : ℝ) ^ (-a) ≤ 1 :=
  ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.prop.one_le)
    (by linarith)⟩

private lemma principal {m : ℕ} (hm : 64 ≤ m) (hq : q ≤ 2 ^ m)
    (he : eulerErr < Real.log m) :
    6 ≤ ∑' p : Nat.Primes, ((1 : DirichletCharacter ℂ q) p.val).re *
      weight (base m) (gap m) m p := by
  have hr : (64 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) < m := by linarith
  have hs : 1 < base m := by unfold base; rw [lt_add_iff_pos_right]; positivity
  have hu : 1 < flank m := by unfold flank; rw [lt_add_iff_pos_right]; positivity
  let a : DirichletCharacter ℂ q := 1
  have H : mass unitChar (base m) ≤
      (∑' p : Nat.Primes, (a p.val).re * weight (base m) (gap m) m p) +
        2 * mass unitChar (flank m) := by
    unfold mass
    rw [← tsum_mul_left, ← Summable.tsum_add (psi_diff a hs
      (by unfold gap; positivity : 0 < gap m) m).summable ((psi_sum unitChar hu).mul_left 2)]
    refine (psi_sum unitChar hs).tsum_le_tsum ?_ ((psi_diff a hs
      (by unfold gap; positivity : 0 < gap m) m).summable.add ((psi_sum unitChar hu).mul_left 2))
    intro p
    rw [unit_psi, unit_psi]
    let y := (p.val : ℝ) ^ (-(1 / (m : ℝ) ^ 45))
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
    have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
    have hy : y ^ m = (p.val : ℝ) ^ (-gap m) := by
      unfold y
      rw [← Real.rpow_mul_natCast hp.le]
      congr 1
      unfold gap
      field_simp
    have hlow : 1 ≤ (a p.val).re * (1 - y ^ m) ^ m + 2 * y := by
      by_cases h : p.val.Coprime q
      · rw [MulChar.one_apply (show IsUnit (p.val : ZMod q) by
          simpa [ZMod.isUnit_iff_coprime] using h), one_re, one_mul]
        exact loss_bound (by omega) (damp (by positivity)).1 (damp (by positivity)).2
      rw [MulChar.map_nonunit _ (show ¬ IsUnit (p.val : ZMod q) by
        simpa [ZMod.isUnit_iff_coprime] using h), zero_re, zero_mul, zero_add]
      have hle := (Nat.le_of_dvd (NeZero.pos q)
        (not_not.mp (mt p.prop.coprime_iff_not_dvd.mpr h))).trans hq
      have h2 : 1 / 2 ≤ y := by
        unfold y
        rw [Real.rpow_neg hp.le, one_div]
        apply inv_anti₀ (by positivity)
        calc
          _ ≤ ((2 : ℝ) ^ m) ^ (1 / (m : ℝ) ^ 45) :=
            Real.rpow_le_rpow hp.le (by exact_mod_cast hle) (by positivity)
          _ ≤ 2 := by
            rw [← Real.rpow_natCast_mul (by norm_num)]
            apply Real.rpow_le_self_of_one_le (by norm_num)
            rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
            exact le_self_pow₀ (by linarith) (by decide)
      linarith
    have hl : (p.val : ℝ) ^ (-base m) * y ≤ (p.val : ℝ) ^ (-flank m) := by
      unfold y
      rw [← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hp1
      unfold flank
      linarith
    rw [weight, ← hy]
    linarith [mul_le_mul_of_nonneg_right hlow
      (by positivity : 0 ≤ (p.val : ℝ) ^ (-base m))]
  have hl := (total_mass hr (n := 200) (by decide)).1
  have hb := (total_mass hr (n := 45) (by decide)).2
  norm_num only [Nat.cast_ofNat] at hl hb
  have hlog : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le hr0]
    linarith [Real.exp_one_lt_three]
  unfold base flank at *
  unfold a at H
  linarith

private lemma lower_sum {m : ℕ} (hm : 64 ≤ m) (hq : q ≤ 2 ^ m)
    (he : eulerErr < Real.log m) (hg : Good q m)
    (hb : 1 + 2 * errSum ≤ 2 ^ m) :
    5 ≤ ∑ χ : DirichletCharacter ℂ q,
      ∑' p : Nat.Primes, (χ p.val).re * weight (base m) (gap m) m p := by
  classical
  have hr : (64 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  have hr1 : (1 : ℝ) ≤ m := by linarith
  have hs : 1 < base m := by unfold base; rw [lt_add_iff_pos_right]; positivity
  have hh : 0 < gap m := by unfold gap; positivity
  have hq' : (q : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hq
  have hq'' : (q : ℝ) ≤ 2 ^ (2 * (m : ℝ)) := by
    apply hq'.trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hc (χ : DirichletCharacter ℂ q) :
      (if χ = 1 then (6 : ℝ) else 0) - 1 / 2 ^ m ≤
        ∑' p : Nat.Primes, (χ p.val).re * weight (base m) (gap m) m p := by
    split_ifs with h
    · subst χ
      exact (sub_le_self _ (by positivity)).trans (principal hm hq he)
    have hD : BoundedOnDisc (series χ) (m : ℝ)⁻¹ ((m : ℝ) ^ 2) :=
      disc_bound hr hq'' χ h
    obtain ⟨G, hG, hG'⟩ := log_disc hr hD (by
      rw [dist_eq_norm, ← ofReal_one, ← ofReal_sub, norm_real, add_sub_cancel_left,
        Real.norm_of_nonneg (by positivity)]) (hg χ h)
    have hR : base m - 1 + m * (17 * gap m) ≤ 1 / (m : ℝ) ^ 40 := by
      unfold base gap
      rw [add_sub_cancel_left]
      have h1 : 1 / (m : ℝ) ^ 200 ≤ 1 / (m : ℝ) ^ 43 := by gcongr; norm_num
      apply (add_le_add_left h1 _).trans
      field_simp
      linarith [le_self_pow₀ hr1 (by decide : 3 ≠ 0)]
    have hw := weighted_bound χ h hs hh (by omega : 0 < m) (hR.trans (by
      apply one_div_le_one_div_of_le (by norm_num)
      exact (by linarith : (4 : ℝ) ≤ m).trans (le_self_pow₀ hr1 (by decide))))
      (G := G) (fun z hz => hG z (hz.trans hR)) (fun x hx hx' => hG' x (by
        rw [dist_eq_norm, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg
          (by linarith : 0 ≤ x - 1)]
        nlinarith))
    have hsmall : (1 + 2 * errSum) / 16 ^ m ≤ 1 / 2 ^ m := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2 : ℝ) ^ m)).trans
      rw [← mul_pow]
      gcongr
      norm_num
    rw [zero_sub]
    exact (neg_le_neg hsmall).trans (abs_le.mp hw).1
  refine le_trans ?_ (sum_le_sum fun χ _ => hc χ)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _), sum_const, card_univ, hcard,
    nsmul_eq_mul, ← mul_div_assoc, mul_one]
  have ht := (Nat.cast_le.mpr (Nat.totient_le q)).trans hq'
  linarith [(div_le_one (by positivity : 0 < (2 : ℝ) ^ m)).mpr ht]

private abbrev tailExp (r : ℝ) := 1 + 1 / r ^ 201

private lemma weight_bounds (p : Nat.Primes) {m : ℕ} (hm : 64 ≤ m) :
    0 ≤ weight (base m) (gap m) m p ∧ weight (base m) (gap m) m p ≤ 1 / p.val ∧
    (p.val ≤ 2 ^ (3 * m) ∨ 2 ^ (m ^ 204) < p.val →
      weight (base m) (gap m) m p ≤ (p.val : ℝ) ^ (-tailExp m) / 16 ^ m) := by
  have hr : (64 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : (1 : ℝ) ≤ m := by linarith
  have h0 : (0 : ℝ) < m := by linarith
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hd := damp (p := p) (a := gap m) (by unfold gap; positivity)
  have hpow : (1 - (p.val : ℝ) ^ (-gap m)) ^ m ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hd.2) (sub_le_self _ hd.1)
  have hle : weight (base m) (gap m) m p ≤ (p.val : ℝ) ^ (-base m) :=
    mul_le_of_le_one_right (by positivity) hpow
  have he : 1 / (m : ℝ) ^ 201 ≤ 1 / (m : ℝ) ^ 200 := by gcongr; norm_num
  refine ⟨mul_nonneg (by positivity) (pow_nonneg (by linarith [hd.2]) _),
    hle.trans ?_, ?_⟩
  · rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    unfold base
    linarith [show 0 < 1 / (m : ℝ) ^ 200 by positivity]
  rintro (hl | hu)
  · have hlog : Real.log p.val ≤ 3 * (m : ℝ) := by
      have H := Real.log_le_log hp (show (p.val : ℝ) ≤ 2 ^ (3 * m) by exact_mod_cast hl)
      rw [Real.log_pow] at H
      push_cast at H
      nlinarith [Real.log_two_lt_d9]
    have hl' : 1 - (p.val : ℝ) ^ (-gap m) ≤ 1 / 16 := by
      rw [Real.rpow_def_of_pos hp]
      have hmul : Real.log p.val * gap m ≤ 1 / 16 := by
        unfold gap
        field_simp
        have hs : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 44 := by gcongr; norm_num
        nlinarith
      linarith [Real.add_one_le_exp (Real.log p.val * -gap m)]
    rw [weight, div_eq_mul_inv, ← inv_pow, ← one_div (16 : ℝ)]
    gcongr
    · exact pow_nonneg (sub_nonneg.mpr hd.2) _
    · unfold base tailExp
      linarith
    · exact sub_nonneg.mpr hd.2
  · apply hle.trans
    rw [le_div_iff₀ (by positivity)]
    have h : (16 : ℝ) ^ m ≤ (p.val : ℝ) ^ (base m - tailExp m) := by
      have hpos : 0 ≤ base m - tailExp m := by unfold base tailExp; linarith
      apply le_trans _ (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hu.le : (2 : ℝ) ^ (m ^ 204) ≤ p.val) hpos)
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, ← Real.rpow_natCast_mul (by norm_num),
        ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold base tailExp
      push_cast
      rw [add_sub_add_left_eq_sub]
      field_simp
      nlinarith [le_self_pow₀ hr1 (by decide : 2 ≠ 0)]
    apply (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hp.le (-base m))).trans
    rw [← Real.rpow_add hp, sub_eq_add_neg, neg_add_cancel_left]

private abbrev multipliers (m W q : ℕ) :=
  (Ioc (2 ^ m) (2 ^ W)).filter fun k => Nat.Prime (k * q + 1)

private lemma truncate {m : ℕ} (hm : 64 ≤ m) (hq : q ≤ 2 ^ m)
    (he : eulerErr < Real.log m) (hg : Good q m) (hb : 1 + 2 * errSum ≤ 2 ^ m) :
    4 ≤ ∑ k ∈ multipliers m (m ^ 204) q, 1 / (k : ℝ) := by
  classical
  let K := multipliers m (m ^ 204) q
  let W := weight (base m) (gap m) m
  let F := fun (χ : DirichletCharacter ℂ q) (p : Nat.Primes) => (χ p.val).re * W p
  let A := fun (k : ℕ) (p : Nat.Primes) => if p.val = k * q + 1 then 1 / (k : ℝ) else 0
  have hs : 1 < base m := by unfold base; rw [lt_add_iff_pos_right]; positivity
  have hh : 0 < gap m := by unfold gap; positivity
  have hF (χ) : Summable (F χ) := (psi_diff χ hs hh m).summable
  have hA (k) (hk : k ∈ K) : HasSum (A k) (1 / (k : ℝ)) := by
    let p : Nat.Primes := ⟨_, (mem_filter.mp hk).2⟩
    have heq : A k = fun x => if x = p then 1 / (k : ℝ) else 0 := by
      ext x
      have hh' : x = p ↔ x.val = k * q + 1 := Subtype.ext_iff
      simp only [A, hh']
    rw [heq]
    exact hasSum_ite_eq _ _
  have hK : HasSum (fun p => ∑ k ∈ K, A k p) (∑ k ∈ K, 1 / (k : ℝ)) :=
    hasSum_sum hA
  have ht : 1 < tailExp m := by unfold tailExp; rw [lt_add_iff_pos_right]; positivity
  have hr : (64 : ℝ) ≤ m := by exact_mod_cast hm
  have hq' : (q : ℝ) ≤ 2 ^ m := by exact_mod_cast hq
  have htail : (q : ℝ) * (mass unitChar (tailExp m) / 16 ^ m) ≤ 1 := by
    have hl : mass unitChar (tailExp m) ≤ 203 * m := by
      have h := (total_mass hr (n := 201) (by decide)).2
      change mass unitChar (tailExp m) ≤ _ at h
      norm_num only [Nat.cast_ofNat] at h
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < m)]
    rw [← mul_div_assoc, div_le_one (by positivity)]
    calc
      _ ≤ (2 : ℝ) ^ m * (203 * m) := by
        exact mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (q : ℝ)) |>.trans
          (mul_le_mul_of_nonneg_right hq' (by positivity))
      _ ≤ (2 : ℝ) ^ m * (4 ^ m * 2 ^ m) := by
        have h1 : (203 : ℝ) ≤ 4 ^ m :=
          le_trans (by norm_num : (203 : ℝ) ≤ 4 ^ 4) (pow_le_pow_right₀ (by norm_num) (by omega))
        have h2 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
        gcongr
      _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
  have hT := (((psi_sum unitChar ht).hasSum.div_const (16 ^ m)).mul_left (q : ℝ)).add hK
  have hL : HasSum (fun p => ∑ χ, F χ p) (∑ χ, ∑' p, F χ p) :=
    hasSum_sum fun χ _ => (hF χ).hasSum
  have hcomp (p : Nat.Primes) :
      (∑ χ, F χ p) ≤ q * (ψ unitChar p (tailExp m) / 16 ^ m) + ∑ k ∈ K, A k p := by
    have ho := congrArg Complex.re (sum_characters_eq ℂ (p.val : ZMod q))
    simp only [re_sum, apply_ite Complex.re, natCast_re, zero_re] at ho
    simp only [F, ← sum_mul, ho, unit_psi]
    have ha (k : ℕ) (_hk : k ∈ K) : 0 ≤ A k p := by unfold A; split <;> positivity
    have ha' := sum_nonneg ha
    split_ifs with h
    · have hp := weight_bounds p hm
      apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) hp.1)
      by_cases H : p.val ≤ 2 ^ (3 * m) ∨ 2 ^ (m ^ 204) < p.val
      · exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_left (hp.2.2 H) (by positivity)) ha'
      push Not at H
      have hd : q ∣ p.val - 1 := by
        have hmod : p.val ≡ 1 [MOD q] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h)
        exact hmod.symm.dvd'
      obtain ⟨k, hk⟩ := hd
      have eq : p.val = k * q + 1 := by rw [mul_comm, ← hk, Nat.sub_add_cancel p.prop.one_le]
      have hkm : 2 ^ m < k := by
        by_contra! hle
        have hm' := H.1
        rw [eq] at hm'
        apply hm'.not_ge
        have h := Nat.mul_le_mul hle hq
        rw [← pow_add] at h
        exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      have hkp : 0 < k := lt_trans (by positivity) hkm
      have hkK : k ∈ K := by
        have hle : k ≤ p.val := by
          rw [eq]
          exact (Nat.le_mul_of_pos_right _ (NeZero.pos q)).trans (Nat.le_succ _)
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hkm, hle.trans H.2⟩, eq ▸ p.prop⟩
      apply le_add_of_nonneg_of_le (by positivity)
      apply le_trans _ (single_le_sum ha hkK)
      unfold A
      rw [ite_eq_left eq]
      refine (mul_le_mul_of_nonneg_left hp.2.1 (Nat.cast_nonneg q)).trans ?_
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by exact_mod_cast p.prop.pos)
        (by exact_mod_cast hkp), one_mul, mul_comm]
      exact_mod_cast (by omega : k * q ≤ p.val)
    · rw [zero_mul]
      positivity
  have hres := hasSum_le hcomp hL hT
  change _ ≤ q * (mass unitChar (tailExp m) / 16 ^ m) + _ at hres
  have H : 5 ≤ ∑ χ, ∑' p, F χ p := lower_sum hm hq he hg hb
  change 4 ≤ ∑ k ∈ K, 1 / (k : ℝ)
  linarith

end

private def Supply (r W : ℕ) : Prop :=
  0 < W ∧ ∀ a b : ℕ, 0 < a → 0 < b → a ≤ 2 ^ r → b ≤ 2 ^ r → a.Coprime b →
    4 ≤ ∑ k ∈ multipliers r W a, 1 / (k : ℝ) ∨ 4 ≤ ∑ k ∈ multipliers r W b, 1 / (k : ℝ)

private lemma eventual_supply : ∀ᶠ m : ℕ in atTop, Supply m (m ^ 204) := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop 64, hl.eventually (eventually_gt_atTop eulerErr),
    hp.eventually (eventually_ge_atTop (1 + 2 * errSum))] with m hm he hb
  have hm0 : 0 < m := by omega
  refine ⟨by positivity, ?_⟩
  intro a b ha hb' ha' hb'' hc
  let instLocalAuto2 : NeZero a := ⟨ha.ne'⟩
  let instLocalAuto3 : NeZero b := ⟨hb'.ne'⟩
  have hab : ((a * b : ℕ) : ℝ) ≤ 2 ^ (2 * (m : ℝ)) := by
    rw [two_mul, Real.rpow_add (by norm_num), Real.rpow_natCast]
    exact_mod_cast Nat.mul_le_mul ha' hb''
  exact (either_good (by exact_mod_cast hm) he hc hab).imp
    (fun h => truncate hm ha' he h hb) (fun h => truncate hm hb'' he h hb)

private lemma harmonic_bound {W : ℕ} (hw : 0 < W) (K : Finset ℕ)
    (hk : K ⊆ Ioc 0 (2 ^ W)) : ∑ k ∈ K, 1 / (k : ℝ) ≤ 2 * W := by
  have he : (∑ k ∈ Ioc (0 : ℕ) (2 ^ W), 1 / (k : ℝ)) = harmonic (2 ^ W) := by
    rw [harmonic_eq_sum_Icc, ← Icc_add_one_left_eq_Ioc]
    push_cast
    simp only [one_div]
  apply (sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => 1 / (k : ℝ))
    hk (by intros; positivity)).trans
  rw [he]
  apply (harmonic_le_one_add_log _).trans
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have : (1 : ℝ) ≤ W := by exact_mod_cast hw
  nlinarith [Real.log_two_lt_d9]

private lemma multiples_bound {W : ℕ} (hw : 0 < W) {q : ℕ} (hq : 0 < q)
    (K : Finset ℕ) (hk : K ⊆ Ioc 0 (2 ^ W)) :
    ∑ k ∈ K with q ∣ k, 1 / (k : ℝ) ≤ 2 * W / q := by
  let A := K.filter fun k => q ∣ k
  have hmul (k) (h : k ∈ A) : k / q * q = k := Nat.div_mul_cancel (mem_filter.mp h).2
  have hinj : Set.InjOn (fun k => k / q) (A : Set ℕ) := by
    intro k hk l hl he
    exact (hmul k hk).symm.trans ((congrArg (· * q) he).trans (hmul l hl))
  have hu : A.image (· / q) ⊆ Ioc 0 (2 ^ W) := by
    intro n hn
    obtain ⟨k, h, rfl⟩ := mem_image.mp hn
    obtain ⟨h1, h2⟩ := mem_Ioc.mp (hk (mem_filter.mp h).1)
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 (mem_filter.mp h).2) hq,
      (Nat.div_le_self _ _).trans h2⟩
  apply le_trans _ (div_le_div_of_nonneg_right (harmonic_bound hw _ hu) (Nat.cast_nonneg q))
  rw [sum_image hinj, sum_div]
  exact sum_le_sum fun k h => by
    rw [div_div, ← Nat.cast_mul, hmul k h]

private lemma clean_bound {W : ℕ} (hw : 0 < W) (Q : Finset ℕ)
    (hq : ∀ q ∈ Q, 2 * W * Q.card ≤ q ∧ Nat.Prime q)
    (K : Finset ℕ) (hk : K ⊆ Ioc 0 (2 ^ W)) (h : 4 ≤ ∑ k ∈ K, 1 / (k : ℝ)) :
    2 ≤ ∑ k ∈ K with Nat.Coprime k (∏ q ∈ Q, q), 1 / (k : ℝ) := by
  let M := ∏ q ∈ Q, q
  have hbad : (∑ k ∈ K with ¬ k.Coprime M, 1 / (k : ℝ)) ≤ 1 := by
    calc
      _ ≤ ∑ k ∈ K, ∑ q ∈ Q, if q ∣ k then 1 / (k : ℝ) else 0 := by
        rw [sum_filter]
        apply sum_le_sum
        intro k hk'
        have h0 (q : ℕ) (_ : q ∈ Q) : 0 ≤ if q ∣ k then 1 / (k : ℝ) else 0 := by
          split <;> positivity
        by_cases hc : k.Coprime M
        · rw [ite_eq_right (not_not.mpr hc)]
          exact sum_nonneg h0
        · rw [ite_eq_left hc]
          unfold M at hc
          rw [Nat.coprime_prod_right_iff] at hc
          push Not at hc
          obtain ⟨q, hq', hc⟩ := hc
          have hd : q ∣ k := by
            by_contra hn
            exact hc ((hq q hq').2.coprime_iff_not_dvd.mpr hn).symm
          exact le_trans (by rw [ite_eq_left hd]) (single_le_sum h0 hq')
      _ ≤ ∑ _q ∈ Q, 1 / (Q.card : ℝ) := by
        rw [sum_comm]
        refine sum_le_sum fun q hq' => ?_
        rw [← sum_filter]
        apply (multiples_bound hw (hq q hq').2.pos K hk).trans
        rw [div_le_div_iff₀ (by exact_mod_cast (hq q hq').2.pos)
          (by exact_mod_cast card_pos.mpr (show Q.Nonempty from ⟨q, hq'⟩)), one_mul]
        exact_mod_cast (hq q hq').1
      _ ≤ 1 := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
        exact div_self_le_one _
  have heq := sum_filter_add_sum_filter_not K (fun k => Nat.Coprime k M)
    (fun k => 1 / (k : ℝ))
  unfold M at *
  linarith

private lemma shared {r W R : ℕ} (hw : 0 < W)
    (Q D : Finset ℕ) (hq : ∀ q ∈ Q, 2 * W * Q.card ≤ q ∧ Nat.Prime q)
    (hs : 2 * W * R < D.card)
    (hb : ∀ d ∈ D, 4 ≤ ∑ k ∈ multipliers r W d, 1 / (k : ℝ)) :
    ∃ k ∈ Ioc (2 ^ r) (2 ^ W), k.Coprime (∏ q ∈ Q, q) ∧
      R ≤ (D.filter fun d => Nat.Prime (k * d + 1)).card := by
  let M := ∏ q ∈ Q, q
  let K := (Ioc (2 ^ r) (2 ^ W)).filter fun k => k.Coprime M
  have hK : K ⊆ Ioc 0 (2 ^ W) := (filter_subset _ _).trans (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
  have hh (d) (hd : d ∈ D) :
      2 ≤ ∑ k ∈ K, if Nat.Prime (k * d + 1) then 1 / (k : ℝ) else 0 := by
    rw [← sum_filter]
    have H := clean_bound hw Q hq _ ((filter_subset _ _).trans
      (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)) (hb d hd)
    simpa only [K, multipliers, filter_filter, and_comm, M] using H
  by_contra! hn
  have hl (k) (hk : k ∈ K) : (D.filter fun d => Nat.Prime (k * d + 1)).card ≤ R :=
    (hn k (mem_filter.mp hk).1 (mem_filter.mp hk).2).le
  have hl' : (D.card : ℝ) ≤ 2 * W * R := by
    calc
      _ ≤ ∑ _d ∈ D, (2 : ℝ) := by
        simp only [sum_const, nsmul_eq_mul]
        linarith [Nat.cast_nonneg (α := ℝ) D.card]
      _ ≤ _ := sum_le_sum hh
      _ = ∑ k ∈ K, ((D.filter fun d => Nat.Prime (k * d + 1)).card : ℝ) *
          (1 / (k : ℝ)) := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ K, (R : ℝ) * (1 / (k : ℝ)) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hl k hk))
          (by positivity)
      _ ≤ _ := by rw [← mul_sum, mul_comm]; gcongr; exact harmonic_bound hw K hK
  exact hs.not_ge (by exact_mod_cast hl')

private lemma selection {r W t : ℕ} (h : Supply r W) (Q : Finset ℕ)
    (hq : ∀ q ∈ Q, Nat.Prime q) (ht : 2 * t + 2 ≤ Q.card) (hm : (∏ q ∈ Q, q) ≤ 2 ^ r) :
    ∃ U ⊆ Q, U.card = t ∧ ∀ T ⊆ U,
      4 ≤ ∑ k ∈ multipliers r W (∏ p ∈ T, p), 1 / (k : ℝ) := by
  obtain ⟨A, ha, hac⟩ := exists_subset_card_eq (by omega : t ≤ Q.card)
  obtain ⟨B, hb, hbc⟩ := exists_subset_card_eq
    (show t ≤ (Q \ A).card by rw [card_sdiff_of_subset ha]; omega)
  have hb' : B ⊆ Q := hb.trans sdiff_subset
  by_cases H : ∀ T ⊆ A, 4 ≤ ∑ k ∈ multipliers r W (∏ p ∈ T, p), 1 / (k : ℝ)
  · exact ⟨A, ha, hac, H⟩
  push Not at H
  obtain ⟨T, htA, hT⟩ := H
  refine ⟨B, hb', hbc, ?_⟩
  intro S hsB
  have bounds (U : Finset ℕ) (hu : U ⊆ Q) :
      0 < (∏ p ∈ U, p) ∧ (∏ p ∈ U, p) ≤ 2 ^ r :=
    ⟨prod_pos fun p hp => (hq p (hu hp)).pos,
      (Nat.le_of_dvd (prod_pos fun p hp => (hq p hp).pos)
        (prod_dvd_prod_of_subset _ _ _ hu)).trans hm⟩
  obtain ⟨htp, htl⟩ := bounds T (htA.trans ha)
  obtain ⟨hsp, hsl⟩ := bounds S (hsB.trans hb')
  apply Or.resolve_left (h.2 _ _ htp hsp htl hsl ?_) hT.not_ge
  refine Nat.coprime_prod_left_iff.mpr fun p hp =>
    Nat.coprime_prod_right_iff.mpr fun q hq' => ?_
  apply (Nat.coprime_primes (hq p (ha (htA hp))) (hq q (hb' (hsB hq')))).mpr
  exact fun e => (mem_sdiff.mp (hb (hsB hq'))).2 (e ▸ htA hp)

private lemma many_divisors {r W t : ℕ} (h : Supply r W)
    (Q : Finset ℕ) (hq : ∀ q ∈ Q, Nat.Prime q) (ht : 2 * t + 2 ≤ Q.card)
    (hm : (∏ q ∈ Q, q) ≤ 2 ^ r) :
    ∃ D : Finset ℕ, D.card = 2 ^ t ∧
      ∀ d ∈ D, 0 < d ∧ d ∣ (∏ q ∈ Q, q) ∧ d < (∏ q ∈ Q, q) ∧
        4 ≤ ∑ k ∈ multipliers r W d, 1 / (k : ℝ) := by
  obtain ⟨U, hu, hc, hU⟩ := selection h Q hq ht hm
  let f := fun T : Finset ℕ => ∏ q ∈ T, q
  have hs {T} (h : T ∈ U.powerset) : T ⊆ Q := (mem_powerset.mp h).trans hu
  have hfac {T} (h : T ∈ U.powerset) : (f T).primeFactors = T :=
    Nat.primeFactors_prod fun p hp => hq p (hs h hp)
  refine ⟨U.powerset.image f, ?_, ?_⟩
  · rw [card_image_of_injOn, card_powerset, hc]
    exact fun T ht S hS h => (hfac ht).symm.trans ((congrArg Nat.primeFactors h).trans (hfac hS))
  intro d hd
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hd
  have hp : 0 < f T := prod_pos fun q h => (hq q (hs hT h)).pos
  have hdiv : f T ∣ f Q := prod_dvd_prod_of_subset _ _ _ (hs hT)
  refine ⟨hp, hdiv, lt_of_le_of_ne
    (Nat.le_of_dvd (prod_pos fun q h => (hq q h).pos) hdiv) ?_, hU T (mem_powerset.mp hT)⟩
  intro h
  have heq := hfac hT
  rw [h, Nat.primeFactors_prod hq] at heq
  have := card_le_card (mem_powerset.mp hT)
  rw [heq] at ht
  omega

private lemma amplify {r W t R : ℕ} (h : Supply r W)
    (Q : Finset ℕ) (hq : ∀ q ∈ Q, 2 * W * Q.card ≤ q ∧ Nat.Prime q)
    (ht : 2 * t + 2 ≤ Q.card) (hM : (∏ q ∈ Q, q) ≤ 2 ^ r) (hs : 2 * W * R < 2 ^ t) :
    ∃ (k : ℕ) (P : Finset ℕ), 0 < k ∧ k ≤ 2 ^ W ∧ k.Coprime (∏ q ∈ Q, q) ∧ P.card = R ∧
      ∀ p ∈ P, 2 ^ r < p ∧ Nat.Prime p ∧ k ∣ p - 1 ∧
        p - 1 ∣ k * (∏ q ∈ Q, q) ∧ p - 1 < k * (∏ q ∈ Q, q) := by
  obtain ⟨D, hd, hd'⟩ := many_divisors h Q (fun q h => (hq q h).2) ht hM
  obtain ⟨k, hk, hcop, hc⟩ := shared (r := r) h.1 Q D hq (hd.symm ▸ hs)
    fun d h => (hd' d h).2.2.2
  obtain ⟨A, ha, hsize⟩ := exists_subset_card_eq hc
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hk
  have hk0 := (Nat.zero_le _).trans_lt hlo
  refine ⟨k, A.image fun d => k * d + 1, hk0, hhi, hcop, ?_, ?_⟩
  · rw [card_image_of_injective, hsize]
    exact fun d d' h => Nat.eq_of_mul_eq_mul_left hk0 (Nat.succ.inj h)
  intro p hp
  obtain ⟨d, hda, rfl⟩ := mem_image.mp hp
  obtain ⟨hdd, hpr⟩ := mem_filter.mp (ha hda)
  obtain ⟨hpos, hdvd, hlt, _⟩ := hd' d hdd
  rw [Nat.add_sub_cancel]
  exact ⟨hlo.trans_le ((Nat.le_mul_of_pos_right k hpos).trans (Nat.le_succ _)),
    hpr, dvd_mul_right _ _, mul_dvd_mul_left k hdvd, Nat.mul_lt_mul_of_pos_left hlt hk0⟩

private lemma initial_primes (t : ℕ) (ht : 4 ≤ t) :
    ∃ S : Finset ℕ, S.card = 2 * t + 2 ∧ (∏ q ∈ S, q) ≤ 2 ^ (t ^ 4) ∧
      ∀ q ∈ S, 2 ^ t < q ∧ q.Prime := by
  choose p hp hlo hhi using fun i : ℕ =>
    Nat.exists_prime_lt_and_le_two_mul (2 ^ (t + i)) (by positivity)
  have hmono : StrictMono p := by
    apply strictMono_nat_of_lt_succ
    intro i
    refine (hhi i).trans_lt ?_
    simpa only [← pow_succ', Nat.add_succ] using hlo (i + 1)
  let S := (range (2 * t + 2)).image p
  have hc : S.card = 2 * t + 2 := by
    unfold S
    rw [card_image_of_injective _ hmono.injective, card_range]
  refine ⟨S, hc, ?_, ?_⟩
  · have hbound : ∀ q ∈ S, q ≤ 2 ^ (t ^ 2) := by
      intro q h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      apply (hhi i).trans
      rw [← pow_succ']
      have := mem_range.mp hi
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    refine (prod_le_pow_card S (fun q => q) _ hbound).trans ?_
    rw [← pow_mul, hc]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ t ^ 2 * t ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = t ^ 4 := by ring
  · intro q h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact ⟨(Nat.pow_le_pow_right (by decide) (Nat.le_add_right t i)).trans_lt (hlo i), hp i⟩

/-- Apply the prime estimate twice. In the first application all the predecessors
divide the same integer `E`. In the second application this bounds the exponent
independently of how many primes we multiply together to form the modulus. -/
private lemma two_steps {t r W u V : ℕ} (ht : 4 ≤ t) (hr : r = t ^ 4)
    (hw : r ≤ W) (hu : u = W ^ 5) (hv : u ≤ V)
    (hsize : 2 * V * (u + 1) < 2 ^ t) (h₁ : Supply r W) (h₂ : Supply u V) :
    ∃ n > t, Nat.IsCarmichaelNumber n := by
  have htr : t ≤ r := hr.symm ▸ Nat.le_self_pow (by decide : 4 ≠ 0) t
  have hw4 : 4 ≤ W := ht.trans (htr.trans hw)
  have hwu : 2 * W ^ 2 + 2 ≤ u := by
    rw [hu]
    exact le_trans (by nlinarith [Nat.mul_le_mul_right (W ^ 2) hw4] : 2 * W ^ 2 + 2 ≤ W ^ 3)
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hw2 := Nat.le_self_pow (by decide : 2 ≠ 0) W
  have hsmall : 2 * W * (2 * W ^ 2 + 2) < 2 ^ t :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)) hsize
  obtain ⟨S, hc, hM, hp⟩ := initial_primes t ht
  rw [← hr] at hM
  obtain ⟨k, Q, hk, hk', _, hQ, hq⟩ := amplify h₁ S (R := 2 * W ^ 2 + 2)
    (fun q h => ⟨(Nat.mul_le_mul_left _ (by omega)).trans
      (hsmall.trans (hp q h).1).le, (hp q h).2⟩) hc.ge hM hsmall
  let E := k * ∏ q ∈ S, q
  have he : 0 < E := Nat.mul_pos hk (prod_pos fun q h => (hp q h).2.pos)
  have he' : E ≤ 2 ^ (2 * W) := by
    apply (Nat.mul_le_mul hk' hM).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hprod : (∏ q ∈ Q, q) ≤ 2 ^ u := by
    have hb (q) (h : q ∈ Q) : q ≤ 2 ^ (2 * W) := by
      have hlt : q - 1 < E := (hq q h).2.2.2.2
      omega
    refine (prod_le_pow_card Q (fun q => q) _ hb).trans ?_
    rw [← pow_mul, hQ, hu]
    apply Nat.pow_le_pow_right (by decide)
    calc
      2 * W * (2 * W ^ 2 + 2) ≤ 2 * W * (3 * W ^ 2) := by gcongr; nlinarith
      _ = 6 * W ^ 3 := by ring
      _ ≤ W ^ 2 * W ^ 3 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = W ^ 5 := by ring
  have hbig : 2 * V * (E * (u + 1)) < 2 ^ (W ^ 2) := by
    calc
      _ = 2 * V * (u + 1) * E := by ring
      _ < 2 ^ t * E := Nat.mul_lt_mul_of_pos_right hsize he
      _ ≤ 2 ^ t * 2 ^ (2 * W) := Nat.mul_le_mul_left _ he'
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  obtain ⟨l, P, _, _, hcop, hP, hp'⟩ := amplify h₂ Q (fun q h => by
    refine ⟨?_, (hq q h).2.1⟩
    exact (Nat.mul_le_mul_left _ (by omega)).trans (hsize.le.trans
      ((Nat.pow_le_pow_right (by decide) htr).trans (hq q h).1.le))) hQ.ge hprod hbig
  apply from_primes (prod_pos fun q h => (hq q h).2.1.pos)
    (hprod.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self u))) he hcop P hP.ge
  · intro p h
    exact ⟨(Nat.lt_two_pow_self (n := t)).trans
      ((Nat.pow_le_pow_right (by decide) (by omega : t ≤ u)).trans_lt (hp' p h).1),
      (hp' p h).2⟩
  · intro p h
    exact exponent_bound Q (fun q hq' => ⟨(hq q hq').2.1, (hq q hq').2.2.2.1⟩)
      (hp' p h).2.1 (hprod.trans_lt (hp' p h).1)

private lemma conclude (C : ℕ) (hc : 0 < C)
    (h : ∀ᶠ r : ℕ in atTop, Supply r (r ^ C)) :
    Set.Infinite {n : ℕ | Nat.IsCarmichaelNumber n} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hb⟩
  obtain ⟨N, hn⟩ := eventually_atTop.1 h
  let a := 4 * C * 5
  let b := 2 + a * C + a
  have htend := tendsto_pow_const_div_const_pow_of_one_lt b (by norm_num : (1 : ℝ) < 2)
  obtain ⟨t, ht, ht4, htn, htb⟩ := ((htend.eventually (gt_mem_nhds zero_lt_one)).and
    ((eventually_ge_atTop 4).and ((eventually_ge_atTop N).and
      (eventually_ge_atTop B)))).exists
  have hlt : t ^ b < 2 ^ t := by
    exact_mod_cast (div_lt_one (by positivity : (0 : ℝ) < 2 ^ t)).mp ht
  let r := t ^ 4
  let W := r ^ C
  let u := W ^ 5
  have htr : t ≤ r := Nat.le_self_pow (by decide : 4 ≠ 0) t
  have hrw : r ≤ W := Nat.le_self_pow hc.ne' r
  have hwu : W ≤ u := Nat.le_self_pow (by decide : 5 ≠ 0) W
  have hbig : 2 * u ^ C * (u + 1) < 2 ^ t := by
    have hu : u = t ^ a := by simp only [u, W, r, a, pow_mul]
    calc
      _ ≤ 2 * u ^ C * (2 * u) := by gcongr; omega
      _ = 4 * u ^ C * u := by ring
      _ ≤ t ^ 2 * u ^ C * u := by gcongr; nlinarith
      _ = t ^ b := by rw [hu, ← pow_mul, ← pow_add, ← pow_add]
      _ < _ := hlt
  obtain ⟨n, hnt, hcar⟩ := two_steps ht4 rfl hrw rfl (Nat.le_self_pow hc.ne' u) hbig
    (hn r (by omega)) (hn u (by omega))
  exact hnt.not_ge ((hb (show n ∈ {m | Nat.IsCarmichaelNumber m} from hcar)).trans htb)

/--
Alford–Granville–Pomerance theorem: there are infinitely many Carmichael
numbers.

Source: W. R. Alford, A. Granville, and C. Pomerance, There are infinitely
many Carmichael numbers, Ann. of Math. 139 (1994), 703–722.
-/
public theorem infinite_carmichael_numbers :
    Set.Infinite {n : ℕ | Nat.IsCarmichaelNumber n} := by
  exact conclude 204 (by decide) eventual_supply

end MathlibExt.NumberTheory.CarmichaelInfinitudeWanted
