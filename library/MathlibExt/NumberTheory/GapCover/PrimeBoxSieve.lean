/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.RatioEnergy
import MathlibExt.NumberTheory.PrimeCounting.WeightedLargeSieve
import MathlibExt.NumberTheory.PrimeCounting.SquarefreeTotient
import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap.Mertens
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# An amplified large sieve for sets of primes

For denominators up to a bound, adjoin squarefree factors supported on primes
above that bound. Different pairs then give distinct denominators. The total
energy is controlled by the additive large sieve.
-/

open Finset

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

/-- The energy of a finite set at any natural modulus is nonnegative. -/
public lemma exactEnergy_nonneg (f : ℕ) (A : Finset ℕ) : 0 ≤ exactEnergy f A := by
  unfold exactEnergy
  split
  · exact le_rfl
  · exact sum_nonneg fun _ _ => sq_nonneg _

private lemma unit_order {d : ℕ} [NeZero d] (u : (ZMod d)ˣ) :
    addOrderOf (ZMod.toAddCircle u.val) = d := by
  rw [addOrderOf_injective _ (ZMod.toAddCircle_injective d)]
  simpa only [ZMod.natCast_zmod_val, (ZMod.val_coe_unit_coprime u).symm.gcd_eq_one,
    Nat.div_one] using ZMod.addOrderOf_coe u.val.val (NeZero.ne d)

private lemma circle_spacing {x y : UnitAddCircle} {d e B : ℕ} (hd : 0 < d) (he : 0 < e)
    (hdB : d ≤ B) (heB : e ≤ B) (hx : addOrderOf x = d) (hy : addOrderOf y = e)
    (hne : x ≠ y) : 1 / (B : ℝ) ^ 2 ≤ ‖x - y‖ := by
  have hn : (d * e) • (x - y) = 0 := by
    rw [smul_sub, mul_comm d e, mul_smul, ← hx, addOrderOf_nsmul_eq_zero, smul_zero,
      mul_comm, mul_smul, ← hy, addOrderOf_nsmul_eq_zero, smul_zero, sub_zero]
  have h := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨d * e, Nat.mul_pos hd he, hn⟩) (sub_ne_zero.mpr hne)
  have ho := (addOrderOf_le_of_nsmul_eq_zero (Nat.mul_pos hd he) hn).trans
    (Nat.mul_le_mul hdB heB)
  have hB := hd.trans_le hdB
  rw [nsmul_eq_mul] at h
  rw [div_le_iff₀ (by positivity), mul_comm, sq]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ho) (norm_nonneg _))

private lemma energy_sieve (D A : Finset ℕ) {N B : ℕ} (hB : 0 < B)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ B) (hA : A ⊆ range N) :
    ∑ d ∈ D, exactEnergy d A ≤ (N + 3 * (B : ℝ) ^ 2 / 2) * A.card := by
  classical
  let : ∀ d : D, NeZero d.val := fun d => ⟨(hD _ d.property).1.ne'⟩
  let I := Σ d : D, (ZMod d.val)ˣ
  let x (i : I) : ℝ := (i.2.val.val : ℝ) / i.1.val
  let δ (_ : I) : ℝ := 1 / (B : ℝ) ^ 2
  let a (n : ℕ) : ℂ := if n ∈ A then 1 else 0
  have repr (i : I) : (x i : UnitAddCircle) = ZMod.toAddCircle i.2.val :=
    (ZMod.toAddCircle_apply _).symm
  have sep (i j : I) (h : i ≠ j) : δ i ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖ := by
    rw [AddCircle.coe_sub, repr, repr]
    apply circle_spacing (hD _ i.1.property).1 (hD _ j.1.property).1 (hD _ i.1.property).2
      (hD _ j.1.property).2 (unit_order _) (unit_order _)
    intro eq
    have he : i.1 = j.1 := Subtype.ext <| by
      rw [← unit_order i.2, ← unit_order j.2, eq]
    obtain ⟨b, u⟩ := i
    obtain ⟨c, v⟩ := j
    change b = c at he
    subst c
    exact h (congrArg (Sigma.mk b) (Units.ext (ZMod.toAddCircle_injective _ eq)))
  have point (i : I) :
      ∑ n ∈ range N, a n * Complex.exp (((2 * Real.pi * (n * x i) : ℝ) : ℂ) * Complex.I) =
        ∑ n ∈ A, ZMod.stdAddChar (i.2.val * (n : ZMod i.1.val)) := by
    simp only [a, ite_mul, one_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr hA]
    refine sum_congr rfl fun n _ => ?_
    conv_rhs => rw [← ZMod.natCast_zmod_val i.2.val, ← Nat.cast_mul, ← Int.cast_natCast,
      ZMod.stdAddChar_coe]
    unfold x
    push_cast
    congr 1
    ring
  have h := PrimeCounting.weightedLargeSieve N x δ a (fun _ => by unfold δ; positivity) sep
  have norm : ∑ n ∈ range N, ‖a n‖ ^ 2 = (A.card : ℝ) := by
    simp [a, apply_ite (fun z : ℂ => ‖z‖), ite_pow, sum_ite_mem, inter_eq_right.mpr hA]
  have w (i : I) : 3 / (2 * δ i) = 3 * (B : ℝ) ^ 2 / 2 := by
    unfold δ
    field_simp
  rw [norm] at h
  simp_rw [point, w] at h
  rw [← mul_sum, inv_mul_le_iff₀ (by positivity), Fintype.sum_sigma] at h
  rw [← sum_coe_sort D]
  refine le_trans (sum_le_sum fun d _ => ?_) h
  simp only [exactEnergy, dite_eq_right (NeZero.ne d.val)]
  exact le_rfl

private def helpers (z : ℕ) (s : Finset ℕ) :=
  (Icc 1 z).filter fun d => Squarefree d ∧ d.Coprime (∏ p ∈ s, p)

private lemma exclude_prime (z : ℕ) (s : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ helpers z s, (d.totient : ℝ)⁻¹ ≤
      (p : ℝ) / (p - 1 : ℝ) * ∑ d ∈ helpers z (insert p s), (d.totient : ℝ)⁻¹ := by
  by_cases hs : p ∈ s
  · rw [insert_eq_of_mem hs]
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [one_le_div (sub_pos.mpr (by exact_mod_cast hp.one_lt : (1 : ℝ) < p))]
    linarith
  let S := helpers z s
  let T := helpers z (insert p s)
  have mem (d : ℕ) : d ∈ T ↔ d ∈ S ∧ ¬p ∣ d := by
    simp only [T, S, helpers, mem_filter, prod_insert hs, Nat.coprime_mul_iff_right,
      ← hp.coprime_iff_not_dvd, Nat.coprime_comm (m := p)]
    tauto
  have eq : {d ∈ S | ¬p ∣ d} = T := by ext d; rw [mem, mem_filter]
  rw [← sum_filter_add_sum_filter_not S (p ∣ ·), eq]
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [show (p : ℝ) / (p - 1 : ℝ) = (p - 1 : ℝ)⁻¹ + 1 by
    have : 0 < (p - 1 : ℝ) := by linarith
    field_simp
    ring, add_mul, one_mul, mul_sum]
  apply add_le_add_left
  refine sum_le_sum_of_injOn (fun d => d / p) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro d hd e he h
    simpa only [Nat.mul_div_cancel' (mem_filter.mp hd).2, Nat.mul_div_cancel' (mem_filter.mp he).2]
      using congrArg (p * ·) h
  · rw [image_subset_iff]
    intro d hd
    obtain ⟨hdS, hpd⟩ := mem_filter.mp hd
    obtain ⟨hI, hsq, hc⟩ := mem_filter.mp hdS
    have h := Nat.squarefree_mul_iff.mp (show Squarefree (p * (d / p)) by
      rwa [Nat.mul_div_cancel' hpd])
    have hd0 := (mem_Icc.mp hI).1
    rw [mem]
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hd0 hpd) hp.pos, (Nat.div_le_self d p).trans (mem_Icc.mp hI).2⟩,
      h.2.2, hc.of_dvd_left (Nat.div_dvd_of_dvd hpd)⟩, hp.coprime_iff_not_dvd.mp h.1⟩
  · intro d hd
    obtain ⟨hdS, hpd⟩ := mem_filter.mp hd
    have hc : p.Coprime (d / p) := Nat.coprime_of_squarefree_mul (by
      rw [Nat.mul_div_cancel' hpd]
      exact (mem_filter.mp hdS).2.1)
    conv_lhs => rw [← Nat.mul_div_cancel' hpd, Nat.totient_mul hc, Nat.totient_prime hp,
      Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, mul_inv]

private lemma helper_mass (z : ℕ) (hz : 6 ≤ z) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Real.log (z + 1 : ℝ) ≤ (∏ p ∈ s, (p : ℝ) / (p - 1 : ℝ)) *
      ∑ d ∈ helpers z s, (d.totient : ℝ)⁻¹ := by
  induction s using Finset.induction_on with
  | empty =>
    have h := PrimeCounting.moebiusSq_div_totient_sum_gt_log z hz
    unfold helpers
    rw [sum_filter, prod_empty, prod_empty, one_mul]
    refine le_trans (le_trans (le_add_of_nonneg_right (by norm_num)) h.le)
      (sum_le_sum fun d _ => ?_)
    by_cases hd : Squarefree d
    · rw [ite_eq_left ⟨hd, Nat.coprime_one_right _⟩, ← Int.cast_pow,
        ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd]
      simp
    · simp [hd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
  | @insert p s hp ih =>
    have hq (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    rw [prod_insert hp, mul_comm _ (∏ q ∈ s, _), mul_assoc]
    refine (ih hq).trans (mul_le_mul_of_nonneg_left
      (exclude_prime z s (hs _ (mem_insert_self ..))) (prod_nonneg fun q h => ?_))
    exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (hq q h).one_le))

private lemma amplify_many (A : Finset ℕ) {f d : ℕ} (hf : 0 < f) (hd : Squarefree d)
    (hc : f.Coprime d) (hA : ∀ a ∈ A, a.Coprime d) :
    exactEnergy f A * (d.totient : ℝ)⁻¹ ≤ exactEnergy (f * d) A := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h1 : d = 1
    · simp [h1]
    obtain ⟨p, hp, e, he⟩ := Nat.exists_prime_and_dvd h1
    subst d
    have h := Nat.squarefree_mul_iff.mp hd
    have he : 0 < e := Nat.pos_of_ne_zero h.2.2.ne_zero
    have lt := lt_mul_of_one_lt_left he hp.one_lt
    have hfe : (f * e).Coprime p := (Nat.coprime_mul_iff_right.mp hc).1.mul_left h.1.symm
    have : NeZero (f * e) := ⟨(Nat.mul_pos hf he).ne'⟩
    have hmiss (a : ℕ) (ha : a ∈ A) : ¬p ∣ a :=
      hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp (hA a ha)).1.symm
    rw [Nat.totient_mul h.1, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le,
      Nat.cast_one, mul_inv_rev, ← mul_assoc, ← div_eq_mul_inv, mul_comm p e, ← mul_assoc]
    refine le_trans (div_le_div_of_nonneg_right (ih e lt h.2.2
      (Nat.coprime_mul_iff_right.mp hc).2 (fun a ha => (Nat.coprime_mul_iff_right.mp (hA a ha)).2))
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le))) (exactEnergy_amplify hp hfe A hmiss)

private lemma box_bound (D A : Finset ℕ) {N B z : ℕ} (hz : 6 ≤ z)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ B ∧ d ≤ z)
    (hA : A ⊆ range N) (hprime : ∀ a ∈ A, Nat.Prime a ∧ z < a) :
    (∑ f ∈ D, exactEnergy f A) * Real.log (z + 1 : ℝ) ≤
      (∏ p ∈ B.primesLE, (p : ℝ) / (p - 1 : ℝ)) *
      ((N + 3 * (z : ℝ) ^ 4 / 2) * A.card) := by
  let H := helpers z B.primesLE
  let merge (x : ℕ × ℕ) := x.1 * x.2
  have hH (d : ℕ) (hd : d ∈ H) : (1 ≤ d ∧ d ≤ z) ∧ Squarefree d ∧ d.Coprime (primorial B) :=
    ⟨mem_Icc.mp (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
  have cop {f d : ℕ} (hf : f ∈ D) (hd : d ∈ H) : f.Coprime d := by
    apply Nat.coprime_of_dvd
    intro p hp hpf hpd
    have hpb := hp.dvd_primorial_iff.mpr ((Nat.le_of_dvd (hD f hf).1 hpf).trans (hD f hf).2.1)
    exact hp.coprime_iff_not_dvd.mp ((hH d hd).2.2.of_dvd_left hpd) hpb
  have inj : Set.InjOn merge (↑(D ×ˢ H) : Set (ℕ × ℕ)) := by
    rintro ⟨f, d⟩ hfd ⟨g, e⟩ hge (h : f * d = g * e)
    obtain ⟨hf, hd⟩ := mem_product.mp hfd
    obtain ⟨hg, he⟩ := mem_product.mp hge
    have hfg : f = g := Nat.dvd_antisymm
      ((cop hf he).dvd_of_dvd_mul_right ⟨d, h.symm⟩)
      ((cop hg hd).dvd_of_dvd_mul_right ⟨e, h⟩)
    subst g
    exact Prod.ext rfl (Nat.mul_left_cancel (hD f hf).1 h)
  have bounds (m : ℕ) (hm : m ∈ (D ×ˢ H).image merge) : 0 < m ∧ m ≤ z ^ 2 := by
    obtain ⟨⟨f, d⟩, h, rfl⟩ := mem_image.mp hm
    obtain ⟨hf, hd⟩ := mem_product.mp h
    rw [sq]
    exact ⟨Nat.mul_pos (hD _ hf).1 (hH _ hd).1.1,
      Nat.mul_le_mul (hD _ hf).2.2 (hH _ hd).1.2⟩
  have total := energy_sieve _ _ (pow_pos (show 0 < z by omega) 2) bounds hA
  rw [sum_image inj, sum_product, Nat.cast_pow, ← pow_mul] at total
  have hp (p : ℕ) (h : p ∈ B.primesLE) : Nat.Prime p := Nat.prime_of_mem_primesLE h
  refine (mul_le_mul_of_nonneg_left (helper_mass z hz B.primesLE hp)
    (sum_nonneg fun _ _ => exactEnergy_nonneg _ _)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ total) (prod_nonneg fun p h =>
    div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (hp p h).one_le)))
  rw [sum_mul_sum]
  refine sum_le_sum fun f hf => sum_le_sum fun d hd => ?_
  refine amplify_many A (hD f hf).1 (hH d hd).2.1 (cop hf hd) fun a ha => ?_
  exact (hprime a ha).1.coprime_iff_not_dvd.mpr fun h =>
    (hprime a ha).2.not_ge ((Nat.le_of_dvd (hH d hd).1.1 h).trans (hH d hd).1.2)

private lemma sum_geometric_blocks (u : ℕ → ℝ) (hu : ∀ f, 0 ≤ u f)
    {z : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j : ℕ, ∀ S : Finset ℕ, (∀ f ∈ S, 0 < f ∧ f ≤ 4 ^ (j + 1) ∧ f ≤ z) →
      ∑ f ∈ S, u f ≤ M * (j + 1 : ℝ)) (w : ℕ) (D : Finset ℕ)
    (hD : ∀ f ∈ D, 4 ^ w < f ∧ f ≤ z) :
    ∑ f ∈ D, u f / Real.sqrt f ≤ M * (2 * (w + 2 : ℝ) / 2 ^ w) := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt z (by decide : (1 : ℕ) < 4)
  have maxD (f : ℕ) (hf : f ∈ D) : f ≤ 4 ^ (w + L) :=
    (hD f hf).2.trans (hL.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
  clear hL
  induction L generalizing w D with
  | zero =>
    have he : D = ∅ := eq_empty_of_forall_notMem fun f hf => (hD f hf).1.not_ge (maxD f hf)
    rw [he, sum_empty]
    positivity
  | succ L ih =>
    let b := 4 ^ (w + 1)
    rw [← sum_filter_add_sum_filter_not D (fun f => f ≤ b)]
    have lo : ∑ f ∈ D with f ≤ b, u f / Real.sqrt f ≤ M * (w + 1 : ℝ) / 2 ^ w := by
      refine le_trans ?_ (div_le_div_of_nonneg_right
        (h w (D.filter fun f => f ≤ b) (fun f hf => ?_)) (by positivity : 0 ≤ (2 : ℝ) ^ w))
      · rw [sum_div]
        refine sum_le_sum fun f hf => div_le_div_of_nonneg_left (hu f) (by positivity) ?_
        have hpow : (2 : ℝ) ^ w = Real.sqrt ((4 ^ w : ℕ) : ℝ) := by
          rw [Nat.cast_pow, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm,
            pow_mul, Real.sqrt_sq (by positivity)]
        rw [hpow]
        exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (hD f (mem_filter.mp hf).1).1.le)
      · obtain ⟨hf, hb⟩ := mem_filter.mp hf
        exact ⟨Nat.zero_lt_of_lt (hD f hf).1, hb, (hD f hf).2⟩
    have hi := ih (w + 1) (D.filter fun f => ¬f ≤ b)
      (fun f hf => ⟨lt_of_not_ge (mem_filter.mp hf).2, (hD f (mem_filter.mp hf).1).2⟩)
      (fun f hf => by rw [show w + 1 + L = w + L.succ by omega]; exact maxD f (mem_filter.mp hf).1)
    refine (add_le_add lo hi).trans_eq ?_
    push_cast
    rw [pow_succ]
    ring

open Filter Topology

private lemma energy_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ, ∀ (z N : ℕ) (D A : Finset ℕ), 6 ≤ z → z ^ 4 ≤ N →
      (∀ f ∈ D, b < f ∧ f ≤ z) → A ⊆ range N → (∀ a ∈ A, Nat.Prime a ∧ z < a) →
      ∑ f ∈ D, exactEnergy f A / Real.sqrt f ≤
        ε * (N * (A.card : ℝ) / Real.log (z + 1 : ℝ)) := by
  obtain ⟨C, hC, hprod⟩ := DuffinSchaeffer.prod_primesLE_div_sub_one_le_mul_log
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have tend : Tendsto (fun w : ℕ => (C * Real.log 4 * 3) * (2 * (w + 2 : ℝ) / 2 ^ w))
      atTop (𝓝 0) := by
    have t := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have u := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
    simpa only [pow_zero, pow_one, ← mul_div_assoc, mul_one, ← add_div, mul_zero, add_zero]
      using ((t.add (u.const_mul 2)).const_mul 2).const_mul (C * Real.log 4 * 3)
  obtain ⟨w, hw⟩ := (tend.eventually (gt_mem_nhds hε)).exists
  refine ⟨4 ^ w, fun z N D A hz hN hD hA hprime => ?_⟩
  have hz' : 0 < Real.log (z + 1 : ℝ) :=
    Real.log_pos (by have : 0 < z := by omega
                     exact lt_add_of_pos_left _ (by positivity))
  let X := N * (A.card : ℝ) / Real.log (z + 1 : ℝ)
  have hX : 0 ≤ X := by unfold X; positivity
  refine le_trans (sum_geometric_blocks (fun f => exactEnergy f A)
    (fun f => exactEnergy_nonneg f A) (M := C * Real.log 4 * 3 * X)
    (by positivity) ?_ w D hD) ?_
  · intro j S hS
    have hb : 2 ≤ 4 ^ (j + 1) := by
      exact le_trans (by decide : 2 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hp := hprod _ hb
    rw [Nat.cast_pow, Real.log_pow] at hp
    push_cast at hp
    have size : (N + 3 * (z : ℝ) ^ 4 / 2) * A.card ≤ 3 * (N : ℝ) * A.card := by
      gcongr
      linarith [show (z : ℝ) ^ 4 ≤ N by exact_mod_cast hN]
    apply le_of_mul_le_mul_right _ hz'
    refine (box_bound S A hz hS hA hprime).trans ?_
    refine (mul_le_mul hp size (by positivity) (by positivity)).trans_eq ?_
    unfold X
    field_simp
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hw.le hX

/-- For each positive `ε` there is a cutoff `b` with the following uniform property.
Let `z ≥ 6`, `z⁴ ≤ N`, and `z⁴ ≤ M`. For any sets of primes `P ⊆ (z, N)` and
`A ⊆ (z, M)`, the sum over any set `D ⊆ (b, z]` of the geometric means of the
energies divided by the square roots of their moduli is at most
`ε * √(N |P| / log (z + 1)) * √(M |A| / log (z + 1))`. -/
public theorem ratio_energy_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ, ∀ (z N M : ℕ) (D P A : Finset ℕ), 6 ≤ z → z ^ 4 ≤ N → z ^ 4 ≤ M →
      (∀ f ∈ D, b < f ∧ f ≤ z) → P ⊆ range N → A ⊆ range M →
      (∀ p ∈ P, Nat.Prime p ∧ z < p) → (∀ q ∈ A, Nat.Prime q ∧ z < q) →
      ∑ f ∈ D, (Real.sqrt (exactEnergy f A) * Real.sqrt (exactEnergy f P)) / Real.sqrt f ≤
        ε * Real.sqrt (N * (P.card : ℝ) / Real.log (z + 1 : ℝ)) *
          Real.sqrt (M * (A.card : ℝ) / Real.log (z + 1 : ℝ)) := by
  obtain ⟨b, hb⟩ := energy_tail ε hε
  refine ⟨b, fun z N M D P A hz hN hM hD hP hA hp hq => ?_⟩
  have hn (X : Finset ℕ) (f : ℕ) : 0 ≤ exactEnergy f X / Real.sqrt f :=
    div_nonneg (exactEnergy_nonneg _ _) (Real.sqrt_nonneg _)
  have cs := Real.sum_sqrt_mul_sqrt_le D (hn A) (hn P)
  refine le_trans (le_of_eq (sum_congr rfl fun f _ => ?_)) (cs.trans ?_)
  · rw [Real.sqrt_div (exactEnergy_nonneg _ _), Real.sqrt_div (exactEnergy_nonneg _ _),
      div_mul_div_comm, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  · refine (mul_le_mul (Real.sqrt_le_sqrt (hb z M D A hz hM hD hA hq))
      (Real.sqrt_le_sqrt (hb z N D P hz hN hD hP hp)) (by positivity) (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul hε.le, Real.sqrt_mul hε.le, mul_mul_mul_comm,
      Real.mul_self_sqrt hε.le, mul_comm (Real.sqrt ((M : ℝ) * _ / _)), mul_assoc]

end

end MathlibExt.NumberTheory.GapCover
