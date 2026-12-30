/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Tests

/-!
# A product bound for local square classes
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K]

open Classical in
def dyadics (K : Type) [Field K] [NumberField K] : Finset (PrimeAt K) :=
  (Ideal.finite_factors (show Ideal.span {(2 : 𝓞 K)} ≠ 0 by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; norm_num)).toFinset

theorem dyadic_iff (v : PrimeAt K) : v ∈ dyadics K ↔ Dyadic v := by
  unfold dyadics Dyadic
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_iff_le,
    Ideal.span_singleton_le_iff_mem, ← v.valuation_lt_one_iff_mem (K := K)]
  change Ev v (algebraMap (𝓞 K) K 2) < 1 ↔ _
  rw [map_ofNat]

private theorem dyadic_card (hs : DyadicSplit K) : #(dyadics K) ≤ finrank ℚ K := by
  classical
  have hdvd : ∏ v ∈ dyadics K, v.asIdeal ∣ Ideal.span {(2 : 𝓞 K)} := by
    apply Finset.prod_dvd_of_coprime
    · intro v _ w _ hn
      exact Ideal.isCoprime_iff_sup_eq.mpr (v.isMaximal.coprime_of_ne w.isMaximal
        (fun he => hn (HeightOneSpectrum.ext he)))
    · intro v hv
      unfold dyadics at hv
      rw [Set.Finite.mem_toFinset] at hv
      exact hv
  have hr : Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 2 ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton, show (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 by norm_num,
      Algebra.norm_algebraMap, RingOfIntegers.rank]
    simp
  have h := map_dvd Ideal.absNorm hdvd
  rw [hr, map_prod, prod_congr rfl (fun v hv => (hs v ((dyadic_iff v).mp hv)).2), prod_const] at h
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h

omit [NumberField K] in
private def positiveAt (φ : K →+* ℝ) : Subgroup Kˣ where
  carrier := {x | 0 < φ x}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change 0 < φ ((x : K) * y)
    rw [map_mul]; exact mul_pos hx hy
  inv_mem' := by
    intro x hx
    change 0 < φ (↑(x⁻¹) : K)
    rw [_root_.Units.val_inv_eq_inv_val, map_inv₀]; exact inv_pos.mpr hx

omit [NumberField K] in
private theorem pos_index (φ : K →+* ℝ) : (positiveAt φ).index ∣ 2 := by
  refine Subgroup.index_dvd_two_iff.mpr ⟨-1, fun x => ?_⟩
  have h : φ x ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr x.ne_zero
  change 0 < φ ((x : K) * -1) ∨ 0 < φ x
  rw [map_mul, map_neg, map_one, mul_neg_one, neg_pos]
  exact lt_or_gt_of_ne h

private theorem real_index [IsTotallyReal K] (U : Subgroup Kˣ) :
    (PosAll K).relIndex U ≤ 2 ^ finrank ℚ K := by
  let F (φ : K →+* ℂ) := positiveAt (IsTotallyReal.complexEmbedding_isReal φ).embedding
  have he : tests F univ = PosAll K := by
    apply le_antisymm
    · intro x hx φ
      have h := hx (Complex.ofRealHom.comp φ) (mem_univ _)
      exact h
    · exact fun x hx φ _ => hx _
  have htest : ∀ φ ∈ (univ : Finset (K →+* ℂ)), (F φ).relIndex U ∣ 2 := by
    intro φ _
    exact (Subgroup.relIndex_dvd_index_of_normal _ _).trans (pos_index _)
  simpa only [he, card_univ, NumberField.Embeddings.card] using (tests_bound_two htest).2

open Classical in
private def cost (I : Finset (PrimeAt K)) (v : PrimeAt K) : ℕ :=
  if v ∈ I then 1 else if Dyadic v then 3 else 2

variable {S I : Finset (PrimeAt K)} {U : Subgroup Kˣ}

private theorem cost_bound (hs : DyadicSplit K) (hi : I ⊆ S) (ho : ∀ v ∈ I, ¬Dyadic v) :
    (∑ v ∈ S, cost I v) + #I ≤ 2 * #S + finrank ℚ K := by
  classical
  have he : S.filter (· ∈ I) = I := by
    ext v
    rw [mem_filter, and_iff_right_of_imp (fun h => hi h)]
  have hd : S.filter Dyadic ⊆ dyadics K := fun v hv => (dyadic_iff _).mpr (mem_filter.mp hv).2
  have hsum : (∑ v ∈ S, cost I v) + #I = 2 * #S + #(S.filter Dyadic) := by
    conv_lhs => rhs; rw [← he]
    rw [card_filter, ← sum_add_distrib, card_filter, mul_comm 2,
      show #S * 2 = ∑ _v ∈ S, 2 by simp, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ I
    · simp [cost, hv, ho v hv]
    · by_cases hh : Dyadic v <;> simp [cost, hv, hh]
  rw [hsum]
  exact Nat.add_le_add_left ((card_le_card hd).trans (dyadic_card hs)) _

private theorem loc_index_for (hs : DyadicSplit K) (ho : ∀ v ∈ I, ¬Dyadic v)
    (hu : U ≤ tests evenAt I) (v : PrimeAt K) :
    (locSq v).relIndex U ≠ 0 ∧ (locSq v).relIndex U ≤ 2 ^ cost I v := by
  classical
  have hd := Subgroup.relIndex_dvd_index_of_normal (locSq v) U
  by_cases hv : v ∈ I
  · have hn := ne_zero_of_dvd_ne_zero (show (4 : ℕ) ≠ 0 by decide) (idx_bound_odd v (ho v hv))
    have hu' : U ≤ evenAt v := fun _ hx => hu hx v hv
    have he : (locSq v).relIndex (evenAt v) = (locSq v).relIndex (localUnits v) := by
      rw [even_eq, Subgroup.relIndex_sup_left]
    have h₁ := (unit_index_odd (ho v hv) le_rfl)
    rw [← he] at h₁
    refine ⟨ne_zero_of_dvd_ne_zero hn hd, ?_⟩
    rw [cost, ite_eq_left hv, pow_one]
    exact (rel_mono _ hu' (ne_zero_of_dvd_ne_zero (by decide) h₁)).trans
      (Nat.le_of_dvd (by decide) h₁)
  · rw [cost, ite_eq_right hv]
    split_ifs with h
    · obtain ⟨hi, hn⟩ := idx_bound_two h hs
      exact ⟨ne_zero_of_dvd_ne_zero hn hd, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hi⟩
    · have ht := hd.trans (idx_bound_odd v h)
      exact ⟨ne_zero_of_dvd_ne_zero (by decide) ht, Nat.le_of_dvd (by decide) ht⟩

theorem global_bound [IsTotallyReal K] (hs : DyadicSplit K) (hi : I ⊆ S)
    (ho : ∀ v ∈ I, ¬Dyadic v) (hu : U ≤ tests evenAt I) :
    (PosAll K ⊓ tests locSq S).relIndex U * 2 ^ #I ≤ 2 ^ (2 * (finrank ℚ K + #S)) := by
  have h := (tests_bound (F := locSq) (S := S) (U := U) (d := fun v => 2 ^ cost I v)
    (fun v _ => loc_index_for hs ho hu v)).2
  rw [Finset.prod_pow_eq_pow_sum] at h
  have h' := Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul (real_index U) h)
  apply (Nat.mul_le_mul_right _ h').trans
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := cost_bound hs hi ho; omega)

end NumberField.QuadraticTower.Internal
