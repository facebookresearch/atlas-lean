/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.CorrelationInequalities.ReimerWeightedPairs
public import MathlibExt.Probability.CorrelationInequalities.ReimerSymmetricWeights
public import Mathlib.Combinatorics.SetFamily.Compression.Down

@[expose] public section

/-!
# Down-compression increases the number of disjoint pairs

Compressing two families downwards at the same coordinate does not decrease the number of disjoint
pairs, and the same holds for the weighted count when the weight favors closed coordinates.

## Main definitions

* `StatMech.pairKernel' w i S T`: `fwt' w i S * fwt' w i T` if `S` and `T` are disjoint, else `0`.

## Main results

* `StatMech.dpairsCount_downDown_mono`:
  `dpairsCount 𝒜 ℬ ≤ dpairsCount (Down.compression i 𝒜) (Down.compression i ℬ)`.
* `StatMech.wdpairs_downDown_mono`: the weighted version, assuming `w i true ≤ w i false`.
* `StatMech.wdpairs_downDown_not_mono_general`: the weighted version fails without that
  assumption.
* `StatMech.wdpairs_symm_downDown_mono`, `StatMech.fmarg_symm_downComp`: the symmetric-weight case.
-/

open Finset
open scoped FinsetFamily

namespace StatMech

variable {α : Type*} [DecidableEq α]

theorem downComp_nonMemberSubfamily (i : α) (𝒜 : Finset (Finset α)) :
    (Down.compression i 𝒜).nonMemberSubfamily i
      = 𝒜.memberSubfamily i ∪ 𝒜.nonMemberSubfamily i := by
  ext s
  simp only [mem_nonMemberSubfamily, mem_union, mem_memberSubfamily, Down.mem_compression]
  constructor
  · rintro ⟨h, hns⟩
    rcases h with ⟨hin, _⟩ | ⟨_, hins⟩
    · exact Or.inr ⟨hin, hns⟩
    · exact Or.inl ⟨hins, hns⟩
  · rintro (⟨hins, hns⟩ | ⟨hin, hns⟩)
    · refine ⟨?_, hns⟩
      by_cases hsA : s ∈ 𝒜
      · exact Or.inl ⟨hsA, by rw [erase_eq_of_notMem hns]; exact hsA⟩
      · exact Or.inr ⟨hsA, hins⟩
    · exact ⟨Or.inl ⟨hin, by rw [erase_eq_of_notMem hns]; exact hin⟩, hns⟩

theorem downComp_memberSubfamily (i : α) (𝒜 : Finset (Finset α)) :
    (Down.compression i 𝒜).memberSubfamily i
      = 𝒜.memberSubfamily i ∩ 𝒜.nonMemberSubfamily i := by
  ext s
  simp only [mem_memberSubfamily, mem_inter, mem_nonMemberSubfamily, Down.mem_compression]
  constructor
  · rintro ⟨h, hns⟩
    rcases h with ⟨hin, herase⟩ | ⟨hnin, hins⟩
    · rw [erase_insert hns] at herase; exact ⟨⟨hin, hns⟩, herase, hns⟩
    · rw [insert_idem] at hins; exact absurd hins hnin
  · rintro ⟨⟨hin, hns⟩, hsA, _⟩
    exact ⟨Or.inl ⟨hin, by rw [erase_insert hns]; exact hsA⟩, hns⟩

theorem dpairsCount_double_sum (𝒜 ℬ : Finset (Finset α)) :
    dpairsCount 𝒜 ℬ = ∑ S ∈ 𝒜, ∑ T ∈ ℬ, (if Disjoint S T then 1 else 0) := by
  unfold dpairsCount
  rw [Finset.card_filter, Finset.sum_product]

theorem dpairsCount_mono_left {𝒜 𝒜' : Finset (Finset α)} (ℬ : Finset (Finset α))
    (h : 𝒜 ⊆ 𝒜') : dpairsCount 𝒜 ℬ ≤ dpairsCount 𝒜' ℬ := by
  rw [dpairsCount_double_sum, dpairsCount_double_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro S _ _; exact Finset.sum_nonneg (fun T _ => by split <;> simp)

theorem dpairsCount_mono_right (𝒞 : Finset (Finset α)) {ℬ ℬ' : Finset (Finset α)}
    (h : ℬ ⊆ ℬ') : dpairsCount 𝒞 ℬ ≤ dpairsCount 𝒞 ℬ' := by
  rw [dpairsCount_double_sum, dpairsCount_double_sum]
  apply Finset.sum_le_sum; intro S _
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro T _ _; split <;> simp

theorem dpairsCount_modular_left (𝒜 ℬ 𝒞 : Finset (Finset α)) :
    dpairsCount (𝒜 ∪ ℬ) 𝒞 + dpairsCount (𝒜 ∩ ℬ) 𝒞
      = dpairsCount 𝒜 𝒞 + dpairsCount ℬ 𝒞 := by
  simp only [dpairsCount_double_sum]; exact Finset.sum_union_inter

theorem dpairsCount_modular_right (𝒜 ℬ 𝒞 : Finset (Finset α)) :
    dpairsCount 𝒞 (𝒜 ∪ ℬ) + dpairsCount 𝒞 (𝒜 ∩ ℬ)
      = dpairsCount 𝒞 𝒜 + dpairsCount 𝒞 ℬ := by
  simp only [dpairsCount_double_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun S _ => Finset.sum_union_inter)

/-- Let `am`, `an`, `bm`, and `bn` be finite families of finsets over a type with decidable
equality. If `D` takes values in a partially ordered cancellative additive commutative monoid and
is modular and monotone under inclusion in each argument, then `D an bn + D am bn + D an bm` is
at most `D (am ∪ an) (bm ∪ bn) + D (am ∩ an) (bm ∪ bn) + D (am ∪ an) (bm ∩ bn)`. -/
private theorem fiber_downDown_ineq_of_modular_mono {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedCancelAddMonoid M] (D : Finset (Finset α) → Finset (Finset α) → M)
    (hmod_left : ∀ 𝒜 ℬ 𝒞, D (𝒜 ∪ ℬ) 𝒞 + D (𝒜 ∩ ℬ) 𝒞 = D 𝒜 𝒞 + D ℬ 𝒞)
    (hmod_right : ∀ 𝒜 ℬ 𝒞, D 𝒞 (𝒜 ∪ ℬ) + D 𝒞 (𝒜 ∩ ℬ) = D 𝒞 𝒜 + D 𝒞 ℬ)
    (hmono_left : ∀ {𝒜 𝒜'} ℬ, 𝒜 ⊆ 𝒜' → D 𝒜 ℬ ≤ D 𝒜' ℬ)
    (hmono_right : ∀ 𝒞 {ℬ ℬ'}, ℬ ⊆ ℬ' → D 𝒞 ℬ ≤ D 𝒞 ℬ')
    (am an bm bn : Finset (Finset α)) :
    D an bn + D am bn + D an bm
      ≤ D (am ∪ an) (bm ∪ bn) + D (am ∩ an) (bm ∪ bn) + D (am ∪ an) (bm ∩ bn) := by
  have hid : D (am ∪ an) (bm ∪ bn) + D (am ∩ an) (bm ∪ bn) + D (am ∪ an) (bm ∩ bn)
        + D (am ∩ an) (bm ∩ bn) = D am bm + D am bn + (D an bm + D an bn) := by
    rw [add_assoc _ (D (am ∪ an) (bm ∩ bn)), hmod_left, hmod_left, add_add_add_comm,
      hmod_right, hmod_right]
  have hmono : D (am ∩ an) (bm ∩ bn) ≤ D am bm :=
    le_trans (hmono_left _ Finset.inter_subset_left) (hmono_right _ Finset.inter_subset_left)
  refine le_of_add_le_add_right (a := D (am ∩ an) (bm ∩ bn)) ?_
  rw [hid]
  calc D an bn + D am bn + D an bm + D (am ∩ an) (bm ∩ bn)
      ≤ D an bn + D am bn + D an bm + D am bm := by gcongr
    _ = D am bm + D am bn + (D an bm + D an bn) := by abel

theorem dpairsCount_fiber_downDown_ineq (am an bm bn : Finset (Finset α)) :
    dpairsCount an bn + dpairsCount am bn + dpairsCount an bm
      ≤ dpairsCount (am ∪ an) (bm ∪ bn) + dpairsCount (am ∩ an) (bm ∪ bn)
        + dpairsCount (am ∪ an) (bm ∩ bn) :=
  fiber_downDown_ineq_of_modular_mono dpairsCount dpairsCount_modular_left
    dpairsCount_modular_right dpairsCount_mono_left dpairsCount_mono_right am an bm bn

/-- Down-compressing both families at `i` does not decrease the number of disjoint pairs. -/
theorem dpairsCount_downDown_mono (𝒜 ℬ : Finset (Finset α)) (i : α) :
    dpairsCount 𝒜 ℬ ≤ dpairsCount (Down.compression i 𝒜) (Down.compression i ℬ) := by
  rw [dpairsCount_fiber_recursion 𝒜 ℬ i,
    dpairsCount_fiber_recursion (Down.compression i 𝒜) (Down.compression i ℬ) i,
    downComp_nonMemberSubfamily i 𝒜, downComp_memberSubfamily i 𝒜,
    downComp_nonMemberSubfamily i ℬ, downComp_memberSubfamily i ℬ]
  exact dpairsCount_fiber_downDown_ineq _ _ _ _

section Weighted

variable [Fintype α]

/-- `fwt' w i S * fwt' w i T` for disjoint `S, T`, and `0` otherwise. -/
noncomputable def pairKernel' (w : α → Bool → ℝ) (i : α) (S T : Finset α) : ℝ :=
  if Disjoint S T then fwt' w i S * fwt' w i T else 0

theorem wdpairs'_double_sum (w : α → Bool → ℝ) (i : α) (𝒜 ℬ : Finset (Finset α)) :
    wdpairs' w i 𝒜 ℬ = ∑ S ∈ 𝒜, ∑ T ∈ ℬ, pairKernel' w i S T := by
  unfold wdpairs' pairKernel'
  rw [Finset.sum_filter, Finset.sum_product]

theorem pairKernel'_nonneg {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (i : α) (S T : Finset α) :
    0 ≤ pairKernel' w i S T := by
  unfold pairKernel'; split
  · exact mul_nonneg (fwt'_nonneg hw _ _) (fwt'_nonneg hw _ _)
  · rfl

theorem wdpairs'_mono_left {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (i : α)
    {𝒜 𝒜' : Finset (Finset α)} (ℬ : Finset (Finset α)) (h : 𝒜 ⊆ 𝒜') :
    wdpairs' w i 𝒜 ℬ ≤ wdpairs' w i 𝒜' ℬ := by
  rw [wdpairs'_double_sum, wdpairs'_double_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun S _ _ => Finset.sum_nonneg (fun T _ => pairKernel'_nonneg hw i S T))

theorem wdpairs'_mono_right {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (i : α)
    (𝒞 : Finset (Finset α)) {ℬ ℬ' : Finset (Finset α)} (h : ℬ ⊆ ℬ') :
    wdpairs' w i 𝒞 ℬ ≤ wdpairs' w i 𝒞 ℬ' := by
  rw [wdpairs'_double_sum, wdpairs'_double_sum]
  exact Finset.sum_le_sum (fun S _ =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun T _ _ => pairKernel'_nonneg hw i S T))

theorem wdpairs'_modular_left (w : α → Bool → ℝ) (i : α) (𝒜 ℬ 𝒞 : Finset (Finset α)) :
    wdpairs' w i (𝒜 ∪ ℬ) 𝒞 + wdpairs' w i (𝒜 ∩ ℬ) 𝒞
      = wdpairs' w i 𝒜 𝒞 + wdpairs' w i ℬ 𝒞 := by
  simp only [wdpairs'_double_sum]; exact Finset.sum_union_inter

theorem wdpairs'_modular_right (w : α → Bool → ℝ) (i : α) (𝒜 ℬ 𝒞 : Finset (Finset α)) :
    wdpairs' w i 𝒞 (𝒜 ∪ ℬ) + wdpairs' w i 𝒞 (𝒜 ∩ ℬ)
      = wdpairs' w i 𝒞 𝒜 + wdpairs' w i 𝒞 ℬ := by
  simp only [wdpairs'_double_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun S _ => Finset.sum_union_inter)

theorem wdpairs'_fiber_downDown_ineq {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (i : α)
    (hdom : w i true ≤ w i false) (am an bm bn : Finset (Finset α)) :
    w i false * w i false * wdpairs' w i an bn
        + w i true * w i false * wdpairs' w i am bn
        + w i false * w i true * wdpairs' w i an bm
      ≤ w i false * w i false * wdpairs' w i (am ∪ an) (bm ∪ bn)
        + w i true * w i false * wdpairs' w i (am ∩ an) (bm ∪ bn)
        + w i false * w i true * wdpairs' w i (am ∪ an) (bm ∩ bn) := by
  have hw0 : 0 ≤ w i false := hw i false
  have hw1 : 0 ≤ w i true := hw i true
  have hC2 : wdpairs' w i an bn ≤ wdpairs' w i (am ∪ an) (bm ∪ bn) :=
    le_trans (wdpairs'_mono_left hw i _ Finset.subset_union_right)
             (wdpairs'_mono_right hw i _ Finset.subset_union_right)
  have hgap := fiber_downDown_ineq_of_modular_mono (wdpairs' w i) (wdpairs'_modular_left w i)
    (wdpairs'_modular_right w i) (wdpairs'_mono_left hw i) (wdpairs'_mono_right hw i) am an bm bn
  -- With `w0 = w i false` and `w1 = w i true`, the right side minus the left side is
  -- `w0 * (w0 - w1) * (gap in hC2) + w0 * w1 * (gap in hgap)`.
  linarith [mul_nonneg (mul_nonneg hw0 (sub_nonneg.mpr hdom)) (sub_nonneg.mpr hC2),
    mul_nonneg (mul_nonneg hw0 hw1) (sub_nonneg.mpr hgap)]

/-- Down-compressing both families at `i` does not decrease the weighted number of disjoint
pairs when `w i true ≤ w i false`. -/
theorem wdpairs_downDown_mono {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (i : α)
    (hdom : w i true ≤ w i false) (𝒜 ℬ : Finset (Finset α)) :
    wdpairs w 𝒜 ℬ ≤ wdpairs w (Down.compression i 𝒜) (Down.compression i ℬ) := by
  rw [wdpairs_fiber_recursion w 𝒜 ℬ i,
    wdpairs_fiber_recursion w (Down.compression i 𝒜) (Down.compression i ℬ) i,
    downComp_nonMemberSubfamily i 𝒜, downComp_memberSubfamily i 𝒜,
    downComp_nonMemberSubfamily i ℬ, downComp_memberSubfamily i ℬ]
  exact wdpairs'_fiber_downDown_ineq hw i hdom _ _ _ _

/-- Without `w i true ≤ w i false`, `wdpairs_downDown_mono` can fail. -/
theorem wdpairs_downDown_not_mono_general :
    ∃ (w : Fin 1 → Bool → ℝ) (𝒜 ℬ : Finset (Finset (Fin 1))) (i : Fin 1),
      (∀ x b, 0 ≤ w x b) ∧
      ¬ (wdpairs w 𝒜 ℬ ≤ wdpairs w (Down.compression i 𝒜) (Down.compression i ℬ)) := by
  refine ⟨fun _ b => if b then 2 else 1, {{0}}, {∅}, 0,
    fun _ b => by cases b <;> norm_num, ?_⟩
  set w : Fin 1 → Bool → ℝ := fun _ b => if b then 2 else 1 with hw
  have hL : wdpairs w ({{0}} : Finset (Finset (Fin 1))) {∅} = 2 := by
    unfold wdpairs fwt
    norm_num [hw, Finset.filter_singleton, Finset.disjoint_singleton_left]
  have hcA : Down.compression (0 : Fin 1) ({{0}} : Finset (Finset (Fin 1))) = {∅} := by decide
  have hcB : Down.compression (0 : Fin 1) ({∅} : Finset (Finset (Fin 1))) = {∅} := by decide
  have hR : wdpairs w (Down.compression (0 : Fin 1) ({{0}} : Finset (Finset (Fin 1))))
              (Down.compression (0 : Fin 1) ({∅} : Finset (Finset (Fin 1)))) = 1 := by
    rw [hcA, hcB]
    unfold wdpairs fwt
    norm_num [hw, Finset.filter_singleton, Finset.disjoint_empty_left]
  rw [hL, hR]; norm_num

theorem wdpairs_symm_downDown_mono {w : α → Bool → ℝ} (hsym : ∀ x, w x false = w x true)
    (i : α) (𝒜 ℬ : Finset (Finset α)) :
    wdpairs w 𝒜 ℬ ≤ wdpairs w (Down.compression i 𝒜) (Down.compression i ℬ) := by
  rw [wdpairs_symm_eq_const_mul_count hsym, wdpairs_symm_eq_const_mul_count hsym]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact_mod_cast dpairsCount_downDown_mono 𝒜 ℬ i

theorem fmarg_symm_downComp {w : α → Bool → ℝ} (hsym : ∀ x, w x false = w x true)
    (i : α) (𝒜 : Finset (Finset α)) :
    fmarg w (Down.compression i 𝒜) = fmarg w 𝒜 := by
  rw [fmarg_symm_eq_const_mul_card hsym, fmarg_symm_eq_const_mul_card hsym,
    Down.card_compression]

end Weighted

end StatMech
