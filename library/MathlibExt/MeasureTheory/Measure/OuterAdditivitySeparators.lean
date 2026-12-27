/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Basic

/-!
# Additivity of outer masses and measurable separators

Two disjoint sets need not have additive outer masses. Their measurable hulls may overlap.
For two finite-outer-mass sets the mass of this overlap is exactly the least total mass placed
on the wrong sides of a measurable separator. For a sequence, keep only the part of each
hull not already covered, and account separately for the repeated mass.
-/

public section

open Set MeasureTheory Filter Function
open scoped ENNReal

namespace OuterAdditivitySeparators

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- **The exact overlap term in outer subadditivity for two arbitrary sets.**
Let $A\subseteq S$ and $B\subseteq T$ in a measure space, with $S$ measurable. Suppose that
$S$ and $T$ have the same outer masses as $A$ and $B$, respectively. Then
$\mu^*(A\cup B)+\mu^*(S\cap T)=\mu^*(A)+\mu^*(B)$, including infinite values.

Source: proved here. -/
theorem pair_balance {A B S T : Set α} (hA : A ⊆ S) (hB : B ⊆ T)
    (hS : MeasurableSet S) (mS : μ S = μ A) (mT : μ T = μ B) :
    μ (A ∪ B) + μ (S ∩ T) = μ A + μ B := by
  rw [measure_union_congr_of_subset hA mS.le hB mT.le, measure_union_add_inter' hS, mS, mT]

/-- **Least total error of a measurable separator for two sets of finite outer mass.**
Let $A\subseteq S$ and $B\subseteq T$ in a measure space, with $S$ measurable. Assume
$\mu^*(S)=\mu^*(A)<\infty$ and $\mu^*(T)=\mu^*(B)<\infty$. Over all measurable $U$, the
minimum of $\mu^*(A\setminus U)+\mu^*(B\cap U)$ is $\mu^*(S\cap T)$, attained at $U=S$.

Source: proved here. -/
theorem least_error {A B S T : Set α} (hA : A ⊆ S) (hB : B ⊆ T) (hS : MeasurableSet S)
    (mS : μ S = μ A) (mT : μ T = μ B) (ha : μ A ≠ ∞) (hb : μ B ≠ ∞) :
    IsLeast {e : ℝ≥0∞ | ∃ U, MeasurableSet U ∧ e = μ (A \ U) + μ (B ∩ U)} (μ (S ∩ T)) := by
  constructor
  · refine ⟨S, hS, ?_⟩
    rw [sdiff_eq_empty.mpr hA, measure_empty, zero_add, inter_comm S T]
    exact (μ.measure_inter_eq_of_measure_eq hS mT.symm hB hb).symm
  · rintro _ ⟨U, hu, rfl⟩
    have ht := μ.measure_inter_eq_of_measure_eq hu mT.symm hB hb
    have hs := μ.measure_inter_eq_of_measure_eq hu.compl mS.symm hA ha
    rw [sdiff_eq, hs, ht]
    calc μ (S ∩ T) = μ ((S ∩ T) \ U) + μ ((S ∩ T) ∩ U) := by
            rw [add_comm, measure_inter_add_sdiff _ hu]
      _ ≤ μ (S ∩ Uᶜ) + μ (T ∩ U) :=
        add_le_add (measure_mono (show (S ∩ T) \ U ⊆ S ∩ Uᶜ from fun _ hx => ⟨hx.1.1, hx.2⟩))
          (measure_mono (inter_subset_inter_left _ inter_subset_right))

omit [MeasurableSpace α] in
private theorem disjointed_formula (H : ℕ → Set α) (n : ℕ) :
    disjointed H n = H n \ ⋃ i < n, H i := by
  simp only [disjointed_apply, Finset.sup_eq_iSup, Finset.mem_Iio, Set.iSup_eq_iUnion]

/-- **Counting the repeated mass of measurable hulls in a sequence.**
Let $A_n$ be arbitrary subsets of a measure space and $H_n$ measurable supersets of the same
outer masses. The sum of the individual outer masses equals the outer mass of the union plus
$\sum_n\mu(H_n\cap\bigcup_{j<n}H_j)$. No finiteness or measurability of the $A_n$ is required.

Source: proved here. -/
theorem repeat_balance (A H : ℕ → Set α) (hsub : ∀ n, A n ⊆ H n)
    (hm : ∀ n, MeasurableSet (H n)) (he : ∀ n, μ (H n) = μ (A n)) :
    μ (⋃ n, A n) + ∑' n, μ (H n ∩ ⋃ i < n, H i) = ∑' n, μ (A n) := by
  rw [measure_iUnion_congr_of_subset hsub (fun n => (he n).le), ← iUnion_disjointed (f := H),
    measure_iUnion (disjoint_disjointed H) (MeasurableSet.disjointed hm), ← tsum_add]
  apply tsum_congr; intro n
  rw [disjointed_formula, add_comm, measure_inter_add_sdiff, he]
  exact MeasurableSet.biUnion (to_countable _) (fun j _ => hm j)

/-- **When a sequence of arbitrary sets has additive outer masses.**
Let $A_n$ be a sequence of subsets whose union has finite outer mass. The outer mass of their
union equals the sum of their outer masses if and only if there are pairwise disjoint measurable
sets $C_n$ such that every $A_n\setminus C_n$ is null.

Source: proved here. -/
theorem additive_iff (A : ℕ → Set α) (hf : μ (⋃ n, A n) ≠ ∞) :
    μ (⋃ n, A n) = ∑' n, μ (A n) ↔ ∃ C : ℕ → Set α,
      (∀ n, MeasurableSet (C n)) ∧ Pairwise (Disjoint on C) ∧ ∀ n, μ (A n \ C n) = 0 := by
  let H := fun n => toMeasurable μ (A n)
  have hs n : A n ⊆ H n := subset_toMeasurable ..
  have hm n : MeasurableSet (H n) := measurableSet_toMeasurable ..
  have he n : μ (H n) = μ (A n) := measure_toMeasurable _
  constructor
  · intro ha
    have hb := repeat_balance μ A H hs hm he
    have h0 : (∑' n, μ (H n ∩ ⋃ i < n, H i)) = 0 := (ENNReal.add_right_inj hf).mp
      (by rw [add_zero]; exact hb.trans ha.symm)
    refine ⟨disjointed H, MeasurableSet.disjointed hm, disjoint_disjointed H, fun n => ?_⟩
    apply measure_mono_null _ (tsum_eq_zero_iff.mp h0 n)
    rw [disjointed_formula]
    exact fun x hx => ⟨hs n hx.1, by by_contra h; exact hx.2 ⟨hs n hx.1, h⟩⟩
  · rintro ⟨C, hC, hd, hmiss⟩; apply le_antisymm (measure_iUnion_le A)
    have hmass (n : ℕ) : μ (H n ∩ C n) = μ (A n) := by
      have hfin : μ (A n) ≠ ∞ := ((measure_mono (subset_iUnion A n)).trans_lt hf.lt_top).ne
      rw [Measure.measure_toMeasurable_inter (hC n) hfin]
      simpa [hmiss n] using measure_inter_add_sdiff (μ := μ) (A n) (hC n)
    let D := fun n => H n ∩ C n
    have hD : Pairwise (Disjoint on D) := fun _ _ hij => (hd hij).mono inter_subset_right
      inter_subset_right
    calc ∑' n, μ (A n) = ∑' n, μ (D n) := tsum_congr fun n => (hmass n).symm
      _ = μ (⋃ n, D n) := (measure_iUnion hD (fun n => (hm n).inter (hC n))).symm
      _ ≤ μ (⋃ n, H n) := measure_mono (iUnion_mono fun _ => inter_subset_left)
      _ = μ (⋃ n, A n) := measure_iUnion_toMeasurable A

end OuterAdditivitySeparators
