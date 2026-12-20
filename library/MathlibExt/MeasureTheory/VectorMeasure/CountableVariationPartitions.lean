/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Logic.Encodable.Lattice

/-!
# Computing variation on countable measurable partitions

The variation bounds the norm sum of each partition by countable additivity. For the reverse
inequality, complete any finite disjoint test family by the leftover set and enumerate its parts,
padding the sequence by empty sets where needed.
-/

public section

open Set Function MeasureTheory
open scoped ENNReal

namespace MeasureTheory.VectorMeasure

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]

/-- **Norm sum on a disjoint measurable family.** For a measure $v$ taking values in a normed
abelian group, and a sequence of pairwise disjoint measurable sets $A_n$, the sum of the
nonnegative numbers $\|v(A_n)\|$ is at most the variation of $v$ on $\bigcup_n A_n$. Both
sides may be infinite.

Source: proved here using countable additivity of the variation measure.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem tsum_eNorm_le_variation_iUnion (v : VectorMeasure X V) (A : ℕ → Set X)
    (hm : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) :
    ∑' n, ‖v (A n)‖ₑ ≤ v.variation (⋃ n, A n) := by
  rw [measure_iUnion hd hm]
  exact tsum_le_tsum (fun n ↦ v.eNorm_measure_le_variation (A n))

/-- **Absolute summability on a disjoint measurable sequence whose union has finite variation.** Let
$v$ be a measure valued in a normed abelian group. For pairwise disjoint measurable $A_n$
whose union has finite variation, the series $\sum_n\|v(A_n)\|$ converges in $\mathbb R$.

Source: derived here from the bound on the sum of norms.
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem summable_norm_of_disjoint_of_variation_ne_top (v : VectorMeasure X V) (A : ℕ → Set X)
    (hm : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A))
    (hf : v.variation (⋃ n, A n) ≠ ∞) : Summable (fun n ↦ ‖v (A n)‖) := by
  have h : (∑' n, ‖v (A n)‖ₑ) ≠ ∞ :=
    ne_top_of_le_ne_top hf (v.tsum_eNorm_le_variation_iUnion A hm hd)
  simpa using ENNReal.summable_toReal h

private lemma enumerate_cells {E : Set X} (hE : MeasurableSet E) (F : Finset (Set X))
    (hs : ∀ s ∈ F, s ⊆ E) (hd : (F : Set (Set X)).PairwiseDisjoint id)
    (hm : ∀ s ∈ F, MeasurableSet s) :
    ∃ A : ℕ → Set X, (∀ n, MeasurableSet (A n)) ∧ Pairwise (Disjoint on A) ∧ ⋃ n, A n = E ∧
      ∃ k : (F : Set (Set X)) ↪ ℕ, ∀ i, A (k i) = (i : Set X) := by
  classical
  let U := ⋃ i : F, i.val
  let J : Option F → Set X := fun j ↦ j.elim (E \ U) Subtype.val
  have hmU : MeasurableSet U := .iUnion fun i : F ↦ hm i i.2
  have hmJ : ∀ j, MeasurableSet (J j) := by
    rintro (_ | i)
    · exact hE.diff hmU
    · exact hm _ i.2
  have hdJ : Pairwise (Disjoint on J) := by
    intro i j hne
    cases i with
    | none =>
      cases j with
      | none => exact (hne rfl).elim
      | some s => exact disjoint_sdiff_self_left.mono_right (subset_iUnion (fun i : F ↦ i.val) s)
    | some s =>
      cases j with
      | none => exact disjoint_sdiff_self_right.mono_left (subset_iUnion (fun i : F ↦ i.val) s)
      | some t => exact hd s.2 t.2 (fun h ↦ hne (congrArg some (Subtype.ext h)))
  let _ := Encodable.ofCountable (Option F)
  let A (n : ℕ) := ⋃ j ∈ Encodable.decode₂ (Option F) n, J j
  refine ⟨A, fun n ↦ Encodable.iUnion_decode₂_cases (f := J) (C := MeasurableSet) (n := n)
    MeasurableSet.empty hmJ, Encodable.iUnion_decode₂_disjoint_on hdJ, ?_, ?_⟩
  · change (⋃ n, ⋃ j ∈ Encodable.decode₂ (Option F) n, J j) = E
    rw [Encodable.iUnion_decode₂]
    apply Subset.antisymm
    · apply iUnion_subset
      rintro (_ | i)
      · exact sdiff_subset
      · exact hs _ i.2
    · intro x hx
      by_cases h : x ∈ U
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨some i, hi⟩
      · exact mem_iUnion.mpr ⟨none, hx, h⟩
  · refine ⟨⟨fun i ↦ Encodable.encode (some i),
      fun _ _ h ↦ Option.some.inj (Encodable.encode_injective h)⟩, fun i ↦ ?_⟩
    simp [A, J]

/-- **Countable-partition formula for variation.** For a measure $v$ valued in a normed abelian
group and a measurable set $E$, its variation $|v|(E)$ equals the supremum of
$\sum_n\|v(A_n)\|$ over pairwise disjoint sequences of measurable sets with union $E$.
Empty cells are allowed, and neither finiteness of the variation nor completeness of the
target group is assumed.

Source: proved here for countable partitions and measures valued in normed abelian groups.
See also Richard F. Bass, *Real Analysis for Graduate Students*, v5.0, §12.4, Exercise 12.7,
p. 109 (not read; unverified).
See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282. -/
theorem variation_eq_iSup_tsum_partition (v : VectorMeasure X V) {E : Set X}
    (hE : MeasurableSet E) :
    v.variation E = ⨆ (A : ℕ → Set X) (_ : ∀ n, MeasurableSet (A n))
      (_ : Pairwise (Disjoint on A)) (_ : ⋃ n, A n = E), ∑' n, ‖v (A n)‖ₑ := by
  classical
  apply le_antisymm
  · by_contra! h
    obtain ⟨F, hs, hd, hm, hlt⟩ := v.exists_lt_sum_of_lt_variation hE h
    obtain ⟨A, hmA, hdA, hc, k, hk⟩ := enumerate_cells hE F hs hd hm
    have hsum : (∑ s ∈ F, ‖v s‖ₑ) ≤ ∑' n, ‖v (A n)‖ₑ := calc
      _ = ∑ i : F, ‖v i.val‖ₑ := (Finset.sum_coe_sort F (fun s ↦ ‖v s‖ₑ)).symm
      _ = ∑' i : F, ‖v i.val‖ₑ := (tsum_fintype _).symm
      _ = ∑' i : F, ‖v (A (k i))‖ₑ := by simp only [hk]
      _ ≤ _ := tsum_comp_le_tsum_of_injective k.injective (fun n ↦ ‖v (A n)‖ₑ)
    exact (hlt.trans_le hsum).not_ge (le_iSup_of_le A (le_iSup_of_le hmA
      (le_iSup_of_le hdA (le_iSup_of_le hc le_rfl))))
  · refine iSup_le fun A ↦ iSup_le fun hm ↦ iSup_le fun hd ↦ iSup_le fun he ↦ ?_
    rw [← he]
    exact v.tsum_eNorm_le_variation_iUnion A hm hd

end MeasureTheory.VectorMeasure

namespace MeasureTheory.ComplexMeasure

/-- **Absolute summability of complex masses.** Let $\nu$ be a complex measure on a measurable
space $X$. If $(E_n)_{n \in \mathbb N}$ is a sequence of pairwise disjoint measurable subsets
of $X$, then $\sum_n |\nu(E_n)|$ converges in $\mathbb R$.

Source: [Shigeru Yamagami, *Notes on Tensor Product Measures* (2016, §1, Proposition 1.6(ii)–(iii),
p. 4)][yamagami2016tensor] (not read; unverified). -/
theorem summable_norm_of_disjoint {X : Type*} [MeasurableSpace X] (ν : ComplexMeasure X)
    (E : ℕ → Set X) (hm : ∀ n, MeasurableSet (E n)) (hd : Pairwise (Disjoint on E)) :
    Summable (fun n ↦ ‖ν (E n)‖) :=
  (ν.m_iUnion hm hd).summable.norm

end MeasureTheory.ComplexMeasure
