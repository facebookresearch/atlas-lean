/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.PSystem
public import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Minor.Restrict

/-!
# Intersections of k matroids are k-systems

On a finite ground set `E`, the family of sets contained in `E` and independent in each of
`k ≥ 1` matroids on `E` is a `k`-system, and for `p ≥ 1` an independence family on `E` is a
`p`-system if and only if, for every `Y ⊆ E`, every member `I ⊆ Y` and every member `A`
blocked in `Y` satisfy `I.card ≤ p * A.card`. The two auxiliary results (extension of a
member to a blocked set; the counting bound for matroid intersections) are private lemmas,
and the conjunction of both statements is
`MathlibExt.ComputerScience.MatroidIntersectionPSystemWanted.isPSystem_matroidIntersection`.

## References

- T. A. Jenkyns, *The Efficacy of the “Greedy” Algorithm*, Proceedings of the 7th
  Southeastern Conference on Combinatorics, Graph Theory and Computing (1976), pp. 341–350.
- Gruia Călinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák, *Maximizing a Monotone
  Submodular Function Subject to a Matroid Constraint*, SIAM Journal on Computing 40(6)
  (2011), Appendix B, p. 1762.
-/

namespace MathlibExt.ComputerScience.MatroidIntersectionPSystemWanted

/-- Every member `I` of a family `𝓘` with `I ⊆ Y` extends to a member `J` of `𝓘` with
`I ⊆ J ⊆ Y` that is blocked in `Y`: no element of `Y` outside `J` extends `J` within `𝓘`. -/
private theorem exists_blocked_extension {α : Type*} [DecidableEq α]
    (𝓘 : Set (Finset α)) (Y I : Finset α) (hI : I ∈ 𝓘) (hIY : I ⊆ Y) :
    ∃ J, I ⊆ J ∧ J ∈ 𝓘 ∧ J ⊆ Y ∧ ∀ e ∈ Y \ J, insert e J ∉ 𝓘 := by
  classical
  let s : Finset (Finset α) := Y.powerset.filter (fun J => J ∈ 𝓘 ∧ I ⊆ J)
  have hIs : I ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hIY, hI, fun x hx => hx⟩
  obtain ⟨J, hJmem, hJmax⟩ := s.exists_maximal ⟨I, hIs⟩
  have hJs : J ∈ Y.powerset ∧ (J ∈ 𝓘 ∧ I ⊆ J) := Finset.mem_filter.mp hJmem
  obtain ⟨hJYps, hJ𝓘, hIJ⟩ := hJs
  have hJY : J ⊆ Y := Finset.mem_powerset.mp hJYps
  refine ⟨J, hIJ, hJ𝓘, hJY, fun e he hins => ?_⟩
  obtain ⟨heY, heJ⟩ := Finset.mem_sdiff.mp he
  have hinsS : insert e J ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset heY hJY), hins,
      hIJ.trans (Finset.subset_insert e J)⟩
  have hle : insert e J ⊆ J := hJmax hinsS (Finset.subset_insert e J)
  exact heJ (hle (Finset.mem_insert_self e J))

/-- For `k ≥ 1` matroids and `Y ⊆ E`, if `A` is a common independent set contained in `Y`
and `B` is a common independent set blocked in `Y`, then `A.card ≤ k * B.card`. Each element
of `A \ B` is blocked by some matroid, and augmentation in each matroid bounds each such part
by `(B \ A).card`. -/
private theorem card_le_of_blocked_of_mem {α : Type*} [DecidableEq α]
    (E : Finset α) (k : ℕ) (hk : 1 ≤ k) (M : Fin k → Matroid α)
    (Y A B : Finset α) (hYE : Y ⊆ E)
    (hA : A ⊆ E ∧ ∀ i, (M i).Indep (A : Set α)) (hAY : A ⊆ Y)
    (hB : B ⊆ E ∧ ∀ i, (M i).Indep (B : Set α))
    (hBblocked : ∀ e ∈ Y \ B,
      insert e B ∉ {I | I ⊆ E ∧ ∀ i, (M i).Indep (I : Set α)}) :
    A.card ≤ k * B.card := by
  classical
  have hchoice : ∀ e ∈ A \ B, ∃ i, ¬ (M i).Indep ((insert e B : Finset α) : Set α) := by
    intro e he
    obtain ⟨heA, heB⟩ := Finset.mem_sdiff.mp he
    have heY : e ∈ Y := hAY heA
    have heYB : e ∈ Y \ B := Finset.mem_sdiff.mpr ⟨heY, heB⟩
    have hnot := hBblocked e heYB
    have hsub : insert e B ⊆ E := Finset.insert_subset (hYE heY) hB.1
    have hfail : ¬ ∀ i, (M i).Indep ((insert e B : Finset α) : Set α) :=
      fun hall => hnot ⟨hsub, hall⟩
    exact not_forall.mp hfail
  let S : Fin k → Finset α :=
    fun i => (A \ B).filter (fun e => ¬ (M i).Indep ((insert e B : Finset α) : Set α))
  have hST : ∀ i, S i ⊆ A \ B := fun i => Finset.filter_subset _ _
  have hcover : A \ B ⊆ Finset.univ.biUnion S := by
    intro e he
    obtain ⟨i, hi⟩ := hchoice e he
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨he, hi⟩⟩
  have hcardT : (A \ B).card ≤ ∑ i, (S i).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hSi : ∀ i, (S i).card ≤ (B \ A).card := by
    intro i
    let C : Finset α := (A ∩ B) ∪ S i
    have hCS : C ⊆ A := Finset.union_subset Finset.inter_subset_left
      ((hST i).trans Finset.sdiff_subset)
    have hCindep : (M i).Indep (C : Set α) :=
      (hA.2 i).subset (Finset.coe_subset.mpr hCS)
    have hdisj : Disjoint (A ∩ B) (S i) :=
      Disjoint.mono Finset.inter_subset_right (hST i) Finset.sdiff_disjoint.symm
    have hCcard : C.card = (A ∩ B).card + (S i).card :=
      Finset.card_union_of_disjoint hdisj
    have hle : C.card ≤ B.card := by
      by_contra hlt
      have hlt' : B.card < C.card := not_le.mp hlt
      obtain ⟨e, heC, heB, hindep⟩ :=
        Matroid.Indep.augment_finset (hB.2 i) hCindep hlt'
      have heC' : e ∈ (A ∩ B) ∪ S i := heC
      rcases Finset.mem_union.mp heC' with heAB | heS
      · exact heB (Finset.mem_inter.mp heAB).2
      · have hmem : ¬ (M i).Indep ((insert e B : Finset α) : Set α) :=
          (Finset.mem_filter.mp heS).2
        rw [Finset.coe_insert] at hmem
        exact hmem hindep
    have hAcard : A.card = (A ∩ B).card + (A \ B).card :=
      (Finset.card_inter_add_card_sdiff A B).symm
    have hBcard : B.card = (B ∩ A).card + (B \ A).card :=
      (Finset.card_inter_add_card_sdiff B A).symm
    have hinter : (A ∩ B).card = (B ∩ A).card := by rw [Finset.inter_comm]
    omega
  have hsum : ∑ i, (S i).card ≤ k * (B \ A).card := by
    calc ∑ i, (S i).card ≤ ∑ _i : Fin k, (B \ A).card :=
            Finset.sum_le_sum (fun i _ => hSi i)
      _ = k * (B \ A).card := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hT : (A \ B).card ≤ k * (B \ A).card := hcardT.trans hsum
  have hAcard : A.card = (A ∩ B).card + (A \ B).card :=
    (Finset.card_inter_add_card_sdiff A B).symm
  have hBcard : B.card = (B ∩ A).card + (B \ A).card :=
    (Finset.card_inter_add_card_sdiff B A).symm
  have hinter : (A ∩ B).card = (B ∩ A).card := by rw [Finset.inter_comm]
  have hB' : (A ∩ B).card + (B \ A).card = B.card := by rw [hinter, hBcard]
  have hI : (A ∩ B).card ≤ k * (A ∩ B).card := by
    conv_lhs => rw [← one_mul ((A ∩ B).card)]
    exact Nat.mul_le_mul_right _ hk
  calc A.card = (A ∩ B).card + (A \ B).card := hAcard
    _ ≤ k * (A ∩ B).card + k * (B \ A).card := add_le_add hI hT
    _ = k * ((A ∩ B).card + (B \ A).card) := (mul_add k _ _).symm
    _ = k * B.card := by rw [hB']

/-- **Intersections of k matroids are k-systems, and the blocked-set characterization of
p-systems.** Let `E` be a finite ground set and `M : Fin k → Matroid α` a family of `k ≥ 1`
matroids on `α`. Then the family of sets contained in `E` and independent
in every `M i` is a `k`-system on `E` in the sense of `Finset.IsPSystem`: it contains `∅`, is
closed under subsets, and any two members maximal within one `Y ⊆ E` have sizes within a
factor of `k`. The case `k = 1` says every matroid is a `1`-system.

More generally, for an independence family `𝓘` on `E` (containing `∅`, closed under subsets,
contained in `E`) and `p ≥ 1`, `E.IsPSystem 𝓘 p` holds if and only if every independent set
blocked in `Y` (no element of `Y` outside it extends it within `𝓘`) has size at least `1/p`
times every independent subset of `Y`, stated multiplicatively as `I.card ≤ p * A.card`.

Sources: T. A. Jenkyns, *The Efficacy of the “Greedy” Algorithm*, Proceedings of the 7th
Southeastern Conference on Combinatorics, Graph Theory and Computing (1976), pp. 341–350;
Gruia Călinescu, Chandra Chekuri, Martin Pál, and Jan Vondrák, *Maximizing a Monotone
Submodular Function Subject to a Matroid Constraint*, SIAM Journal on Computing 40(6)
(2011), Appendix B, p. 1762.
Călinescu et al., Appendix B, p. 1762 (citing Jenkyns 1976 as [25]), assume every matroid has
ground set `E`; the version restricting arbitrary matroids on `α` to subsets of `E` is derived
here. -/
public theorem isPSystem_matroidIntersection
    {α : Type*} [DecidableEq α] (E : Finset α) (k : ℕ) (hk : 1 ≤ k)
    (M : Fin k → Matroid α) :
    E.IsPSystem {I | I ⊆ E ∧ ∀ i, (M i).Indep (I : Set α)} k ∧
    ∀ (𝓘 : Set (Finset α)) (p : ℕ), ∅ ∈ 𝓘 → IsLowerSet 𝓘 → 𝓘 ⊆ Set.Iic E →
      1 ≤ p → (E.IsPSystem 𝓘 p ↔ ∀ (Y : Finset α), Y ⊆ E → ∀ A I : Finset α,
        (A ∈ 𝓘 ∧ A ⊆ Y ∧ ∀ e ∈ Y \ A, insert e A ∉ 𝓘) → (I ∈ 𝓘 ∧ I ⊆ Y) →
        I.card ≤ p * A.card) := by
  have hmem_empty : (∅ : Finset α) ∈ {I | I ⊆ E ∧ ∀ i, (M i).Indep (I : Set α)} := by
    refine ⟨Finset.empty_subset E, fun i => ?_⟩
    simp
  have hdown : IsLowerSet {I | I ⊆ E ∧ ∀ i, (M i).Indep (I : Set α)} := by
    intro a b hab hb
    obtain ⟨hbE, hbindep⟩ := hb
    exact ⟨le_trans hab hbE, fun i => (hbindep i).subset (Finset.coe_subset.mpr hab)⟩
  have hsub : {I | I ⊆ E ∧ ∀ i, (M i).Indep (I : Set α)} ⊆ Set.Iic E := by
    intro I hI
    exact hI.1
  have hsys : E.IsPSystem {I | I ⊆ E ∧ ∀ i, (M i).Indep (I : Set α)} k := by
    refine (Finset.isPSystem_iff_forall_insert E
      {I | I ⊆ E ∧ ∀ i, (M i).Indep (I : Set α)} k).mpr ⟨hmem_empty, hdown, hsub, ?_⟩
    intro Y hYE A B hA hB
    exact card_le_of_blocked_of_mem E k hk M Y A B hYE hA.1 hA.2.1 hB.1 hB.2.2
  have hchar : ∀ (𝓘 : Set (Finset α)) (p : ℕ), ∅ ∈ 𝓘 → IsLowerSet 𝓘 → 𝓘 ⊆ Set.Iic E →
      1 ≤ p → (E.IsPSystem 𝓘 p ↔ ∀ (Y : Finset α), Y ⊆ E → ∀ A I : Finset α,
        (A ∈ 𝓘 ∧ A ⊆ Y ∧ ∀ e ∈ Y \ A, insert e A ∉ 𝓘) → (I ∈ 𝓘 ∧ I ⊆ Y) →
        I.card ≤ p * A.card) := by
    intro 𝓘 p h₀ hdown' hsub' hp
    rw [Finset.isPSystem_iff_forall_insert E 𝓘 p]
    constructor
    · rintro ⟨-, -, -, hbound⟩ Y hYE A I hA hI
      obtain ⟨J, hIJ, hJ𝓘, hJY, hJblocked⟩ :=
        exists_blocked_extension 𝓘 Y I hI.1 hI.2
      have hJI : I.card ≤ J.card := Finset.card_le_card hIJ
      have hJ : J.card ≤ p * A.card := hbound Y hYE J A ⟨hJ𝓘, hJY, hJblocked⟩ hA
      exact hJI.trans hJ
    · intro hrhs
      refine ⟨h₀, hdown', hsub', fun Y hYE A B hA hB => ?_⟩
      exact hrhs Y hYE B A hB ⟨hA.1, hA.2.1⟩
  exact ⟨hsys, hchar⟩

end MathlibExt.ComputerScience.MatroidIntersectionPSystemWanted
