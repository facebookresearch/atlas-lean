/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.SkewLinear
public import MathlibExt.InformationTheory.MinimalSupportDecodingMoves
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Matroid.Circuit

/-!
# Circuits of binary representations

In a representation of a finite matroid over the two-element field, the circuits are the
inclusion-minimal nonempty sets of columns with sum zero.

Source: J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, chapter 6 on
binary matroids (not read; unverified).
-/

public section

namespace Matroid.DivisionRingRepresentation

open MathlibExt.InformationTheory.MinimalSupportDecodingMoves

universe v w

variable {α : Type v} {M : Matroid α} [M.Finite]
  (R : DivisionRingRepresentation.{0, v, w} (ZMod 2) M)

private lemma dep_iff_contains_zeroSum (s : Finset M.E) :
    M.Dep (Subtype.val '' (s : Set M.E)) ↔
      ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, R.vec i = 0 := by
  have hsub : Subtype.val '' (s : Set M.E) ⊆ M.E := fun _ ⟨i, _, hi⟩ ↦ hi ▸ i.property
  rw [← not_indep_iff hsub, R.indep_iff]
  constructor
  · intro h
    obtain ⟨f, hsum, i, hi, hne⟩ := not_linearIndepOn_finset_iff.mp h
    refine ⟨s.filter (fun j ↦ f j ≠ 0), Finset.filter_subset ..,
      ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩, ?_⟩
    have bit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    refine Eq.trans ?_ hsum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : f j = 0
    · simp [hj]
    have one : f j = 1 := MulOpposite.unop_injective <|
      bit (f j).unop fun he ↦ hj (MulOpposite.unop_injective he)
    simp [one]
  · rintro ⟨t, hts, ⟨i, hi⟩, hsum⟩ h
    have hi0 := linearIndepOn_iff'.mp h t (fun _ ↦ 1) (Finset.coe_subset.mpr hts)
      (by simpa using hsum) i hi
    exact one_ne_zero hi0

/-- Let $M$ have finite ground set $E$ and a representation by vectors $v_e$ over the
two-element field. A subset $S$ of $E$ is a circuit of $M$ if and only if $S$ is nonempty,
$\sum_{e\in S}v_e=0$, and no nonempty proper subset of $S$ has sum zero. -/
theorem isCircuit_iff_atom_zeroSum (s : Finset M.E) :
    M.IsCircuit (Subtype.val '' (s : Set M.E)) ↔
      Atom {t : Finset M.E | ∑ i ∈ t, R.vec i = 0} s := by
  classical
  have inj : Function.Injective (fun t : Finset M.E ↦ Subtype.val '' (t : Set M.E)) :=
    (Set.image_injective.mpr Subtype.val_injective).comp Finset.coe_injective
  constructor
  · intro hc
    have eq : ∀ t ⊆ s, t.Nonempty → ∑ i ∈ t, R.vec i = 0 → t = s := by
      intro t hts ht hz
      have hd := (R.dep_iff_contains_zeroSum t).mpr ⟨t, Finset.Subset.refl _, ht, hz⟩
      exact inj (hc.eq_of_dep_subset hd (Set.image_mono (Finset.coe_subset.mpr hts)))
    obtain ⟨t, hts, ht, hz⟩ := (R.dep_iff_contains_zeroSum s).mp hc.dep
    obtain rfl := eq t hts ht hz
    exact ⟨hz, ht, fun u hu hlt hne ↦ hlt.ne (eq u hlt.subset hne hu)⟩
  · rintro ⟨hz, hs, hmin⟩
    refine isCircuit_iff_forall_ssubset.mpr
      ⟨(R.dep_iff_contains_zeroSum s).mpr ⟨s, Finset.Subset.refl _, hs, hz⟩, ?_⟩
    intro I hI
    let u := s.filter fun i ↦ i.val ∈ I
    have hu : Subtype.val '' (u : Set M.E) = I := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
      · intro hx
        obtain ⟨i, hi, rfl⟩ := hI.subset hx
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hx⟩, rfl⟩
    have hus : u ⊂ s := (Finset.filter_subset ..).ssubset_of_ne fun he ↦
      hI.ne (hu.symm.trans (congrArg (fun t : Finset M.E ↦ Subtype.val '' (t : Set M.E)) he))
    rw [← hu]
    by_contra hn
    obtain ⟨t, htu, ht, ht0⟩ := (R.dep_iff_contains_zeroSum u).mp
      ⟨hn, fun _ ⟨i, _, hi⟩ ↦ hi ▸ i.property⟩
    exact hmin t ht0 (htu.trans_ssubset hus) ht

end Matroid.DivisionRingRepresentation
