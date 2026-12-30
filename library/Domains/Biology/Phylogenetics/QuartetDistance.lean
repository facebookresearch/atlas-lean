/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Quartet distance under partial taxon placement

Use `Fin k ⊕ Fin m` for the `n = k + m` taxa. An `UnrootedBinaryTree` has a bijection from
these taxa to the leaves of a finite tree with all internal degrees three. Take any reference
labelling: the left summand labels the pinned leaf set `S`, and the right summand just numbers
the free leaves. Every partial labelling has such a presentation. Permuting the right summand
runs through all completions exactly once, even if the tree has symmetries.

## References

* [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
  (arXiv:2111.13101v1, §§2–3)][snir2022quartet]
-/

@[expose] public noncomputable section

namespace Domains.Biology.Phylogenetics.QuartetDistance

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped BigOperators

open Classical in
/-- The quartet distance between two unrooted binary trees on the same finite taxon set `X`.
Count one for each resolution displayed by `T` but not by `U`. Each four-set has exactly one
resolution in `T`, so this counts all four-sets minus those on which the trees agree.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(§2, p. 4)][snir2022quartet]. -/
def distance {X : Type} [Fintype X] [DecidableEq X] (T U : UnrootedBinaryTree X) : ℝ :=
  quartetScore (fun q ρ => if Induces U q ρ then 0 else 1) T

variable {k m : ℕ} (T : UnrootedBinaryTree (Fin k ⊕ Fin m))

/-- Complete the partial labelling specified by the `k` left labels of `T`. The free taxon `x`
goes to the leaf numbered `σ x` among the `m` right labels of `T`.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(§2, pp. 4–5)][snir2022quartet]. -/
def completion (σ : Equiv.Perm (Fin m)) : UnrootedBinaryTree (Fin k ⊕ Fin m) :=
  { T with label := (Equiv.sumCongr (Equiv.refl (Fin k)) σ).trans T.label }

/-- Expected quartet distance between two independent uniform completions of the same partial
labelling: average over both permutations of the `m` free leaves, with replacement.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(§2, p. 5)][snir2022quartet]. -/
def expectedDistance : ℝ :=
  𝔼 σ : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin m), distance (completion T σ) (completion T τ)

open Classical in
/-- For distinct pinned taxa `a,b`, the fraction of free leaf pairs separating them. Each
unordered pair occurs in both orders. The average is zero if there are fewer than two free
leaves; then this term has zero weight in the expectation.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(§3.1, p. 8, type 2)][snir2022quartet]. -/
def separationProb (a b : Fin k) : ℝ :=
  𝔼 xy ∈ (Finset.univ : Finset (Fin m)).offDiag,
    if DisplaysQuartet T (.inl a) (.inl b) (.inr xy.1) (.inr xy.2) then (0 : ℝ) else 1

open Classical in
/-- For distinct pinned taxa `a,b,c`, the fraction of free leaves `x` displaying `ab|cx`.
The average is zero if no leaf is free; then this term has zero weight in the expectation.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(§3.1, p. 8, type 3)][snir2022quartet]. -/
def tripleProb (a b c : Fin k) : ℝ :=
  𝔼 x : Fin m, if DisplaysQuartet T (.inl a) (.inl b) (.inl c) (.inr x) then (1 : ℝ) else 0

/-- Infimum of the expected distance over all tree shapes and placements of `k` pinned taxa
with `m` free leaves. It is zero by convention if there is no such tree.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(Definition 2.1, p. 5)][snir2022quartet]. -/
def minExp (k m : ℕ) : ℝ :=
  ⨅ U : UnrootedBinaryTree (Fin k ⊕ Fin m), expectedDistance U

/-- Supremum of the expected distance over all tree shapes and placements of `k` pinned taxa
with `m` free leaves. It is zero by convention if there is no such tree.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(Definition 2.1, p. 5)][snir2022quartet]. -/
def maxExp (k m : ℕ) : ℝ :=
  ⨆ U : UnrootedBinaryTree (Fin k ⊕ Fin m), expectedDistance U

/-- Whenever there is an unrooted binary tree with `k` pinned and `m` free leaves, `minExp`
and `maxExp` are the least and greatest attainable expected quartet distances. Derived here:
the tree presentations need not form a finite type, but the tables of induced resolutions do.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(Definition 2.1, p. 5, for the extrema)][snir2022quartet]. -/
theorem extrema_attained (k m : ℕ) [hT : Nonempty (UnrootedBinaryTree (Fin k ⊕ Fin m))] :
    IsLeast (Set.range (expectedDistance (k := k) (m := m))) (minExp k m) ∧
    IsGreatest (Set.range (expectedDistance (k := k) (m := m))) (maxExp k m) := by
  classical
  let data := fun (U : UnrootedBinaryTree (Fin k ⊕ Fin m)) σ => Induces (completion U σ)
  have hf : Function.FactorsThrough expectedDistance data := by
    intro U V h
    have hi : ∀ σ, Induces (completion U σ) = Induces (completion V σ) := congrFun h
    simp only [expectedDistance, distance, quartetScore, hi]
  have hfin : (Set.range (expectedDistance (k := k) (m := m))).Finite := by
    obtain ⟨f, e⟩ := (Function.factorsThrough_iff _).mp hf
    rw [e, Set.range_comp]
    exact (Set.toFinite _).image f
  have hne := Set.range_nonempty (expectedDistance (k := k) (m := m))
  exact ⟨hne.isLeast_csInf hfin, hne.isGreatest_csSup hfin⟩

end Domains.Biology.Phylogenetics.QuartetDistance
