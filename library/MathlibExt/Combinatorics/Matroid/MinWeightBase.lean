/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum-weight bases of a matroid

For a matroid `M` and real weights `w` on its elements, compare the weights `∑_{x ∈ B} w x` of
its finite bases `B`.

## Main results

* `Matroid.IsBase.exists_insert_isBase_of_mem_sdiff`: the reverse basis exchange. For bases `B₁`
  and `B₂` and `f ∈ B₂ \ B₁`, some `e ∈ B₁ \ B₂` makes `insert f (B₁ \ {e})` a base.
* `Matroid.IsBase.sum_le_of_forall_exchange`: a base that no single exchange `B - e + f` makes
  lighter has minimum weight among the finite bases.
* `Matroid.IsBase.forall_sum_le_iff`: which bases have minimum weight depends only on how the
  weights order the elements of the ground set.

## Implementation notes

Bases are compared as `Finset`s, so that their weights are finite sums; a matroid with an
infinite base has no finite base (`Matroid.IsBase.infinite_of_infinite`), and the statements are
then vacuous. The exchange argument moves a second base toward the given one an element at a
time: the lightest element `f` of `B' \ B` enters `B` in place of some `e ∈ B \ B'` with
`w e ≤ w f`, and `e` enters `B'` in place of some `g ∈ B' \ B`, whose weight is at least `w f`.

## References

* H. Ackermann, H. Röglin and B. Vöcking, "On the impact of combinatorial structure on
  congestion games", Journal of the ACM 55(6) (2008), 1–22; numbering of the authors' version of
  18 December 2007, the version read: Proposition 2.2.
-/

@[expose] public section

open Finset

namespace Matroid

variable {α : Type*} {M : Matroid α}

/-- **Reverse basis exchange.** Let `B₁` and `B₂` be bases of a matroid `M` and `f ∈ B₂ \ B₁`.
Then some `e ∈ B₁ \ B₂` makes `insert f (B₁ \ {e})` a base.

Ackermann, Röglin and Vöcking's version (Proposition 2.2): for bases `B₁` and `B₂` of a matroid on
a finite set and `r₂ ∈ B₂ \ B₁`, some `r₁ ∈ B₁ \ B₂` makes `B₁ ∪ {r₂} \ {r₁}` a base.

Source: H. Ackermann, H. Röglin and B. Vöcking, "On the impact of combinatorial structure on
congestion games", Journal of the ACM 55(6) (2008), 1–22, numbering of the authors' version of
18 December 2007 (the version read): Proposition 2.2, which they cite from A. Schrijver,
*Combinatorial Optimization: Polyhedra and Efficiency*, Volume B, Springer, 2003. -/
theorem IsBase.exists_insert_isBase_of_mem_sdiff {B₁ B₂ : Set α} {f : α} (hB₁ : M.IsBase B₁)
    (hB₂ : M.IsBase B₂) (hf : f ∈ B₂ \ B₁) :
    ∃ e ∈ B₁ \ B₂, M.IsBase (insert f (B₁ \ {e})) := by
  have hfE : f ∈ M.E := hB₂.subset_ground hf.1
  have hC := hB₁.fundCircuit_isCircuit hfE hf.2
  have hnot : ¬ M.fundCircuit f B₁ ⊆ B₂ := fun h => hC.not_indep (hB₂.indep.subset h)
  obtain ⟨e, heC, heB₂⟩ := Set.not_subset.1 hnot
  have hef : e ≠ f := fun h => heB₂ (h ▸ hf.1)
  have heB₁ : e ∈ B₁ := by
    rcases M.fundCircuit_subset_insert f B₁ heC with h | h
    · exact absurd h hef
    · exact h
  have hI : M.Indep (insert f B₁ \ {e}) :=
    (hB₁.indep.mem_fundCircuit_iff (by rw [hB₁.closure_eq]; exact hfE) hf.2).1 heC
  refine ⟨e, ⟨heB₁, heB₂⟩, ?_⟩
  rw [Set.insert_sdiff_singleton_comm hef.symm]
  exact hB₁.exchange_isBase_of_indep' heB₁ hf.2 hI

/-- **Locally optimal bases have minimum weight.** Let `B` be a finite base of a matroid `M` and
`w : α → ℝ`. Suppose that `w e ≤ w f` whenever `e ∈ B`, `f ∉ B` and `insert f (B \ {e})` is a
base. Then `∑_{x ∈ B} w x ≤ ∑_{x ∈ B'} w x` for every finite base `B'`.

Source: derived here. -/
theorem IsBase.sum_le_of_forall_exchange {w : α → ℝ} {B : Finset α} (hB : M.IsBase (B : Set α))
    (hloc : ∀ e ∈ B, ∀ f ∉ B, M.IsBase (insert f ((B : Set α) \ {e})) → w e ≤ w f)
    {B' : Finset α} (hB' : M.IsBase (B' : Set α)) :
    ∑ x ∈ B, w x ≤ ∑ x ∈ B', w x := by
  classical
  induction h : (B' \ B).card using Nat.strong_induction_on generalizing B' with
  | _ k ih =>
  rcases (B' \ B).eq_empty_or_nonempty with hempty | hne
  · have hsub : B' ⊆ B := Finset.sdiff_eq_empty_iff_subset.1 hempty
    have heq : (B' : Set α) = B := hB'.eq_of_subset_isBase hB (by exact_mod_cast hsub)
    rw [Finset.coe_inj.1 heq]
  · -- the lightest element of `B' \ B` enters `B` in place of some `e`
    obtain ⟨f, hf, hfmin⟩ := (B' \ B).exists_min_image w hne
    have hf' := Finset.mem_sdiff.1 hf
    obtain ⟨e, ⟨heB, heB'⟩, hbase⟩ := hB.exists_insert_isBase_of_mem_sdiff hB' (f := f)
      ⟨by exact_mod_cast hf'.1, by exact_mod_cast hf'.2⟩
    have heBf : e ∈ B := by exact_mod_cast heB
    have heB'f : e ∉ B' := by exact_mod_cast heB'
    have hef : w e ≤ w f := hloc e heBf f hf'.2 hbase
    -- and `e` enters `B'` in place of some `g`, no lighter than `f`
    obtain ⟨g, ⟨hgB', hgB⟩, hbase'⟩ := hB'.exists_insert_isBase_of_mem_sdiff hB (f := e)
      ⟨heB, heB'⟩
    have hgB'f : g ∈ B' := by exact_mod_cast hgB'
    have hgBf : g ∉ B := by exact_mod_cast hgB
    have hfg : w f ≤ w g := hfmin g (Finset.mem_sdiff.2 ⟨hgB'f, hgBf⟩)
    have hB''base : M.IsBase ((insert e (B'.erase g) : Finset α) : Set α) := by
      rw [Finset.coe_insert, Finset.coe_erase]
      exact hbase'
    have heB'' : e ∉ B'.erase g := fun h => heB'f (Finset.mem_of_mem_erase h)
    have hsum : ∑ x ∈ insert e (B'.erase g), w x = ∑ x ∈ B', w x - w g + w e := by
      rw [Finset.sum_insert heB'', Finset.sum_erase_eq_sub hgB'f]
      ring
    have hsdiff : insert e (B'.erase g) \ B = (B' \ B).erase g := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxg, hxB'⟩, hxB⟩
        · exact absurd heBf hxB
        · exact ⟨hxg, hxB', hxB⟩
      · rintro ⟨hxg, hxB', hxB⟩
        exact ⟨Or.inr ⟨hxg, hxB'⟩, hxB⟩
    have hcard : (insert e (B'.erase g) \ B).card < k := by
      rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hgB'f, hgBf⟩), ← h]
      have := Finset.card_pos.2 hne
      omega
    have := ih _ hcard hB''base rfl
    linarith

/- A base of minimum weight admits no lighter single exchange. -/
private theorem IsBase.le_of_forall_sum_le {w : α → ℝ} {B : Finset α}
    (hmin : ∀ B' : Finset α, M.IsBase (B' : Set α) → ∑ x ∈ B, w x ≤ ∑ x ∈ B', w x)
    {e f : α} (he : e ∈ B) (hf : f ∉ B) (hbase : M.IsBase (insert f ((B : Set α) \ {e}))) :
    w e ≤ w f := by
  classical
  have hbase' : M.IsBase ((insert f (B.erase e) : Finset α) : Set α) := by
    rw [Finset.coe_insert, Finset.coe_erase]
    exact hbase
  have hfB : f ∉ B.erase e := fun h => hf (Finset.mem_of_mem_erase h)
  have := hmin _ hbase'
  rw [Finset.sum_insert hfB, Finset.sum_erase_eq_sub he] at this
  linarith

/- If `w x ≤ w y` implies `w' x ≤ w' y` on the ground set, a base of minimum `w`-weight has
minimum `w'`-weight. -/
private theorem IsBase.forall_sum_le_of_le_imp_le {w w' : α → ℝ}
    (hw : ∀ x ∈ M.E, ∀ y ∈ M.E, w x ≤ w y → w' x ≤ w' y) {B : Finset α}
    (hB : M.IsBase (B : Set α))
    (hmin : ∀ B' : Finset α, M.IsBase (B' : Set α) → ∑ x ∈ B, w x ≤ ∑ x ∈ B', w x)
    (B' : Finset α) (hB' : M.IsBase (B' : Set α)) : ∑ x ∈ B, w' x ≤ ∑ x ∈ B', w' x := by
  refine hB.sum_le_of_forall_exchange (fun e he f hf hbase => ?_) hB'
  refine hw e (hB.subset_ground (by exact_mod_cast he)) f
    (hbase.subset_ground (Set.mem_insert f _)) ?_
  exact IsBase.le_of_forall_sum_le hmin he hf hbase

/-- **Minimum-weight bases depend only on the order of the weights.** Let `B` be a finite base of
a matroid `M`, and let `w, w' : α → ℝ` order the elements of the ground set alike:
`w x ≤ w y ↔ w' x ≤ w' y` for all `x, y ∈ M.E`. Then `B` has minimum `w`-weight among the finite
bases if and only if it has minimum `w'`-weight among them.

Source: derived here. -/
theorem IsBase.forall_sum_le_iff {w w' : α → ℝ}
    (hw : ∀ x ∈ M.E, ∀ y ∈ M.E, w x ≤ w y ↔ w' x ≤ w' y) {B : Finset α}
    (hB : M.IsBase (B : Set α)) :
    (∀ B' : Finset α, M.IsBase (B' : Set α) → ∑ x ∈ B, w x ≤ ∑ x ∈ B', w x) ↔
      ∀ B' : Finset α, M.IsBase (B' : Set α) → ∑ x ∈ B, w' x ≤ ∑ x ∈ B', w' x :=
  ⟨hB.forall_sum_le_of_le_imp_le fun x hx y hy => (hw x hx y hy).1,
    hB.forall_sum_le_of_le_imp_le fun x hx y hy => (hw x hx y hy).2⟩

end Matroid
