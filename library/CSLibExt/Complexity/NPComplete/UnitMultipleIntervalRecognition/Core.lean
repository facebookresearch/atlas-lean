/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognitionDefs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

/-!
# Switches for the unit interval reduction

Each switch has a choice of two exits. A variable cycle constrains these choices to agree,
while a clause cycle is broken if at least one switch takes its satisfying exit. Intervals
here have length twenty, so that the construction can use integer coordinates.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch

/-- Two closed intervals of length twenty intersect. -/
def Near (x y : ℝ) : Prop := x ≤ y + 20 ∧ y ≤ x + 20

/-- A drawing with `k v` disjoint pieces at each vertex `v`, realizing the relation `E`
exactly on distinct vertices. -/
structure Drawing {V : Type} (k : V → ℕ) (E : V → V → Prop) where
  loc : (v : V) → Fin (k v) → ℝ
  apart : ∀ v i j, Near (loc v i) (loc v j) → i = j
  sound : ∀ {u v}, u ≠ v → ∀ {i j}, Near (loc u i) (loc v j) → E u v
  hit : ∀ {u v}, E u v → ∃ i j, Near (loc u i) (loc v j)

section Saturation

variable {V : Type} {k : V → ℕ} {E : V → V → Prop} {c : V} {P : V → Prop}

/-- Intersection of two length-twenty intervals is symmetric. -/
theorem Near.symm {x y : ℝ} (h : Near x y) : Near y x := ⟨h.2, h.1⟩

/-- Each piece touches two different members of the indicated family, and no member
of that family touches two pieces. -/
structure Filled (D : Drawing k E) (c : V) (P : V → Prop) : Prop where
  sides : ∀ i, ∃ u v j l, P u ∧ P v ∧ u ≠ v ∧
    Near (D.loc c i) (D.loc u j) ∧ Near (D.loc c i) (D.loc v l) ∧
    D.loc u j < D.loc c i ∧ D.loc c i < D.loc v l
  unique : ∀ {u}, P u → ∀ {i i' j j'}, Near (D.loc c i) (D.loc u j) →
    Near (D.loc c i') (D.loc u j') → i = i'

private theorem same_side {x y z : ℝ} (h : Near x y) (g : Near x z)
    (hs : decide (y ≤ x) = decide (z ≤ x)) : Near y z := by
  have he : y ≤ x ↔ z ≤ x := by simpa using hs
  unfold Near at *
  by_cases hy : y ≤ x
  · have := he.mp hy
    constructor <;> linarith
  · have := mt he.mpr hy
    constructor <;> linarith

/-- If a vertex with `k c` pieces has `2 * k c` mutually nonadjacent neighbours in
`P`, both sides of every piece are occupied by different neighbours. -/
theorem filled (D : Drawing k E) {ι : Type} [Fintype ι] (n : ι → V)
    (size : Fintype.card ι = 2 * k c) (covers : ∀ u, P u ↔ ∃ t, n t = u)
    (edges : ∀ t, E c (n t)) (indep : ∀ i j, i ≠ j → n i ≠ n j ∧ ¬ E (n i) (n j)) :
    Filled D c P := by
  classical
  choose f g h using fun i => D.hit (edges i)
  let side (t : ι) (i : Fin (k c)) (j : Fin (k (n t))) := decide (D.loc (n t) j ≤ D.loc c i)
  let key (t : ι) := (f t, side t (f t) (g t))
  have agree (s t : ι) {i : Fin (k c)} {j : Fin (k (n s))} {l : Fin (k (n t))}
      (hs : Near (D.loc c i) (D.loc (n s) j)) (ht : Near (D.loc c i) (D.loc (n t) l))
      (he : side s i j = side t i l) : s = t := by
    by_contra hst
    obtain ⟨hne, hno⟩ := indep s t hst
    exact hno (D.sound hne (same_side hs ht he))
  have hi : Function.Injective key := by
    intro s t he
    obtain ⟨hf, hg⟩ := Prod.mk.inj he
    apply agree s t (h s) (j := g s) (l := g t)
    · rw [hf]; exact h t
    · rw [hf] at hg ⊢; assumption
  have onto : Function.Surjective key := hi.surjective_of_finite
    (Fintype.equivOfCardEq (by simp [size, Nat.mul_comm]))
  have uniq (t : ι) (i : Fin (k c)) (j : Fin (k (n t)))
      (ht : Near (D.loc c i) (D.loc (n t) j)) : f t = i := by
    obtain ⟨s, hs⟩ := onto (i, side t i j)
    obtain ⟨hf, hg⟩ := Prod.mk.inj hs
    have he : s = t := by
      apply agree s t (h s) (j := g s) (l := j)
      · rw [hf]; exact ht
      · rw [hf] at hg ⊢; assumption
    exact he ▸ hf
  constructor
  · intro i
    obtain ⟨s, hs⟩ := onto (i, true)
    obtain ⟨t, ht⟩ := onto (i, false)
    have hne : s ≠ t := by rintro rfl; simp [hs] at ht
    obtain ⟨hne', hno⟩ := indep s t hne
    obtain ⟨hfs, hgs⟩ := Prod.mk.inj hs
    obtain ⟨hft, hgt⟩ := Prod.mk.inj ht
    have h₁ := h s
    have h₂ := h t
    rw [hfs] at h₁ hgs
    rw [hft] at h₂ hgt
    simp only [side, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hgs hgt
    refine ⟨n s, n t, g s, g t, (covers _).mpr ⟨s, rfl⟩, (covers _).mpr ⟨t, rfl⟩,
      hne', h₁, h₂, lt_of_le_of_ne hgs ?_, hgt⟩
    intro he
    exact hno (D.sound hne' (by rw [he]; exact h₂))
  · intro u hu i i' j j' hj hj'
    obtain ⟨t, rfl⟩ := (covers u).mp hu
    exact (uniq t i j hj).symm.trans (uniq t i' j' hj')

end Saturation

/-- Two permutations of the switch sites. The variable successor has no fixed points.
`bad` is the exit that continues a clause. -/
structure Wiring (S : Type) where
  var : Equiv.Perm S
  step : Equiv.Perm S
  bad : S → Bool
  moves : ∀ s, var s ≠ s

/-- Vertex types at a switch: input, spare, pivot, shared junction, two outputs,
their two markers, and a variable marker. -/
inductive Role
  | input | spare | pivot | joint | out (b : Bool) | mark (b : Bool) | tag
  deriving DecidableEq, Fintype

open Role

/-- The pivot, junction and variable marker each have two pieces. -/
def slots : Role → ℕ
  | pivot | joint | tag => 2
  | _ => 1

variable {S : Type} (W : Wiring S)

/-- Every nonempty family closed under the clause successor contains a satisfying exit. -/
def Breaks (b : S → Bool) : Prop :=
  ∀ K : Set S, K.Nonempty → (∀ s ∈ K, W.step s ∈ K) → ∃ s ∈ K, b s ≠ W.bad s

/-- A consistent exit choice breaking all clause cycles. -/
def Accepts : Prop := ∃ b : S → Bool, (∀ s, b s = b (W.var s)) ∧ Breaks W b

/-- The right junction is shared with the next switch, the left with the preceding one. -/
def port (s : S) (b : Bool) : S := if b then s else W.var.symm s

/-- Directed edge templates. Only the clause wire depends on the sign of a literal. -/
def wire (s t : S) : Role → Role → Prop
  | pivot, input | pivot, spare => s = t
  | pivot, joint => s = t ∨ W.var t = s
  | out b, joint | mark b, joint => port W s b = t
  | out b, input => b = W.bad s ∧ W.step s = t
  | mark b, out c => b = c ∧ s = t
  | mark _, pivot => s = t
  | tag, input | tag, pivot => s = t ∨ W.var s = t
  | tag, joint => s = t
  | tag, tag => W.var s = t
  | _, _ => False

/-- Undirected adjacency between the vertices of the switch network. -/
def Edge (x y : S × Role) : Prop := wire W x.1 y.1 x.2 y.2 ∨ wire W y.1 x.1 y.2 x.2

/-- A drawing of the two-exit network before adding the private stars. -/
abbrev Realization := Drawing (fun x : S × Role => slots x.2) (Edge W)

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch
