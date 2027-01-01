/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Computability.Circuit.Wire
public import Mathlib.Basic.Rel
public import Mathlib.Logic.Function.DependsOn
public import MathlibExt.Combinatorics.Enumerative.UnateMonotoneBoolean
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Piecewise

/-!
# Binary gate networks and unstable variables

An excitation describes the value a gate requests at the current input and state.
The dependence relation is determined by the excitations and permits feedback.
-/

@[expose] public section

namespace Cslib.Circuits

open MetaMathlibExt

/-- A binary gate network with `n` inputs and `m` gate outputs. Both counts are positive
to exclude empty tuples, which Lean would otherwise allow. A state assigns a bit to each
gate output. A total state pairs an input assignment with such a state. Each gate has
one Boolean excitation on total states. The two constructors of `Wire n m` distinguish
the input and state variables. The relation `BinaryGateNetwork.edges` records exactly
which variables affect each excitation, with no acyclicity condition.

Source: [J. Brzozowski and M. Gheorghiu, *Simulation of Gate Circuits in the Algebra
of Transients* (§2, Definition 1 and paragraphs after Example 1, authors' PDF pp. 1–2,
and §3 for the binary domain)][brzozowski2003simulation] (not read; unverified). -/
structure BinaryGateNetwork (n m : ℕ) where
  /-- There is at least one input. -/
  inputs_pos : 0 < n
  /-- There is at least one gate output. -/
  gates_pos : 0 < m
  /-- The value requested by each gate at a given total state. -/
  excitation : Fin m → (Fin n → Bool) × (Fin m → Bool) → Bool

namespace BinaryGateNetwork

variable {n m : ℕ} (N : BinaryGateNetwork n m)

/-- The edges run from input or state variables to gate outputs. An edge into gate
`i` exists exactly when flipping the source bit can change its excitation.
`IsBoolFunNondegenerateOn` tests the input vector with the state held fixed, or the
state vector with the input held fixed.

Source: [J. Brzozowski and M. Gheorghiu, *Simulation of Gate Circuits in the Algebra
of Transients* (§2, Definition 1 and paragraphs after Example 1, authors' PDF pp. 1–2,
and §3 for the binary domain)][brzozowski2003simulation] (not read; unverified). -/
def edges : SetRel (Wire n m) (Fin m) :=
  {p | Wire.elim
    (fun j => ∃ b, IsBoolFunNondegenerateOn (fun a => N.excitation p.2 (a, b)) j)
    (fun j => ∃ a, IsBoolFunNondegenerateOn (fun b => N.excitation p.2 (a, b)) j) p.1}

private theorem nondegenerate_iff {k : ℕ} (f : (Fin k → Bool) → Bool) (i : Fin k) :
    IsBoolFunNondegenerateOn f i ↔
      ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x, Function.update x i (!x i), fun _ hj => (Function.update_of_ne hj _ _).symm, h⟩
  · rintro ⟨x, y, ha, h⟩
    have hne : x i ≠ y i := by
      intro he
      exact h (congrArg f (funext fun j => if hj : j = i then hj ▸ he else ha j hj))
    have e : Function.update x i (!x i) = y :=
      Function.update_eq_iff.mpr ⟨(Bool.eq_not_iff.mpr hne.symm).symm, ha⟩
    exact ⟨x, by rwa [e]⟩

/-- An edge from `w` to gate `i` is witnessed by two total states that agree at
every wire other than `w` and give different excitations at gate `i`. -/
theorem mem_edges_iff (w : Wire n m) (i : Fin m) :
    (w, i) ∈ N.edges ↔ ∃ x y : (Fin n → Bool) × (Fin m → Bool),
      (∀ v, v ≠ w → Wire.elim x.1 x.2 v = Wire.elim y.1 y.2 v) ∧
      N.excitation i x ≠ N.excitation i y := by
  cases w with
  | input j =>
    simp only [edges, Set.mem_ofPred_eq, Wire.elim_input, nondegenerate_iff]
    constructor
    · rintro ⟨b, a, c, h, he⟩
      refine ⟨(a, b), (c, b), ?_, he⟩
      rintro (k | k) hk
      · exact h k (fun e => hk (congrArg Wire.input e))
      · rfl
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩, h, he⟩
      have : b = d := funext fun k => h (.gate k) (by simp)
      subst d
      exact ⟨b, a, c, fun k hk => h (.input k) (by simp [hk]), he⟩
  | gate j =>
    simp only [edges, Set.mem_ofPred_eq, Wire.elim_gate, nondegenerate_iff]
    constructor
    · rintro ⟨a, b, d, h, he⟩
      refine ⟨(a, b), (a, d), ?_, he⟩
      rintro (k | k) hk
      · rfl
      · exact h k (fun e => hk (congrArg Wire.gate e))
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩, h, he⟩
      have : a = c := funext fun k => h (.input k) (by simp)
      subst c
      exact ⟨a, b, d, fun k hk => h (.gate k) (by simp [hk]), he⟩

/-- The value requested at a gate depends only on the values of its incoming
wires, even when several other wires change together. -/
theorem dependsOn_incoming (i : Fin m) :
    DependsOn (fun x : Wire n m → Bool => N.excitation i (x ∘ Wire.input, x ∘ Wire.gate))
      {w | (w, i) ∈ N.edges} := by
  intro x y h
  let f := fun z : Wire n m → Bool => N.excitation i (z ∘ Wire.input, z ∘ Wire.gate)
  suffices ∀ s : Finset (Wire n m), f (s.piecewise x y) = f y by
    simpa only [Finset.piecewise_univ] using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert w s hw ih =>
    refine Eq.trans ?_ ih
    by_contra he
    have hedge : (w, i) ∈ N.edges := by
      let u := (insert w s).piecewise x y
      let v := s.piecewise x y
      refine (N.mem_edges_iff w i).mpr
        ⟨(u ∘ Wire.input, u ∘ Wire.gate), (v ∘ Wire.input, v ∘ Wire.gate), ?_, he⟩
      rintro (j | j) hj <;> exact Finset.piecewise_insert_of_ne _ _ _ hj
    have e : x w = s.piecewise x y w := by
      rw [Finset.piecewise_eq_of_notMem _ _ _ hw]
      exact h w hedge
    rw [Finset.piecewise_insert, e, Function.update_eq_self] at he
    exact he rfl

/-- The unstable variables in total state `x = (a,b)` are the gates whose current
outputs disagree with their excitations at that same input and state.

Source: [J. Brzozowski and M. Gheorghiu, *Simulation of Gate Circuits in the Algebra
of Transients* (§2, Definition 1 and paragraphs after Example 1, authors' PDF pp. 1–2,
and §3 for the binary domain)][brzozowski2003simulation] (not read; unverified). -/
def unstable (x : (Fin n → Bool) × (Fin m → Bool)) : Set (Fin m) :=
  {i | x.2 i ≠ N.excitation i x}

/-- A total state is stable when its unstable set is empty.

Source: [J. Brzozowski and M. Gheorghiu, *Simulation of Gate Circuits in the Algebra
of Transients* (§2, Definition 1 and paragraphs after Example 1, authors' PDF pp. 1–2,
and §3 for the binary domain)][brzozowski2003simulation] (not read; unverified). -/
def Stable (x : (Fin n → Bool) × (Fin m → Bool)) : Prop :=
  N.unstable x = ∅

/-- With input `a` fixed, stability of `(a,b)` is equivalent to `b` being a fixed
point of simultaneous evaluation of the gate excitations. -/
theorem stable_iff_isFixedPt (a : Fin n → Bool) (b : Fin m → Bool) :
    N.Stable (a, b) ↔ Function.IsFixedPt (fun c i => N.excitation i (a, c)) b := by
  rw [Stable, Set.eq_empty_iff_forall_notMem, Function.IsFixedPt, eq_comm]
  simp only [unstable, Set.mem_ofPred_eq, ne_eq, not_not, funext_iff]

end BinaryGateNetwork

end Cslib.Circuits
