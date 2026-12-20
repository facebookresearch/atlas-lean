/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CSP.GeneralizedArcConsistency

/-! # Generalized arc consistency: supports, pruning and wipe-outs -/

namespace Cslib.Algorithms.Lean.ArcConsistency.Tests

-- The only allowed ordered pair is (false, true).
private def rises (a b : Bool) := !a && b

private def pinned (i : Bool) : Finset Bool := {i}

example : IsGAC (fun t => rises (t false) (t true) = true) pinned := by
  apply (is_gac_binary_iff rises pinned).mpr
  unfold ArcConsistent
  decide

-- Reading the *same* relation in both directions loses the legitimate reverse support.
example : ¬ ArcConsistent { binaryArcs rises with allowed := fun _ _ => rises }
    pinned (true, false) := by
  unfold ArcConsistent
  decide

-- With an extra unsupported value on the right, checking just the forward arc is insufficient.
private def extraRight (i : Bool) : Finset Bool := if i then Finset.univ else {false}

example : ArcConsistent (binaryArcs rises) extraRight (false, true) ∧
    ¬ IsGAC (fun t => rises (t false) (t true) = true) extraRight := by
  rw [is_gac_binary_iff]
  unfold ArcConsistent
  decide

-- Fixing the first two parity bits to zero forces the third to zero.
private abbrev evenParity (t : Fin 3 → Bool) : Prop :=
  (t 0 ^^ t 1) = t 2

private def firstTwoZero (i : Fin 3) : Finset Bool := if i = 2 then Finset.univ else {false}

example : ∀ i, gacClosure evenParity firstTwoZero i = {false} := by decide

private def missingRight (i : Bool) : Finset Bool := if i then ∅ else {false}

-- The left value has no support. Projection empties even its initially nonempty domain.
example : ¬ IsGAC (fun t => rises (t false) (t true) = true) missingRight ∧
    ∀ i, gacClosure (fun t => rises (t false) (t true) = true) missingRight i = ∅ := by
  constructor
  · unfold IsGAC HasSupport
    decide
  · decide

-- A unary constraint on the left must ignore the empty domain on its right.
private def onlyLeft : ScopedConstraint (fun _ : Bool => Bool) where
  scope := {false}
  scope_nonempty := Finset.singleton_nonempty _
  allows t := t ⟨false, Finset.mem_singleton_self _⟩ = false

example : NetworkGAC [onlyLeft] missingRight := by
  intro c hc
  obtain rfl : c = onlyLeft := List.mem_singleton.mp hc
  intro i v hv
  have hi : i.val = false := Finset.mem_singleton.mp i.property
  have hv' : v = false := by simpa [hi, missingRight] using hv
  refine ⟨fun _ => false, ?_, rfl, hv'.symm⟩
  intro j
  have hj : j.val = false := Finset.mem_singleton.mp j.property
  simp [hj, missingRight]

-- At total wipe-out GAC is vacuous, but no tuple survives.
example : IsGAC evenParity (fun _ => ∅) ∧ allowedTuples evenParity (fun _ => ∅) = ∅ := by
  constructor
  · intro i v hv
    exact (Finset.notMem_empty _ hv).elim
  · decide

-- A network can require equality and disequality of the very same variables.
private def pairConstraint (R : Bool → Bool → Prop) : ScopedConstraint (fun _ : Bool => Bool) where
  scope := Finset.univ
  scope_nonempty := ⟨false, Finset.mem_univ _⟩
  allows t := R (t ⟨false, Finset.mem_univ _⟩) (t ⟨true, Finset.mem_univ _⟩)

private def conflicting := [pairConstraint (· = ·), pairConstraint (· ≠ ·)]

example : NetworkGAC conflicting (fun _ => Finset.univ) ∧
    ¬ ∃ a : Bool → Bool, ∀ c ∈ conflicting, c.allows (fun i => a i.val) := by
  constructor
  · simp only [NetworkGAC, conflicting, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    simp only [IsGAC, HasSupport, pairConstraint, Finset.mem_univ, forall_const]
    decide
  · rintro ⟨a, h⟩
    have heq : a false = a true := h (pairConstraint (· = ·)) (by simp [conflicting])
    have hne : a false ≠ a true := h (pairConstraint (· ≠ ·)) (by simp [conflicting])
    exact hne heq

-- Different coordinates can have different, even infinite, ambient value types.
private abbrev valueType : Bool → Type
  | false => Nat
  | true => Bool

private instance (i : Bool) : DecidableEq (valueType i) := by
  cases i
  · exact inferInstanceAs (DecidableEq Nat)
  · exact inferInstanceAs (DecidableEq Bool)

private def mixedDomains : (i : Bool) → Finset (valueType i)
  | false => ({7, 9} : Finset Nat)
  | true => ({false} : Finset Bool)

private abbrev mixedRelation (t : (i : Bool) → valueType i) : Prop :=
  (t false : Nat) = (if t true = true then 9 else 7)

example : gacClosure mixedRelation mixedDomains false = ({7} : Finset Nat) ∧
    gacClosure mixedRelation mixedDomains true = ({false} : Finset Bool) := by decide

-- Use the headline, not the component lemmas, on the same heterogeneous closure we computed.
example : IsGreatest {E | E ≤ mixedDomains ∧ IsGAC mixedRelation E}
    (gacClosure mixedRelation mixedDomains) :=
  ((gac_closure_spec mixedRelation mixedDomains).1 _).mpr rfl

example (n : Nat) : n ∈ gacClosure mixedRelation mixedDomains false ↔
    HasSupport mixedRelation mixedDomains false n :=
  (gac_closure_spec mixedRelation mixedDomains).2.1 false n

-- Generic clients keep their own decisions and may project either clause independently.
section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, DecidableEq (V i)] (C : ((i : ι) → V i) → Prop) [DecidablePred C]
    (D : (i : ι) → Finset (V i))

example : IsGreatest {E | E ≤ D ∧ IsGAC C E} (gacClosure C D) :=
  ((gac_closure_spec C D).1 _).mpr rfl

example (i : ι) (v : V i) : v ∈ gacClosure C D i ↔ HasSupport C D i v :=
  (gac_closure_spec C D).2.1 i v

end

-- An arbitrary predicate still has a unique greatest GAC subdomain: the mathematical claim
-- needs no equality, finiteness, or decision assumptions on the ambient value types.
example {ι : Type*} [Fintype ι] [Nonempty ι] {V : ι → Type*}
    (C : ((i : ι) → V i) → Prop) (D : (i : ι) → Finset (V i)) :
    ∃! E, IsGreatest {F | F ≤ D ∧ IsGAC C F} E := by
  classical
  have h := (gac_closure_spec C D).1
  exact ⟨_, (h _).mpr rfl, fun E hE => (h E).mp hE⟩

end Cslib.Algorithms.Lean.ArcConsistency.Tests
