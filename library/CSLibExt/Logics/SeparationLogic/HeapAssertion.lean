/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.SeparationPrecondition

/-!
# Separating implication on finite heaps

This models the ATLAS page *Separating implication* in *Separating implication and small axioms*.
Unlike the natural-number stores of `Cslib.IMP`, stores here can hold negative integers.
The types of heap addresses and stored values are independent of the type of variables.
Expressions are represented by their denotations on stores.

## References

The ATLAS page credits [J. C. Reynolds, *Separation Logic: A Logic for Shared Mutable Data
Structures* (§§2–3)][reynolds2002separation] (not read; unverified).
-/

@[expose] public section

namespace Cslib.SeparationLogic

/-- A heap assertion is a predicate of a store assigning integers to variables and a finite
partial map from addresses to values. -/
abbrev HeapAssertion (Var Addr Value : Type*) :=
  (Var → Int) → Finmap (fun _ : Addr => Value) → Prop

namespace HeapAssertion

variable {Var Addr Value : Type*}

/-- An assertion is valid when it holds for every store and every heap. -/
def Valid (P : HeapAssertion Var Addr Value) : Prop := ∀ s h, P s h

/-- The empty-heap assertion holds precisely on the empty map, independently of the store. -/
def emp : HeapAssertion Var Addr Value := fun _ h => h = ∅

/-- The points-to assertion for expressions $e$ and $v$ holds at store $s$ precisely when the
heap consists of the single binding of address $e(s)$ to value $v(s)$. -/
def pointsTo (e : (Var → Int) → Addr) (v : (Var → Int) → Value) : HeapAssertion Var Addr Value :=
  fun s h => h = Finmap.singleton (e s) (v s)

variable [DecidableEq Addr]

/-- Separating conjunction holds when the heap splits into two maps with disjoint domains,
one satisfying the first assertion and the other the second, both at the original store. -/
def star (P Q : HeapAssertion Var Addr Value) : HeapAssertion Var Addr Value :=
  fun s h => ∃ h₀ h₁, Finmap.Disjoint h₀ h₁ ∧ h = h₀ ∪ h₁ ∧ P s h₀ ∧ Q s h₁

/-- **Separating implication.** For assertions $P$ and $Q$ on integer stores and finite heaps,
$P \mathrel{-\!\!\ast} Q$ holds at $(s,h)$ if and only if every heap $k$ disjoint from $h$
that satisfies $P$ at $s$ makes $Q$ hold at $(s,h \cup k)$. If no such $k$ exists, the
implication holds. -/
def wand (P Q : HeapAssertion Var Addr Value) : HeapAssertion Var Addr Value :=
  fun s h => ∀ k, Finmap.Disjoint k h → P s k → Q s (h ∪ k)

/-- If $P$ holds and the cell at $e(s)$ contains $v(s)$, erasing that cell leaves a heap
satisfying the separating implication from $e \mapsto v$ to $P$ at the same store. -/
theorem wand_pointsTo_erase {P : HeapAssertion Var Addr Value} {s : Var → Int}
    {h : Finmap (fun _ : Addr => Value)} {e : (Var → Int) → Addr} {v : (Var → Int) → Value}
    (hp : P s h) (hcell : h.lookup (e s) = some (v s)) :
    wand (pointsTo e v) P s (h.erase (e s)) := by
  intro k _ hk
  change k = Finmap.singleton (e s) (v s) at hk
  rw [hk, Finmap.erase_union_singleton _ _ _ hcell]
  exact hp

/-- With natural-number variables, addresses and heap values, restricting the store to
nonnegative integers by casting the values of an IMP store commutes with separating
implication. -/
theorem wand_ofNat_iff (P Q : HeapAssertion Nat Nat Nat) (s : IMP.State) (h : IMP.Heap) :
    wand P Q (fun x => Int.ofNat (s x)) h ↔
      IMP.HAssertion.wand (fun t => P (fun x => Int.ofNat (t x)))
        (fun t => Q (fun x => Int.ofNat (t x))) s h := by
  constructor
  · intro hw k hd hp
    exact hw k (IMP.Heap.Disjoint.symm hd) hp
  · intro hw k hd hp
    exact hw k (Finmap.Disjoint.symm k h hd) hp

end HeapAssertion

end Cslib.SeparationLogic
