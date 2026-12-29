/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # The loop-or-cycle variable component -/

@[expose] public section

namespace VariableRing

/-- **Successor selected by a marked-arc mask.**
At vertex $i$ a true bit follows the given cyclic successor; a false bit selects the loop.
The two choices are arcs, not merely destinations, so both choices exist even on a singleton.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, proof of Theorem 9.8, pp. 176–177, Figure 9.3,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The forward arcs and the loops are the
two alternatives in the variable component. -/
def destination {V : Type*} (σ : Equiv.Perm V) (mask : V → Bool) (i : V) : V :=
  if mask i then σ i else i

private theorem advance {V} (σ : Equiv.Perm V) (m : V → Bool)
    (inj : Function.Injective (destination σ m)) (i : V) (hi : m i = true) : m (σ i) = true := by
  by_contra h
  have h' : m (σ i) = false := by simpa using h
  have e : i = σ i := inj (by simp [destination,hi,h'])
  exact h (e ▸ hi)

/-- **On a one-orbit ring, only constant masks give an injective successor map.**
Let $σ$ be a permutation of a type $V$ (not necessarily finite) whose iterates carry each vertex
to every vertex. For a mask $m : V → \mathrm{Bool}$, the map `destination σ m` is injective
exactly when the bits of $m$ are all false or all true. `diagram_covers` applies this to the
variable component.

Source: used for the variable gadget of S. Arora and B. Barak, Computational Complexity:
A Modern Approach, 8 January 2007 draft, proof of Theorem 9.8, pp. 176–177, Figure 9.3,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The cited passage states no such criterion; this one-orbit criterion is this module's own. -/
theorem cover_iff {V : Type*} (σ : Equiv.Perm V)
    (orbit : ∀ i j : V, ∃ k : Nat, σ^[k] i = j) (m : V → Bool) :
    Function.Injective (destination σ m) ↔ (∀ i, m i = false) ∨ (∀ i, m i = true) := by
  constructor
  · intro inj
    by_cases allzero : ∀ i, m i = false
    · exact Or.inl allzero
    · push Not at allzero
      obtain ⟨v,hv⟩ := allzero
      have h1 : m v = true := by simpa using hv
      right; intro w
      obtain ⟨k,rfl⟩ := orbit v w
      induction k with
      | zero => exact h1
      | succ k ih => rw [Function.iterate_succ_apply']; exact advance σ m inj _ ih
  · rintro (z | o)
    · intro x y e; simpa [destination,z] using e
    · intro x y e; apply σ.injective; simpa [destination,o] using e

private theorem orbit_fin (n : Nat) (i j : Fin (n + 1)) :
    ∃ k : Nat, (finRotate (n + 1))^[k] i = j := by
  refine ⟨(j-i).val,?_⟩
  rw [← finCycle_eq_finRotate_iterate (k := j-i),finCycle_apply]; abel

/-- **Mask inventory for a ring of any positive size.**
Index $n+1$ vertices cyclically by `finRotate`, allowing $n=0$. The masks for which the
successor map `destination (finRotate (n + 1)) m` is injective are exactly the all-false mask
and the all-true mask.

Source: used for the variable gadget of S. Arora and B. Barak, Computational Complexity:
A Modern Approach, 8 January 2007 draft, proof of Theorem 9.8, pp. 176–177, Figure 9.3,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The cited passage states no such inventory; this statement on the contracted ring is this
module's own. -/
theorem masks (n : Nat) :
    (Finset.univ.filter fun m : Fin (n + 1) → Bool =>
      Function.Injective (destination (finRotate (n + 1)) m)) =
      {fun _ => false, fun _ => true} := by
  ext m
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_singleton,cover_iff _ (orbit_fin n)]
  simp only [funext_iff]

private def target {n : Nat} (j : Fin (n + 1)) : Option (Fin (n + 1)) :=
  if j = 0 then none else some j

private theorem target_inj (n : Nat) : Function.Injective (@target n) := by
  intro i j e
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [target]

/-- **Restore the two endpoints and the forced return arc of the variable component.**
There are $n$ interior vertices and two endpoints. The right endpoint (none) always returns
straight to the left (index zero). At the left endpoint a false bit chooses the direct arc
to the right; a true bit takes the first chain arc. Each interior vertex either stays at its
loop or continues down the chain. The last forward arc reaches the right endpoint.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, proof of Theorem 9.8, pp. 176–177, Figure 9.3,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the uncontracted directed
diagram; bits distinguish parallel arcs. -/
@[no_expose] def edgeMap (n : Nat) (m : Fin (n + 1) → Bool) :
    Option (Fin (n + 1)) → Option (Fin (n + 1))
  | none => some 0
  | some i => target (destination (finRotate (n + 1)) m i)

/-- **The two cycle covers of the variable component before contraction.**
For every number $n$ of interior vertices, choose at each of the $n+1$ decision vertices
either the forward arc (bit true) or the alternative (bit false: the loop, or the false edge
at the left endpoint). The resulting successor map `edgeMap n m` is a bijection exactly when
all bits are false or all bits are true.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, proof of Theorem 9.8, pp. 176–177, Figure 9.3,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The proof contracts the forced return
and transfers injectivity in both directions. -/
theorem diagram_covers (n : Nat) (m : Fin (n + 1) → Bool) :
    Function.Bijective (edgeMap n m) ↔ (∀ i, m i = false) ∨ (∀ i, m i = true) := by
  rw [← cover_iff _ (orbit_fin n), ← Finite.injective_iff_bijective]
  constructor
  · intro h i j e
    have eq : edgeMap n m (some i) = edgeMap n m (some j) := congrArg target e
    exact Option.some.inj (h eq)
  · intro h x y e
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j =>
        have hn : target (destination (finRotate (n + 1)) m j) ≠ some 0 := by simp [target]
        exact (hn e.symm).elim
    | some i =>
      cases y with
      | none => simp [edgeMap,target] at e
      | some j => exact congrArg some (h (target_inj n e))

end VariableRing
