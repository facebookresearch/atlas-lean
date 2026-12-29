/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-!
# Alternation along disjoint walks

A pair of edges has an endpoint equation in characteristic two. Sum over a walk
in each coordinate. The two contributions of each internal vertex cancel.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

variable {V : Type*} {G : SimpleGraph V} {a b c d : V}

@[expose] public section

/-- Parity of the four comparisons between two endpoint pairs, with comparison function
`B`. For disjoint endpoints ordered by a strict total order this detects interleaving. -/
def alternation (B : V → V → ZMod 2) (a b c d : V) : ZMod 2 :=
  B a c + B a d + (B b c + B b d)

/-- Sum of edge functions along an oriented walk, evaluated at a vertex. -/
def walkPotential (A : V → V → V → ZMod 2) {a b : V} : G.Walk a b → V → ZMod 2
  | .nil, _ => 0
  | .cons (u := u) (v := v) _ p, z => A u v z + walkPotential A p z

end

private theorem telescope (A : V → V → V → ZMod 2) (p : G.Walk a b) (x y : V)
    (f : V → ZMod 2) (h : ∀ u v, G.Adj u v → u ∈ p.support → v ∈ p.support →
      A u v x + A u v y = f u + f v) :
    walkPotential A p x + walkPotential A p y = f a + f b := by
  induction p with
  | nil => simp [walkPotential, CharTwo.add_self_eq_zero]
  | @cons u v w huv p ih =>
    rw [walkPotential, walkPotential, add_add_add_comm, h u v huv (by simp) (by simp),
      ih (fun i j hij hi hj => h i j hij (by simp [hi]) (by simp [hj])),
      ← add_assoc, CharTwo.add_cancel_right]

/-- If the two edge functions on each pair of disjoint edges sum at the opposite
endpoints to the four comparisons, the same equation holds for the accumulated
functions on any two walks with disjoint supports. -/
public theorem walkPotential_add (A : V → V → V → ZMod 2) (B : V → V → ZMod 2)
    (h : ∀ u v x y, G.Adj u v → G.Adj x y → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      A u v x + A u v y + (A x y u + A x y v) = alternation B u v x y)
    (p : G.Walk a b) (q : G.Walk c d) (hpq : p.support.Disjoint q.support) :
    walkPotential A p c + walkPotential A p d + (walkPotential A q a + walkPotential A q b) =
      alternation B a b c d := by
  have hn := List.disjoint_iff_ne.mp hpq
  let f := fun v => B v c + B v d + walkPotential A q v
  have ht : ∀ u v, G.Adj u v → u ∈ p.support → v ∈ p.support →
      A u v c + A u v d = f u + f v := by
    intro u v huv hu hv
    have aux := telescope A q u v (fun x => B u x + B v x + A u v x) (by
      intro x y hxy hx hy
      have he := h u v x y huv hxy (hn _ hu _ hx) (hn _ hu _ hy) (hn _ hv _ hx) (hn _ hv _ hy)
      rw [add_add_add_comm, add_add_add_comm (B u x), ← alternation, ← he,
        add_comm (A u v x + A u v y + _),
        CharTwo.add_cancel_left])
    unfold f
    rw [add_add_add_comm, aux, add_add_add_comm (B u c + B v c),
      add_add_add_comm (B u c) (B v c), CharTwo.add_cancel_left]
  rw [telescope A p c d f ht]
  unfold f alternation
  rw [add_add_add_comm (B a c + B a d), CharTwo.add_cancel_right]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
