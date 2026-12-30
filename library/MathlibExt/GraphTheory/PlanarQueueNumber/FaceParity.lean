/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Sym.Sym2
public import MathlibExt.Combinatorics.Sperner

/-! # Tricolored faces detected by a mod-two boundary chain -/

namespace PlanarQueueNumber

open MathlibExt.Combinatorics.Sperner

/-- **Triangle boundary modulo two.** The unoriented edge boundary of a triangle, with
coefficients modulo two. -/
@[expose] public noncomputable def triangleBoundary {V : Type*} (a b c : V) : Sym2 V →₀ ZMod 2 :=
  Finsupp.single s(a, b) 1 + Finsupp.single s(b, c) 1 + Finsupp.single s(c, a) 1

private def mark (e : Sym2 (Fin 3)) : ZMod 2 := if e = s(0, 1) then 1 else 0

private theorem mark_sum_zero (a b c : Fin 3) (h : ¬ IsRainbow a b c) :
    mark s(a, b) + mark s(b, c) + mark s(c, a) = 0 := by
  revert a b c
  decide

/-- **Tricolored triangle from boundary parity.** If the sum of triangle boundaries is the edge
chain of $E$ modulo two, and exactly one edge of $E$ has colors zero and one, then some triangle
has all three colors. -/
public theorem exists_rainbow_of_boundary {V T : Type*} (S : Finset T) (E : Finset (Sym2 V))
    (a b c : T → V) (color : V → Fin 3)
    (hbd : ∑ t ∈ S, triangleBoundary (a t) (b t) (c t) = ∑ e ∈ E, Finsupp.single e 1)
    (hdoor : ∃! e : Sym2 V, e ∈ E ∧ e.map color = s(0, 1)) :
    ∃ t ∈ S, IsRainbow (color (a t)) (color (b t)) (color (c t)) := by
  classical
  let parity : (Sym2 V →₀ ZMod 2) →+ ZMod 2 :=
    Finsupp.liftAddHom fun e => AddMonoidHom.mulRight (mark (e.map color))
  have basis (e : Sym2 V) : parity (Finsupp.single e 1) = mark (e.map color) := by
    simp [parity]
  have h := congrArg parity hbd
  simp only [map_sum, triangleBoundary, map_add, basis, Sym2.map_mk] at h
  obtain ⟨e, ⟨he, hm⟩, hu⟩ := hdoor
  have hone : ∑ i ∈ E, mark (i.map color) = 1 := by
    rw [Finset.sum_eq_single_of_mem e he, hm]
    · decide
    · intro i hi hie
      exact ite_eq_right (fun hm' => hie (hu i ⟨hi, hm'⟩))
  by_contra! hn
  have hz := Finset.sum_eq_zero (s := S) fun t ht =>
    mark_sum_zero (color (a t)) (color (b t)) (color (c t)) (hn t ht)
  exact zero_ne_one (hz.symm.trans (h.trans hone))

end PlanarQueueNumber
