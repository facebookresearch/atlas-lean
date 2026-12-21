/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Cochains on ordered polygon triangles

The endpoint and face tables are supplied by each polygon. The construction below does not
require its attaching word, its choice of cohomology coordinates, or a fixed coefficient ring.

## References

* A. Hatcher, *Algebraic Topology*, the author’s online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  pp. 206–207 for the front-edge/back-edge cochain formula.
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicTopology.OrderedPolygonCochains

variable {V E T : Type} (R : Type) [AddCommGroup R]

-- For each edge list its terminal and initial vertex, in face order.
@[expose] def dZero (b a : E → V) : (V → R) →+ (E → R) where
  toFun v e := v (b e) - v (a e)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp; abel

@[simp] theorem dZero_apply (b a : E → V) (u : V → R) (e : E) :
    dZero R b a u e = u (b e) - u (a e) := rfl

-- The three faces, in order, are the back, long and front edges.
@[expose] def dOne (s : T → Fin 3 → E) : (E → R) →+ (T → R) where
  toFun w t := w (s t 0) - w (s t 1) + w (s t 2)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp; abel

@[simp] theorem dOne_apply (s : T → Fin 3 → E) (w : E → R) (t : T) :
    dOne R s w t = w (s t 0) - w (s t 1) + w (s t 2) := rfl

@[expose] def complex (b a : E → V) (s : T → Fin 3 → E)
    (middle : ∀ t, a (s t 0) = b (s t 2)) (last : ∀ t, b (s t 0) = b (s t 1))
    (first : ∀ t, a (s t 1) = a (s t 2)) : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom (dZero R b a)) (AddCommGrpCat.ofHom (dOne R s)) (by
    apply ConcreteCategory.ext_apply; intro u; funext t
    change (u (b (s t 0)) - u (a (s t 0))) - (u (b (s t 1)) - u (a (s t 1))) +
      (u (b (s t 2)) - u (a (s t 2))) = 0
    rw [middle, last, first]; abel)

@[expose] def frontBack {S : Type*} [Mul S] (s : T → Fin 3 → E) (u v : E → S) (t : T) :=
  u (s t 2) * v (s t 0)

-- Descend the cochain cup itself using its proven coordinate formula.
@[expose] def descend {A B C : Type*} [AddCommGroup A] (N : AddSubgroup A)
    (pair : A → A → B) (coord : B → C) (inj : Function.Injective coord)
    (formula : (A ⧸ N) → (A ⧸ N) → C)
    (eqn : ∀ u v, coord (pair u v) = formula (QuotientAddGroup.mk u) (QuotientAddGroup.mk v))
    (a b : A ⧸ N) : B :=
  Quotient.liftOn₂' a b pair (by
    intro u v u' v' hu hv
    exact inj <| (eqn u v).trans <|
      (congrArg₂ formula (Quotient.sound' hu) (Quotient.sound' hv)).trans (eqn u' v').symm)

end AlgebraicTopology.OrderedPolygonCochains
