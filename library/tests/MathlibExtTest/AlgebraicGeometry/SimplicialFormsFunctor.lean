/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SimplicialFormsFunctor

/-!
# Tests for the functor of differential forms on simplicial algebras
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialFormsFunctor
open scoped KaehlerDifferential

universe u

variable {k : Type u} [CommRing k] {B C : Type u} [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C]

-- Pushforward sends `b db'` to `f(b) df(b')`.
example (f : B →ₐ[k] C) (b b' : B) :
    formsMap 1 f (b • exteriorPower.ιMulti B 1 fun _ => KaehlerDifferential.D k B b') =
      f b • exteriorPower.ιMulti C 1 fun _ => KaehlerDifferential.D k C (f b') :=
  formsMap_gen 1 f ![b, b']

-- On functions, the forms of degree zero, it is the algebra map.
example (f : B →ₐ[k] C) (b : B) :
    exteriorPower.zeroEquiv C (Ω[C⁄k]) (formsMap 0 f (b • exteriorPower.ιMulti B 0 Fin.elim0)) =
      f b := by
  have h : (fun i => KaehlerDifferential.D k B ((fun _ => b : Fin 1 → B) i.succ)) =
      (Fin.elim0 : Fin 0 → Ω[B⁄k]) := funext fun i => i.elim0
  have h₁ := formsMap_gen 0 f fun _ => b
  rw [gen, gen, h] at h₁
  rw [h₁, map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

-- An algebra isomorphism induces an isomorphism on forms of every degree.
example (p : ℕ) {A A' : CommAlgCat.{u} k} (e : A ≅ A') : IsIso ((formsFunctor k p).map e.hom) :=
  inferInstance
