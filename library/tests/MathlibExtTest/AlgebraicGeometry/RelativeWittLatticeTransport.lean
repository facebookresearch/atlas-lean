/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RelativeWittLatticeTransport

/-! # Coordinates, scalar extension and the zero bound for unramified Witt lattices -/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittUnramifiedNormalization
open MathlibExt.LinearAlgebra.LocalizedLattices (IsBoundedBy boundedZero_eq standard)
open WantedExt.AlgebraicGeometry.RelativeWittSourceComparisons

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
  (perfect : Function.Bijective (fun x : k ↦ x ^ p)) {n : ℕ}
  (D : ScalarExtension p k (WittVector p k) (p : WittVector p k) n)
  {R S : PerfectAlgebra p k}

example (L : Lattice p k (WittVector p k) (p : WittVector p k) R n)
    (v : Fin n → Rational p k (WittVector p k) (p : WittVector p k) R) :
    (fun i ↦ rationalEquiv p k R (v i)) ∈
      ((unramifiedLatticeTransport p k perfect n D).lattice R L).module ↔ v ∈ L.module := by
  rw [(unramifiedLatticeTransport p k perfect n D).coordinates]
  constructor
  · rintro ⟨x, hx⟩
    have he : v = x.val := funext fun i ↦ (rationalEquiv p k R).injective (congrFun hx i)
    exact he.symm ▸ x.property
  · exact fun hv ↦ ⟨⟨v, hv⟩, rfl⟩

example (f : R ⟶ S) (L : WittLattice p k R n) :
    (((unramifiedLatticeTransport p k perfect n D).functor.map f (ULift.up L)).down).module =
      directCoordinateSpan p k f L := by
  let E := unramifiedLatticeTransport p k perfect n D
  change (E.lattice S (D.map f ((E.lattice R).symm L))).module = _
  rw [E.base_change_image, Equiv.apply_symm_apply]

example (L : Lattice p k (WittVector p k) (p : WittVector p k) R n)
    (h : IsBoundedBy _ _ _ L 0) :
    ((unramifiedLatticeTransport p k perfect n D).lattice R L).module =
      standard (WittVector p R.obj) (p : WittVector p R.obj) n :=
  boundedZero_eq _ _ _ _ ((unramifiedLatticeTransport p k perfect n D).bounds R L 0 |>.mp h)

#print axioms unramifiedLatticeTransport
