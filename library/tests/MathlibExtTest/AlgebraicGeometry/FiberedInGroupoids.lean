/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.FiberedInGroupoids

@[expose] public section

open CategoryTheory Functor

open WantedExt.AlgebraicGeometry.FiberedInGroupoids

universe uC vC uS vS

/-- The statement of the page. -/
private theorem exactSource (C : Type uC) (S : Type uS) [Category.{vC} C] [Category.{vS} S]
    (p : S ⥤ C) :
    List.TFAE [
      ((∀ (U V : C) (f : V ⟶ U) (x : p.Fiber U),
          ∃ (y : S) (φ : y ⟶ x.val), p.IsHomLift f φ) ∧
        ∀ (x y z : S) (φ : y ⟶ x) (ψ : z ⟶ x) (h : p.obj y ⟶ p.obj z),
          h ≫ p.map ψ = p.map φ →
            ∃! χ : y ⟶ z, p.map χ = h ∧ χ ≫ ψ = φ),
      (p.IsFibered ∧ ∀ (x y : S) (φ : x ⟶ y), p.IsStronglyCartesian (p.map φ) φ),
      (p.IsFibered ∧ ∀ U : C, IsGroupoid (p.Fiber U))] :=
  characterization C S p

/-- In a fibered category with groupoid fibers, every arrow is strongly cartesian. -/
private theorem isStronglyCartesian_of_groupoid_fibers {C : Type uC} {S : Type uS}
    [Category.{vC} C] [Category.{vS} S] (p : S ⥤ C) (hfib : p.IsFibered)
    (hgr : ∀ U : C, IsGroupoid (p.Fiber U)) {x y : S} (φ : x ⟶ y) :
    p.IsStronglyCartesian (p.map φ) φ := by
  have h := (characterization C S p).out 3 2
  exact (h.1 ⟨hfib, hgr⟩).2 x y φ
