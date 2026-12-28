/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Order.PiLex

/-!
# Combining order-preserving actions lexicographically

A coordinate separating a pair still separates it after taking the diagonal action. Unlike the
pointwise order, the lexicographic order on finitely many linearly ordered coordinates is linear.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

variable {ι : Type*} [LinearOrder ι] {X : ι → Type*} [∀ i, LinearOrder (X i)]

/-- A family of coordinate order automorphisms acts on the lexicographic product. The first
coordinate witnessing a strict inequality still witnesses it after applying the family. -/
@[expose] public def lexAut (e : ∀ i, X i ≃o X i) : Lex (∀ i, X i) ≃o Lex (∀ i, X i) :=
  OrderIso.ofRelIsoLT
    { toEquiv := Equiv.piCongrRight (fun i ↦ (e i).toEquiv)
      map_rel_iff' := by
        intro x y
        constructor
        · rintro ⟨i, h, hi⟩
          exact ⟨i, fun j hj ↦ (e j).injective (h j hj), (e i).lt_iff_lt.mp hi⟩
        · rintro ⟨i, h, hi⟩
          exact ⟨i, fun j hj ↦ congrArg (e j) (h j hj), (e i).strictMono hi⟩ }

variable {S : Type*} [Monoid S]

/-- Act on a lexicographic product by acting on each coordinate. Taking `S = Gᵐᵒᵖ` gives a
right action of `G`. -/
@[expose] public def lexAction (σ : ∀ i, S →* X i ≃o X i) :
    S →* (Lex (∀ i, X i) ≃o Lex (∀ i, X i)) where
  toFun s := lexAut (fun i ↦ σ i s)
  map_one' := by
    apply RelIso.ext
    intro x
    funext i
    change (σ i 1) (x i) = x i
    rw [map_one]
    rfl
  map_mul' s t := by
    apply RelIso.ext
    intro x
    funext i
    change (σ i (s * t)) (x i) = (σ i s) ((σ i t) (x i))
    rw [map_mul]
    rfl

/-- Evaluation of the diagonal action commutes with each coordinate projection. -/
public theorem lexAction_apply (σ : ∀ i, S →* X i ≃o X i) (s : S)
    (x : Lex (∀ i, X i)) (i : ι) : (lexAction σ s x) i = σ i s (x i) := rfl

/-- If all coordinate basepoints are fixed by `w`, and some coordinate distinguishes each
pair of prefix images, then the diagonal basepoint is fixed and all its prefix images differ. -/
public theorem lexAction_fixed_and_injective {J : Type*} (σ : ∀ i, S →* X i ≃o X i)
    (x : ∀ i, X i) (w : S) (p : J → S) (hw : ∀ i, σ i w (x i) = x i)
    (hp : ∀ j k, j ≠ k → ∃ i, σ i (p j) (x i) ≠ σ i (p k) (x i)) :
    lexAction σ w (toLex x) = toLex x ∧
      Function.Injective (fun j ↦ lexAction σ (p j) (toLex x)) := by
  refine ⟨funext hw, ?_⟩
  intro j k h
  by_contra hn
  obtain ⟨i, hi⟩ := hp j k hn
  exact hi (congrFun h i)

end MathlibExt.GroupTheory.WiegoldNormalRank
