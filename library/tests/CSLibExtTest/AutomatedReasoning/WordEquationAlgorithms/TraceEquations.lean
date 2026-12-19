/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.TraceEquations
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases

/-! # Tests for trace equations with recognizable constraints -/

namespace Cslib.AutomatedReasoning.TraceEquations

open Cslib.AutomatedReasoning.StringConstraints (WordEq)

/-! ### Partial commutation -/

/-- Three letters: `0` uses resource `0`, `1` uses resource `1`, and `2` uses both. -/
private def ρ₃ : Fin 3 → Set (Fin 2)
  | 0 => {0}
  | 1 => {1}
  | 2 => {0, 1}

-- Letters with disjoint resources commute.
example : Commute (ResourceMonoid.proj ρ₃ (.of 0)) (ResourceMonoid.proj ρ₃ (.of 1)) :=
  (ResourceMonoid.commute_proj_of_iff_inter_eq_empty ρ₃ (by decide)).2
    (by ext r; fin_cases r <;> simp [ρ₃])

-- Letters that share a resource do not commute.
example : ¬ Commute (ResourceMonoid.proj ρ₃ (.of 0)) (ResourceMonoid.proj ρ₃ (.of 2)) := by
  rw [ResourceMonoid.commute_proj_of_iff_inter_eq_empty ρ₃ (by decide)]
  intro h
  have h0 : (0 : Fin 2) ∈ ρ₃ 0 ∩ ρ₃ 2 := by simp [ρ₃]
  rw [h] at h0
  exact h0

-- A letter with no resource commutes with every other letter.
example : Commute (ResourceMonoid.proj (fun i : Fin 2 => if i = 0 then (∅ : Set Unit) else {()})
    (.of 0)) (ResourceMonoid.proj (fun i : Fin 2 => if i = 0 then (∅ : Set Unit) else {()})
    (.of 1)) :=
  (ResourceMonoid.commute_proj_of_iff_inter_eq_empty _ (by decide)).2 (by simp)

-- With one resource shared by all letters the projection is bijective, so distinct words stay
-- distinct traces.
example : ResourceMonoid.proj (fun _ : Bool => ({()} : Set Unit)) (.of true * .of false) ≠
    ResourceMonoid.proj (fun _ : Bool => ({()} : Set Unit)) (.of false * .of true) := fun h =>
  absurd (congrArg FreeMonoid.toList
    ((ResourceMonoid.proj_bijective_of_forall_mem _ () fun _ => rfl).1 h)) (by decide)

/-! ### Involutions -/

/-- One resource, shared by every constant and every variable. -/
private def ρ : Bool ⊕ Bool → Set Unit := fun _ => {()}

/-- The constants `a = true` and `ā = false`. -/
private def ιA : ResourceInvolution (ρ ∘ Sum.inl) := ⟨not, Bool.not_not, fun _ => rfl⟩

/-- The variables `X = false` and `X̄ = true`. -/
private def ιX : ResourceInvolution (ρ ∘ Sum.inr) := ⟨not, Bool.not_not, fun _ => rfl⟩

-- The involution reverses a trace and bars its letters: the image of `a a ā` is `a ā ā`.
example : star (TraceMonoid.proj ιA (.of true * .of true * .of false)) =
    TraceMonoid.proj ιA (.of true * .of false * .of false) := by
  simp only [map_mul, star_mul, TraceMonoid.star_proj_of]
  rfl

-- The morphism induced by the inclusion of the constants sends the trace of a constant to the
-- trace of that constant.
example : TraceMonoid.inclConst ιA ιX (TraceMonoid.proj ιA (.of true)) =
    TraceMonoid.proj (ιA.sum ιX) (.of (.inl true)) :=
  rfl

-- It is injective, so distinct traces of constants stay distinct.
example : TraceMonoid.inclConst ιA ιX (TraceMonoid.proj ιA (.of true)) ≠
    TraceMonoid.inclConst ιA ιX (TraceMonoid.proj ιA (.of false)) := fun h =>
  absurd (congrArg FreeMonoid.toList ((ResourceMonoid.proj_bijective_of_forall_mem _ ()
    fun _ => rfl).1 (TraceMonoid.inclConst_injective ιA ιX h))) (by decide)

/-! ### An involution on a resource monoid that is not free -/

/-- Letters `0` and `1` use resource `0`, and letters `2` and `3` use resource `1`. -/
private def ρ₄ : Fin 4 → Set (Fin 2)
  | 0 => {0}
  | 1 => {0}
  | 2 => {1}
  | 3 => {1}

/-- The involution `0 ↔ 1`, `2 ↔ 3`. -/
private def bar₄ : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

private theorem bar₄_involutive : Function.Involutive bar₄ := by
  intro a
  fin_cases a <;> rfl

private theorem ρ₄_bar₄ (a : Fin 4) : ρ₄ (bar₄ a) = ρ₄ a := by
  fin_cases a <;> rfl

private def ι₄ : ResourceInvolution ρ₄ := ⟨bar₄, bar₄_involutive, ρ₄_bar₄⟩

-- The involution sends the trace of `0 2` to the trace of `3 1`, which equals
-- the trace of `1 3` since `1` and `3` share no resource.
example : star (TraceMonoid.proj ι₄ (.of 0 * .of 2)) = TraceMonoid.proj ι₄ (.of 1 * .of 3) := by
  rw [map_mul, star_mul, TraceMonoid.star_proj_of, TraceMonoid.star_proj_of, map_mul]
  exact ((ResourceMonoid.commute_proj_of_iff_inter_eq_empty ρ₄ (by decide : (3 : Fin 4) ≠ 1)).2
    (by ext r; fin_cases r <;> simp [ρ₄])).eq

-- A letter and its image under the involution share a resource, so they do not commute.
example : ¬ Commute (ResourceMonoid.proj ρ₄ (.of 0)) (ResourceMonoid.proj ρ₄ (.of 1)) := by
  rw [ResourceMonoid.commute_proj_of_iff_inter_eq_empty ρ₄ (by decide)]
  intro h
  have h0 : (0 : Fin 2) ∈ ρ₄ 0 ∩ ρ₄ 1 := by simp [ρ₄]
  rw [h] at h0
  exact h0

/-! ### Constraints and solutions -/

/-- The group of order two is commutative, so the identity is an involution of it. -/
local instance : StarMul (Multiplicative (ZMod 2)) := starMulOfComm

/-- The constraint that records the parity of the length, in the group of order two. -/
private def parity : Constraint (ιA.sum ιX) (Multiplicative (ZMod 2)) :=
  TraceMonoid.lift (ιA.sum ιX) (fun _ => Multiplicative.ofAdd 1) (fun _ _ _ => mul_comm _ _)
    (fun _ => rfl)

/-- The images of the letters under `σ w`: each constant is fixed, `X ↦ w` and `X̄ ↦ w̄`. -/
private def images (w : List Bool) : Bool ⊕ Bool → TraceMonoid ιA
  | .inl c => TraceMonoid.proj ιA (.of c)
  | .inr false => TraceMonoid.proj ιA (FreeMonoid.ofList w)
  | .inr true => star (TraceMonoid.proj ιA (FreeMonoid.ofList w))

private theorem images_star (w : List Bool) (g : Bool ⊕ Bool) :
    images w ((ιA.sum ιX).toFun g) = star (images w g) := by
  rcases g with c | (_ | _)
  · rfl
  · rfl
  · exact (star_star _).symm

/-- The morphism `σ` with `σ(X) = w`, fixing the constants. -/
private def σ (w : List Bool) : TraceMonoid (ιA.sum ιX) →⋆* TraceMonoid ιA :=
  TraceMonoid.lift (ιA.sum ιX) (images w)
    (fun _ _ h => absurd h (Set.nonempty_iff_ne_empty.1 ⟨(), rfl, rfl⟩)) (images_star w)

/-- The equation `X = a ā a`. -/
private def e₁ : WordEq Bool Bool := ⟨[.inr false], [.inl true, .inl false, .inl true]⟩

-- `X ↦ a ā a` solves `X = a ā a` under the parity constraint: `a ā a` has odd length, like `X`.
example : IsSolution e₁ parity (σ [true, false, true]) where
  map_const _ := rfl
  map_lhs_eq_map_rhs := rfl
  constraint_map_var := by decide

/-- The equation `X = a a`. -/
private def e₂ : WordEq Bool Bool := ⟨[.inr false], [.inl true, .inl true]⟩

-- `X ↦ a a` satisfies `X = a a`, but `a a` has even length: the constraint fails.
example : σ [true, true] (TraceMonoid.proj (ιA.sum ιX) (FreeMonoid.ofList e₂.lhs)) =
    σ [true, true] (TraceMonoid.proj (ιA.sum ιX) (FreeMonoid.ofList e₂.rhs)) :=
  rfl

example : ¬ IsSolution e₂ parity (σ [true, true]) := fun h =>
  absurd (h.constraint_map_var false) (by decide)

-- The empty value `X ↦ 1` is allowed: it solves `X a = a X` under the trivial constraint.
example : IsSolution (⟨[.inr false, .inl true], [.inl true, .inr false]⟩ : WordEq Bool Bool)
    (TraceMonoid.lift (ιA.sum ιX) (fun _ => (1 : Multiplicative (ZMod 2)))
      (fun _ _ _ => rfl) (fun _ => rfl)) (σ []) where
  map_const _ := rfl
  map_lhs_eq_map_rhs := rfl
  constraint_map_var := by decide

/-! ### A solution in a resource monoid that is not free -/

/-- Constants `a = 0` and `b = 1` with the resources `{0}` and `{1}`, so that `a b = b a`, and
variables `X = false` and `X̄ = true` that use every resource. -/
private def ρc : Fin 2 ⊕ Bool → Set (Fin 2)
  | .inl c => {c}
  | .inr _ => Set.univ

/-- Every constant is its own image under the involution. -/
private def ιAc : ResourceInvolution (ρc ∘ Sum.inl) := ⟨id, fun _ => rfl, fun _ => rfl⟩

/-- The variables `X = false` and `X̄ = true`. -/
private def ιXc : ResourceInvolution (ρc ∘ Sum.inr) := ⟨not, Bool.not_not, fun _ => rfl⟩

/-- The images of the letters under `σc w`: each constant is fixed, `X ↦ w` and `X̄ ↦ w̄`. -/
private def imagesC (w : List (Fin 2)) : Fin 2 ⊕ Bool → TraceMonoid ιAc
  | .inl c => TraceMonoid.proj ιAc (.of c)
  | .inr false => TraceMonoid.proj ιAc (FreeMonoid.ofList w)
  | .inr true => star (TraceMonoid.proj ιAc (FreeMonoid.ofList w))

private theorem imagesC_mul_comm (w : List (Fin 2)) (g h : Fin 2 ⊕ Bool)
    (hgh : ρc g ∩ ρc h = ∅) : imagesC w g * imagesC w h = imagesC w h * imagesC w g := by
  rcases g with c | x <;> rcases h with d | y
  · exact PresentedMonoid.mk_eq_mk_of_rel ⟨c, d, hgh, rfl, rfl⟩
  · exact absurd hgh (Set.nonempty_iff_ne_empty.1 ⟨c, Set.mem_singleton c, trivial⟩)
  · exact absurd hgh (Set.nonempty_iff_ne_empty.1 ⟨d, trivial, Set.mem_singleton d⟩)
  · exact absurd hgh (Set.nonempty_iff_ne_empty.1 ⟨0, trivial, trivial⟩)

private theorem imagesC_star (w : List (Fin 2)) (g : Fin 2 ⊕ Bool) :
    imagesC w ((ιAc.sum ιXc).toFun g) = star (imagesC w g) := by
  rcases g with c | (_ | _)
  · rfl
  · rfl
  · exact (star_star _).symm

/-- The morphism `σc w` with `σc w (X) = w`, fixing the constants. -/
private def σc (w : List (Fin 2)) : TraceMonoid (ιAc.sum ιXc) →⋆* TraceMonoid ιAc :=
  TraceMonoid.lift (ιAc.sum ιXc) (imagesC w) (imagesC_mul_comm w) (imagesC_star w)

/-- The equation `X = a b`. -/
private def e₃ : WordEq (Fin 2) Bool := ⟨[.inr false], [.inl 0, .inl 1]⟩

/-- The constraint that sends every trace to `1`. -/
private def trivialC : Constraint (ιAc.sum ιXc) (Multiplicative (ZMod 2)) :=
  TraceMonoid.lift (ιAc.sum ιXc) (fun _ => 1) (fun _ _ _ => rfl) (fun _ => rfl)

private theorem ρc_inter : (ρc ∘ Sum.inl) 1 ∩ (ρc ∘ Sum.inl) 0 = ∅ := by
  ext r; fin_cases r <;> simp [ρc]

-- `X ↦ b a` solves `X = a b`, since `b a = a b` in the resource monoid of the constants.
example : IsSolution e₃ trivialC (σc [1, 0]) where
  map_const _ := rfl
  map_lhs_eq_map_rhs :=
    PresentedMonoid.mk_eq_mk_of_rel (rels := CommutationRel (ρc ∘ Sum.inl))
      ⟨1, 0, ρc_inter, rfl, rfl⟩
  constraint_map_var := by decide

-- The input size of `X = a ā a` is `|UV| + |Γ| = 4 + 4`.
example : inputSize e₁ = 8 := by
  simp [inputSize, e₁]

end Cslib.AutomatedReasoning.TraceEquations
