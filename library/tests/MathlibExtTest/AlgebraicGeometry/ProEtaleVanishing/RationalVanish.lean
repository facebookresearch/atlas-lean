/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ProEtaleVanishing.RationalVanish

/-!
# Tests for the vanishing of rational `ℓ`-adic cohomology above twice the dimension

Over an algebraically closed field the theorem kills every class of positive degree on a point,
which is smooth of relative dimension `0`, both in characteristic zero and in positive
characteristic different from `ℓ`. The strict inequality `2 * d < n` is needed: for `d = 0`, the
rational cohomology of a nonempty scheme is not zero in degree `0`.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.ProEtaleVanishing

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry.EllAdicCohomology
open MathlibExt.AlgebraicGeometry.ProEtaleVanishing (isTerminal_terminalObj)
open WantedExt.AlgebraicGeometry.EllAdicCohomologyWanted
open scoped TensorProduct

universe u

section Point

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsAlgClosed k]

/-- On the spectrum of an algebraically closed field of characteristic different from `ℓ`, every
rational class of positive degree is zero. -/
theorem rationalClass_eq_zero (hℓ : ℓ ≠ ringChar k) (n : ℕ) (hn : 0 < n)
    (x : RationalCohomology ℓ (Spec (.of k)) n) : x = 0 := by
  let X : Over (Spec (.of k)) := Over.mk (𝟙 _)
  have : IsProper X.hom := inferInstanceAs (IsProper (𝟙 _))
  have : SmoothOfRelativeDimension 0 X.hom := inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
  have h : Subsingleton (RationalCohomology ℓ X.left n) := rationalVanish ℓ k X 0 n hℓ hn
  exact h.elim x 0

end Point

/-- Characteristic zero, where every prime is allowed. -/
example (x : RationalCohomology 3 (Spec (.of (AlgebraicClosure ℚ))) 2) : x = 0 :=
  rationalClass_eq_zero 3 _ (by rw [ringChar.eq_zero]; decide) 2 two_pos x

/-- Characteristic `2`, with `ℓ = 3`. -/
example (x : RationalCohomology 3 (Spec (.of (AlgebraicClosure (ZMod 2)))) 1) : x = 0 :=
  rationalClass_eq_zero 3 _ (by rw [ringChar.eq (AlgebraicClosure (ZMod 2)) 2]; decide) 1 one_pos x

section Sharp

variable (ℓ : ℕ) [Fact ℓ.Prime] (S : Scheme.{u})

/-- A class of degree zero is a continuous function on `S`. -/
def sections : S.EllAdicCohomology ℓ 0 ≃+ ULift.{u + 1} C(S, ℤ_[ℓ]) :=
  Sheaf.H.equiv₀ ((coefficientLift S).obj (S.ellAdicSheaf ℓ)) (isTerminal_terminalObj S)

theorem sections_smul (a : ℤ_[ℓ]) (x : S.EllAdicCohomology ℓ 0) (s : S) :
    (sections ℓ S (a • x)).down s = a * (sections ℓ S x).down s :=
  (congrArg (fun f : ULift.{u + 1} C(S, ℤ_[ℓ]) ↦ f.down s)
    (Sheaf.H.equiv₀_naturality (isTerminal_terminalObj S) (liftedScalar ℓ S a) x)).symm

/-- The value of a class of degree zero at a point. -/
def evalAt (s : S) : S.EllAdicCohomology ℓ 0 →ₗ[ℤ_[ℓ]] ℤ_[ℓ] where
  toFun x := (sections ℓ S x).down s
  map_add' x y := by
    rw [map_add]
    rfl
  map_smul' a x := sections_smul ℓ S a x s

/-- The bound `2 * d < n` cannot be weakened to `2 * d ≤ n`: the constant function `1` gives a
nonzero rational class of degree `0` on every nonempty scheme. -/
theorem nontrivial_rationalCohomology_zero [Nonempty S] :
    Nontrivial (RationalCohomology ℓ S 0) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  let x : S.EllAdicCohomology ℓ 0 := (sections ℓ S).symm ⟨ContinuousMap.const S (1 : ℤ_[ℓ])⟩
  have hx : evalAt ℓ S s x = 1 := by
    change (sections ℓ S ((sections ℓ S).symm _)).down s = 1
    rw [AddEquiv.apply_symm_apply]
    rfl
  refine ⟨1 ⊗ₜ x, 0, fun h ↦ ?_⟩
  have h1 := congrArg (TensorProduct.rid ℤ_[ℓ] ℚ_[ℓ] ∘ (evalAt ℓ S s).lTensor ℚ_[ℓ]) h
  simp [hx] at h1

end Sharp

end MathlibExtTest.AlgebraicGeometry.ProEtaleVanishing
