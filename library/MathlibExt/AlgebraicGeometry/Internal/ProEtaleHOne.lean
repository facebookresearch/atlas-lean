/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import MathlibExt.AlgebraicGeometry.Internal.ContCocycle.FieldExtension
public import MathlibExt.AlgebraicGeometry.Internal.ProEtaleCechClass

/-!
# First pro-étale cohomology with coefficients in `ℤ/n`

The first pro-étale cohomology `ProEtaleHOne n X` of a scheme `X` with coefficients in `ℤ/n`, its
inverse images (`ProEtaleHOne.res`), its description by cocycles on weakly étale coverings
(`ProEtaleHOne.exists_contCocycle`, `ProEtaleHOne.exists_of_contCocycle`) and its vanishing for the
spectrum of a separably closed field in which `n` is invertible
(`ProEtaleHOne.eq_zero_of_isSepClosed`).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.ProEtaleCechClass
open MathlibExt.AlgebraicGeometry.ContinuousAdicCoefficients
open MathlibExt.AlgebraicGeometry.ProEtaleCohomologyFunctoriality

namespace AlgebraicGeometry

section Comp

variable (R : Type) [CommRing R] (M : Type (u + 1)) [TopologicalSpace M] [AddCommGroup M]
  [Module R M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] {X X' X'' : Scheme.{u}}

-- On first cohomology, the inverse image along a composite is the composite of the inverse images.
private theorem h1_pullback_comp [CompactSpace X] [QuasiSeparatedSpace X] (f : X' ⟶ X)
    (g : X'' ⟶ X') (x : H1 R M X) :
    continuousCohomologyPullback R M g 1 (continuousCohomologyPullback R M f 1 x) =
      continuousCohomologyPullback R M (g ≫ f) 1 x := by
  obtain ⟨W, p, _, _, _, _, c, hc⟩ := exists_representedBy x
  have h1 := hc.pullback f (pullback.fst f p) (pullback.snd f p) pullback.condition
  have h2 := h1.pullback g (pullback.fst g (pullback.fst f p)) (pullback.snd g (pullback.fst f p))
    pullback.condition
  have w : pullback.fst g (pullback.fst f p) ≫ g ≫ f =
      (pullback.snd g (pullback.fst f p) ≫ pullback.snd f p) ≫ p := by
    rw [pullback.condition_assoc, Category.assoc, pullback.condition]
  have h3 := hc.pullback (g ≫ f) (pullback.fst g (pullback.fst f p)) _ w
  rw [ContCocycle.comap_comap _ _ _ _ _ _ _ w rfl] at h2
  exact h2.unique h3

theorem h1_pullback_id [CompactSpace X] [QuasiSeparatedSpace X] (x : H1 R M X) :
    continuousCohomologyPullback R M (𝟙 X) 1 x = x := by
  obtain ⟨W, p, _, _, _, _, c, hc⟩ := exists_representedBy x
  have h1 := hc.pullback (𝟙 X) p (𝟙 W) (by simp)
  have h2 : c.comap (𝟙 W) (𝟙 X) (by simp) = c :=
    ContCocycle.ext_val fun a b h ↦ c.val_congr (Category.comp_id _) (Category.comp_id _) _ _
  rw [h2] at h1
  exact h1.unique hc

end Comp

-- The first pro-étale cohomology of a scheme `X` with coefficients in `ℤ/n`.
def ProEtaleHOne (n : ℕ) (X : Scheme.{u}) := H1 (ZMod n) (ULift.{u + 1} (ZMod n)) X

-- The first cohomology with coefficients in `ℤ/n` is an abelian group.
noncomputable instance instAddCommGroupProEtaleHOne (n : ℕ) (X : Scheme.{u}) :
    AddCommGroup (ProEtaleHOne n X) := by
  unfold ProEtaleHOne
  infer_instance

namespace ProEtaleHOne

variable {n : ℕ} {X X' X'' : Scheme.{u}}

-- The inverse image along a morphism `f : X' ⟶ X` on the first pro-étale cohomology with
-- coefficients in `ℤ/n`.
noncomputable def res (f : X' ⟶ X) : ProEtaleHOne n X →+ ProEtaleHOne n X' := by
  unfold ProEtaleHOne
  exact continuousCohomologyPullback (ZMod n) (ULift.{u + 1} (ZMod n)) f 1

lemma res_res [CompactSpace X] [QuasiSeparatedSpace X] (f : X' ⟶ X) (g : X'' ⟶ X')
    (x : ProEtaleHOne n X) : res g (res f x) = res (g ≫ f) x :=
  h1_pullback_comp (ZMod n) _ f g x

lemma res_id [CompactSpace X] [QuasiSeparatedSpace X] (x : ProEtaleHOne n X) : res (𝟙 X) x = x :=
  h1_pullback_id (ZMod n) _ x

variable (n) in
-- The projection `ULift (ℤ/n) → ℤ/n` as a continuous homomorphism.
private def down : ULift.{u + 1} (ZMod n) →ₜ+ ZMod n where
  toFun := ULift.down
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_uliftDown

variable (n) in
-- The bijection `ℤ/n → ULift (ℤ/n)` as a continuous homomorphism.
private def up : ZMod n →ₜ+ ULift.{u + 1} (ZMod n) where
  toFun := ULift.up
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_uliftUp

-- For every class of the first pro-étale cohomology of a quasi-compact and quasi-separated scheme
-- `X` with coefficients in `ℤ/n` there is a cocycle with values in `ℤ/n`, for a weakly étale,
-- surjective and quasi-compact morphism from an affine scheme to `X`, such that the inverse image
-- of the class along a morphism to `X` vanishes exactly when the pullback of the cocycle is a
-- coboundary.
theorem exists_contCocycle [CompactSpace X] [QuasiSeparatedSpace X] (x : ProEtaleHOne n X) :
    ∃ (W : Scheme.{u}) (p : W ⟶ X) (_ : WeaklyEtale p) (_ : IsAffine W) (_ : Surjective p)
      (_ : QuasiCompact p) (c : ContCocycle p (ZMod n)),
      ∀ {T : Scheme.{u}} (g : T ⟶ X), res g x = 0 ↔ c.TrivialOn g := by
  obtain ⟨W, p, h₁, h₂, h₃, h₄, c, hc⟩ :=
    exists_representedBy (R := ZMod n) (M := ULift.{u + 1} (ZMod n)) x
  refine ⟨W, p, h₁, h₂, h₃, h₄, c.map (down.{u} n), fun {T} g ↦ ?_⟩
  have h := (hc.pullback g (pullback.fst g p) (pullback.snd g p) pullback.condition).eq_zero_iff
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    refine ⟨(down.{u} n : C(ULift.{u + 1} (ZMod n), ZMod n)).comp b, fun Z a b' hab ↦ ?_⟩
    exact congrArg (fun f : C(Z, ULift.{u + 1} (ZMod n)) ↦
      (down.{u} n : C(ULift.{u + 1} (ZMod n), ZMod n)).comp f) (hb a b' hab)
  · rintro ⟨b, hb⟩
    refine ⟨(up.{u} n : C(ZMod n, ULift.{u + 1} (ZMod n))).comp b, fun Z a b' hab ↦ ?_⟩
    exact congrArg (fun f : C(Z, ZMod n) ↦
      (up.{u} n : C(ZMod n, ULift.{u + 1} (ZMod n))).comp f) (hb a b' hab)

-- For every cocycle with values in `ℤ/n` for a weakly étale, surjective and quasi-compact morphism
-- to a scheme `X` there is a class of the first pro-étale cohomology of `X` with coefficients in
-- `ℤ/n` such that, whenever the inverse image of the class along a morphism to `X` vanishes, the
-- pullback of the cocycle is a coboundary.
theorem exists_of_contCocycle {W : Scheme.{u}} (p : W ⟶ X) [WeaklyEtale p] [Surjective p]
    [QuasiCompact p] (c : ContCocycle p (ZMod n)) :
    ∃ x : ProEtaleHOne n X, ∀ {T : Scheme.{u}} (g : T ⟶ X), res g x = 0 → c.TrivialOn g := by
  obtain ⟨x, hx⟩ := exists_representedBy_of_contCocycle (ZMod n) p (c.map (up n))
  refine ⟨x, fun {T} g h ↦ ?_⟩
  obtain ⟨b, hb⟩ := (hx.pullback g (pullback.fst g p) (pullback.snd g p)
    pullback.condition).eq_zero_iff.1 h
  refine ⟨(down.{u} n : C(ULift.{u + 1} (ZMod n), ZMod n)).comp b, fun Z a b' hab ↦ ?_⟩
  exact congrArg (fun f : C(Z, ULift.{u + 1} (ZMod n)) ↦
    (down.{u} n : C(ULift.{u + 1} (ZMod n), ZMod n)).comp f) (hb a b' hab)

section Field

variable [NeZero n] {K : Type u} [Field K]

-- The first pro-étale cohomology with coefficients in `ℤ/n` of the spectrum of a separably closed
-- field in which `n` is invertible vanishes.
theorem eq_zero_of_isSepClosed (Ω : Type u) [Field Ω] [IsSepClosed Ω] (hn : (n : Ω) ≠ 0)
    (x : ProEtaleHOne n (Spec (.of Ω))) : x = 0 := by
  obtain ⟨W, p, _, _, _, _, c, hc⟩ := exists_contCocycle x
  have : NeZero (n : Ω) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
  have := IsAffineHom.of_comp p (terminal.from _)
  rw [← res_id x]
  exact (hc (𝟙 _)).2 (ContCocycle.trivialOn_of_isSepClosed c (𝟙 _) hn hζ Ω (𝟙 _))

end Field

end ProEtaleHOne

end AlgebraicGeometry
