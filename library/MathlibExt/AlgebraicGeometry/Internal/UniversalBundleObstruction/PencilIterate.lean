/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PencilPeriodic

@[expose] public noncomputable section

/-!
# The iterate of the symmetry on copies of a pulled-back bundle
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
open MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal

universe u
variable {X Y : Scheme.{u}} {M N : X.Modules} {s : X ⟶ X} {W : X.Opens}

-- Naturality on sections of a square over an endomorphism of schemes.
private theorem semi_square {f : (Scheme.Modules.pullback s).obj M ⟶ M}
    {g : (Scheme.Modules.pullback s).obj N ⟶ N} (i : M ⟶ N)
    (h : f ≫ i = (Scheme.Modules.pullback s).map i ≫ g) (hw : s ⁻¹ᵁ W = W) (x : Γ(M, W)) :
    i.app W (semilinearSection s f W hw x) = semilinearSection s g W hw (i.app W x) := by
  unfold semilinearSection
  refine (ModulesCohomology.app_rs i hw.symm.le (f.app _ (localPullback s M W x))).trans ?_
  rw [← StableBundleModuli.Internal.localPullback_naturality]
  exact congrArg (N.presheaf.map _) (congrArg (fun a ↦ Scheme.Modules.Hom.app a _
    (localPullback s M W x)) h)

-- Naturality for the iterates of a square.
theorem semi_square_pow {f : (Scheme.Modules.pullback s).obj M ⟶ M}
    {g : (Scheme.Modules.pullback s).obj N ⟶ N} (i : M ⟶ N)
    (h : f ≫ i = (Scheme.Modules.pullback s).map i ≫ g) (hw : s ⁻¹ᵁ W = W) (m : ℕ) (x : Γ(M, W)) :
    i.app W ((semilinearSection s f W hw)^[m] x) =
      (semilinearSection s g W hw)^[m] (i.app W x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', semi_square i h hw, ih,
      Function.iterate_succ_apply']

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem array_commute (e : (Scheme.Modules.pullback s).obj M ≅ M)
    (A : Matrix I I Γ(X, ⊤)) (h : A.map s.appTop.hom = A) :
    (pullCopies s e I).hom ≫ scalarArray M A =
      (Scheme.Modules.pullback s).map (scalarArray M A) ≫ (pullCopies s e I).hom := by
  symm
  apply pullCopies_arrayMap
  intro i j
  have ha : s.appTop (A i j) = A i j := congrArg (fun B ↦ B i j) h
  rw [pullback_weightedMap, ha, CategoryTheory.Functor.map_id, weightedMap_post, weightedMap_pre,
    Category.id_comp, Category.comp_id]

private theorem semi_array (e : (Scheme.Modules.pullback s).obj M ≅ M)
    (A : Matrix I I Γ(X, ⊤)) (h : A.map s.appTop.hom = A) (hw : s ⁻¹ᵁ W = W)
    (m : ℕ) (x : Γ(copies I M, W)) :
    (semilinearSection s ((pullCopies s e I).hom ≫ scalarArray M A) W hw)^[m] x =
      (scalarArray M (A ^ m)).app W ((semilinearSection s (pullCopies s e I).hom W hw)^[m] x) := by
  have h1 (y : Γ(copies I M, W)) :
      semilinearSection s ((pullCopies s e I).hom ≫ scalarArray M A) W hw y =
      (scalarArray M A).app W (semilinearSection s (pullCopies s e I).hom W hw y) := by
    unfold semilinearSection
    exact (ModulesCohomology.app_rs (scalarArray M A) hw.symm.le
      ((pullCopies s e I).hom.app _ (localPullback s (copies I M) W y))).symm
  induction m generalizing x with
  | zero => rw [pow_zero, scalarArray_one]; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, h1, ih,
      ← semi_square_pow (scalarArray M A) (array_commute e A h),
      ← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, scalarArray_mul, ← pow_succ,
      Function.iterate_succ_apply]

private theorem scalar_array_apply (M : X.Modules) (a : Γ(X, ⊤)) (W : X.Opens)
    (x : Γ(copies I M, W)) : (scalarArray M (a • (1 : Matrix I I Γ(X, ⊤)))).app W x =
      onOpen a W • x := by
  apply copies_ext
  intro i
  rw [scalarArray, arrayMap_apply, Scheme.Modules.Hom.app_smul]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      weightedMap_app, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  · intro j _ h
    rw [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm h), smul_zero, weightedMap_zero]
    rfl
  · simp

-- The paired shift composed with the canonical action has full iterate equal to multiplication by
-- the invariant unit `u` on every invariant open.
theorem source_period (s : X ⟶ X) (q : X ⟶ Y) (h : s ≫ q = q) (F : Y.Modules)
    {n : ℕ} [NeZero n] (hn : iterHom s n = 𝟙 _) {u : Γ(X, ⊤)} (hu : IsUnit u)
    (hfix : s.appTop u = u) (W : X.Opens) (hw : s ⁻¹ᵁ W = W)
    (x : Γ(copies (Fin n ⊕ Fin n) ((Scheme.Modules.pullback q).obj F), W)) :
    let e := (Scheme.Modules.pullbackComp s q ≪≫ Scheme.Modules.pullbackCongr h).app F
    (semilinearSection s ((pullCopies s e (Fin n ⊕ Fin n)).hom ≫ (sourceShift n _ hu).hom)
      W hw)^[n] x = onOpen u W • x := by
  intro e
  let M := (Scheme.Modules.pullback q).obj F
  let I := Fin n ⊕ Fin n
  have he : (semilinearSection s (pullCopies s e I).hom W hw)^[n] x = x := by
    apply copies_ext
    intro i
    rw [semi_square_pow (pr M i) (pullCopies_pr s e i)]
    exact canonical_period s q h F hn W hw _
  let A := paired (shift (n := n) u)
  have ha : A.map s.appTop.hom = A := by
    have hS : (shift (n := n) u).map s.appTop.hom = shift u := (shift_map s.appTop.hom u).trans
      (congrArg shift hfix)
    have hh (i j : Fin n) : s.appTop.hom (shift u i j) = shift u i j := congrArg (fun B ↦ B i j) hS
    ext i j
    cases i <;> cases j <;> simp [A, paired, hh]
  have hpow : A ^ n = u • 1 := by unfold A; rw [paired_pow, shift_pow, paired_scalar]
  exact (semi_array e A ha hw n x).trans (by rw [he, hpow, scalar_array_apply])

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
