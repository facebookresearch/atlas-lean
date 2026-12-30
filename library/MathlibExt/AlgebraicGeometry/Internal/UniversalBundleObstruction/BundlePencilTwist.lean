/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePencilMap

@[expose] public noncomputable section

/-!
# Common twists in a pencil
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.LinearAlgebra.SectionPencil.Internal
open StableBundleModuli

universe u
attribute [local instance] Abelian.hasFiniteBiproducts
variable {X : Scheme.{u}} {I J : Type} [Fintype I] [Fintype J]
  {M N M' N' : X.Modules} {x : X}

-- Componentwise naturality for a square of bundle matrices.
private theorem arrayMap_square (A : I → J → (M ⟶ N)) (B : I → J → (M' ⟶ N'))
    (u : M ⟶ M') (v : N ⟶ N') (h : ∀ i j, A i j ≫ v = u ≫ B i j) :
    arrayMap A ≫ biproduct.map (fun _ : I ↦ v) =
      biproduct.map (fun _ : J ↦ u) ≫ arrayMap B := by
  apply arrayMap_ext
  intro i j
  unfold inj pr
  rw [Category.assoc, Category.assoc, biproduct.map_π, biproduct.ι_map_assoc,
    ← Category.assoc _ _ v,
    ← Category.assoc _ _ v, arrayMap_entry, arrayMap_entry, h]

-- The natural map to a sum after lowering the twist of each summand.
private def lowerComponents {F : X.Modules} (a : F ⟶ copies J M)
    (e : M' ≅ twistDown x M) : twistDown x F ⟶ copies J M' :=
  biproduct.lift (fun j ↦ twistDownMap (x := x) (a ≫ pr M j) ≫ e.inv)

-- The twist inclusion factors componentwise.
private theorem lowerComponents_comp {F : X.Modules} (a : F ⟶ copies J M) (e : M' ≅ twistDown x M) :
    lowerComponents a e ≫ biproduct.map (fun _ : J ↦ e.hom ≫ twistDownι x M) =
      twistDownι x F ≫ a := by
  apply biproduct.hom_ext
  intro j
  simp only [lowerComponents, Category.assoc, biproduct.map_π, biproduct.lift_π_assoc,
    Iso.inv_hom_id_assoc, twistDownMap_ι, pr]

-- A subobject in the kernel of the original matrix descends into the modified kernel.
private theorem lowerComponents_kernel {F : X.Modules} (a : F ⟶ copies J M) [Mono a]
    (e : M' ≅ twistDown x M) (d : N' ≅ twistDown x N)
    (A : I → J → (M ⟶ N)) (B : I → J → (M' ⟶ N')) (h : a ≫ arrayMap A = 0)
    (hs : ∀ i j, B i j ≫ d.hom ≫ twistDownι x N = (e.hom ≫ twistDownι x M) ≫ A i j) :
    Mono (lowerComponents a e) ∧ lowerComponents a e ≫ arrayMap B = 0 := by
  let q := biproduct.map (fun _ : I ↦ d.hom ≫ twistDownι x N)
  have hq : Mono q := by
    constructor
    intro Z f g hfg
    apply biproduct.hom_ext
    intro i
    have he := congrArg (fun t ↦ t ≫ pr N i) hfg
    simp only [q, pr, Category.assoc, biproduct.map_π] at he
    rw [← Category.assoc, ← Category.assoc] at he
    exact (cancel_mono (d.hom ≫ twistDownι x N)).mp he
  refine ⟨mono_of_mono_fac (lowerComponents_comp a e), ?_⟩
  rw [← cancel_mono q, zero_comp, Category.assoc]
  unfold q
  rw [arrayMap_square B A _ _ hs, ← Category.assoc, lowerComponents_comp,
    Category.assoc, h, comp_zero]

-- A simultaneous square of the five maps intertwines the pencils with identical parameters.
private theorem Five.Square.entry {G : Five M N} {F : Five M' N'} {a : M ⟶ M'} {b : N ⟶ N'}
    (h : Five.Square G F a b) {n : ℕ} (S D : Matrix (Fin n) (Fin n) Γ(X, ⊤))
    (δ : Γ(X, ⊤)) (i : Fin n) (j : Fin n ⊕ Fin n) :
    G.entry n S D δ i j ≫ b = a ≫ F.entry n S D δ i j := by
  cases j <;> simp only [Five.entry, Five.original, Five.variation, Preadditive.add_comp,
    Preadditive.comp_add, weightedMap_pre, weightedMap_post, h.shift, h.diag, h.mixed] <;>
    split <;> simp only [h.fst, h.snd, zero_comp, comp_zero]

namespace PointCharts

variable [IsIntegral X] {T : PointCharts X} {r : ℕ}

private theorem eq_tuple {M N : Matrix (Fin r) (Fin r) X.functionField}
    (h : M = N) {U V W : X.Opens} (hw : Nonempty W) (s : Γ(gluedSheaf U V M, W)) :
    gluedTuple hw ((eqToHom (congrArg (gluedSheaf U V) h)).app W s) = gluedTuple hw s := by
  subst h
  rfl

-- The elementary twist isomorphism, with the inclusion formula on sections.
private theorem Transition.twist_coord {M : Matrix (Fin r) (Fin r) X.functionField}
    (h : T.Transition M)
    (i j : ℤ) (hij : i = j - 1) : ∃ e : T.twist M i ≅ twistDown T.x (T.twist M j),
    ∀ (O : X.Opens) (ho : Nonempty O) (s : Γ(T.twist M i, O)),
      gluedTuple ho ((e.hom ≫ twistDownι T.x _).app O s) = gluedTuple ho s := by
  obtain ⟨N, h₁, h₂, hN⟩ := (h.pow j).inv
  have hh := (h.pow j).reg
  have := isIso_twistLift T.left T.unit T.span T.ne h₁ h₂ hN hh T.sup
  have he : T.τ ^ i • M = T.τ⁻¹ • (T.τ ^ j • M) := by
    rw [hij, smul_smul, zpow_sub₀ T.ne, zpow_one, div_eq_mul_inv, mul_comm]
  let e := eqToIso (congrArg (gluedSheaf T.U T.V) he) ≪≫
    asIso (twistLift T.left T.unit T.span T.ne h₁ h₂ hN hh T.sup)
  refine ⟨e, fun O ho s ↦ ?_⟩
  have hinc : e.hom ≫ twistDownι T.x _ = eqToHom (congrArg (gluedSheaf T.U T.V) he) ≫
      twistIncl T.left T.ne (T.τ ^ j • M) := by
    have hh' : (asIso (twistLift T.left T.unit T.span T.ne h₁ h₂ hN hh T.sup)).hom ≫
        twistDownι T.x _ = twistIncl T.left T.ne (T.τ ^ j • M) := kernel.lift_ι _ _ _
    change (eqToHom (congrArg (gluedSheaf T.U T.V) he) ≫ _) ≫ _ = _
    erw [Category.assoc, hh']
  erw [hinc, Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
  exact (ratTuple_twistIncl T.left T.ne ho _).trans (eq_tuple he ho s)

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsProperCurve f] [Algebra k X.functionField]
  {hf : algebraMap k X.functionField = kK f} {d : ℤ}

-- Simultaneous lowering by one of the twists of all pencil entries.
theorem Presentation.lower (P : T.Presentation f hf r d) (j : ℤ) (n : ℕ)
    (ζ u z : Γ(X, ⊤)) {E : X.Modules}
    (a : E ⟶ copies (Fin n ⊕ Fin n) (T.twist P.M j)) [Mono a]
    (ha : a ≫ (P.five j).pencil n ζ u z = 0) :
    ∃ b : twistDown T.x E ⟶ copies (Fin n ⊕ Fin n) (T.twist P.M (j - 1)),
      Mono b ∧ b ≫ (P.five (j - 1)).pencil n ζ u z = 0 := by
  obtain ⟨e, he⟩ := P.transition.twist_coord (j - 1) j rfl
  obtain ⟨e', he'⟩ := P.transition.twist_coord (j - 1 + P.q) (j + P.q) (by omega)
  let i := e.hom ≫ twistDownι T.x _
  let i' := e'.hom ≫ twistDownι T.x _
  have haux {v : X.functionField} (hv : v ∈ T.space f hf P.q) :
      mulSection P.M (j - 1) hv ≫ i' = i ≫ mulSection P.M j hv := by
    ext O s
    by_cases ho : Nonempty O
    · apply gluedTuple_injective ho
      change gluedTuple ho (i'.app O ((mulSection P.M (j - 1) hv).app O s)) =
        gluedTuple ho ((mulSection P.M j hv).app O (i.app O s))
      exact (he' O ho _).trans ((tuple_mulSection P.M (j - 1) hv ho s).trans
        (((tuple_mulSection P.M j hv ho (i.app O s)).trans
          (congrArg (v • ·) (he O ho s))).symm))
    · have := subsingleton_of_isEmpty_opens (T.twist P.M (j + P.q)) ho
      exact Subsingleton.elim _ _
  have h : Five.Square (P.five (j - 1)) (P.five j) i i' :=
    ⟨haux P.one_mem, haux P.scalar.sec.1, haux P.scalar.sec.2.1,
      haux P.scalar.sec.2.2.1, haux P.scalar.sec.2.2.2⟩
  let S := MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal.shift (n := n) u
  let D := MathlibExt.LinearAlgebra.CyclicShiftMatrix.Internal.twistDiag (n := n) ζ z
  exact ⟨lowerComponents a e, lowerComponents_kernel a e e'
    ((P.five j).entry n S D (z ^ n - 1)) ((P.five (j - 1)).entry n S D (z ^ n - 1)) ha
    (h.entry S D (z ^ n - 1))⟩

end PointCharts

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
