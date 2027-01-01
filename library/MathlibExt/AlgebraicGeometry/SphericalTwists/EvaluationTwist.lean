/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.TwistComponents
public import MathlibExt.CategoryTheory.Triangulated.ShiftedHomLinear

/-!
# The evaluation twist of a spherical structure sheaf

For a proper, smooth and noetherian scheme over a field whose structure sheaf is spherical, the
twist data of the structure sheaf on the bounded coherent objects of the derived category
(`sphericalTwistData`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
  CategoryTheory.Pretriangulated DerivedCategory

universe u

namespace MathlibExt.AlgebraicGeometry.EvaluationTwist

open PullbackSections SectionExt FlatBaseChange SectionMap ProductBaseChange UnitComparison
  FlasqueModules CoherentClosure BoundedCoherent FourierMukai SchemeModuleLinear SphericalTwists
  Detection TwistTriangle DerivedAdjunction KernelFunctor Abelian ExtHomComparison TwistComponents
  MathlibExt.CategoryTheory.Triangulated.ShiftedHomLinear
  MathlibExt.CategoryTheory.Triangulated.SphericalTwist
  MathlibExt.CategoryTheory.Triangulated.TwistDecomposition

noncomputable section

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))

-- The diagonal.
abbrev dg : X.left ⟶ pullback X.hom X.hom := pullback.diagonal X.hom

lemma dg₁ : dg X ≫ p₁ X = 𝟙 X.left := pullback.diagonal_fst X.hom

lemma dg₂ : dg X ≫ p₂ X = 𝟙 X.left := pullback.diagonal_snd X.hom

local instance linX : Linear k X.left.Modules := modulesLinear k X

local instance linYY : Linear k (pullback X.hom X.hom).Modules := linY X (p₁ X)

local instance linear₁ : (Scheme.Modules.pullback (p₁ X)).Linear k := pullback_linear X (p₁ X)

local instance linear₂ : (Scheme.Modules.pullback (p₂ X)).Linear k := by
  have h1 : linY X (p₂ X) = linY X (p₁ X) := by
    unfold linY
    rw [← pullback.condition]
  have h2 := pullback_linear X (p₂ X)
  rw [h1] at h2
  exact h2

variable [IsProper X.hom]

instance instIsClosedImmersionDg : IsClosedImmersion (dg X) := inferInstance

instance exact_dg : PreservesFiniteColimits (Scheme.Modules.pushforward (dg X)) :=
  pushforward_exact (p₁ X) (dg X) (dg₁ X)

instance epi₁ (M : X.left.Modules) : Epi ((rmap (p₁ X) (dg X) (dg₁ X)).app M) :=
  epi_rmap (p₁ X) (dg X) (dg₁ X) M

variable [HasDerivedPushforwards.{u}]

-- The derived direct image along the second projection.
abbrev RF : D (pullback X.hom X.hom) ⥤ D X.left := derivedPushforward (p₂ X)

-- Its unit.
abbrev βF : (Scheme.Modules.pushforward (p₂ X)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF X := derivedPushforwardUnit (p₂ X)

instance isRightDerived_RF : (RF X).IsRightDerivedFunctor (βF X)
    (HomologicalComplex.quasiIso (pullback X.hom X.hom).Modules (ComplexShape.up ℤ)) :=
  derivedPushforward_isRightDerivedFunctor (p₂ X)

local instance commShiftRF : (RF X).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift (RF X) (βF X)
    (HomologicalComplex.quasiIso (pullback X.hom X.hom).Modules (ComplexShape.up ℤ)) ℤ

instance instCommShiftβF : NatTrans.CommShift (βF X) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift (RF X) (βF X)
    (HomologicalComplex.quasiIso (pullback X.hom X.hom).Modules (ComplexShape.up ℤ)) ℤ

instance instIsTriangulatedRF : (RF X).IsTriangulated :=
  RightDerivedKInjective.isTriangulated (Scheme.Modules.pushforward (p₂ X)) (βF X)

-- The adjunction for the second projection.
abbrev adj₂ : Scheme.Modules.pullback (p₂ X) ⊣ Scheme.Modules.pushforward (p₂ X) :=
  Scheme.Modules.pullbackPushforwardAdjunction (p₂ X)

-- The restriction map for the first projection.
abbrev r₁ : Scheme.Modules.pullback (p₁ X) ⟶ Scheme.Modules.pushforward (dg X) :=
  rmap (p₁ X) (dg X) (dg₁ X)

-- The restriction map for the second projection.
abbrev r₂ : Scheme.Modules.pullback (p₂ X) ⟶ Scheme.Modules.pushforward (dg X) :=
  rmap (p₂ X) (dg X) (dg₂ X)

-- The comparison of the two pullbacks of the structure sheaf.
abbrev l₀ : (Scheme.Modules.pullback (p₂ X)).obj (OO X.left) ⟶
    (Scheme.Modules.pullback (p₁ X)).obj (OO X.left) := ll (p₂ X) (p₁ X)

omit [IsProper X.hom] [HasDerivedPushforwards.{u}] in
lemma l₀_r : l₀ X ≫ (r₁ X).app (OO X.left) = (r₂ X).app (OO X.left) :=
  ll_rmap (p₂ X) (p₁ X) (dg X) (dg₂ X) (dg₁ X)

variable [Smooth X.hom] [IsNoetherian X.left]

omit [AlgebraicGeometry.IsNoetherian X.left] in
lemma isIso_ζ (N : D X.left) (hN : boundedCoherent X.left N) :
    IsIso ((ζ (adj₂ X) (r₂ X) (βF X)).app N) := by
  obtain ⟨m, hm⟩ := hN.2.bddBelow
  have : N.IsGE m := by
    rw [isGE_iff]
    intro i hi
    by_contra h1
    exact absurd (hm h1) (by omega)
  exact isIso_ζ_of_isGE (p₂ X) (dg X) (dg₂ X) (βF X) N m

-- A basis of the functions on an open.
def basI (V : X.left.Opens) : Type u :=
  letI := secModule X V
  Module.Basis.ofVectorSpaceIndex k Γ(X.left, V)

-- The basis elements.
def basF (V : X.left.Opens) : basI X V → Γ(X.left, V) :=
  letI := secModule X V
  Module.Basis.ofVectorSpace k Γ(X.left, V)

omit [IsProper X.hom] [HasDerivedPushforwards.{u}] [Smooth X.hom]
  [AlgebraicGeometry.IsNoetherian X.left] in
lemma basF_spec (V : X.left.Opens) : letI := secModule X V
    ∃ bas : Module.Basis (basI X V) k Γ(X.left, V), ⇑bas = basF X V :=
  letI := secModule X V
  ⟨Module.Basis.ofVectorSpace k Γ(X.left, V), rfl⟩

-- The projection formula for test maps.
lemma bijective_test {V : X.left.Opens} (hV : IsAffineOpen V) (M : D X.left)
    (hM : boundedCoherent X.left M) (i : ℤ) :
    Function.Bijective (fun x : basI X V →₀ (EE (OO X.left) i ⟶ M) => x.sum fun b y =>
      testMap (OO X.left) (toMap X (basF X V b)) i ≫
        phi (k := k) (adj₂ X) (βF X) (OO X.left) (l₀ X) i M y) := by
  have hg := goodD_product X (basF X V) hV (basF_spec X V) M (fun n => (hM.1 n).1) hM.2
  have hW : cutI (p₁ X) (p₂ X ⁻¹ᵁ V) ⊤ = p₂ X ⁻¹ᵁ V := top_inf_eq _
  refine bijective_phi (adj₂ X) (βF X) (OO X.left) (l₀ X)
    (sig (p₁ X) (p₂ X ⁻¹ᵁ V) (rP X (basF X V)) ⊤) (fun b => toMap X (basF X V b))
    (ZfTop X.left) (pullZf (p₂ X) V hW) (fun b => ?_) hg i
  refine star (p₂ X) (p₁ X) hW (cutI_le _ _ _) (basF X V b) _ ?_
  rw [sig, Equiv.apply_symm_apply]
  rfl

-- The decomposition of the values of `P`.
theorem decomposition (M : D X.left) (hM : boundedCoherent X.left M)
    (hfin : ∀ m, Module.Finite k (EE (OO X.left) m ⟶ M))
    (hsupp : {m | Nontrivial (EE (OO X.left) m ⟶ M)}.Finite) :
    ∃ (A : Type) (_ : Fintype A) (n : A → ℤ) (e : ∀ a, EE (OO X.left) (n a) ⟶ M)
      (p : ∀ a, (RF X).obj ((Scheme.Modules.pullback (p₁ X)).mapDerivedCategory.obj M) ⟶
        EE (OO X.left) (n a)),
      (∑ a, p a ≫ phi (k := k) (adj₂ X) (βF X) (OO X.left) (l₀ X) (n a) M (e a) = 𝟙 _) ∧
      (∀ a m (e' : EE (OO X.left) m ⟶ M), m ≠ n a →
        phi (k := k) (adj₂ X) (βF X) (OO X.left) (l₀ X) m M e' ≫ p a = 0) ∧
      (∀ a, phi (k := k) (adj₂ X) (βF X) (OO X.left) (l₀ X) (n a) M (e a) ≫ p a = 𝟙 _) ∧
      (∀ a b, a ≠ b →
        phi (k := k) (adj₂ X) (βF X) (OO X.left) (l₀ X) (n a) M (e a) ≫ p b = 0) := by
  exact exists_decomp (EE (OO X.left)) M _
    (fun m => phi (k := k) (adj₂ X) (βF X) (OO X.left) (l₀ X) m M) hfin hsupp
    (I := X.left.affineOpens)
    (fun V i => ((singleFunctor X.left.Modules 0).obj (Zf (V : X.left.Opens)))⟦i⟧)
    (fun f hf => isIso_of_bijective f fun V hV i => hf ⟨V, hV⟩ i)
    (fun V i b => testMap (OO X.left) (toMap X (basF X V b)) i)
    (fun V i t => test_span X _ (basF_spec X V) i t)
    (fun V i j hij t => test_zero X V.2 hij t)
    (fun V i => bijective_test X V.2 M hM i)

section Spherical

omit [IsProper X.hom] [HasDerivedPushforwards.{u}] [Smooth X.hom]
variable {d : ℤ} (S : SphericalStructure k X d)

-- The bounded coherent structure sheaf.
lemma mem_E (m : ℤ) : boundedCoherent X.left (EE (OO X.left) m) := by
  refine boundedCoherent_shift ?_ m
  rw [boundedCoherent_iff]
  have h0 : ∀ n : ℤ, n ≠ 0 → IsZero ((homologyFunctor X.left.Modules n).obj
      ((singleFunctor X.left.Modules 0).obj (OO X.left))) := by
    intro n hn
    obtain h | h := lt_or_gt_of_ne hn
    · exact isZero_of_isGE _ 0 n h
    · exact isZero_of_isLE _ 0 n h
  constructor
  · intro n
    by_cases hn : n = 0
    · subst hn
      exact (coherent_unit X.left).of_iso
        ((singleFunctorCompHomologyFunctorIso X.left.Modules 0).app (OO X.left)).symm
    · exact (Coh.kernel (𝟙 (OO X.left)) (coherent_unit X.left) (coherent_unit X.left)).of_iso
        ((isZero_kernel_of_mono _).iso (h0 n hn))
  · refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
    by_contra h
    exact hn (h0 n h)

-- The fundamental class.
def eps₀ : structureObject k X ⟶ (structureObject k X)⟦d⟧ := (S.trace_bijective.2 1).choose

lemma trace_eps₀ : S.trace (eps₀ X S) = 1 := (S.trace_bijective.2 1).choose_spec

lemma eq_smul_eps₀ (g : structureObject k X ⟶ (structureObject k X)⟦d⟧) :
    g = S.trace g • eps₀ X S := by
  apply S.trace_bijective.1
  rw [map_smul, trace_eps₀, smul_eq_mul, mul_one]

-- The fundamental classes in all degrees.
def eps (m : ℤ) : EE (OO X.left) m ⟶ EE (OO X.left) (m + d) :=
  up (k := k) (add_comm d m) (eps₀ X S)

lemma eps_ne (m : ℤ) : eps X S m ≠ 0 := by
  intro h
  have h1 : eps₀ X S = 0 := up_injective (k := k) (add_comm d m) (h.trans (map_zero _).symm)
  have h2 := trace_eps₀ X S
  rw [h1, map_zero] at h2
  exact zero_ne_one h2

include S in
lemma sph_scalar (m : ℤ) (f : EE (OO X.left) m ⟶ EE (OO X.left) m) : ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨g, rfl⟩ := (shiftFunctor (D X.left) m).map_surjective f
  obtain ⟨c, rfl⟩ := S.degreeZero.surjective g
  refine ⟨c, ?_⟩
  rw [S.degreeZero_normalization, Functor.map_smul, (shiftFunctor (D X.left) m).map_id]

lemma sph_top (m : ℤ) (f : EE (OO X.left) m ⟶ EE (OO X.left) (m + d)) :
    ∃ c : k, f = c • eps X S m := by
  obtain ⟨g, rfl⟩ := up_surjective (k := k) (add_comm d m) f
  refine ⟨S.trace g, ?_⟩
  conv_lhs => rw [eq_smul_eps₀ X S g, map_smul]
  rfl

include S in
lemma sph_other (m n : ℤ) (f : EE (OO X.left) m ⟶ EE (OO X.left) n) (h : n ≠ m)
    (h' : n ≠ m + d) : f = 0 := by
  obtain ⟨g, rfl⟩ := up_surjective (k := k) (show (n - m) + m = n by omega) f
  have := S.vanish (n - m) (by omega) (by omega)
  rw [Subsingleton.elim g 0, map_zero]

include S in
lemma sph_finite (M : D X.left) (hM : boundedCoherent X.left M) (m : ℤ) :
    Module.Finite k (EE (OO X.left) m ⟶ M) := by
  have := ((S.finiteHom M hM).1 (-m)).2
  exact Module.Finite.of_injective (dn (k := k) (add_neg_cancel m)) (dn_injective _)

include S in
lemma sph_supp (M : D X.left) (hM : boundedCoherent X.left M) :
    {m | Nontrivial (EE (OO X.left) m ⟶ M)}.Finite := by
  have h1 := (S.finiteHom M hM).2.2
  refine (h1.preimage (f := fun m => -m) (fun a _ b _ h => neg_injective h)).subset fun m hm => ?_
  have : Nontrivial (EE (OO X.left) m ⟶ M) := hm
  exact (dn_injective (k := k) (A := structureObject k X) (M := M) (add_neg_cancel m)).nontrivial

include S in
lemma sph_left (M : D X.left) (hM : boundedCoherent X.left M) (m : ℤ)
    (g : M ⟶ EE (OO X.left) (m + d)) (hg : ∀ e : EE (OO X.left) m ⟶ M, e ≫ g = 0) : g = 0 := by
  by_contra h
  obtain ⟨b, hb⟩ := S.left_nondegenerate M hM (m + d) g h
  obtain ⟨e, rfl⟩ := dn_surjective (k := k) (show m + (d - (m + d)) = 0 by omega) b
  apply hb
  rw [traceComposition, ← Category.assoc, ← dn_comp, hg, map_zero, zero_comp, map_zero]

include S in
lemma sph_right (M : D X.left) (hM : boundedCoherent X.left M) (m : ℤ)
    (e : EE (OO X.left) m ⟶ M) (he : ∀ g : M ⟶ EE (OO X.left) (m + d), e ≫ g = 0) : e = 0 := by
  by_contra h
  have h1 : dn (k := k) (show m + (d - (m + d)) = 0 by omega) e ≠ 0 := fun h2 =>
    h (dn_injective (k := k) _ (h2.trans (map_zero _).symm))
  obtain ⟨a, ha⟩ := S.right_nondegenerate M hM (m + d) _ h1
  apply ha
  rw [traceComposition, ← Category.assoc, ← dn_comp, he, map_zero, zero_comp, map_zero]

end Spherical

/-- **Twist data of a spherical structure sheaf.** Assume that derived direct images exist
(`HasDerivedPushforwards`). Let `X` be a proper, smooth and noetherian scheme over a field `k` whose
structure sheaf is `d`-spherical (`SphericalStructure`), `p₁` and `p₂` the projections of `X ×_k X`
and `Δ` its diagonal. The twist data (`TwistData`) for the bounded coherent objects of the derived
category of `X` given by the shifts of `𝒪_X` and the functors `P M = Rp₂_* (p₁^* M)` and
`T M = Rp₂_* (ker (p₁^* M ⟶ Δ_* M))⟦1⟧`. -/
def sphericalTwistData {d : ℤ} (S : SphericalStructure k X d) :
    TwistData k (boundedCoherent X.left) d :=
  mkTwistData (adj₂ X) (βF X) (OO X.left) (l₀ X) (r₁ X) (r₂ X) (boundedCoherent X.left)
    (isIso_ζ X) (l₀_r X) d S.positive.ne' (mem_E X) (sph_scalar X S) (eps X S) (eps_ne X S)
    (sph_top X S) (sph_other X S) (sph_finite X S) (sph_left X S) (sph_right X S)
    (fun M hM => decomposition X M hM (sph_finite X S M hM) (sph_supp X S M hM))
    (fun hN hQ x => exists_fibre hN hQ x)

end

end MathlibExt.AlgebraicGeometry.EvaluationTwist
