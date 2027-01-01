/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Transfer on full scalar cochains of simplicial orbits

Sum over group elements (with multiplicities), not over distinct points. Thus no freeness
is needed in the algebraic descent result. In the free case this is a sum over the sheets.
-/

public noncomputable section
open CategoryTheory Limits Opposite HomologicalComplex AlgebraicTopology
open scoped Simplicial BigOperators

namespace SimplicialOrbitTransfer

variable {G : Type} [Group G]
abbrev Space (G : Type) [Group G] := SimplicialObject (Action (Type 0) G)
variable (X : Space G)
abbrev forgetSpace := X ⋙ Action.forget (Type 0) G

abbrev rel (m : SimplexCategoryᵒᵖ) (x y : (X.obj m).V) :=
  letI : MulAction G (X.obj m).V := Action.instMulAction (X.obj m)
  MulAction.orbitRel G (X.obj m).V y x

lemma comm {a b : SimplexCategoryᵒᵖ} (u : a ⟶ b) (g : G) (x : (X.obj a).V) :
    (X.map u).hom ((X.obj a).ρ g x) = (X.obj b).ρ g ((X.map u).hom x) :=
  ConcreteCategory.congr_hom ((X.map u).comm g) x

-- The degreewise orbit quotient; simplex operators descend by equivariance.
@[expose] def quotient : SSet.{0} where
  obj m := Quot (rel X m)
  map u := ↾Quot.map (X.map u).hom (by rintro x _ ⟨g, rfl⟩; exact ⟨g, (comm X u g x).symm⟩)
  map_id m := by
    apply ConcreteCategory.hom_ext; rintro ⟨x⟩; change Quot.mk _ ((X.map (𝟙 m)).hom x) = _
    rw [X.map_id]; rfl
  map_comp u v := by
    apply ConcreteCategory.hom_ext; rintro ⟨x⟩
    change Quot.mk _ ((X.map (u ≫ v)).hom x) = _; rw [X.map_comp]; rfl

@[expose] def project : forgetSpace X ⟶ quotient X where
  app _ := ↾Quot.mk _
  naturality _ _ _ := rfl

@[expose] def translate (g : G) : forgetSpace X ⟶ forgetSpace X where
  app m := ((X.obj m).ρ g).asHom
  naturality {a b} u := by apply ConcreteCategory.hom_ext; intro x; exact (comm X u g x).symm

variable (F : Type) [Field F]

@[expose] def coscalar (Y : SSet.{0}) : CosimplicialObject (ModuleCat F) where
  obj a := ModuleCat.of F (Y.obj (op a) → F)
  map u := ModuleCat.ofHom (LinearMap.funLeft F F (Y.map u.op))
  map_id a := by rw [op_id, Y.map_id]; rfl
  map_comp u v := by rw [op_comp, Y.map_comp]; rfl

abbrev C (Y : SSet.{0}) := (alternatingCofaceMapComplex _).obj (coscalar F Y)

def pullCos {Y Z : SSet.{0}} (f : Y ⟶ Z) : coscalar F Z ⟶ coscalar F Y where
  app m := ModuleCat.ofHom (LinearMap.funLeft F F (f.app (op m)))
  naturality {a b} u := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro q; funext x
    exact congrArg q (ConcreteCategory.congr_hom (f.naturality u.op) x).symm

abbrev pull {Y Z : SSet.{0}} (f : Y ⟶ Z) := (alternatingCofaceMapComplex _).map (pullCos F f)

variable [Fintype G]
private def norm (m : SimplexCategoryᵒᵖ) (q : (X.obj m).V → F) : (quotient X).obj m → F :=
  Quot.lift (fun x => ∑ g : G, q ((X.obj m).ρ g x)) (by
    rintro x _ ⟨t, rfl⟩
    change (∑ g : G, q ((X.obj m).ρ g x)) = ∑ g : G, q ((X.obj m).ρ g ((X.obj m).ρ t x))
    have he (g : G) : (X.obj m).ρ g ((X.obj m).ρ t x) = (X.obj m).ρ (g * t) x := by
      rw [map_mul]; rfl
    simp only [he]; exact (Equiv.sum_comp (Equiv.mulRight t) fun g => q ((X.obj m).ρ g x)).symm)

private def traceAt (m : SimplexCategoryᵒᵖ) : ((X.obj m).V → F) →ₗ[F] ((quotient X).obj m → F) where
  toFun := norm X F m
  map_add' q r := by
    funext z; induction z using Quot.inductionOn with | h x => exact Finset.sum_add_distrib
  map_smul' a q := by
    funext z; induction z using Quot.inductionOn with | h x => exact (Finset.mul_sum ..).symm

private def traceCos : coscalar F (forgetSpace X) ⟶ coscalar F (quotient X) where
  app m := ModuleCat.ofHom (traceAt X F (op m))
  naturality {a b} u := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro q; funext z
    induction z using Quot.inductionOn with | h x =>
      change ∑ g : G, q ((X.map u.op).hom ((X.obj _).ρ g x)) = _
      simp_rw [comm]; rfl

/-- **The orbit transfer sums all translates of a simplex.** For a finite group acting on
a simplicial set, the scalar cochain transfer to its orbit quotient sums the values on all
translates of a representative simplex. Equivariance of simplex operators makes this a
morphism of the alternating coface complexes; stabilizers are counted with multiplicity.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, pp. 321–322 and Example 3G.6, printed p. 325, for transfer in
a free finite-group quotient. The degreewise simplicial orbit version is derived here. -/
def trace : C F (forgetSpace X) ⟶ C F (quotient X) :=
  (alternatingCofaceMapComplex _).map (traceCos X F)

lemma trace_read (n : ℕ) (q : (C F (forgetSpace X)).X n) (x : (X.obj (op ⦋n⦌)).V) :
    (trace X F).f n q ((project X).app _ x) = ∑ g : G, q ((X.obj _).ρ g x) := by rfl

lemma project_trace : pull F (project X) ≫ trace X F = Fintype.card G • 𝟙 _ := by
  apply HomologicalComplex.hom_ext; intro n; apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
  funext z; obtain ⟨x⟩ := z
  change (∑ g : G, q (Quot.mk _ ((X.obj _).ρ g x))) = Fintype.card G • q (Quot.mk _ x)
  have eq (g : G) : Quot.mk (rel X _) ((X.obj _).ρ g x) = Quot.mk _ x := (Quot.sound ⟨g, rfl⟩).symm
  simp [eq]

lemma trace_project : trace X F ≫ pull F (project X) = ∑ g : G, pull F (translate X g) := by
  apply HomologicalComplex.hom_ext; intro n; apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
  have he := (HomologicalComplex.eval _ _ n).map_sum (fun g => pull F (translate X g)) Finset.univ
  change _ = (((HomologicalComplex.eval _ _ n).map (∑ g : G, pull F (translate X g))).hom) q
  rw [he, ModuleCat.hom_sum, LinearMap.sum_apply]; funext x
  exact (Finset.sum_apply x Finset.univ
    (fun (g : G) (y : (X.obj (op ⦋n⦌)).V) => q ((X.obj _).ρ g y))).symm

abbrev H (Y : SSet.{0}) (n : ℕ) := (C F Y).homology n
abbrev restriction (n : ℕ) := (homologyMap (pull F (project X)) n).hom
abbrev transfer (n : ℕ) := (homologyMap (trace X F) n).hom
abbrev moved (n : ℕ) (g : G) := (homologyMap (pull F (translate X g)) n).hom

lemma transfer_restrict (n : ℕ) (z : H F (quotient X) n) :
    transfer X F n (restriction X F n z) = (Fintype.card G : F) • z := by
  let hF := homologyFunctor (ModuleCat F) (.up ℕ) n
  have h := congrArg hF.map (project_trace X F)
  rw [hF.map_comp, hF.map_nsmul, hF.map_id] at h
  refine (ConcreteCategory.congr_hom h z).trans ?_
  change (Fintype.card G • (𝟙 _ : H F (quotient X) n ⟶ _)).hom z = _
  rw [ModuleCat.hom_nsmul, Nat.cast_smul_eq_nsmul]; rfl

lemma restrict_transfer (n : ℕ) (v : H F (forgetSpace X) n) :
    restriction X F n (transfer X F n v) = ∑ g : G, moved X F n g v := by
  let hF := homologyFunctor (ModuleCat F) (.up ℕ) n
  have h := congrArg hF.map (trace_project X F); rw [hF.map_comp, hF.map_sum] at h
  refine (ConcreteCategory.congr_hom h v).trans ?_
  change (∑ g : G, hF.map (pull F (translate X g))).hom v = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]; rfl

omit [Fintype G] in
lemma restrict_fixed (n : ℕ) (z : H F (quotient X) n) (g : G) :
    moved X F n g (restriction X F n z) = restriction X F n z := by
  have h : pull F (project X) ≫ pull F (translate X g) = pull F (project X) := by
    apply HomologicalComplex.hom_ext; intro m; apply ModuleCat.hom_ext; apply LinearMap.ext
    intro q; funext x; exact congrArg q (Quot.sound ⟨g, rfl⟩).symm
  exact ConcreteCategory.congr_hom ((homologyMap_comp ..).symm.trans
    (congrArg (fun f => homologyMap f n) h)) z

/-- **Orbit restriction identifies cohomology with the invariant classes in tame characteristic.**
For a finite group acting on a simplicial set and a field in which the group order is
nonzero, pullback from the degreewise orbit quotient is injective. Its range in every degree
is exactly the classes fixed by all group pullbacks. An invariant class lifts by transfer
divided by the group order.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Proposition 3G.1, printed pp. 321–322, and Example 3G.6,
printed p. 325, for a finite covering action. The simplicial orbit formulation is derived here. -/
theorem restriction_range (h : (Fintype.card G : F) ≠ 0) (n : ℕ) :
    Function.Injective (restriction X F n) ∧ ∀ v : H F (forgetSpace X) n,
      v ∈ (restriction X F n).range ↔ ∀ g, moved X F n g v = v := by
  constructor
  · intro a b eq; have k := congrArg (transfer X F n) eq
    rw [transfer_restrict, transfer_restrict] at k
    have e := congrArg (fun x : H F (quotient X) n => (Fintype.card G : F)⁻¹ • x) k
    simpa only [smul_smul, inv_mul_cancel₀ h, one_smul] using e
  · intro v; constructor
    · rintro ⟨z, rfl⟩; exact restrict_fixed X F n z
    · intro hv; refine ⟨(Fintype.card G : F)⁻¹ • transfer X F n v, ?_⟩
      rw [map_smul, restrict_transfer]; simp only [hv, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ h, one_smul]

end SimplicialOrbitTransfer
