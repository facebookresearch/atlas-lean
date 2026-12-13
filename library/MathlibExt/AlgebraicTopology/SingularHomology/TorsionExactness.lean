/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.CircleDegree
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import MathlibExt.Topology.Homotopy.MappingCylinder
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Data.ZMod.QuotientGroup
import MathlibExt.Topology.Hurewicz
import MathlibExt.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Two failures of exactness in integral singular homology

Use the pair consisting of a circle power mapping cylinder and its bottom circle. Taking
torsion loses exactness at relative homology; removing torsion loses it at ambient homology.
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology Function Set
open scoped unitInterval
namespace HomologyTorsionDefect

local notation "𝕋" => UnitAddCircle
local notation "Z" => (AddCommGrpCat.of ℤ)
private abbrev H (n : ℕ) := (singularHomologyFunctor AddCommGrpCat.{0} n).obj Z
private abbrev C₁ := (H 1).obj (TopCat.of 𝕋)
private abbrev C₂ := (H 1).obj (TopCat.of (𝕋 × 𝕋))

private def coord {X A : Type} [TopologicalSpace X] [PathConnectedSpace X] [AddCommGroup A]
    (x : X) (e : FundamentalGroup X x ≃* Multiplicative A) : (H 1).obj (TopCat.of X) ≃+ A :=
  let h := MathlibExt.Topology.HurewiczWanted.Topology.Hurewicz.hurewicz_h1_abelianization X x
  h.some.symm.trans ((e.abelianizationCongr.trans Group.Abelianization.equivOfComm.symm).toAdditive)

abbrev circle : ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).obj (TopCat.of 𝕋) ≃+ ℤ :=
  AddCircle.homologyWindingIso.addCommGroupIsoToAddEquiv

private def prodLoops : FundamentalGroup (𝕋 × 𝕋) (0, 0) ≃*
    FundamentalGroup 𝕋 0 × FundamentalGroup 𝕋 0 where
  toFun g := (.of (Path.Homotopic.projLeft g.asHom), .of (Path.Homotopic.projRight g.asHom))
  invFun g := .of (Path.Homotopic.prod g.1.asHom g.2.asHom)
  left_inv g := End.ext (Path.Homotopic.prod_projLeft_projRight g.asHom)
  right_inv _ := Prod.ext (End.ext (Path.Homotopic.projLeft_prod ..))
    (End.ext (Path.Homotopic.projRight_prod ..))
  map_mul' a b := Prod.ext ((FundamentalGroup.map ContinuousMap.fst (0, 0)).map_mul a b)
    ((FundamentalGroup.map ContinuousMap.snd (0, 0)).map_mul a b)

private def torus : C₂ ≃+ ℤ × ℤ := coord (0, 0) (prodLoops.trans
  (((AddCircle.windingNumberIso 0).prodCongr (AddCircle.windingNumberIso 0)).trans
    (MulEquiv.prodMultiplicative ℤ ℤ).symm))

private def push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :=
  ((H 1).map (TopCat.ofHom f)).hom
private lemma push_comp {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] (g : C(Y, B)) (f : C(X, Y)) (x : (H 1).obj (TopCat.of X)) :
    push (g.comp f) x = push g (push f x) := by
  exact ConcreteCategory.congr_hom ((H 1).map_comp (TopCat.ofHom f) (TopCat.ofHom g)) x
private lemma push_id (x : C₁) : push (ContinuousMap.id 𝕋) x = x :=
  ConcreteCategory.congr_hom ((H 1).map_id (TopCat.of 𝕋)) x

private lemma push_const (x : C₁) : push (ContinuousMap.const 𝕋 (0 : 𝕋)) x = 0 := by
  let a := ContinuousMap.const 𝕋 PUnit.unit
  let b := ContinuousMap.const PUnit (0 : 𝕋)
  change push (b.comp a) x = 0; rw [push_comp]
  have hh := MathlibExt.Topology.HurewiczWanted.Topology.Hurewicz.hurewicz_h1_abelianization
    PUnit PUnit.unit
  have zs : Subsingleton (Group.Abelianization (FundamentalGroup PUnit PUnit.unit)) :=
    (Group.Abelianization.surjective_of _).subsingleton
  have := hh.some.symm.injective.subsingleton
  rw [Subsingleton.elim (push a x) 0, map_zero]

private abbrev i₁ : C(𝕋, 𝕋 × 𝕋) := (ContinuousMap.id 𝕋).prodMk (.const _ 0)
private abbrev i₂ : C(𝕋, 𝕋 × 𝕋) := (ContinuousMap.const _ 0).prodMk (.id 𝕋)
private abbrev proj : C₂ →+ C₁ × C₁ := (push ContinuousMap.fst).prod (push ContinuousMap.snd)
private lemma axes (x y : C₁) : proj (push i₁ x + push i₂ y) = (x, y) := by
  ext <;> dsimp only [proj, AddMonoidHom.prod_apply] <;> rw [map_add]
  · rw [← push_comp, ← push_comp]
    exact (congrArg₂ (· + ·) (push_id x) (push_const y)).trans (add_zero _)
  · rw [← push_comp, ← push_comp]
    exact (congrArg₂ (· + ·) (push_const x) (push_id y)).trans (zero_add _)

-- The projection map is split surjective between groups both isomorphic to ℤ². An
-- arbitrary Hurewicz coordinate suffices: no natural choice of this isomorphism is needed.
private lemma proj_inj : Injective proj := by
  let e := torus.trans (circle.prodCongr circle).symm
  let u := (proj.comp e.symm.toAddMonoidHom).toIntLinearMap
  have : IsNoetherianRing ℤ := PrincipalIdealRing.isNoetherianRing
  have := (circle.prodCongr circle).toIntLinearEquiv.isNoetherian_iff.mpr
    (inferInstance : IsNoetherian ℤ (ℤ × ℤ))
  have sur : Surjective u := fun ⟨x, y⟩ ↦ ⟨e (push i₁ x + push i₂ y), by
    change proj (e.symm (e _)) = _; rw [e.symm_apply_apply, axes]⟩
  intro a b h; exact e.injective (IsNoetherian.injective_of_surjective_endomorphism u sur
    (show u (e a) = u (e b) by change proj (e.symm (e a)) = proj (e.symm (e b)); simpa using h))

private def plus : C(𝕋 × 𝕋, 𝕋) := ⟨fun z ↦ z.1 + z.2, continuous_add⟩
private lemma push_plus (a : C₂) : push plus a = (proj a).1 + (proj a).2 := by
  have split := proj_inj (axes (proj a).1 (proj a).2)
  conv_lhs => rw [← split]
  rw [map_add, ← push_comp, ← push_comp]
  have l : plus.comp i₁ = .id 𝕋 := by ext; simp [plus, i₁]
  have r : plus.comp i₂ = .id 𝕋 := by ext; simp [plus, i₂]
  rw [l, r, push_id, push_id]

@[expose] def power (n : ℕ) : C(𝕋, 𝕋) := ⟨fun x ↦ n • x, by fun_prop⟩
private lemma power_read (n : ℕ) (x : C₁) : push (power n) x = n • x := by
  induction n with
  | zero => rw [show power 0 = ContinuousMap.const 𝕋 0 by ext; simp [power], push_const, zero_smul]
  | succ n ih =>
    let f := (power n).prodMk (ContinuousMap.id 𝕋)
    have eq : power (n + 1) = plus.comp f := by ext; simp [power, plus, f, succ_nsmul]
    rw [eq, push_comp, push_plus]
    change push ContinuousMap.fst (push f x) + push ContinuousMap.snd (push f x) = _
    rw [← push_comp, ← push_comp]
    exact (congrArg₂ (· + ·) ih (push_id x)).trans (succ_nsmul x n).symm

/-- **The circle power map multiplies integral first homology by its exponent.**
For the circle of turns, $x\mapsto nx$ sends every integral first homology class $c$ to $nc$.
The proof uses the two coordinate circles of the torus to compute how addition acts on
first homology, without identifying a chosen Hurewicz isomorphism as natural.

Source: Derived here for the exactness question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.3, Exercise 1, p. 165, using the degree-one Hurewicz theorem (Theorem 2A.1). -/
theorem circle_power (n : ℕ) (x : ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).obj
    (TopCat.of 𝕋)) : (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).map
      (TopCat.ofHom (power n))) x = n • x := power_read n x

-- Read the bottom on a complex disk: interpolate its unit-circle coordinate to zero at
-- the glued end. This proves embeddedness without assuming the quotient is Hausdorff.
private def radial (n : ℕ) : C(MappingCylinder (power n), ℂ) := by
  let rim := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let a : C(𝕋 × I, ℂ) := ⟨fun z ↦ (1 - (z.2 : ℝ)) • ((rim z.1 : Circle) : ℂ), by fun_prop⟩
  let b := Sum.elim a (fun _ : 𝕋 ↦ (0 : ℂ))
  refine ⟨Quot.lift b (by rintro _ _ ⟨x, rfl, rfl⟩; simp [b, a]), ?_⟩
  exact continuous_quot_lift _ (a.continuous.sumElim continuous_const)

theorem bottom_embedding (n : ℕ) : IsEmbedding (MappingCylinder.source (power n)) := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  apply IsEmbedding.of_comp (MappingCylinder.source (power n)).continuous (radial n).continuous
  have eq : radial n ∘ MappingCylinder.source (power n) = fun x ↦ ((e x : Circle) : ℂ) := by
    funext x; change (1 - (0 : ℝ)) • ((e x : Circle) : ℂ) = _; simp
  rw [eq]; exact IsEmbedding.subtypeVal.comp e.isEmbedding

/-- **The bottom circle in a power mapping cylinder is an embedded topological pair.**
Use the actual mapping cylinder of $x\mapsto nx$ on $\mathbb R/\mathbb Z$, with the source
circle at height zero as subspace. A continuous map to the complex plane restricts to the
unit circle parametrization on the bottom and contracts to zero at the glued end.

Source: The two failures of exactness are posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.3, Exercise 1, p. 165. This choice of witnessing pair is derived here; the
mapping cylinder and its retraction are described in Chapter 0, pp. 2–3. -/
@[expose] def pair (n : ℕ) : TopPair := TopPair.of (X := TopCat.of (MappingCylinder (power n)))
  (A := TopCat.of 𝕋) (TopCat.ofHom (MappingCylinder.source (power n))) (bottom_embedding n)

private abbrev IMap (n k : ℕ) := (H k).map (pair n).map
private abbrev JMap (n : ℕ) := singularHomologyPairQuotientMap AddCommGrpCat Z (pair n) 1
private abbrev DMap (n : ℕ) := (relativeSingularBoundary AddCommGrpCat Z 0).app (pair n)

private def retIso (n k : ℕ) : (H k).obj (pair n).fst ≅ (H k).obj (TopCat.of 𝕋) where
  hom := (H k).map (TopCat.ofHom (MappingCylinder.retract (power n)))
  inv := (H k).map (TopCat.ofHom (MappingCylinder.target (power n)))
  hom_inv_id := by
    erw [← Functor.map_comp, ← (H k).map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (MappingCylinder.deformation (power n)).toHomotopy.symm Z k
  inv_hom_id := by erw [← Functor.map_comp, ← (H k).map_id]; rfl

def ambient (n : ℕ) : ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).obj (pair n).fst ≃+ ℤ :=
  (retIso n 1).addCommGroupIsoToAddEquiv.trans circle
private lemma incl_read (n : ℕ) (x : C₁) : ambient n (IMap n 1 x) = n • circle x := by
  rw [← map_nsmul]; apply congrArg circle
  change (((H 1).map (pair n).map ≫ (retIso n 1).hom) x) = _
  change (((H 1).map _ ≫ (H 1).map _) x) = _
  erw [← Functor.map_comp]; exact power_read n x

private lemma inc_zero_iso (n : ℕ) : IsIso (IMap n 0) := by
  have eq : IMap n 0 ≫ (retIso n 0).hom = (H 0).map (TopCat.ofHom (power n)) := by
    change (H 0).map _ ≫ (H 0).map _ = _; erw [← Functor.map_comp]; rfl
  have hpow : IsIso ((H 0).map (TopCat.ofHom (power n))) :=
    TopCat.isIso_singularHomologyMap_zero_of_pathConnected _ Z
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ (retIso n 0).isIso_hom hpow eq

private abbrev seqExact (n : ℕ) := singularPairShortComplex_shortExact AddCommGrpCat Z (pair n)

/-- **The relative boundary to degree zero vanishes for the power mapping cylinder.**
The inclusion of the bottom circle induces an isomorphism in degree zero: after retracting
the mapping cylinder, it induces the degree-zero homology map of a circle self-map. Thus
the connecting map from relative first homology to the zeroth homology of the circle is zero.

Source: Derived for the examples posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.3, Exercise 1, p. 165, using the long exact sequence of a pair (§2.1). -/
theorem boundary_zero (n : ℕ) : (relativeSingularBoundary AddCommGrpCat Z 0).app (pair n) = 0 := by
  have := inc_zero_iso n
  apply (cancel_mono (IMap n 0)).mp; erw [zero_comp]; exact (seqExact n).δ_comp 1 0 rfl

private lemma onto (n : ℕ) : Surjective (JMap n) := by
  have e := (ShortComplex.ab_exact_iff_function_exact _).mp ((seqExact n).homology_exact₃ 1 0 rfl)
  change Function.Exact (JMap n) (DMap n) at e
  intro x; exact (e x).mp (by unfold DMap; erw [boundary_zero]; rfl)

private lemma exactAtAmbient (n : ℕ) : Function.Exact (IMap n 1) (JMap n) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp ((seqExact n).homology_exact₂ 1)

private def fromInt (n : ℕ) :
    ℤ →+ (relativeSingularHomologyFunctor AddCommGrpCat Z 1).obj (pair n) :=
  (JMap n).hom.comp (ambient n).symm.toAddMonoidHom
private lemma fromInt_ker (n : ℕ) : (fromInt n).ker = AddSubgroup.zmultiples (n : ℤ) := by
  ext k; rw [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff]; constructor
  · intro h; obtain ⟨x, hx⟩ := (exactAtAmbient n ((ambient n).symm k)).mp h
    have eq := congrArg (ambient n) hx
    erw [incl_read n x, (ambient n).apply_symm_apply] at eq
    exact ⟨circle x, by simpa [nsmul_eq_mul, zsmul_eq_mul, mul_comm] using eq⟩
  · rintro ⟨l, hl⟩; apply (exactAtAmbient n ((ambient n).symm k)).mpr
    refine ⟨circle.symm l, (ambient n).injective ?_⟩
    rw [incl_read, circle.apply_symm_apply, (ambient n).apply_symm_apply]
    simpa [nsmul_eq_mul, zsmul_eq_mul, mul_comm] using hl

/-- **Relative first homology of the degree-$n$ power cylinder is the residue group modulo $n$.**
The first homology of the circle and of its power mapping cylinder are infinite cyclic.
In compatible coordinates the bottom inclusion multiplies by $n$. The map from ambient
to relative first homology reduces an integer modulo $n$, so its cokernel computation is
on the actual topological pair, not just a chain complex with a prescribed differential.
The formula also covers $n=0$ (where $\mathbb Z/0=\mathbb Z$) and $n=1$.

Source: Derived for the exactness questions posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.3, Exercise 1, p. 165. -/
def relative (n : ℕ) : (relativeSingularHomologyFunctor AddCommGrpCat Z 1).obj (pair n) ≃+ ZMod n :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (fromInt n)
    ((onto n).comp (ambient n).symm.surjective)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (fromInt_ker n)).trans
      (Int.quotientZMultiplesNatEquivZMod n))

private lemma relative_read (n : ℕ) (a : (H 1).obj (pair n).fst) :
    relative n (JMap n a) = (ambient n a : ZMod n) := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (fromInt n)
    ((onto n).comp (ambient n).symm.surjective)
  have h : e (QuotientAddGroup.mk (ambient n a)) = JMap n a := by
    change JMap n ((ambient n).symm (ambient n a)) = _; rw [(ambient n).symm_apply_apply]
  rw [← h]; unfold relative; simp only [AddEquiv.trans_apply]
  change (Int.quotientZMultiplesNatEquivZMod n)
    ((QuotientAddGroup.quotientAddEquivOfEq _) (e.symm (e _))) = _
  rw [e.symm_apply_apply]; rfl

/-- **One pair sequence has multiplication and reduction as its two consecutive maps.**
For the bottom circle in the degree-$n$ mapping cylinder, identify its $H_1$ and ambient
$H_1$ with the integers using the same circle coordinate after retraction. Inclusion
multiplies by $n$ and passage to relative $H_1$ reduces modulo $n$. Changing the initial
choice of circle generator changes the corresponding coordinates together.

Source: Derived for the two functors posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.3, Exercise 1, p. 165. -/
theorem pair_maps (n : ℕ) :
    (∀ x, ambient n ((((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).map (pair n).map) x) =
      n • circle x) ∧
      (∀ y, relative n (singularHomologyPairQuotientMap AddCommGrpCat Z (pair n) 1 y) =
        (ambient n y : ZMod n)) := ⟨incl_read n, relative_read n⟩

theorem target_class (n : ℕ) (x : ((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).obj
    (TopCat.of 𝕋)) : relative n (singularHomologyPairQuotientMap AddCommGrpCat Z (pair n) 1
      ((((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).map
        (TopCat.ofHom (MappingCylinder.target (power n)))) x)) = (circle x : ZMod n) := by
  erw [relative_read]; change (circle (((retIso n 1).hom) (((retIso n 1).inv) x)) : ZMod n) = _
  have he := ConcreteCategory.congr_hom (retIso n 1).inv_hom_id x
  exact congrArg (fun a ↦ (circle a : ZMod n)) he

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/- Induced maps on Mathlib's actual torsion subgroups and quotients. -/
def onTorsion (f : A →+ B) : AddCommGroup.torsion A →+ AddCommGroup.torsion B :=
  (f.comp (AddCommGroup.torsion A).subtype).codRestrict _ fun x ↦
    AddCommGroup.le_comap_torsion f x.2

def modTorsion (f : A →+ B) : A ⧸ AddCommGroup.torsion A →+ B ⧸ AddCommGroup.torsion B :=
  QuotientAddGroup.map _ _ f (AddCommGroup.le_comap_torsion f)

private lemma torsionless (e : A ≃+ ℤ) : AddCommGroup.torsion A = ⊥ := by
  have h : AddCommGroup.torsion ℤ = ⊥ :=
    AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mp inferInstance
  rw [← e.comap_torsion, h]; ext x; exact e.map_eq_zero_iff

private lemma torsionfull (n : ℕ) (hn : n ≠ 0) :
    AddCommGroup.torsion ((relativeSingularHomologyFunctor AddCommGrpCat Z 1).obj (pair n)) =
      ⊤ := by
  have : NeZero n := ⟨hn⟩
  have : Finite ((relativeSingularHomologyFunctor AddCommGrpCat Z 1).obj (pair n)) :=
    Finite.of_equiv (ZMod n) (relative n).symm.toEquiv
  exact AddCommGroup.torsion_eq_top_iff.mpr (fun _ ↦ isOfFinAddOrder_of_finite _)

private def fullEquiv (G : Type*) [AddCommGroup G] (h : AddCommGroup.torsion G = ⊤) :
    AddCommGroup.torsion G ≃+ G :=
  (AddEquiv.addSubgroupCongr h).trans AddSubgroup.topEquiv
private def freeEquiv (e : A ≃+ ℤ) : (A ⧸ AddCommGroup.torsion A) ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq (torsionless e)).trans
    (QuotientAddGroup.quotientBot.trans e)

private lemma torsion_in (n : ℕ) : onTorsion (JMap n).hom = 0 := by
  ext x; have h : x.val ∈ (⊥ : AddSubgroup _) := (torsionless (ambient n)).le x.property
  change (JMap n) x.val = 0; rw [show x.val = 0 from h]; exact map_zero _
private lemma torsion_out (n : ℕ) : onTorsion (DMap n).hom = 0 := by
  ext x; change (DMap n) x.val = 0; unfold DMap; rw [boundary_zero]; rfl
private lemma free_out (n : ℕ) (hn : n ≠ 0) : modTorsion (JMap n).hom = 0 := by
  apply AddMonoidHom.ext; intro z; induction z using QuotientAddGroup.induction_on with
  | _ x =>
    change QuotientAddGroup.mk ((JMap n) x) = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr; rw [torsionfull n hn]; trivial
private lemma free_read (n : ℕ) (x : C₁ ⧸ AddCommGroup.torsion C₁) :
    freeEquiv (ambient n) (modTorsion (IMap n 1).hom x) = n • freeEquiv circle x := by
  induction x using QuotientAddGroup.induction_on with | _ x => exact incl_read n x

/-- **Taking torsion destroys exactness at relative first homology.**
In the mapping cylinder of degree $n\ge2$ relative to its bottom circle, applying the
torsion-subgroup operation to the two arrows around relative $H_1$ gives two zero maps.
The entire middle group is cyclic of order $n$, so its nonzero classes cannot lie in the
incoming image. This witnesses the failure of the pair exactness axiom for torsion homology.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.3, Exercise 1, p. 165. The mapping-cylinder witness and its defect are derived here. -/
theorem torsion_failure (n : ℕ) (hn : 2 ≤ n) : ¬ Function.Exact
    (onTorsion (singularHomologyPairQuotientMap AddCommGrpCat Z (pair n) 1).hom)
    (onTorsion ((relativeSingularBoundary AddCommGrpCat Z 0).app (pair n)).hom) := by
  have : Fact (1 < n) := ⟨hn⟩
  let e := (fullEquiv _ (torsionfull n (by omega))).trans (relative n)
  intro h; obtain ⟨y, hy⟩ := (h (e.symm 1)).mp (by rw [torsion_out]; rfl)
  rw [torsion_in] at hy
  have he := congrArg e hy; change e 0 = e (e.symm 1) at he
  rw [map_zero, e.apply_symm_apply] at he; exact zero_ne_one he

/-- **Removing torsion destroys exactness one term earlier, at the ambient first homology.**
In the degree-$n$ circle mapping cylinder for $n\ge2$, quotienting each group by its torsion
leaves the first two terms infinite cyclic; the inclusion still acts by multiplication by
$n$. The next term is zero, so every ambient class is in the kernel, but the class with
coordinate one is not in the image. Thus quotienting out torsion also fails the pair axiom.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.3, Exercise 1, p. 165. The witness at two adjacent terms is derived here. -/
theorem mod_failure (n : ℕ) (hn : 2 ≤ n) : ¬ Function.Exact
    (modTorsion (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).map (pair n).map).hom)
    (modTorsion (singularHomologyPairQuotientMap AddCommGrpCat Z (pair n) 1).hom) := by
  intro h; let e := freeEquiv (ambient n)
  obtain ⟨y, hy⟩ := (h (e.symm 1)).mp (by erw [free_out n (by omega)]; rfl)
  have eq := congrArg e hy; erw [free_read n y, e.apply_symm_apply] at eq
  have dvd : (n : ℤ) ∣ 1 := ⟨freeEquiv circle y, (by simpa [nsmul_eq_mul] using eq.symm)⟩
  have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) dvd; omega

private lemma free_range (n : ℕ) :
    ((modTorsion (IMap n 1).hom).range.map (freeEquiv (ambient n)).toAddMonoidHom) =
      AddSubgroup.zmultiples (n : ℤ) := by
  ext k; rw [AddSubgroup.mem_zmultiples_iff]; constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; refine ⟨freeEquiv circle y, ?_⟩
    erw [free_read n y]; exact mul_comm ..
  · rintro ⟨l, rfl⟩
    let y := (freeEquiv circle).symm l
    refine ⟨_, ⟨y, rfl⟩, ?_⟩; change freeEquiv (ambient n) (modTorsion (IMap n 1).hom y) = _
    rw [free_read, (freeEquiv circle).apply_symm_apply]; exact mul_comm ..

/-- **The two exactness defects of a power cylinder are cyclic of the same order.**
For positive $n$, the outgoing maps at the two tested terms are zero. Divide each middle
group by the incoming image, first at the relative torsion group and then at the ambient
group modulo torsion. Both resulting defect groups are $\mathbb Z/n$. For $n=1$ both
vanish; for composite $n$ the defects retain the full modulus, not just its prime divisors.

Source: Derived for the failures posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.3, Exercise 1, p. 165. -/
def defects (n : ℕ) (hn : n ≠ 0) :
    ((AddCommGroup.torsion ((relativeSingularHomologyFunctor AddCommGrpCat Z 1).obj (pair n)) ⧸
      (onTorsion (singularHomologyPairQuotientMap AddCommGrpCat Z (pair n) 1).hom).range) ≃+
        ZMod n) ×
    ((((((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).obj (pair n).fst) ⧸
      AddCommGroup.torsion
        (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).obj (pair n).fst)) ⧸
      (modTorsion (((singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z).map
        (pair n).map).hom).range) ≃+ ZMod n) := by
  let e := freeEquiv (ambient n)
  refine ⟨?_, (QuotientAddGroup.congr _ _ e (free_range n)).trans
    (Int.quotientZMultiplesNatEquivZMod n)⟩
  have bot : (onTorsion (JMap n).hom).range = ⊥ := by rw [torsion_in]; simp
  exact (QuotientAddGroup.quotientAddEquivOfEq bot).trans (QuotientAddGroup.quotientBot.trans
    ((fullEquiv _ (torsionfull n hn)).trans (relative n)))

theorem defect_outgoing (n : ℕ) (hn : n ≠ 0) :
    onTorsion ((relativeSingularBoundary AddCommGrpCat Z 0).app (pair n)).hom = 0 ∧
    modTorsion (singularHomologyPairQuotientMap AddCommGrpCat Z (pair n) 1).hom = 0 :=
  ⟨torsion_out n, free_out n hn⟩

end HomologyTorsionDefect
