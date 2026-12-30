/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import MathlibExt.Algebra.Homology.HomCochainComplex
public import MathlibExt.Algebra.Homology.LinearHomCochainComplex
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import MathlibExt.Algebra.Homology.HomologicalComplex.MapHomologyIso
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.CategoryTheory.Abelian.Injective.Basic
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-!
# Singular cohomology over a commutative ring and its field duality

Over a commutative ring $k$, an abelian-group cochain on integral singular chains and a
$k$-linear cochain on $k$-valued singular chains are specified by the same values on singular
simplices. This comparison respects the coboundary, not just the groups in each degree. Over a
semisimple commutative ring, for example a field, the linear dual is exact, so the cohomology of
the linear cochains is the linear dual of homology. Hatcher's field-coefficient statement is the
special case where $k$ is a field.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1,
  pp. 198–199 (field coefficients), p. 201 (pullback). Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex
open scoped Simplicial

universe u

namespace AlgebraicTopology

private theorem faceFormula (k : Type u) [AddCommGroup k] {C : Type*} [Category* C]
    [Preadditive C] [HasCoproducts.{u} C]
    (S : SSet.{u}) {R V : C} (v : (R ⟶ V) →+ k) {n : ℕ} (φ : (S.chainComplex R).X n ⟶ V)
    (σ : S _⦋n + 1⦌) :
    v (S.ιChainComplex σ ≫ (S.chainComplex R).d _ n ≫ φ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • v (S.ιChainComplex (S.δ i σ) ≫ φ) := by
  rw [← Category.assoc, S.ιChainComplex_d, Preadditive.sum_comp, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Preadditive.zsmul_comp, map_zsmul]

section comparison

variable (k : Type u) [CommRing k] (X : TopCat.{u})

private abbrev vChains := (singularChainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)
private abbrev ZC := singularIntegralChainFunctor.{u}.obj X
private abbrev VC := (vChains k).obj X
private abbrev Zdual := (homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of k)).obj
  (op (ZC X))
private abbrev Vdual := (linearHomCochainComplexFunctor k (ModuleCat k) (ModuleCat.of k k)).obj
  (op (VC k X))
private abbrev VdualAb := ((forget₂ (ModuleCat k) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
  (Vdual k X)

private abbrev zUnit := AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of k)

private def vUnit : (ModuleCat.of k k ⟶ ModuleCat.of k k) ≃+ k :=
  (ModuleCat.homLinearEquiv (S := k)).toAddEquiv.trans
    (LinearMap.ringLmapEquivSelf k k k).toAddEquiv

private def summandValues {C : Type*} [Category.{u} C] [Preadditive C] {ι : Type u}
    (R V : C) [HasCoproduct fun _ : ι => R] : ((∐ fun _ : ι => R) ⟶ V) ≃+ (ι → (R ⟶ V)) where
  toFun φ σ := Sigma.ι (fun _ : ι => R) σ ≫ φ
  invFun := Sigma.desc
  left_inv _ := Sigma.hom_ext _ _ fun _ => Sigma.ι_comp_desc _ _
  right_inv _ := funext fun _ => Sigma.ι_comp_desc _ _
  map_add' _ _ := funext fun _ => Preadditive.comp_add ..

private abbrev idx (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

private def coordZ (n : ℕ) : ((ZC X).X n ⟶ AddCommGrpCat.of k) ≃+ (idx X n → k) :=
  (summandValues (ι := idx X n) singularIntegralCoefficients (AddCommGrpCat.of k)).trans
    (AddEquiv.piCongrRight fun _ => zUnit k)

private def coordV (n : ℕ) : ((VC k X).X n ⟶ ModuleCat.of k k) ≃+ (idx X n → k) :=
  (summandValues (ι := idx X n) (ModuleCat.of k k) (ModuleCat.of k k)).trans
    (AddEquiv.piCongrRight fun _ => vUnit k)

private def term (n : ℕ) : (Zdual k X).X n ≅ (VdualAb k X).X n :=
  ((coordZ k X n).trans (coordV k X n).symm).toAddCommGrpIso

private lemma values_term (n : ℕ) (φ : (Zdual k X).X n) :
    coordV k X n ((term k X n).hom φ) = coordZ k X n φ := (coordV k X n).apply_symm_apply _

private theorem term_comm (n : ℕ) : (term k X n).hom ≫ (VdualAb k X).d n (n + 1) =
    (Zdual k X).d n (n + 1) ≫ (term k X (n + 1)).hom := by
  apply AddCommGrpCat.ext
  intro φ
  apply (coordV k X (n + 1)).injective
  change coordV k X (n + 1) ((VC k X).d (n + 1) n ≫ (term k X n).hom φ) =
    coordV k X (n + 1) ((term k X (n + 1)).hom ((ZC X).d (n + 1) n ≫ φ))
  funext σ
  let S := TopCat.toSSet.obj X
  let ψ := (term k X n).hom φ
  let dφ : (ZC X).X (n + 1) ⟶ AddCommGrpCat.of k := (ZC X).d (n + 1) n ≫ φ
  have h₁ := faceFormula k S (vUnit k).toAddMonoidHom
    (show (VC k X).X n ⟶ ModuleCat.of k k from ψ) σ
  have h₂ := faceFormula k S (zUnit k).toAddMonoidHom
    (show (ZC X).X n ⟶ AddCommGrpCat.of k from φ) σ
  let boundary (a : idx X n → k) := ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • a (S.δ i σ)
  calc
    _ = boundary (coordV k X n ψ) := h₁
    _ = boundary (coordZ k X n φ) := congrArg boundary (values_term k X n φ)
    _ = coordZ k X (n + 1) dφ σ := h₂.symm
    _ = _ := congrFun (values_term k X (n + 1) dφ).symm σ

/-- **Two descriptions of singular cochains over a commutative ring.** Let $k$ be a
commutative ring and $X$ a topological space. Additive $k$-valued cochains on the integral
singular chains and linear $k$-valued cochains on the singular chains over $k$ are isomorphic
as cochain complexes of abelian groups, with the same value on each singular simplex.

Hatcher states this for a field $k$; that is the special case where $k$ is a field.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 198. -/
def singularFieldCochainsIso :
    (homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of k)).obj
      (op (singularIntegralChainFunctor.obj X)) ≅
    ((forget₂ (ModuleCat k) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
      ((linearHomCochainComplexFunctor k (ModuleCat k) (ModuleCat.of k k)).obj
        (op (((singularChainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).obj X))) :=
  Hom.isoOfComponents (term k X) (fun i _ h => by subst h; exact term_comm k X i)

/-- **The cochain comparison preserves values on simplex generators.** Let $X$ be a space,
$k$ a commutative ring, $n\geq0$ and $\phi:C_n(X;\mathbb Z)\to k$ additive. If $\psi:C_n(X;k)\to k$
is the corresponding linear cochain, then $\psi(1_k\sigma)=\phi(1_{\mathbb Z}\sigma)$
for each singular $n$-simplex $\sigma$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, p. 198 (both cochains as functions on singular simplices; stated there
for a field $k$, a special case). -/
theorem singularFieldCochainsIso_simplex (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (φ : (singularIntegralChainFunctor.obj X).X n ⟶ AddCommGrpCat.of k) :
    let S := TopCat.toSSet.obj X
    let ψ := (singularFieldCochainsIso k X).hom.f n φ
    (S.ιChainComplex (R := ModuleCat.of k k) σ ≫ ψ) (1 : k) =
      (S.ιChainComplex (R := singularIntegralCoefficients.{u}) σ ≫ φ) (ULift.up 1) :=
  congrFun (values_term k X n φ) σ

private abbrev zFunctor := singularIntegralChainFunctor.{u}.op ⋙
  homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of k)

private abbrev vFunctor := (vChains k).op ⋙
  linearHomCochainComplexFunctor k (ModuleCat k) (ModuleCat.of k k)

omit [CommRing k] in
private theorem restriction {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C]
    {S T : SSet.{u}} (f : S ⟶ T) {R V : C} (v : (R ⟶ V) → k) {n : ℕ}
    (φ : (T.chainComplex R).X n ⟶ V) (σ : S _⦋n⦌) :
    v (S.ιChainComplex σ ≫ (SSet.chainComplexMap f R).f n ≫ φ) =
      v (T.ιChainComplex (f.app _ σ) ≫ φ) :=
  congrArg v ((Category.assoc ..).symm.trans (congrArg (· ≫ φ) (SSet.ι_chainComplexMap_f ..)))

private def cochainsNatural : zFunctor k ≅ vFunctor k ⋙
    (forget₂ (ModuleCat k) AddCommGrpCat).mapHomologicalComplex (.up ℕ) :=
  NatIso.ofComponents (fun X => singularFieldCochainsIso k X.unop) (fun {X Y} f => by
    apply HomologicalComplex.hom_ext
    intro n
    apply AddCommGrpCat.ext
    intro φ
    let g := TopCat.toSSet.map f.unop
    let φ' := (singularIntegralChainFunctor.map f.unop).f n ≫
      (show (ZC X.unop).X n ⟶ AddCommGrpCat.of k from φ)
    let ψ := (term k X.unop n).hom φ
    apply (coordV k Y.unop n).injective
    funext σ
    calc
      _ = coordZ k Y.unop n φ' σ := congrFun (values_term k Y.unop n φ') σ
      _ = coordZ k X.unop n φ (g.app _ σ) := restriction k g (zUnit k) φ σ
      _ = coordV k X.unop n ψ (g.app _ σ) := congrFun (values_term k X.unop n φ).symm _
      _ = _ := (restriction k g (vUnit k)
        (show (VC k X.unop).X n ⟶ ModuleCat.of k k from ψ) σ).symm)

end comparison

section duality

variable (k : Type u) [CommRing k] [IsSemisimpleRing k] (X : TopCat.{u})

private instance exactDual :
    ((linearYoneda k (ModuleCat.{u} k)).obj (ModuleCat.of k k)).PreservesHomology := by
  let G := ModuleCat.of k k
  let F := (linearYoneda k (ModuleCat.{u} k)).obj G
  let U := forget₂ (ModuleCat.{u} k) AddCommGrpCat
  have inj : CategoryTheory.Injective G := (Module.injective_iff_injective_object k k).mp
    (Module.injective_of_isSemisimpleRing k k)
  have : (F ⋙ U).PreservesEpimorphisms :=
    (CategoryTheory.Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj G).mp inj
  have : F.PreservesEpimorphisms := F.preservesEpimorphisms_of_preserves_of_reflects U
  exact Functor.preservesHomology_of_preservesEpis_and_kernels F

open CategoryTheory.Functor in
private def fieldDualNatural (n : ℕ) :
    vFunctor k ⋙ homologyFunctor (ModuleCat k) (.up ℕ) n ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).op ⋙
        (linearYoneda k (ModuleCat k)).obj (ModuleCat.of k k) := by
  let M := ModuleCat.{u} k
  let F := (linearYoneda k M).obj (ModuleCat.of k k)
  let O := opFunctor M (.down ℕ)
  let a := isoWhiskerLeft ((vChains k).op ⋙ O) (F.mapHomologicalComplexHomologyIso (.up ℕ) n)
  let b := isoWhiskerLeft (vChains k).op (isoWhiskerRight (homologyOpNatIso M (.down ℕ) n) F)
  exact a ≪≫ b

/-- **Singular cohomology over a semisimple ring is the linear dual of homology.** For every space
$X$, semisimple commutative ring $k$ and $n\geq0$, the cohomology of the linear dual of its
singular $k$-chain complex is isomorphic, as a $k$-module, to $\operatorname{Hom}_k(H_n(X;k),k)$.
There is no finite-dimensionality assumption on homology. Hatcher's statement over a field is
the special case where $k$ is a field.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 198–199. -/
def singularFieldLinearDualIso (n : ℕ) :
    let K := ((singularChainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)).obj X
    ((linearHomCochainComplexFunctor k (ModuleCat k) (ModuleCat.of k k)).obj (op K)).homology n ≅
      ModuleCat.of k (Module.Dual k (K.homology n)) := by
  intro K
  exact (fieldDualNatural k n).app (op X) ≪≫ (ModuleCat.homLinearEquiv (S := k)).toModuleIso

/-- **Singular cohomology is naturally dual to singular homology over a semisimple ring.** For any
semisimple commutative ring $k$ and degree $n\ge 0$, ordinary singular cohomology with
coefficients in the additive group of $k$ is naturally isomorphic to the additive group of
linear functionals on $H_n(X;k)$. Pullback along a continuous map corresponds to precomposition
with the induced map in homology. Hatcher's statement for a field $k$ is the special case where
$k$ is a field.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 198–199 (field duality) and p. 201 (pullback). -/
def singularFieldCohomologyNatIso (n : ℕ) :
    (singularIntegralChainFunctor.{u}.op ⋙ homCochainComplexFunctor _ (AddCommGrpCat.of k)) ⋙
        homologyFunctor AddCommGrpCat (.up ℕ) n ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).op ⋙
        preadditiveYoneda.obj (ModuleCat.of k k) := by
  let U := forget₂ (ModuleCat.{u} k) AddCommGrpCat
  let a := Functor.isoWhiskerRight (cochainsNatural k) (homologyFunctor _ (.up ℕ) n)
  let b := Functor.isoWhiskerLeft (vFunctor k) (U.mapHomologicalComplexHomologyIso (.up ℕ) n)
  let c := Functor.isoWhiskerRight (fieldDualNatural k n) U
  exact a ≪≫ b ≪≫ c

end duality

end AlgebraicTopology
