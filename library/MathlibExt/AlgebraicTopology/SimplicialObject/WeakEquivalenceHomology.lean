/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
public import MathlibExt.AlgebraicTopology.SingularHomology.LoopSimplex
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import MathlibExt.Algebra.Homology.QuasiIsoElements
import MathlibExt.AlgebraicTopology.SingularHomology.RealizationComparison
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence

/-!
# Trivial fibrations of simplicial abelian groups and homology

Let `f : A ⟶ B` be a map of simplicial abelian groups which is a Kan fibration and whose geometric
realization is a weak homotopy equivalence. Then `f` induces a quasi-isomorphism of alternating
face map complexes.
-/

public noncomputable section

open CategoryTheory Limits Simplicial Opposite Topology.Homotopy
open SSet

universe u

namespace AlgebraicTopology.SimplicialAbelianGroup

variable {A B : SimplicialObject AddCommGrpCat.{u}}

/-- The underlying simplicial set of a simplicial abelian group. -/
abbrev toSSet (A : SimplicialObject AddCommGrpCat.{u}) : SSet.{u} :=
  ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{u})).obj A

/-- The underlying map of simplicial sets of a map of simplicial abelian groups. -/
abbrev toSSetMap (f : A ⟶ B) : toSSet A ⟶ toSSet B :=
  ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{u})).map f

/-- The homomorphism from the integers which sends one to a given element. -/
private def ofElement {G : AddCommGrpCat.{u}} (x : G) : singularIntegralCoefficients.{u} ⟶ G :=
  AddCommGrpCat.ofHom ((zmultiplesHom G x).comp AddEquiv.ulift.toAddMonoidHom)

private theorem ofElement_one {G : AddCommGrpCat.{u}} (x : G) : ofElement x (ULift.up 1) = x := by
  change (1 : ℤ) • x = x
  exact one_zsmul x

private theorem ofElement_comp {G H : AddCommGrpCat.{u}} (x : G) (φ : G ⟶ H) :
    ofElement x ≫ φ = ofElement (φ x) := by
  ext n
  exact map_zsmul φ.hom n.down x

/-- The additive extension of the identity from the free simplicial abelian group on `A`. -/
private def counit (A : SimplicialObject AddCommGrpCat.{u}) :
    ((SimplicialObject.whiskering _ _).obj
      (sigmaConst.obj singularIntegralCoefficients.{u})).obj (toSSet A) ⟶ A where
  app n := Sigma.desc fun x : A.obj n => ofElement x
  naturality m n g := by
    refine Sigma.hom_ext _ _ fun x => ?_
    have h₁ : Sigma.ι (fun _ : A.obj m => singularIntegralCoefficients.{u}) x ≫
        (sigmaConst.obj singularIntegralCoefficients.{u}).map ((toSSet A).map g) =
          Sigma.ι (fun _ : A.obj n => singularIntegralCoefficients.{u}) (A.map g x) := by
      simp [sigmaConst]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) h₁).trans ?_
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, ofElement_comp]

/-- The additive extension of the identity on simplicial chains. -/
private def counitChain (A : SimplicialObject AddCommGrpCat.{u}) :
    (toSSet A).integralChainComplex ⟶ (alternatingFaceMapComplex _).obj A :=
  (alternatingFaceMapComplex _).map (counit A)

private theorem ι_counitChain {n : ℕ} (x : A _⦋n⦌) :
    (toSSet A).ιChainComplex (R := singularIntegralCoefficients.{u}) x ≫ (counitChain A).f n =
      ofElement x :=
  Sigma.ι_comp_desc _ _

private theorem counitChain_simplexChain {n : ℕ} (x : A _⦋n⦌) :
    (counitChain A).f n (simplexChain (X := toSSet A) x) = x := by
  rw [hom_simplexChain, ι_counitChain, ofElement_one]

private theorem counitChain_naturality (f : A ⟶ B) (n : ℕ)
    (c : (toSSet A).integralChainComplex.X n) :
    ((alternatingFaceMapComplex _).map f).f n ((counitChain A).f n c) =
      (counitChain B).f n ((integralChainComplexMap (toSSetMap f)).f n c) := by
  have h : (counitChain A).f n ≫ f.app (op ⦋n⦌) =
      (integralChainComplexMap (toSSetMap f)).f n ≫ (counitChain B).f n := by
    refine chainComplex_hom_ext fun x => ?_
    rw [← Category.assoc, ι_counitChain, ofElement_comp, ι_chainComplexMap_f_assoc, ι_counitChain]
    rfl
  exact ConcreteCategory.congr_hom h c

private theorem d_counitChain (i j : ℕ) (c : (toSSet A).integralChainComplex.X i) :
    ((alternatingFaceMapComplex _).obj A).d i j ((counitChain A).f i c) =
      (counitChain A).f j ((toSSet A).integralChainComplex.d i j c) :=
  ConcreteCategory.congr_hom ((counitChain A).comm i j) c

/-! ### Representatives for the comparison with singular chains -/

/-- The unit of the adjunction between realization and singular simplices. -/
private abbrev unitHom (X : SSet.{u}) : X ⟶ TopCat.toSSet.obj |X| := sSetTopAdj.unit.app X

section Comparison

variable {X : SSet.{u}} {n : ℕ}

private theorem comparison_injective (v : X.integralChainComplex.X n)
    (hv : X.integralChainComplex.d n ((ComplexShape.down ℕ).next n) v = 0)
    (w : (TopCat.toSSet.obj |X|).integralChainComplex.X (n + 1))
    (hw : (TopCat.toSSet.obj |X|).integralChainComplex.d (n + 1) n w =
      (integralChainComplexMap (unitHom X)).f n v) :
    ∃ u, X.integralChainComplex.d (n + 1) n u = v :=
  ((HomologicalComplex.ab_quasiIsoAt_iff (realizationComparison singularIntegralCoefficients.{u} X)
    (n + 1) n _ (by simp) rfl).1 inferInstance).1 v hv w hw

private theorem comparison_surjective (v : (TopCat.toSSet.obj |X|).integralChainComplex.X n)
    (hv : (TopCat.toSSet.obj |X|).integralChainComplex.d n
      ((ComplexShape.down ℕ).next n) v = 0) :
    ∃ (u : X.integralChainComplex.X n)
      (w : (TopCat.toSSet.obj |X|).integralChainComplex.X (n + 1)),
      X.integralChainComplex.d n ((ComplexShape.down ℕ).next n) u = 0 ∧
        (integralChainComplexMap (unitHom X)).f n u +
          (TopCat.toSSet.obj |X|).integralChainComplex.d (n + 1) n w = v :=
  ((HomologicalComplex.ab_quasiIsoAt_iff (realizationComparison singularIntegralCoefficients.{u} X)
    (n + 1) n _ (by simp) rfl).1 inferInstance).2 v hv

end Comparison

/-! ### Elements with vanishing faces as loops in the realization -/

/-- The realization of a simplicial abelian group, based at zero. -/
private def base (A : SimplicialObject AddCommGrpCat.{u}) : |toSSet A| :=
  TopCat.toSSetObj₀Equiv ((unitHom (toSSet A)).app (op ⦋0⦌) (0 : A _⦋0⦌))

private theorem unit_zero (A : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    (unitHom (toSSet A)).app (op ⦋n⦌) (0 : A _⦋n⦌) = constSimplex (base A) n := by
  let g : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.isTerminalZero.from _
  have h : (0 : A _⦋n⦌) = (toSSet A).map g.op (0 : A _⦋0⦌) := (map_zero (A.map g.op).hom).symm
  rw [h]
  refine (NatTrans.naturality_apply (unitHom (toSSet A)) g.op _).trans ?_
  exact map_eq_constSimplex _ g

/-- The proper faces of `x` vanish. -/
private def IsNormalized {n : ℕ} (x : A _⦋n⦌) : Prop :=
  ∀ ⦃m : ℕ⦄ (g : ⦋m⦌ ⟶ ⦋n⦌), m < n → A.map g.op x = 0

private theorem IsNormalized.sameFaces {n : ℕ} {x : A _⦋n⦌} (hx : IsNormalized x) :
    SameFaces (X := toSSet A) x (0 : A _⦋n⦌) := fun _ g hm =>
  (hx g hm).trans (map_zero (A.map g.op).hom).symm

/-- An element with vanishing proper faces is a loop in the realization. -/
private theorem IsNormalized.exists_loop {n : ℕ} {x : A _⦋n⦌} (hx : IsNormalized x) :
    ∃ p : GenLoop (Fin n) |toSSet A| (base A),
      loopSimplex p = (unitHom (toSSet A)).app (op ⦋n⦌) x :=
  exists_loopSimplex_eq _ (unit_zero A n ▸ SameFaces.map _ hx.sameFaces)

variable (f : A ⟶ B)

private theorem unit_naturality {n : ℕ} (x : A _⦋n⦌) :
    (TopCat.toSSet.map (SSet.toTop.map (toSSetMap f))).app (op ⦋n⦌)
      ((unitHom (toSSet A)).app (op ⦋n⦌) x) =
      (unitHom (toSSet B)).app (op ⦋n⦌) (f.app (op ⦋n⦌) x) := by
  let x' : (toSSet A) _⦋n⦌ := x
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (sSetTopAdj.unit.naturality (toSSetMap f)) (op ⦋n⦌)) x').symm

private theorem toTop_map_base : SSet.toTop.map (toSSetMap f) (base A) = base B := by
  apply constSimplex_injective (n := 0)
  rw [← toSSet_map_constSimplex, ← unit_zero, ← unit_zero, unit_naturality, map_zero]

open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels in
/-- **Injectivity.** If the realization of `f` is a weak homotopy equivalence, then a cycle of `A`
with vanishing faces and image zero bounds. -/
private theorem exists_d_eq (hw : WeakEquivalence (toSSetMap f)) {n : ℕ} (x : A _⦋n⦌)
    (hx : IsNormalized x) (hfx : f.app (op ⦋n⦌) x = 0) :
    ∃ u : A _⦋n + 1⦌, ((alternatingFaceMapComplex _).obj A).d (n + 1) n u = x := by
  obtain ⟨p, hp⟩ := hx.exists_loop
  have : Nonempty |toSSet A| := ⟨base A⟩
  have hπ := (isWeakHomotopyEquivalence_iff_forall_pi _).1 hw (base A) n
  let F := SSet.toTop.map (toSSetMap f)
  -- The loop of `x` becomes constant in the realization of `B`, so it is null homotopic.
  have e : GenLoop.mapOfEq F.hom rfl p = GenLoop.mapOfEq F.hom rfl GenLoop.const := by
    apply loopSimplex_injective
    rw [← toSSet_map_loopSimplex F p _ fun _ => rfl,
      ← toSSet_map_loopSimplex F GenLoop.const _ fun _ => rfl, hp, loopSimplex_const,
      unit_naturality, hfx, unit_zero, toSSet_map_constSimplex, toTop_map_base]
  have hp₀ : GenLoop.Homotopic p GenLoop.const := Quotient.exact (hπ.1 (congrArg (Quotient.mk _) e))
  -- Hence `[x] - [0]` bounds in the singular chains, and then in the simplicial chains.
  obtain ⟨c, hc⟩ := exists_d_eq_loopSimplex_sub hp₀
  obtain ⟨c', hc'⟩ := comparison_injective _ (hx.sameFaces.d_sub _) c (by
    rw [hc, map_sub, integralChainComplexMap_simplexChain, integralChainComplexMap_simplexChain, hp,
      loopSimplex_const, unit_zero])
  refine ⟨(counitChain A).f (n + 1) c', ?_⟩
  rw [d_counitChain, hc', map_sub, counitChain_simplexChain, counitChain_simplexChain, sub_zero]

open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels in
/-- **Surjectivity.** If the realization of `f` is a weak homotopy equivalence, then a cycle of `B`
with vanishing faces is homologous to the image of a cycle of `A`. -/
private theorem exists_add_d_eq (hw : WeakEquivalence (toSSetMap f)) {n : ℕ} (y : B _⦋n⦌)
    (hy : IsNormalized y) : ∃ (u : ((alternatingFaceMapComplex _).obj A).X n)
      (w : ((alternatingFaceMapComplex _).obj B).X (n + 1)),
      ((alternatingFaceMapComplex _).obj A).d n ((ComplexShape.down ℕ).next n) u = 0 ∧
        ((alternatingFaceMapComplex _).map f).f n u +
          ((alternatingFaceMapComplex _).obj B).d (n + 1) n w = y := by
  let F := SSet.toTop.map (toSSetMap f)
  have : Nonempty |toSSet A| := ⟨base A⟩
  have hπ := (isWeakHomotopyEquivalence_iff_forall_pi _).1 hw (base A) n
  obtain ⟨p, hp⟩ : ∃ p : GenLoop (Fin n) |toSSet B| (F (base A)),
      loopSimplex p = (unitHom (toSSet B)).app (op ⦋n⦌) y := by
    rw [show F (base A) = base B from toTop_map_base f]
    exact hy.exists_loop
  -- A loop `q` in the realization of `A` whose image is homotopic to the loop of `y`.
  obtain ⟨q', hq'⟩ := hπ.2 (Quotient.mk _ p)
  obtain ⟨q, rfl⟩ := Quotient.exists_rep q'
  obtain ⟨c, hc⟩ := exists_d_eq_loopSimplex_sub (Quotient.exact hq')
  -- The simplicial chain `a` represents the class of `q`.
  obtain ⟨a, b, ha, hab⟩ := comparison_surjective _ ((sameFaces_loopSimplex q).d_sub _)
  let S := integralChainComplexMap (toSSetMap f)
  let T := integralChainComplexMap (TopCat.toSSet.map F)
  have hS (z) : (integralChainComplexMap (unitHom (toSSet B))).f n (S.f n z) =
      T.f n ((integralChainComplexMap (unitHom (toSSet A))).f n z) := by
    have h : S ≫ integralChainComplexMap (unitHom (toSSet B)) =
        integralChainComplexMap (unitHom (toSSet A)) ≫ T := by
      refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp _ _ _))
      exact congrArg _ (sSetTopAdj.unit.naturality (toSSetMap f))
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) z
  have hT : T.f n (simplexChain (loopSimplex q) - simplexChain (constSimplex (base A) n)) =
      simplexChain (loopSimplex (GenLoop.mapOfEq F.hom rfl q)) -
        simplexChain (constSimplex (F (base A)) n) := by
    rw [map_sub, integralChainComplexMap_simplexChain, integralChainComplexMap_simplexChain,
      toSSet_map_constSimplex,
      toSSet_map_loopSimplex F q (GenLoop.mapOfEq F.hom rfl q) fun _ => rfl]
  have h₀ : constSimplex (F (base A)) n = (unitHom (toSSet B)).app (op ⦋n⦌) (0 : B _⦋n⦌) := by
    rw [unit_zero, show F (base A) = base B from toTop_map_base f]
  let v := S.f n a - (simplexChain (X := toSSet B) y - simplexChain (X := toSSet B) (0 : B _⦋n⦌))
  have hv : (toSSet B).integralChainComplex.d n ((ComplexShape.down ℕ).next n) v = 0 := by
    have h : (toSSet B).integralChainComplex.d n ((ComplexShape.down ℕ).next n)
        (S.f n a) = 0 :=
      (ConcreteCategory.congr_hom (S.comm n _) a).trans ((congrArg (S.f _) ha).trans (map_zero _))
    rw [map_sub, h, hy.sameFaces.d_sub, sub_zero]
  obtain ⟨c', hc'⟩ := comparison_injective v hv (c - T.f (n + 1) b) (by
    have hTb : (TopCat.toSSet.obj |toSSet B|).integralChainComplex.d (n + 1) n
        (T.f (n + 1) b) = T.f n ((TopCat.toSSet.obj |toSSet A|).integralChainComplex.d
          (n + 1) n b) := ConcreteCategory.congr_hom (T.comm (n + 1) n) b
    rw [map_sub, hc, hTb, map_sub, map_sub, hS, eq_sub_of_add_eq hab, map_sub, hT,
      integralChainComplexMap_simplexChain, integralChainComplexMap_simplexChain, ← hp, ← h₀]
    change simplexChain (loopSimplex (GenLoop.mapOfEq F.hom rfl q)) - _ - _ = _
    abel)
  refine ⟨(counitChain A).f n a, -(counitChain B).f (n + 1) c', ?_, ?_⟩
  · rw [d_counitChain, ha, map_zero]
  · let y' : ((alternatingFaceMapComplex _).obj B).X n := y
    have h : (counitChain B).f n v = (counitChain B).f n (S.f n a) - y' := by
      rw [map_sub, map_sub, counitChain_simplexChain, counitChain_simplexChain, sub_zero]
    have e {G : Type u} [AddCommGroup G] (s t : G) : s + -(s - t) = t := by abel
    rw [map_neg, d_counitChain, hc', h, counitChain_naturality]
    exact e (G := ((alternatingFaceMapComplex _).obj B).X n) _ y'

/-! ### Reduction to vanishing faces and horn lifting -/

/-- An element all of whose codimension-one faces vanish has vanishing proper faces. -/
private theorem isNormalized_of_δ {n : ℕ} (x : A _⦋n + 1⦌) (hx : ∀ i, A.δ i x = 0) :
    IsNormalized x := by
  intro m g hm
  obtain ⟨i, g', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective g fun hg => by
    have := Fintype.card_le_of_surjective _ hg
    simp only [Fintype.card_fin, SimplexCategory.len_mk] at this
    omega
  rw [op_comp, A.map_comp, ConcreteCategory.comp_apply]
  exact (congrArg _ (hx i)).trans (map_zero _)

/-- The projection of the alternating face map complex onto the elements whose faces of positive
index vanish. -/
private def proj (A : SimplicialObject AddCommGrpCat.{u}) :
    (alternatingFaceMapComplex _).obj A ⟶ (alternatingFaceMapComplex _).obj A := DoldKan.PInfty

private def projHomotopy (A : SimplicialObject AddCommGrpCat.{u}) :
    Homotopy (proj A) (𝟙 ((alternatingFaceMapComplex _).obj A)) := DoldKan.homotopyPInftyToId A

private theorem proj_naturality (n : ℕ) (x : ((alternatingFaceMapComplex _).obj A).X n) :
    ((alternatingFaceMapComplex _).map f).f n ((proj A).f n x) =
      (proj B).f n (((alternatingFaceMapComplex _).map f).f n x) :=
  (ConcreteCategory.congr_hom (DoldKan.PInfty_f_naturality n f) x).symm

private theorem δ_succ_proj {n : ℕ} (x : ((alternatingFaceMapComplex _).obj A).X (n + 1))
    (j : Fin (n + 1)) : A.δ j.succ ((proj A).f (n + 1) x) = 0 :=
  ConcreteCategory.congr_hom (DoldKan.HigherFacesVanish.of_P (X := A) (n + 1) n j le_add_self) x

private theorem ofElement_zero {G : AddCommGrpCat.{u}} : ofElement (0 : G) = 0 := by
  ext n
  exact smul_zero n.down

/-- The differential of an element whose faces of positive index vanish. -/
private theorem d_of_δ_succ {n : ℕ} (x : ((alternatingFaceMapComplex _).obj A).X (n + 1))
    (hx : ∀ j : Fin (n + 1), A.δ j.succ x = 0) :
    ((alternatingFaceMapComplex _).obj A).d (n + 1) n x = A.δ 0 x := by
  have h : ofElement x ≫ ((alternatingFaceMapComplex _).obj A).d (n + 1) n =
      ofElement x ≫ A.δ 0 := by
    rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Preadditive.comp_sum,
      Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · simp
    · intro j _
      rw [Preadditive.comp_zsmul]
      refine (congrArg _ (ofElement_comp x _)).trans ?_
      rw [hx j, ofElement_zero, smul_zero]
  have h₁ := ConcreteCategory.congr_hom h (ULift.up 1)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ofElement_one] at h₁
  exact h₁

/-- Every cycle is homologous to its projection. -/
private theorem exists_proj_eq {n : ℕ} (x : ((alternatingFaceMapComplex _).obj A).X n)
    (hx : ((alternatingFaceMapComplex _).obj A).d n ((ComplexShape.down ℕ).next n) x = 0) :
    ∃ z, (proj A).f n x = ((alternatingFaceMapComplex _).obj A).d (n + 1) n z + x := by
  let H := projHomotopy A
  refine ⟨H.hom n (n + 1) x, ?_⟩
  have h : (proj A).f n x = dNext n H.hom x + prevD n H.hom x + x :=
    ConcreteCategory.congr_hom (H.comm n) x
  have hd : dNext n H.hom x = 0 := by
    cases n with
    | zero => rw [Homotopy.dNext_zero_chainComplex]; rfl
    | succ n =>
      rw [ChainComplex.next_nat_succ] at hx
      rw [Homotopy.dNext_succ_chainComplex]
      exact (congrArg (H.hom n (n + 1)) hx).trans (map_zero _)
  have hp : prevD n H.hom x = ((alternatingFaceMapComplex _).obj A).d (n + 1) n
      (H.hom n (n + 1) x) := by
    rw [Homotopy.prevD_chainComplex]; rfl
  rw [h, hd, zero_add, hp]

/-- The projection of a cycle has vanishing proper faces. -/
private theorem isNormalized_proj {n : ℕ} (x : ((alternatingFaceMapComplex _).obj A).X n)
    (hx : ((alternatingFaceMapComplex _).obj A).d n ((ComplexShape.down ℕ).next n) x = 0) :
    IsNormalized (A := A) (n := n) ((proj A).f n x) := by
  cases n with
  | zero => exact fun m g hm => (Nat.not_lt_zero m hm).elim
  | succ n =>
    refine isNormalized_of_δ _ fun i => ?_
    refine Fin.cases ?_ (fun j => δ_succ_proj x j) i
    rw [← d_of_δ_succ _ (δ_succ_proj x)]
    rw [ChainComplex.next_nat_succ] at hx
    exact (ConcreteCategory.congr_hom ((proj A).comm (n + 1) n) x).trans
      ((congrArg ((proj A).f n) hx).trans (map_zero _))

/-- Horn lifting for elements with vanishing faces of positive index. -/
private theorem exists_lift (hf : SSet.modelCategoryQuillen.J.rlp (toSSetMap f)) {n : ℕ}
    (w : B _⦋n + 1⦌) (hw : ∀ j : Fin (n + 1), B.δ j.succ w = 0) :
    ∃ x : A _⦋n + 1⦌, f.app (op ⦋n + 1⦌) x = w ∧ ∀ j : Fin (n + 1), A.δ j.succ x = 0 := by
  let z : (Λ[n + 1, 0] : SSet.{u}) ⟶ toSSet A :=
    { app := fun m => ↾ fun _ => (0 : A.obj m)
      naturality := fun m m' g => by
        ext t
        exact (map_zero (A.map g).hom).symm }
  let s : (Δ[n + 1] : SSet.{u}) ⟶ toSSet B := yonedaEquiv.symm w
  have sq : CommSq z (Λ[n + 1, 0] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (toSSetMap f) s := by
    refine ⟨horn.hom_ext _ _ fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    refine (map_zero (f.app (op ⦋n⦌)).hom).trans ((hw j).symm.trans ?_)
    have h : yonedaEquiv (SSet.stdSimplex.δ j.succ ≫ s) = (toSSet B).δ j.succ w := by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    refine h.symm.trans ?_
    rw [← horn.ι_ι 0 j.succ hj, ← horn.yonedaEquiv_ι 0 j.succ hj, Category.assoc]
    rfl
  have := hf _ (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) 0)
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (this.sq_hasLift sq).exists_lift
  refine ⟨yonedaEquiv l, ?_, fun j => ?_⟩
  · refine (yonedaEquiv_comp l (toSSetMap f)).symm.trans ?_
    rw [hl₂, Equiv.apply_symm_apply]
  · refine (yonedaEquiv_naturality (SimplexCategory.δ j.succ) l).trans ?_
    change yonedaEquiv (SSet.stdSimplex.δ j.succ ≫ l) = _
    rw [← horn.ι_ι 0 j.succ (Fin.succ_ne_zero j), Category.assoc, hl₁]
    rfl

/-- The zeroth face of an element whose faces of positive index vanish has vanishing proper
faces. -/
private theorem isNormalized_δ_zero {n : ℕ} (x : A _⦋n + 1⦌)
    (hx : ∀ j : Fin (n + 1), A.δ j.succ x = 0) : IsNormalized (A.δ 0 x) := by
  cases n with
  | zero => exact fun m g hm => (Nat.not_lt_zero m hm).elim
  | succ n =>
    refine isNormalized_of_δ _ fun j => ?_
    have h := ConcreteCategory.congr_hom (A.δ_comp_δ (Fin.zero_le j)) x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx j, map_zero] at h
    exact h.symm

/-- **Trivial fibrations induce homology isomorphisms.** A map of simplicial abelian groups which is
a Kan fibration and whose geometric realization is a weak homotopy equivalence induces a
quasi-isomorphism of alternating face map complexes. -/
theorem quasiIso_alternatingFaceMapComplex_map
    (hf : SSet.modelCategoryQuillen.J.rlp (toSSetMap f))
    (hw : MathlibExt.AlgebraicGeometry.SimplicialDerivedModels.WeakEquivalence (toSSetMap f)) :
    QuasiIso ((alternatingFaceMapComplex _).map f) := by
  rw [quasiIso_iff]
  intro n
  rw [HomologicalComplex.ab_quasiIsoAt_iff _ (n + 1) n _ (by simp) rfl]
  constructor
  · intro v hv w hw'
    obtain ⟨z, hz⟩ := exists_proj_eq v hv
    let v' : A _⦋n⦌ := (proj A).f n v
    let w' : B _⦋n + 1⦌ := (proj B).f (n + 1) w
    obtain ⟨x, hx, hx'⟩ := exists_lift f hf w' (δ_succ_proj w)
    -- Correct the projection of `v` by the boundary of a lift of the projection of `w`.
    have hdw : B.δ 0 w' = f.app (op ⦋n⦌) v' := by
      rw [← d_of_δ_succ w' (δ_succ_proj w)]
      refine (ConcreteCategory.congr_hom ((proj B).comm (n + 1) n) w).trans ?_
      exact (congrArg ((proj B).f n) hw').trans (proj_naturality f n v).symm
    have hfx : f.app (op ⦋n⦌) (A.δ 0 x) = B.δ 0 w' := by
      rw [← hx]
      exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ 0).op) x
    obtain ⟨u, hu⟩ := exists_d_eq f hw (v' - A.δ 0 x)
      (fun m g hm => by
        rw [map_sub, isNormalized_proj v hv g hm, isNormalized_δ_zero x hx' g hm, sub_zero])
      (by rw [map_sub, hfx, hdw, sub_self])
    let K := (alternatingFaceMapComplex AddCommGrpCat.{u}).obj A
    let x₀ : K.X (n + 1) := x
    let y₀ : K.X n := A.δ 0 x
    let u₀ : K.X (n + 1) := u
    have hu' : K.d (n + 1) n u₀ = (proj A).f n v - y₀ := hu
    have hx₀ : K.d (n + 1) n x₀ = y₀ := d_of_δ_succ x hx'
    refine ⟨u₀ + x₀ - z, ?_⟩
    rw [map_sub, map_add, hu', hx₀, hz]
    abel
  · intro v hv
    obtain ⟨z, hz⟩ := exists_proj_eq v hv
    obtain ⟨u, w, hu, huw⟩ := exists_add_d_eq f hw _ (isNormalized_proj v hv)
    refine ⟨u, w - z, hu, ?_⟩
    rw [map_sub, ← add_sub_assoc, huw, hz, add_sub_cancel_left]

end AlgebraicTopology.SimplicialAbelianGroup
