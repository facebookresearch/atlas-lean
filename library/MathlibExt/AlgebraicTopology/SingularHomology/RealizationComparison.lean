/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
import MathlibExt.Algebra.Homology.ExactColimits
import MathlibExt.Algebra.Homology.ShortComplex.MiddleQuasiIso
import MathlibExt.AlgebraicTopology.SimplicialSet.ChainComplexColimits
import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexContraction
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.BoundaryDeformation
import MathlibExt.AlgebraicTopology.SingularHomology.RelativeCobaseChange
import MathlibExt.AlgebraicTopology.SingularSet.Coproducts
import MathlibExt.Analysis.Convex.StdSimplexHull
import MathlibExt.Topology.Category.TopCat.Colimits.ClosedSequence
import MathlibExt.Topology.Category.TopCat.Colimits.FilteredClosedColimit
import MathlibExt.Topology.Category.TopCat.DiskAttachmentNeighborhood
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Simplicial chains and singular chains of the realization

For every simplicial set `X`, the unit `X ⟶ Sing |X|` induces a quasi-isomorphism from the
simplicial chains of `X` to the singular chains of its geometric realization.
-/

public noncomputable section

open CategoryTheory Limits Simplicial Topology

universe u

namespace SSet

variable (G : AddCommGrpCat.{u})

/-- The comparison of the simplicial chains of `X` with the singular chains of its realization. -/
abbrev realizationComparison (X : SSet.{u}) :
    X.chainComplex G ⟶ ((AlgebraicTopology.singularChainComplexFunctor _).obj G).obj |X| :=
  chainComplexMap (sSetTopAdj.unit.app X) G

namespace RealizationComparison

private abbrev S := (chainComplexFunctor AddCommGrpCat.{u}).obj G
private abbrev T :=
  SSet.toTop ⋙ (AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat.{u}).obj G

private abbrev Q (X : SSet.{u}) : Prop := QuasiIso (realizationComparison G X)

private def η : S G ⟶ T G where
  app X := realizationComparison G X
  naturality X Y f := by
    change (S G).map f ≫ (S G).map _ = (S G).map _ ≫ (S G).map (TopCat.toSSet.map (toTop.map f))
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (sSetTopAdj.unit.naturality f)

private abbrev F := ShortComplex.cokernelSequenceFunctor (C := ChainComplex AddCommGrpCat.{u} ℕ)

private def ηArrow {K L : SSet.{u}} (i : K ⟶ L) : Arrow.mk ((S G).map i) ⟶ Arrow.mk ((T G).map i) :=
  Arrow.homMk ((η G).app K) ((η G).app L) ((η G).naturality i).symm

variable {G}

/-- Attaching along a monomorphism whose realization is a closed embedding with a neighborhood
deformation preserves the simplicial sets for which the comparison is a quasi-isomorphism. -/
private theorem of_isPushout {K L A Y : SSet.{u}} {a : K ⟶ A} {i : K ⟶ L} {r : A ⟶ Y}
    {b : L ⟶ Y} (sq : IsPushout a i r b) [Mono i] [Mono r]
    (c : TopCat.NeighborhoodDeformation (toTop.map i)) (hi : IsClosedEmbedding (toTop.map i))
    (hK : Q G K) (hL : Q G L) (hA : Q G A) : Q G Y := by
  have sq' := sq.map toTop
  have hr : IsClosedEmbedding (toTop.map r) :=
    AlgebraicTopology.DiskAttachment.pushoutClosedEmbedding sq' hi
  let P : TopPair := TopPair.of (toTop.map i) hi.isEmbedding
  let P' : TopPair := TopPair.of (toTop.map r) hr.isEmbedding
  let φ : P ⟶ P' := TopPair.ofHom (toTop.map b) (toTop.map a) sq'.w
  let α : Arrow.mk ((S G).map i) ⟶ Arrow.mk ((S G).map r) :=
    Arrow.homMk ((S G).map a) ((S G).map b) (sq.toCommSq.map (S G)).w
  let β : Arrow.mk ((T G).map i) ⟶ Arrow.mk ((T G).map r) :=
    Arrow.homMk ((T G).map a) ((T G).map b) (sq.toCommSq.map (T G)).w
  have hT : QuasiIso (F.map β).τ₃ :=
    AlgebraicTopology.quasiIso_relativeSingularChain_of_isPushout G sq' c hi.isEmbedding
      hr.isEmbedding
  have hS : IsIso (F.map α).τ₃ := isIso_cokernel_map_of_isPushout (sq.map (S G)).flip
  have shortExact₁ {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
      (F.obj (Arrow.mk ((S G).map i))).ShortExact := by
    have : Mono (Arrow.mk ((S G).map i)).hom :=
      HomologicalComplex.mono_of_mono_f _ fun n =>
        inferInstanceAs (Mono ((sigmaConst.obj G).map (i.app (.op ⦋n⦌))))
    exact ShortComplex.cokernelSequence_shortExact _
  have shortExact₂ {K L : SSet.{u}} (i : K ⟶ L) (hi : IsEmbedding (toTop.map i)) :
      (F.obj (Arrow.mk ((T G).map i))).ShortExact :=
    AlgebraicTopology.singularPairShortComplex_shortExact _ G (TopPair.of (toTop.map i) hi)
  have h₁ : QuasiIso (F.map (ηArrow G i)).τ₃ :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ _ (shortExact₁ i)
      (shortExact₂ i hi.isEmbedding) hK hL
  have h₂ : QuasiIso (F.map (ηArrow G r)).τ₃ := by
    have h : QuasiIso ((F.map α).τ₃ ≫ (F.map (ηArrow G r)).τ₃) := by
      have e : α ≫ ηArrow G r = ηArrow G i ≫ β :=
        Arrow.hom_ext _ _ ((η G).naturality a) ((η G).naturality b)
      rw [← ShortComplex.comp_τ₃, ← F.map_comp, e, F.map_comp, ShortComplex.comp_τ₃]
      infer_instance
    exact quasiIso_of_comp_left (F.map α).τ₃ _
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂ (F.map (ηArrow G r)) (shortExact₁ r)
    (shortExact₂ r hr.isEmbedding) hA h₂

/-- Exact colimits which are preserved by singular chains of the realization preserve the simplicial
sets for which the comparison is a quasi-isomorphism. -/
private theorem of_isColimit {J : Type*} [Category* J] [HasColimitsOfShape J (Type u)]
    [HasColimitsOfShape J AddCommGrpCat.{u}] [HasExactColimitsOfShape J AddCommGrpCat.{u}]
    {D : J ⥤ SSet.{u}} (c : Cocone D) (hc : IsColimit c) (hT : IsColimit ((T G).mapCocone c))
    (h : ∀ j, Q G (D.obj j)) : Q G c.pt := by
  rw [Q, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ) n
  have h₁ := isColimitOfPreserves H (isColimitOfPreserves (S G) hc)
  have h₂ := isColimitOfPreserves H hT
  let α : (D ⋙ S G) ⋙ H ⟶ (D ⋙ T G) ⋙ H := Functor.whiskerRight (Functor.whiskerLeft D (η G)) H
  have : IsIso α := by
    have (j : J) : IsIso (α.app j) := by
      have := h j
      change IsIso (HomologicalComplex.homologyMap (realizationComparison G (D.obj j)) n)
      infer_instance
    exact NatIso.isIso_of_isIso_app α
  have e : HomologicalComplex.homologyMap (realizationComparison G c.pt) n =
      (IsColimit.coconePointsIsoOfNatIso h₁ h₂ (asIso α)).hom := by
    refine h₁.hom_ext fun j => ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    change H.map ((S G).map (c.ι.app j)) ≫ H.map ((η G).app c.pt) =
      H.map ((η G).app (D.obj j)) ≫ H.map ((T G).map (c.ι.app j))
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map ((η G).naturality (c.ι.app j))
  rw [e]
  infer_instance

private theorem of_cofan {J : Type u} {D : J → SSet.{u}} (c : Cofan D) (hc : IsColimit c)
    (h : ∀ j, Q G (D j)) : Q G c.pt :=
  of_isColimit c hc
    (isColimitOfPreserves (S G)
      (isColimitOfPreserves TopCat.toSSet (isColimitOfPreserves toTop hc)))
    fun j => h j.as

private theorem stdSimplex_zero : Q G Δ[0] := by
  have : IsIso (sSetTopAdj.unit.app Δ[0]) := by
    have (m : SimplexCategoryᵒᵖ) : IsIso ((sSetTopAdj.unit.app Δ[0]).app m) := by
      have h₁ : Subsingleton ((TopCat.toSSet.obj |(Δ[0] : SSet.{u})|).obj m) :=
        (TopCat.toSSetObjEquiv _ m).injective.subsingleton
      have h₂ : Unique ((Δ[0] : SSet.{u}).obj m) :=
        (SSet.stdSimplex.objEquiv (m := m)).unique
      rw [isIso_iff_bijective]
      exact ⟨fun _ _ _ => h₂.instSubsingleton.elim _ _, fun y => ⟨h₂.default, h₁.elim _ _⟩⟩
    exact NatIso.isIso_of_isIso_app _
  change QuasiIso ((S G).map (sSetTopAdj.unit.app Δ[0]))
  infer_instance

private theorem stdSimplex (n : ℕ) : Q G Δ[n] := by
  let f : (Δ[n] : SSet.{u}) ⟶ Δ[0] := SSet.const (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  let g : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last n))
  have hgf : g ≫ f = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hfg := SSet.stdSimplex.homotopyIdConstLast.{u} n
  have h₁ : QuasiIso ((S G).map f) := by
    rw [quasiIso_iff]
    intro m
    rw [quasiIsoAt_iff_isIso_homologyMap]
    refine ⟨HomologicalComplex.homologyMap ((S G).map g) m, ?_, ?_⟩
    · rw [← HomologicalComplex.homologyMap_comp, ← (S G).map_comp]
      refine (hfg.congr_homologyMap G m).symm.trans ?_
      exact SSet.homologyMap_id _ _ _
    · rw [← HomologicalComplex.homologyMap_comp, ← (S G).map_comp, hgf]
      exact SSet.homologyMap_id _ _ _
  have h₂ : QuasiIso ((T G).map f) := by
    have hc : ContractibleSpace |(Δ[n] : SSet.{u})| := by
      have : ContractibleSpace
          (Set.range fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) => ⇑t.weights) :=
        MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights.contractibleSpace
          (Set.range_nonempty _)
      have := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ
        (Fin (n + 1))).toHomeomorph.contractibleSpace
      exact ⦋n⦌.toTopHomeo.contractibleSpace
    obtain ⟨y, hy⟩ := id_nullhomotopic |(Δ[n] : SSet.{u})|
    have hu (u : C(|(Δ[n] : SSet.{u})|, |(Δ[n] : SSet.{u})|)) : u.Homotopic (.const _ y) :=
      hy.comp (.refl u)
    refine AlgebraicTopology.quasiIso_singularChain_of_homotopy G (toTop.map f) (toTop.map g)
      ((hu _).trans (hu _).symm) ?_
    rw [show (toTop.map f).hom.comp (toTop.map g).hom = ContinuousMap.id |(Δ[0] : SSet.{u})| from
      ContinuousMap.ext fun _ => Subsingleton.elim _ _]
  have h : QuasiIso (realizationComparison G Δ[n] ≫ (T G).map f) := by
    have := stdSimplex_zero (G := G)
    have e := (η G).naturality f
    change (S G).map f ≫ realizationComparison G Δ[0] =
      realizationComparison G Δ[n] ≫ (T G).map f at e
    rw [← e]
    infer_instance
  exact quasiIso_of_comp_right _ ((T G).map f)

private theorem of_iso {X Y : SSet.{u}} (e : X ≅ Y) (h : Q G X) : Q G Y := by
  have : QuasiIso ((S G).map e.hom ≫ realizationComparison G Y) := by
    have e := (η G).naturality e.hom
    change _ ≫ realizationComparison G Y = realizationComparison G X ≫ _ at e
    rw [e]
    infer_instance
  exact quasiIso_of_comp_left ((S G).map e.hom) _

private theorem isEmpty_realization_bot (X : SSet.{u}) :
    IsEmpty |((⊥ : X.Subcomplex) : SSet.{u})| :=
  ⟨fun z => (exists_toTop_map_eq (J := PEmpty.{1}) (F := fun j => j.elim) (fun j => j.elim)
    (fun f g _ => by ext n ⟨x, hx⟩; exact hx.elim) z).choose.elim⟩

private theorem bot (X : SSet.{u}) : Q G ((⊥ : X.Subcomplex) : SSet.{u}) := by
  have := isEmpty_realization_bot X
  have h₁ := isZero_chainComplex ((⊥ : X.Subcomplex) : SSet.{u}) G
  have h₂ := AlgebraicTopology.isZero_singularChainFunctor_of_isEmpty _ G
    |((⊥ : X.Subcomplex) : SSet.{u})|
  have : IsIso (realizationComparison G ((⊥ : X.Subcomplex) : SSet.{u})) :=
    ⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩
  infer_instance

section Skeleton

open relativeCellComplexOfMono

variable (X : SSet.{u})

private abbrev sk (d : ℕ) : X.Subcomplex := skeletonOfMono (⊥ : X.Subcomplex).ι d

private def cofan₁ (d : ℕ) :
    IsColimit (Cofan.mk |sigmaBoundary (⊥ : X.Subcomplex).ι d|
      fun c : Cell (⊥ : X.Subcomplex).ι d => toTop.map c.ιSigmaBoundary) :=
  isColimitCofanMkObjOfIsColimit toTop _ _ (coproductIsCoproduct _)

private def cofan₂ (d : ℕ) :
    IsColimit (Cofan.mk |sigmaStdSimplex (⊥ : X.Subcomplex).ι d|
      fun c : Cell (⊥ : X.Subcomplex).ι d => toTop.map c.ιSigmaStdSimplex) :=
  isColimitCofanMkObjOfIsColimit toTop _ _ (coproductIsCoproduct _)

private theorem toTop_ι_l (d : ℕ) (c : Cell (⊥ : X.Subcomplex).ι d) :
    toTop.map c.ιSigmaBoundary ≫ toTop.map (l (⊥ : X.Subcomplex).ι d) =
      toTop.map ∂Δ[d].ι ≫ toTop.map c.ιSigmaStdSimplex := by
  rw [← Functor.map_comp, ← Functor.map_comp, c.ι_l]

private theorem isClosedEmbedding_l (d : ℕ) :
    IsClosedEmbedding (toTop.map (l (⊥ : X.Subcomplex).ι d)) :=
  TopCat.isClosedEmbedding_of_cofan (cofan₁ X d) (cofan₂ X d) _ (toTop_ι_l X d)
    fun _ => isClosedEmbedding_toTop_map_boundary d

private theorem isClosedEmbedding_r (d : ℕ) :
    IsClosedEmbedding (toTop.map (r (⊥ : X.Subcomplex).ι d)) :=
  AlgebraicTopology.DiskAttachment.pushoutClosedEmbedding
    ((isPushout (⊥ : X.Subcomplex).ι d).map toTop) (isClosedEmbedding_l X d)

private theorem t1Space_sk (d : ℕ) : T1Space |(sk X d : SSet.{u})| := by
  induction d with
  | zero =>
    have : IsEmpty |(sk X 0 : SSet.{u})| := by
      have h : sk X 0 = ⊥ := by simp
      rw [h]
      exact isEmpty_realization_bot X
    exact ⟨fun x => isEmptyElim x⟩
  | succ d ih =>
    have : T1Space |sigmaStdSimplex (⊥ : X.Subcomplex).ι d| :=
      TopCat.t1Space_of_cofan (cofan₂ X d) fun _ => inferInstance
    exact TopCat.t1Space_of_isPushout ((isPushout (⊥ : X.Subcomplex).ι d).map toTop)
      (isClosedEmbedding_r X d)

private theorem sk_eq_top (d : ℕ) [X.HasDimensionLT d] : sk X d = ⊤ := by
  rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ d]
  intro n hn x _
  rw [skeletonOfMono_obj_eq_top _ hn]
  trivial

private theorem of_sk (d : ℕ) [X.HasDimensionLT d] (h : Q G (sk X d)) : Q G X := by
  rw [sk_eq_top X d] at h
  exact of_iso (Subcomplex.topIso X) h

private theorem sk_succ (d : ℕ) (ih : ∀ X : SSet.{u}, Q G (sk X d)) : Q G (sk X (d + 1)) := by
  let c : TopCat.NeighborhoodDeformation (toTop.map (l (⊥ : X.Subcomplex).ι d)) :=
    TopCat.NeighborhoodDeformation.coproduct (fun _ => boundaryDeformation d) (cofan₁ X d)
      (cofan₂ X d) _ (toTop_ι_l X d)
  exact of_isPushout (isPushout (⊥ : X.Subcomplex).ι d) c (isClosedEmbedding_l X d)
    (of_cofan _ (coproductIsCoproduct _) fun _ => of_sk _ d (ih _))
    (of_cofan _ (coproductIsCoproduct _) fun _ => stdSimplex d) (ih X)

private theorem all_sk (d : ℕ) : ∀ X : SSet.{u}, Q G (sk X d) := by
  induction d with
  | zero =>
    intro X
    have h : sk X 0 = ⊥ := by simp
    rw [h]
    exact bot X
  | succ d ih => exact fun X => sk_succ X d ih

private theorem all : Q G X := by
  let R := relativeCellComplexOfMono (⊥ : X.Subcomplex).ι
  let c : Cocone R.F := ⟨X, R.incl⟩
  have hF {m n : ℕ} (f : m ⟶ n) : IsClosedEmbedding (toTop.map (R.F.map f)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
    induction k with
    | zero =>
      rw [Subsingleton.elim f (𝟙 m), R.F.map_id, toTop.map_id]
      exact .id
    | succ k ih =>
      rw [Subsingleton.elim f (homOfLE (Nat.le_add_right m k) ≫ homOfLE (Nat.le_succ (m + k))),
        R.F.map_comp, toTop.map_comp]
      exact (isClosedEmbedding_r X (m + k)).comp (ih _)
  have hc : IsColimit (toTop.mapCocone c) := isColimitOfPreserves toTop R.isColimit
  obtain ⟨hT⟩ := TopCat.nonempty_isColimit_toSSet_mapCocone hc (t1Space_sk X) fun n =>
    (TopCat.isClosedEmbedding_ι_of_filtered_of_isClosedEmbedding _ hc
      (fun _ _ f => hF f) n).isEmbedding
  exact of_isColimit c R.isColimit (isColimitOfPreserves (S G) hT) fun d => all_sk d X

end Skeleton

end RealizationComparison

/-- **Simplicial chains compute the singular homology of the realization.** For every simplicial
set `X`, the unit `X ⟶ Sing |X|` induces a quasi-isomorphism from the simplicial chains of `X` to
the singular chains of its geometric realization. -/
instance quasiIso_realizationComparison (X : SSet.{u}) : QuasiIso (realizationComparison G X) :=
  RealizationComparison.all X

end SSet
