/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.BoundaryDesc
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
public import Mathlib.Data.Finset.BooleanAlgebra
public import MathlibExt.Topology.Category.TopCat.Embedding.ClosedT1Embedding
public import MathlibExt.Topology.Category.TopCat.Colimits.FiniteClosedColimit
public import MathlibExt.AlgebraicTopology.TopologicalSpace.SimplicialRealization.PointSet.RealizedBoundaryZeroRangeEmpty
public import MathlibExt.Analysis.Convex.StdSimplex

/-!
# Realized boundary inclusions are closed T1-embeddings

For `n : ℕ`, the boundary `∂Δ[n]` is `⨆ i, face {i}ᶜ` as a subcomplex of `Δ[n]`.
Its realization `|∂Δ[n]| → |Δ[n]|` is a closed embedding; with the ambient
`Convexity.StdSimplex ℝ (Fin (n+1))` Hausdorff this strengthens to a closed T1-embedding.
The finite-face gluing is presented as a multicoequalizer diagram on
`Fin (n+1)` with `U i = face {i}ᶜ` and `V i j = face {i, j}ᶜ`; the SSet-colimit
is preserved by `SSet.toTop` (`IsLeftAdjoint`). Coordinate bridges are isolated
through `SimplexCategory.toTopHomeo` so the `Convexity.StdSimplex`
representation stays in this file.
-/

@[expose] public section

universe u

open CategoryTheory Limits Simplicial TopCat

namespace SSet

namespace boundary

variable (n : ℕ)

/-- Compatibility alias for the former realization-specific location of the
standard boundary multicoequalizer. -/
@[deprecated multicoequalizerDiagram (since := "2026-10-22")]
theorem realizationMulticoequalizerDiagram :
    Subcomplex.MulticoequalizerDiagram (SSet.boundary.{u} n)
      (fun i : Fin (n + 1) => SSet.stdSimplex.face.{u} (n := n) {i}ᶜ)
      (fun i j : Fin (n + 1) => SSet.stdSimplex.face.{u} (n := n) {i, j}ᶜ) :=
  multicoequalizerDiagram n

/-- Realized colimit certificate for the boundary multicoequalizer diagram
(linear-order form used by `closedT1Embeddings_toTop_map_ι`). -/
noncomputable def isColimitToTop' :
    IsColimit
      (SSet.toTop.{u}.mapCocone
        ((multicoequalizerDiagram n).multicofork.toLinearOrder.map
          Subcomplex.toSSetFunctor)) :=
  isColimitOfPreserves SSet.toTop.{u} (boundary.isColimit n)

end boundary

end SSet

namespace SSet

namespace boundary

private def emptyFace_isInitialBot (n : ℕ) :
    IsInitial ((⊥ : (SSet.stdSimplex.obj ⦋n⦌ : SSet.{u}).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.isInitialBot

private def botSubcomplex (n : ℕ) : (SSet.stdSimplex.obj ⦋n⦌ : SSet.{u}).Subcomplex := ⊥

private noncomputable def botSSet (n : ℕ) : SSet.{u} :=
  (botSubcomplex (n := n) : SSet.{u})

private noncomputable def botTop (n : ℕ) : TopCat.{u} :=
  SSet.toTop.obj (botSSet (n := n))

private lemma isClosedEmbedding_realizedFaceInclusion (n : ℕ) (i : Fin (n + 1)) :
    Topology.IsClosedEmbedding (SSet.toTop.{u}.map (SSet.stdSimplex.face (n := n) {i}ᶜ).ι) := by
  cases n with
  | zero =>
    -- For `n = 0`, `Fin 1` has the unique element `0`; then `{i}ᶜ = ∅`
    -- and `face ∅ = ⊥`. The realized inclusion `|⊥| → |Δ[0]|` is the
    -- initial map `∅ → point`, a closed embedding.
    have hi : i = 0 := by
      have h0 : i.val = 0 := by
        have := i.isLt
        omega
      exact Fin.ext h0
    subst hi
    have h_compl : (({(0 : Fin 1)}ᶜ : Finset (Fin 1)) = ∅) := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_singleton, Finset.notMem_empty]
      have hx : x = 0 := by
        have : x.val = 0 := by
          have := x.isLt
          omega
        exact Fin.ext this
      simp [hx]
    have h_face : SSet.stdSimplex.face (n := 0) ({(0 : Fin 1)}ᶜ : Finset (Fin 1)) = ⊥ := by
      rw [h_compl, SSet.stdSimplex.face_empty]
    rw [h_face]
    have hInitSSet : IsInitial (botSSet (n := 0) : SSet.{u}) := emptyFace_isInitialBot 0
    have hInitTop : IsInitial (botTop (n := 0) : TopCat.{u}) :=
      hInitSSet.isInitialObj (G := SSet.toTop.{u})
    have hIso : botTop (n := 0) ≅ (TopCat.of PEmpty : TopCat.{u}) :=
      hInitTop.uniqueUpToIso TopCat.isInitialPEmpty
    have hElim : ∀ x : ↑(botTop (n := 0) : TopCat.{u}), False := fun x =>
      PEmpty.elim ((TopCat.homeoOfIso hIso) x)
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (by fun_prop) (fun x => (hElim x).elim) ?_
    intro s hs
    have : s = ∅ := by
      ext x
      exact (hElim x).elim
    rw [this, Set.image_empty]
    exact isClosed_empty
  | succ n =>
    have hEq : SSet.toTop.map (SSet.stdSimplex.face (n := n + 1) {i}ᶜ).ι =
        SSet.toTop.map (SSet.stdSimplex.faceSingletonComplIso (n := n) i).inv ≫
          SSet.toTop.map (SSet.stdSimplex.δ (n := n) i) := by
      have h := SSet.stdSimplex.faceSingletonComplIso_hom_ι (n := n) (i := i)
      calc SSet.toTop.map (SSet.stdSimplex.face (n := n + 1) {i}ᶜ).ι
          = SSet.toTop.map ((SSet.stdSimplex.faceSingletonComplIso (n := n) i).inv ≫
              (SSet.stdSimplex.faceSingletonComplIso (n := n) i).hom ≫
                (SSet.stdSimplex.face (n := n + 1) {i}ᶜ).ι) := by
                simp only [Iso.inv_hom_id_assoc]
        _ = SSet.toTop.map ((SSet.stdSimplex.faceSingletonComplIso (n := n) i).inv ≫
              SSet.stdSimplex.δ (n := n) i) := by rw [h]
        _ = SSet.toTop.map (SSet.stdSimplex.faceSingletonComplIso (n := n) i).inv ≫
              SSet.toTop.map (SSet.stdSimplex.δ (n := n) i) := by
                rw [Functor.map_comp]
    let hHomeo_n : SSet.toTop.obj Δ[n] ≃ₜ Convexity.StdSimplex ℝ (Fin (n + 1)) :=
      SimplexCategory.toTopHomeo (SimplexCategory.mk n)
    let hHomeo_succ : SSet.toTop.obj Δ[n + 1] ≃ₜ Convexity.StdSimplex ℝ (Fin (n + 2)) :=
      SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1))
    have hδ_eq : ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n := n) i)) =
        ⇑hHomeo_succ.symm ∘ (Convexity.StdSimplex.map (Fin.succAbove i) : _ → _) ∘ ⇑hHomeo_n := by
      funext x
      have h_nat :
          hHomeo_succ ((ConcreteCategory.hom (SSet.toTop.map (SSet.stdSimplex.δ (n := n) i))) x) =
          (Convexity.StdSimplex.map (Fin.succAbove i)) (hHomeo_n x) := by
        have h_fun : (hHomeo_succ : _ → _) ∘ ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n := n) i)) =
            (Convexity.StdSimplex.map (Fin.succAbove i) : _ → _) ∘ ⇑hHomeo_n := by
            have h1 :
                (SSet.stdSimplex.δ.{u} (n := n) i : Δ[n] ⟶ Δ[n + 1]) =
                SSet.stdSimplex.{u}.map (SimplexCategory.δ (n := n) i) := rfl
            have h2 :
                (⇑(SimplexCategory.δ (n := n) i) : Fin (n + 1) → Fin (n + 2)) =
                Fin.succAbove i := rfl
            have h_nat' :
                (SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk (n + 1)) : SSet.toTop.{u}.obj
                Δ[n + 1] → Convexity.StdSimplex ℝ (Fin (n + 2))) ∘
                ⇑(SSet.toTop.{u}.map (SSet.stdSimplex.{u}.map (SimplexCategory.δ (n := n) i))) =
                (Convexity.StdSimplex.map (Fin.succAbove i) : _ → _) ∘
                ⇑(SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk n)) := by
              simpa [h1, h2] using SimplexCategory.toTopHomeo_naturality (f :=
                  SimplexCategory.δ (n := n) i)
            change (hHomeo_succ : _ → _) ∘ ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n := n) i)) =
                (Convexity.StdSimplex.map (Fin.succAbove i) : _ → _) ∘ ⇑hHomeo_n
            change (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1)) : _ → _) ∘
                ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n := n) i)) =
                (Convexity.StdSimplex.map (Fin.succAbove i) : _ → _) ∘
                ⇑(SimplexCategory.toTopHomeo (SimplexCategory.mk n)) at h_nat'
            exact h_nat'
        exact congr_fun h_fun x
      apply hHomeo_succ.injective
      simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using h_nat
    have hEq_fun : ⇑(SSet.toTop.map (SSet.stdSimplex.face (n := n + 1) {i}ᶜ).ι) =
        ⇑hHomeo_succ.symm ∘ (Convexity.StdSimplex.map (Fin.succAbove i) : _ → _) ∘ ⇑hHomeo_n ∘
          ⇑(SSet.toTop.map (SSet.stdSimplex.faceSingletonComplIso (n := n) i).inv) := by
      funext x
      apply hHomeo_succ.injective
      have h1 := ConcreteCategory.congr_hom hEq x
      simp only [CategoryTheory.comp_apply] at h1 ⊢
      rw [h1]
      have h2 := congr_fun hδ_eq (SSet.toTop.map (SSet.stdSimplex.faceSingletonComplIso (n :=
          n) i).inv x)
      simp only [Function.comp_apply] at h2 ⊢
      rw [h2]
    rw [hEq_fun]
    have hCoord : Topology.IsClosedEmbedding
        (Convexity.StdSimplex.map (R := ℝ) (Fin.succAbove i)) :=
      Convexity.StdSimplex.isClosedEmbedding_map_succAbove i
    have hHomeo_n_emb : Topology.IsClosedEmbedding (⇑hHomeo_n : _ → _) :=
      Homeomorph.isClosedEmbedding hHomeo_n
    have hHomeo_succ_emb : Topology.IsClosedEmbedding (⇑hHomeo_succ.symm : _ → _) :=
      Homeomorph.isClosedEmbedding hHomeo_succ.symm
    have hIso_emb :
        Topology.IsClosedEmbedding (SSet.toTop.map (SSet.stdSimplex.faceSingletonComplIso (n :=
        n) i).inv) :=
      (TopCat.homeoOfIso (SSet.toTop.mapIso (SSet.stdSimplex.faceSingletonComplIso (n :=
          n) i |>.symm))).isClosedEmbedding
    exact (hHomeo_succ_emb.comp (hCoord.comp hHomeo_n_emb)).comp hIso_emb

private lemma isClosedEmbedding_realizedFacePair (n : ℕ) (i j : Fin (n + 1)) (h : i < j) :
    Topology.IsClosedEmbedding (SSet.toTop.{u}.map (SSet.stdSimplex.face (n := n) {i, j}ᶜ).ι) := by
  cases n with
  | zero =>
    have hi : i.val < 1 := i.isLt
    have hj : j.val < 1 := j.isLt
    have hij : i.val < j.val := h
    omega
  | succ n =>
    cases n with
    | zero =>
      have h_pair : (({i, j} : Finset (Fin 2)) = Finset.univ) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        have hi0 : i = 0 := by
          have : i.val = 0 := by
            have hiLt : i.val < 2 := i.isLt
            have hjLt : j.val < 2 := j.isLt
            have hij : i.val < j.val := h
            omega
          exact Fin.ext this
        have hj1 : j = 1 := by
          have : j.val = 1 := by
            have hiLt : i.val < 2 := i.isLt
            have hjLt : j.val < 2 := j.isLt
            have hij : i.val < j.val := h
            omega
          exact Fin.ext this
        simp [hi0, hj1]
        omega
      have h_compl : (({i, j}ᶜ : Finset (Fin 2)) = ∅) := by
        rw [h_pair, Finset.compl_univ]
      have h_face : SSet.stdSimplex.face (n := 1) ({i, j}ᶜ) = ⊥ := by
        rw [h_compl, SSet.stdSimplex.face_empty]
      rw [h_face]
      have hInitSSet : IsInitial (botSSet (n := 1) : SSet.{u}) := emptyFace_isInitialBot 1
      have hInitTop : IsInitial (botTop (n := 1) : TopCat.{u}) :=
        hInitSSet.isInitialObj (G := SSet.toTop.{u})
      have hIso : botTop (n := 1) ≅ (TopCat.of PEmpty : TopCat.{u}) :=
        hInitTop.uniqueUpToIso TopCat.isInitialPEmpty
      have hElim : ∀ x : ↑(botTop (n := 1) : TopCat.{u}), False := fun x =>
        PEmpty.elim ((TopCat.homeoOfIso hIso) x)
      refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (by fun_prop) (fun x => (hElim x).elim) ?_
      intro s hs
      have : s = ∅ := by
        ext x
        exact (hElim x).elim
      rw [this, Set.image_empty]
      exact isClosed_empty
    | succ n =>
      have hEq : SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i, j}ᶜ).ι =
          SSet.toTop.map (SSet.stdSimplex.facePairComplIso (n := n) i j h).inv ≫
            SSet.toTop.map (SSet.stdSimplex.δ (n := n) (i.castPred (Fin.ne_last_of_lt h))) ≫
              SSet.toTop.map (SSet.stdSimplex.δ (n := n + 1) j) := by
        have h' := SSet.stdSimplex.facePairComplIso_hom_ι (n := n) (i := i) (j := j) (h := h)
        calc SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i, j}ᶜ).ι
            = SSet.toTop.map ((SSet.stdSimplex.facePairComplIso (n := n) i j h).inv ≫
                (SSet.stdSimplex.facePairComplIso (n := n) i j h).hom ≫
                  (SSet.stdSimplex.face (n := n + 2) {i, j}ᶜ).ι) := by
                simp only [Iso.inv_hom_id_assoc]
          _ = SSet.toTop.map ((SSet.stdSimplex.facePairComplIso (n := n) i j h).inv ≫
                (SSet.stdSimplex.δ (n := n) (i.castPred (Fin.ne_last_of_lt h)) ≫
                    SSet.stdSimplex.δ (n := n + 1) j)) := by rw [h']
          _ = SSet.toTop.map (SSet.stdSimplex.facePairComplIso (n := n) i j h).inv ≫
                SSet.toTop.map (SSet.stdSimplex.δ (n := n) (i.castPred (Fin.ne_last_of_lt h))) ≫
                  SSet.toTop.map (SSet.stdSimplex.δ (n := n + 1) j) := by
                simp only [Functor.map_comp]
      let hHomeo_n : SSet.toTop.obj Δ[n] ≃ₜ Convexity.StdSimplex ℝ (Fin (n + 1)) :=
        SimplexCategory.toTopHomeo (SimplexCategory.mk n)
      let hHomeo_mid : SSet.toTop.obj Δ[n + 1] ≃ₜ Convexity.StdSimplex ℝ (Fin (n + 2)) :=
        SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1))
      let hHomeo_succ : SSet.toTop.obj Δ[n + 2] ≃ₜ Convexity.StdSimplex ℝ (Fin (n + 3)) :=
        SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 2))
      have hδ1_eq :
          ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n := n) (i.castPred (Fin.ne_last_of_lt h)))) =
          ⇑hHomeo_mid.symm ∘
              (Convexity.StdSimplex.map (Fin.succAbove (i.castPred (Fin.ne_last_of_lt h))) : _ →
              _) ∘ ⇑hHomeo_n := by
        funext x
        have h_nat :
            hHomeo_mid ((ConcreteCategory.hom (SSet.toTop.map (SSet.stdSimplex.δ (n :=
            n) (i.castPred (Fin.ne_last_of_lt h))))) x) =
            (Convexity.StdSimplex.map (Fin.succAbove (i.castPred (Fin.ne_last_of_lt h)))) (hHomeo_n
                x) := by
          have h_fun :
              (hHomeo_mid : _ → _) ∘ ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n :=
              n) (i.castPred (Fin.ne_last_of_lt h)))) =
              (Convexity.StdSimplex.map (Fin.succAbove (i.castPred (Fin.ne_last_of_lt h))) : _ →
                  _) ∘ ⇑hHomeo_n := by
            have h1 :
                (SSet.stdSimplex.δ.{u} (n :=
                n) (i.castPred (Fin.ne_last_of_lt h)) : Δ[n] ⟶ Δ[n + 1]) =
                SSet.stdSimplex.{u}.map (SimplexCategory.δ (n :=
                n) (i.castPred (Fin.ne_last_of_lt h))) := rfl
            have h2 :
                (⇑(SimplexCategory.δ (n :=
                n) (i.castPred (Fin.ne_last_of_lt h))) : Fin (n + 1) → Fin (n + 2)) =
                Fin.succAbove (i.castPred (Fin.ne_last_of_lt h)) := rfl
            have h_nat' :
                (SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk (n + 1)) : SSet.toTop.{u}.obj
                Δ[n + 1] → Convexity.StdSimplex ℝ (Fin (n + 2))) ∘
                ⇑(SSet.toTop.{u}.map (SSet.stdSimplex.{u}.map (SimplexCategory.δ (n :=
                n) (i.castPred (Fin.ne_last_of_lt h))))) =
                (Convexity.StdSimplex.map (Fin.succAbove (i.castPred (Fin.ne_last_of_lt h))) : _ →
                _) ∘ ⇑(SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk n)) := by
              simpa [h1, h2] using SimplexCategory.toTopHomeo_naturality (f :=
                  SimplexCategory.δ (n := n) (i.castPred (Fin.ne_last_of_lt h)))
            change (hHomeo_mid : _ → _) ∘ ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n :=
                n) (i.castPred (Fin.ne_last_of_lt h)))) =
                (Convexity.StdSimplex.map (Fin.succAbove (i.castPred (Fin.ne_last_of_lt h))) : _ →
                _) ∘ ⇑hHomeo_n
            change (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1)) : _ → _) ∘
                ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n :=
                n) (i.castPred (Fin.ne_last_of_lt h)))) =
                (Convexity.StdSimplex.map (Fin.succAbove (i.castPred (Fin.ne_last_of_lt h))) : _ →
                _) ∘ ⇑(SimplexCategory.toTopHomeo (SimplexCategory.mk n)) at h_nat'
            exact h_nat'
          exact congr_fun h_fun x
        apply hHomeo_mid.injective
        simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using h_nat
      have hδ2_eq : ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n := n + 1) j)) =
          ⇑hHomeo_succ.symm ∘ (Convexity.StdSimplex.map (Fin.succAbove j) : _ → _) ∘
              ⇑hHomeo_mid := by
        funext x
        have h_nat :
            hHomeo_succ ((ConcreteCategory.hom (SSet.toTop.map (SSet.stdSimplex.δ (n :=
            n + 1) j))) x) =
            (Convexity.StdSimplex.map (Fin.succAbove j)) (hHomeo_mid x) := by
          have h_fun :
              (hHomeo_succ : _ → _) ∘ ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n := n + 1) j)) =
              (Convexity.StdSimplex.map (Fin.succAbove j) : _ → _) ∘ ⇑hHomeo_mid := by
            have h1 :
                (SSet.stdSimplex.δ.{u} (n := n + 1) j : Δ[n + 1] ⟶ Δ[n + 2]) =
                SSet.stdSimplex.{u}.map (SimplexCategory.δ (n := n + 1) j) := rfl
            have h2 :
                (⇑(SimplexCategory.δ (n := n + 1) j) : Fin (n + 2) → Fin (n + 3)) =
                Fin.succAbove j := rfl
            have h_nat' :
                (SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk (n + 2)) : SSet.toTop.{u}.obj
                Δ[n + 2] → Convexity.StdSimplex ℝ (Fin (n + 3))) ∘
                ⇑(SSet.toTop.{u}.map (SSet.stdSimplex.{u}.map (SimplexCategory.δ (n :=
                n + 1) j))) = (Convexity.StdSimplex.map (Fin.succAbove j) : _ → _) ∘
                ⇑(SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk (n + 1))) := by
              simpa [h1, h2] using SimplexCategory.toTopHomeo_naturality (f :=
                  SimplexCategory.δ (n := n + 1) j)
            change (hHomeo_succ : _ → _) ∘ ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n :=
                n + 1) j)) = (Convexity.StdSimplex.map (Fin.succAbove j) : _ → _) ∘ ⇑hHomeo_mid
            change (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 2)) : _ → _) ∘
                ⇑(SSet.toTop.map (SSet.stdSimplex.δ (n := n + 1) j)) =
                (Convexity.StdSimplex.map (Fin.succAbove j) : _ → _) ∘
                ⇑(SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1))) at h_nat'
            exact h_nat'
          exact congr_fun h_fun x
        apply hHomeo_succ.injective
        simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using h_nat
      have hEq_fun : ⇑(SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i, j}ᶜ).ι) =
          ⇑hHomeo_succ.symm ∘ (Convexity.StdSimplex.map (Fin.succAbove j) ∘
              Convexity.StdSimplex.map (Fin.succAbove (i.castPred (Fin.ne_last_of_lt h)))) ∘
            ⇑hHomeo_n ∘ ⇑(SSet.toTop.map (SSet.stdSimplex.facePairComplIso (n :=
                n) i j h).inv) := by
        funext x
        apply hHomeo_succ.injective
        have h1 := ConcreteCategory.congr_hom hEq x
        simp only [CategoryTheory.comp_apply, Function.comp_apply] at h1 ⊢
        rw [h1]
        have h2 := congr_fun hδ1_eq (SSet.toTop.map (SSet.stdSimplex.facePairComplIso (n :=
            n) i j h).inv x)
        have h3 := congr_fun hδ2_eq (SSet.toTop.map (SSet.stdSimplex.δ (n :=
            n) (i.castPred (Fin.ne_last_of_lt h))) (SSet.toTop.map (SSet.stdSimplex.facePairComplIso
            (n := n) i j h).inv x))
        simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at h2 h3 ⊢
        rw [h3]
        simp only [h2, Homeomorph.apply_symm_apply]
      rw [hEq_fun]
      have hCoord1 : Topology.IsClosedEmbedding
          (Convexity.StdSimplex.map (R := ℝ) (Fin.succAbove (i.castPred (Fin.ne_last_of_lt h)))) :=
        Convexity.StdSimplex.isClosedEmbedding_map_succAbove _
      have hCoord2 : Topology.IsClosedEmbedding
          (Convexity.StdSimplex.map (R := ℝ) (Fin.succAbove j)) :=
        Convexity.StdSimplex.isClosedEmbedding_map_succAbove j
      have hIso_emb :
          Topology.IsClosedEmbedding (SSet.toTop.map (SSet.stdSimplex.facePairComplIso (n :=
          n) i j h).inv) :=
        (TopCat.homeoOfIso (SSet.toTop.mapIso (SSet.stdSimplex.facePairComplIso (n :=
            n) i j h |>.symm))).isClosedEmbedding
      have hHomeo_n_emb : Topology.IsClosedEmbedding (hHomeo_n : _ → _) :=
        Homeomorph.isClosedEmbedding hHomeo_n
      have hHomeo_succ_emb : Topology.IsClosedEmbedding (hHomeo_succ.symm : _ → _) :=
        Homeomorph.isClosedEmbedding hHomeo_succ.symm
      -- The pair face inclusion is `hHomeo_succ.symm ∘ (StdSimplex.map (succAbove j) ∘
      -- StdSimplex.map (succAbove i.castPred)) ∘ hHomeo_n ∘ isoInv`
      -- after cancelling the middle `hHomeo_mid` terms; this is a composite of closed embeddings.
      have hPairCoord : Topology.IsClosedEmbedding
          (Convexity.StdSimplex.map (R := ℝ) (Fin.succAbove j) ∘ Convexity.StdSimplex.map (R :=
              ℝ) (Fin.succAbove (i.castPred (Fin.ne_last_of_lt h)))) :=
        hCoord2.comp hCoord1
      have hTotal : Topology.IsClosedEmbedding
          ((hHomeo_succ.symm : _ → _) ∘ (Convexity.StdSimplex.map (Fin.succAbove j) ∘
              Convexity.StdSimplex.map (Fin.succAbove (i.castPred (Fin.ne_last_of_lt h))) ) ∘
              (hHomeo_n : _ → _)) :=
        hHomeo_succ_emb.comp (hPairCoord.comp hHomeo_n_emb)
      exact hTotal.comp hIso_emb

/-- A point of the realized face `{i}ᶜ` of `Δ[n + 1]` has `i`-th barycentric coordinate zero. -/
lemma singleton_face_coord_zero {n : ℕ} (i : Fin (n + 2))
    (p : SSet.toTop.obj (SSet.stdSimplex.face (n := n + 1) {i}ᶜ : SSet.{u}))
    (w : Convexity.StdSimplex ℝ (Fin (n + 2)))
    (hw : w = (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1)))
        (SSet.toTop.map (SSet.stdSimplex.face (n := n + 1) {i}ᶜ).ι p)) :
    w.weights i = 0 := by
  have h_range : w ∈ Set.range (Convexity.StdSimplex.map (R := ℝ) (Fin.succAbove i)) := by
    let e := SSet.stdSimplex.faceSingletonComplIso (n := n) i
    have hEq :
        (SSet.stdSimplex.face (n := n + 1) {i}ᶜ).ι = e.inv ≫ SSet.stdSimplex.δ (n :=
        n) i := by
      calc (SSet.stdSimplex.face (n := n + 1) {i}ᶜ).ι
          = e.inv ≫ e.hom ≫ (SSet.stdSimplex.face (n := n + 1) {i}ᶜ).ι := by simp
        _ = e.inv ≫ SSet.stdSimplex.δ (n :=
            n) i := by rw [SSet.stdSimplex.faceSingletonComplIso_hom_ι]
    have hEqTop : SSet.toTop.map (SSet.stdSimplex.face (n := n + 1) {i}ᶜ).ι =
        SSet.toTop.map e.inv ≫ SSet.toTop.map (SSet.stdSimplex.δ (n := n) i) := by
      rw [hEq, Functor.map_comp]
    have hEqFun : SSet.toTop.map (SSet.stdSimplex.face (n := n + 1) {i}ᶜ).ι p =
        SSet.toTop.map (SSet.stdSimplex.δ (n := n) i) (SSet.toTop.map e.inv p) := by
      have h1 := ConcreteCategory.congr_hom hEqTop p
      simpa [CategoryTheory.comp_apply] using h1
    have h_nat :
        (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1)) : SSet.toTop.{u}.obj Δ[n + 1] →
        Convexity.StdSimplex ℝ (Fin (n + 2))) (SSet.toTop.map (SSet.stdSimplex.δ (n :=
        n) i) (SSet.toTop.map e.inv p)) = (Convexity.StdSimplex.map (Fin.succAbove i) : _ →
        _) (SimplexCategory.toTopHomeo (SimplexCategory.mk n) (SSet.toTop.map e.inv p)) := by
      have h1 :
          (SSet.stdSimplex.δ.{u} (n := n) i : Δ[n] ⟶ Δ[n + 1]) =
          SSet.stdSimplex.{u}.map (SimplexCategory.δ (n := n) i) := rfl
      have h2 :
          (⇑(SimplexCategory.δ (n := n) i) : Fin (n + 1) → Fin (n + 2)) = Fin.succAbove i :=
          rfl
      have h_nat' :
          (SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk (n + 1)) : _ → _) ∘
          ⇑(SSet.toTop.{u}.map (SSet.stdSimplex.{u}.map (SimplexCategory.δ (n := n) i))) =
          (Convexity.StdSimplex.map (Fin.succAbove i) : _ → _) ∘
          ⇑(SimplexCategory.toTopHomeo.{u} (SimplexCategory.mk n)) := by
        simpa [h1, h2] using SimplexCategory.toTopHomeo_naturality (f := SimplexCategory.δ (n :=
            n) i)
      exact congr_fun h_nat' (SSet.toTop.map e.inv p)
    rw [hw, hEqFun]
    simp only at ⊢
    rw [h_nat]
    exact ⟨_, rfl⟩
  rw [Convexity.StdSimplex.mem_range_map_iff] at h_range
  exact h_range i (by simp)

/-- If points of the realized faces `{i₀}ᶜ` and `{j₀}ᶜ` of `Δ[n]`, with `i₀ < j₀`, have the same
image in the realization of `Δ[n]`, then that image comes from a point of the realized face
`{i₀, j₀}ᶜ`. -/
lemma realizedFacePair_lift {n : ℕ} (i₀ j₀ : Fin (n + 1)) (h_lt : i₀ < j₀)
    (p₀ : SSet.toTop.obj (SSet.stdSimplex.face (n := n) {i₀}ᶜ : SSet.{u}))
    (q₀ : SSet.toTop.obj (SSet.stdSimplex.face (n := n) {j₀}ᶜ : SSet.{u}))
    (h_eq : SSet.toTop.map (SSet.stdSimplex.face (n := n) {i₀}ᶜ).ι p₀ =
        SSet.toTop.map (SSet.stdSimplex.face (n := n) {j₀}ᶜ).ι q₀) :
    ∃ r : SSet.toTop.obj (SSet.stdSimplex.face (n := n) {i₀, j₀}ᶜ : SSet.{u}),
      SSet.toTop.map (SSet.stdSimplex.face (n := n) {i₀, j₀}ᶜ).ι r =
        SSet.toTop.map (SSet.stdSimplex.face (n := n) {i₀}ᶜ).ι p₀ ∧
      SSet.toTop.map (SSet.stdSimplex.face (n := n) {i₀, j₀}ᶜ).ι r =
        SSet.toTop.map (SSet.stdSimplex.face (n := n) {j₀}ᶜ).ι q₀ := by
  cases n with
  | zero =>
    have hi : i₀.val < 1 := i₀.isLt
    have hj : j₀.val < 1 := j₀.isLt
    have hij : i₀.val < j₀.val := h_lt
    omega
  | succ n =>
    cases n with
    | zero =>
      have hi0 : i₀ = 0 := by
        have : i₀.val = 0 := by omega
        exact Fin.ext this
      have hj1 : j₀ = 1 := by
        have : j₀.val = 1 := by omega
        exact Fin.ext this
      subst hi0
      subst hj1
      let hHomeo := SimplexCategory.toTopHomeo (SimplexCategory.mk 1)
      have hDistinct : SSet.toTop.map (SSet.stdSimplex.face (n := 1) {0}ᶜ).ι p₀ ≠
          SSet.toTop.map (SSet.stdSimplex.face (n := 1) {1}ᶜ).ι q₀ := by
        intro heq
        have hw_eq : hHomeo (SSet.toTop.map (SSet.stdSimplex.face (n := 1) {0}ᶜ).ι p₀) =
            hHomeo (SSet.toTop.map (SSet.stdSimplex.face (n := 1) {1}ᶜ).ι q₀) := congrArg hHomeo heq
        have h_zero_0 : (hHomeo
            (SSet.toTop.map (SSet.stdSimplex.face (n := 1) {0}ᶜ).ι p₀)).weights 0 = 0 :=
          singleton_face_coord_zero (n := 0) (0 : Fin 2) p₀ _ (by rfl)
        have h_zero_1 : (hHomeo
            (SSet.toTop.map (SSet.stdSimplex.face (n := 1) {1}ᶜ).ι q₀)).weights 1 = 0 :=
          singleton_face_coord_zero (n := 0) (1 : Fin 2) q₀ _ (by rfl)
        have h_sum : (hHomeo (SSet.toTop.map (SSet.stdSimplex.face (n := 1) {0}ᶜ).ι p₀)).weights 0 +
            (hHomeo (SSet.toTop.map (SSet.stdSimplex.face (n := 1) {0}ᶜ).ι p₀)).weights 1 = 1 :=
          Convexity.StdSimplex.total_fin_two _
        have h_zero_0' : (hHomeo
            (SSet.toTop.map (SSet.stdSimplex.face (n := 1) {1}ᶜ).ι q₀)).weights 0 = 0 := by
          rw [← hw_eq]; exact h_zero_0
        have h_sum' :
            (hHomeo (SSet.toTop.map (SSet.stdSimplex.face (n := 1) {1}ᶜ).ι q₀)).weights 0 +
            (hHomeo (SSet.toTop.map (SSet.stdSimplex.face (n := 1) {1}ᶜ).ι q₀)).weights 1 = 1 := by
          rw [← hw_eq]; exact h_sum
        rw [h_zero_0', h_zero_1] at h_sum'
        simp at h_sum'
      exact absurd h_eq hDistinct
    | succ n =>
      let hHomeo := SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 2))
      let w : Convexity.StdSimplex ℝ (Fin (n + 3)) :=
        hHomeo (SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i₀}ᶜ).ι p₀)
      have h_w_eq : w = hHomeo (SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {j₀}ᶜ).ι q₀) := by
        dsimp [w]
        rw [h_eq]
      have h_w_i0 : w.weights i₀ = 0 :=
        singleton_face_coord_zero (n := n + 1) i₀ p₀ w (by rfl)
      have h_w_j0 : w.weights j₀ = 0 :=
        singleton_face_coord_zero (n := n + 1) j₀ q₀ w (by
          dsimp [w] at h_w_eq ⊢
          exact h_w_eq)
      let pairMap : Fin (n + 1) → Fin (n + 3) := fun k =>
          (SSet.stdSimplex.finOrderIsoPairCompl (n := n + 1) i₀ j₀ h_lt k).val
      have h_mem_pair : w ∈ Set.range (Convexity.StdSimplex.map (R := ℝ) pairMap) := by
        rw [Convexity.StdSimplex.mem_range_map_iff]
        intro a ha
        by_cases ha_i : a = i₀
        · rw [ha_i, h_w_i0]
        · by_cases ha_j : a = j₀
          · rw [ha_j, h_w_j0]
          · exfalso
            have hmem : a ∈ Set.range pairMap := by
              have h_a_mem : a ∈ ({i₀, j₀}ᶜ : Finset (Fin (n + 3))) := by
                simp [Finset.mem_compl, ha_i, ha_j]
              have h_pair_val :
                  pairMap ((SSet.stdSimplex.finOrderIsoPairCompl i₀ j₀ h_lt).symm ⟨a,
                  h_a_mem⟩) = a := by
                simp only [pairMap]
                have h_eq : (SSet.stdSimplex.finOrderIsoPairCompl i₀ j₀ h_lt)
                    ((SSet.stdSimplex.finOrderIsoPairCompl i₀ j₀ h_lt).symm ⟨a, h_a_mem⟩) =
                        ⟨a, h_a_mem⟩ := by
                  simp
                exact congrArg Subtype.val h_eq
              exact ⟨(SSet.stdSimplex.finOrderIsoPairCompl i₀ j₀ h_lt).symm ⟨a, h_a_mem⟩,
                  h_pair_val⟩
            exact ha hmem
      obtain ⟨y, hy⟩ := h_mem_pair
      have h_pair_range : SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i₀}ᶜ).ι p₀ ∈
          Set.range (SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i₀, j₀}ᶜ).ι) := by
        let hIsoPair : Δ[n] ≅ (SSet.stdSimplex.face (n := n + 2) {i₀, j₀}ᶜ : SSet.{u}) :=
          SSet.stdSimplex.facePairComplIso (n := n) i₀ j₀ h_lt
        have h_y : w = Convexity.StdSimplex.map (R := ℝ) pairMap y := hy.symm
        have hTop_eq : SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i₀, j₀}ᶜ).ι
            (SSet.toTop.map hIsoPair.hom ((SimplexCategory.toTopHomeo (SimplexCategory.mk n)).symm
                y)) =
            SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i₀}ᶜ).ι p₀ := by
          have hEq : hIsoPair.hom ≫ (SSet.stdSimplex.face (n := n + 2) {i₀, j₀}ᶜ).ι =
              SSet.stdSimplex.δ (i₀.castPred (Fin.ne_last_of_lt h_lt)) ≫ SSet.stdSimplex.δ j₀ :=
            SSet.stdSimplex.facePairComplIso_hom_ι (n := n) i₀ j₀ h_lt
          have hEqTop :
              SSet.toTop.map hIsoPair.hom ≫ SSet.toTop.map (SSet.stdSimplex.face (n :=
              n + 2) {i₀, j₀}ᶜ).ι =
              SSet.toTop.map (SSet.stdSimplex.δ (i₀.castPred (Fin.ne_last_of_lt h_lt)) ≫
                  SSet.stdSimplex.δ j₀) := by
            rw [← hEq, Functor.map_comp]
          have hEqFun : SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i₀, j₀}ᶜ).ι
                (SSet.toTop.map hIsoPair.hom ((SimplexCategory.toTopHomeo (SimplexCategory.mk
                    n)).symm y)) =
              SSet.toTop.map (SSet.stdSimplex.δ (i₀.castPred (Fin.ne_last_of_lt h_lt)) ≫
                  SSet.stdSimplex.δ j₀)
                  ((SimplexCategory.toTopHomeo (SimplexCategory.mk n)).symm y) := by
            have h1 :=
                ConcreteCategory.congr_hom hEqTop ((SimplexCategory.toTopHomeo (SimplexCategory.mk
                n)).symm y)
            simpa [CategoryTheory.comp_apply] using h1
          calc SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i₀, j₀}ᶜ).ι
                (SSet.toTop.map hIsoPair.hom ((SimplexCategory.toTopHomeo (SimplexCategory.mk
                    n)).symm y))
              = SSet.toTop.map (SSet.stdSimplex.δ (i₀.castPred (Fin.ne_last_of_lt h_lt)) ≫
                  SSet.stdSimplex.δ j₀)
                  ((SimplexCategory.toTopHomeo (SimplexCategory.mk n)).symm y) := hEqFun
            _ = SSet.toTop.map (SSet.stdSimplex.δ j₀)
                  (SSet.toTop.map (SSet.stdSimplex.δ (i₀.castPred (Fin.ne_last_of_lt h_lt)))
                    ((SimplexCategory.toTopHomeo (SimplexCategory.mk n)).symm y)) := by
                simp only [Functor.map_comp, CategoryTheory.comp_apply]
            _ = (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 2))).symm
                  (Convexity.StdSimplex.map (Fin.succAbove j₀)
                    (Convexity.StdSimplex.map (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt h_lt)))
                        y)) := by
                have hδ₁ :
                    (SSet.stdSimplex.δ.{u} (n :=
                    n) (i₀.castPred (Fin.ne_last_of_lt h_lt)) : Δ[n] ⟶ Δ[n + 1]) =
                    SSet.stdSimplex.{u}.map (SimplexCategory.δ (n :=
                        n) (i₀.castPred (Fin.ne_last_of_lt h_lt))) := rfl
                have hδ₂ : (SSet.stdSimplex.δ.{u} (n := n + 1) j₀ : Δ[n + 1] ⟶ Δ[n + 2]) =
                    SSet.stdSimplex.{u}.map (SimplexCategory.δ (n := n + 1) j₀) := rfl
                have hSucc₁ :
                    (⇑(SimplexCategory.δ (n :=
                    n) (i₀.castPred (Fin.ne_last_of_lt h_lt))) : Fin (n + 1) → Fin (n + 2)) =
                    Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt h_lt)) := rfl
                have hSucc₂ : (⇑(SimplexCategory.δ (n := n + 1) j₀) : Fin (n + 2) → Fin (n + 3)) =
                    Fin.succAbove j₀ := rfl
                have hNat₁ :
                    SSet.toTop.map (SSet.stdSimplex.δ.{u} (n :=
                    n) (i₀.castPred (Fin.ne_last_of_lt h_lt))) ((SimplexCategory.toTopHomeo
                    (SimplexCategory.mk n)).symm y) =
                    (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1))).symm
                        (Convexity.StdSimplex.map (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt
                        h_lt))) y) := by
                  have h1 :
                      (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1)) : SSet.toTop.obj Δ[n
                      + 1] → Convexity.StdSimplex ℝ (Fin (n + 2))) ∘
                      ⇑(SSet.toTop.map (SSet.stdSimplex.{u}.map (SimplexCategory.δ (n :=
                      n) (i₀.castPred (Fin.ne_last_of_lt h_lt))))) =
                      (Convexity.StdSimplex.map (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt
                          h_lt))) : _ → _) ∘
                          ⇑(SimplexCategory.toTopHomeo (SimplexCategory.mk n)) := by
                    simpa [hδ₁, hSucc₁] using SimplexCategory.toTopHomeo_naturality (f :=
                        SimplexCategory.δ (n := n) (i₀.castPred (Fin.ne_last_of_lt h_lt)))
                  have h2 :=
                      congr_fun h1 ((SimplexCategory.toTopHomeo (SimplexCategory.mk n)).symm y)
                  have h := SimplexCategory.toTopHomeo_symm_naturality_apply (f :=
                      SimplexCategory.δ (n := n) (i₀.castPred (Fin.ne_last_of_lt h_lt))) (x := y)
                  change SSet.toTop.map (SSet.stdSimplex.δ (n :=
                      n) (i₀.castPred (Fin.ne_last_of_lt h_lt))) ((SimplexCategory.toTopHomeo
                      (SimplexCategory.mk n)).symm y) =
                      (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1))).symm
                      (Convexity.StdSimplex.map (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt
                      h_lt))) y)
                  simpa [hδ₁, hSucc₁] using h.symm
                have hNat₂ :
                    SSet.toTop.map (SSet.stdSimplex.δ.{u} (n :=
                    n + 1) j₀) ((SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1))).symm
                    (Convexity.StdSimplex.map (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt h_lt)))
                    y)) =
                    (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 2))).symm
                        (Convexity.StdSimplex.map (Fin.succAbove j₀) (Convexity.StdSimplex.map
                        (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt h_lt))) y)) := by
                  have h1 :
                      (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 2)) : SSet.toTop.obj Δ[n
                      + 2] → Convexity.StdSimplex ℝ (Fin (n + 3))) ∘
                      ⇑(SSet.toTop.map (SSet.stdSimplex.{u}.map (SimplexCategory.δ (n :=
                      n + 1) j₀))) =
                      (Convexity.StdSimplex.map (Fin.succAbove j₀) : _ → _) ∘
                          ⇑(SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1))) := by
                    simpa [hδ₂, hSucc₂] using SimplexCategory.toTopHomeo_naturality (f :=
                        SimplexCategory.δ (n := n + 1) j₀)
                  have h2 :=
                      congr_fun h1 ((SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1))).symm
                      (Convexity.StdSimplex.map (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt
                      h_lt))) y))
                  have h := SimplexCategory.toTopHomeo_symm_naturality_apply (f :=
                      SimplexCategory.δ (n := n + 1) j₀) (x :=
                      Convexity.StdSimplex.map
                          (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt h_lt)))
                      y)
                  change SSet.toTop.map (SSet.stdSimplex.δ (n :=
                      n + 1) j₀) ((SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 1))).symm
                      (Convexity.StdSimplex.map (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt
                      h_lt))) y)) =
                      (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 2))).symm
                      (Convexity.StdSimplex.map (Fin.succAbove j₀) (Convexity.StdSimplex.map
                      (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt h_lt))) y))
                  simpa [hδ₂, hSucc₂] using h.symm
                rw [hNat₁, hNat₂]
            _ = (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 2))).symm
                  (Convexity.StdSimplex.map pairMap y) := by
                have h_pair_eq : pairMap =
                    (Fin.succAbove j₀) ∘
                        (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt h_lt))) := by
                  funext k
                  simp only [pairMap, SSet.stdSimplex.finOrderIsoPairCompl_apply_val,
                      Function.comp_apply]
                have h_map_pair : Convexity.StdSimplex.map (R := ℝ) pairMap y =
                    Convexity.StdSimplex.map (R := ℝ)
                      ((Fin.succAbove j₀) ∘
                          (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt h_lt)))) y := by
                  rw [h_pair_eq]
                have h_map_comp : Convexity.StdSimplex.map (R := ℝ)
                      ((Fin.succAbove j₀) ∘
                          (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt h_lt)))) y =
                    Convexity.StdSimplex.map (R := ℝ) (Fin.succAbove j₀)
                      (Convexity.StdSimplex.map (R :=
                          ℝ) (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt h_lt))) y) :=
                  Convexity.StdSimplex.map_comp y _ _
                have h_eq : Convexity.StdSimplex.map (R := ℝ) (Fin.succAbove j₀)
                      (Convexity.StdSimplex.map (R :=
                          ℝ) (Fin.succAbove (i₀.castPred (Fin.ne_last_of_lt h_lt))) y) =
                    Convexity.StdSimplex.map (R := ℝ) pairMap y := by
                  rw [← h_map_comp, ← h_map_pair]
                rw [h_eq]
            _ = (SimplexCategory.toTopHomeo (SimplexCategory.mk (n + 2))).symm w := by rw [h_y]
            _ = SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i₀}ᶜ).ι p₀ := by
                simp only [w, hHomeo, Homeomorph.symm_apply_apply]
        exact Set.mem_range.mpr ⟨SSet.toTop.map hIsoPair.hom ((SimplexCategory.toTopHomeo
            (SimplexCategory.mk n)).symm y), hTop_eq⟩
      obtain ⟨r, hr⟩ := h_pair_range
      have hr₁ :
          SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i₀, j₀}ᶜ).ι r =
          SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i₀}ᶜ).ι p₀ := hr
      have hr₂ :
          SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {i₀, j₀}ᶜ).ι r =
          SSet.toTop.map (SSet.stdSimplex.face (n := n + 2) {j₀}ᶜ).ι q₀ := hr.trans h_eq
      exact ⟨r, hr₁, hr₂⟩

/-- Every point of the realized boundary of `Δ[n]` is the image of a point of the realized face
`{i}ᶜ` for some vertex `i`. -/
private lemma exists_toTop_map_faceι_eq (n : ℕ)
    (x : SSet.toTop.obj (SSet.boundary.{u} n : SSet.{u})) :
    ∃ (i : Fin (n + 1)) (p : SSet.toTop.obj (SSet.stdSimplex.face (n := n) {i}ᶜ : SSet.{u})),
      SSet.toTop.map (faceι i) p = x := by
  let c := SSet.toTop.{u}.mapCocone
    ((multicoequalizerDiagram n).multicofork.toLinearOrder.map Subcomplex.toSSetFunctor)
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget TopCat) (isColimitToTop' n)) x
  cases j with
  | right i => exact ⟨i, z, hz⟩
  | left p =>
    exact ⟨p.1.1, _, (ConcreteCategory.congr_hom (c.w (WalkingMultispan.Hom.fst p)) z).trans hz⟩

/-- For subcomplexes `A ≤ B` of `Δ[n]`, the realized inclusion of `A` in `B` followed by that of
`B` in `Δ[n]` is the realized inclusion of `A` in `Δ[n]`. -/
private lemma toTop_map_homOfLE_comp_ι {n : ℕ} {A B : (Δ[n] : SSet.{u}).Subcomplex} (h : A ≤ B) :
    SSet.toTop.map (Subcomplex.homOfLE h) ≫ SSet.toTop.map B.ι = SSet.toTop.map A.ι := by
  rw [← Functor.map_comp, Subcomplex.homOfLE_ι]

/-- Let `A` be a subcomplex of the face `{i}ᶜ` of `Δ[n]`. If a point `r` of the realization of `A`
and a point `p` of the realized face have the same image in the realization of `Δ[n]`, then they
have the same image in the realized boundary of `Δ[n]`. -/
private lemma toTop_map_homOfLE_eq_faceι {n : ℕ} (i : Fin (n + 1))
    {A : (Δ[n] : SSet.{u}).Subcomplex} (h : A ≤ SSet.stdSimplex.face (n := n) {i}ᶜ)
    (r : SSet.toTop.obj (A : SSet.{u}))
    (p : SSet.toTop.obj (SSet.stdSimplex.face (n := n) {i}ᶜ : SSet.{u}))
    (hrp : SSet.toTop.map A.ι r = SSet.toTop.map (SSet.stdSimplex.face (n := n) {i}ᶜ).ι p) :
    SSet.toTop.map (Subcomplex.homOfLE (h.trans (face_singleton_compl_le_boundary i))) r =
      SSet.toTop.map (faceι i) p := by
  have hp : SSet.toTop.map (Subcomplex.homOfLE h) r = p :=
    (isClosedEmbedding_realizedFaceInclusion n i).injective
      ((ConcreteCategory.congr_hom (toTop_map_homOfLE_comp_ι h) r).trans hrp)
  exact (ConcreteCategory.congr_hom (SSet.toTop.map_comp (Subcomplex.homOfLE h) (faceι i)) r).trans
    (congrArg (SSet.toTop.map (faceι i)) hp)

/-- If points of the realized faces `{i}ᶜ` and `{j}ᶜ` of `Δ[n]`, with `i < j`, have the same image
in the realization of `Δ[n]`, then they have the same image in the realized boundary of
`Δ[n]`. -/
private lemma toTop_map_faceι_eq_of_lt {n : ℕ} (i j : Fin (n + 1)) (hij : i < j)
    (p : SSet.toTop.obj (SSet.stdSimplex.face (n := n) {i}ᶜ : SSet.{u}))
    (q : SSet.toTop.obj (SSet.stdSimplex.face (n := n) {j}ᶜ : SSet.{u}))
    (hpq : SSet.toTop.map (SSet.stdSimplex.face (n := n) {i}ᶜ).ι p =
      SSet.toTop.map (SSet.stdSimplex.face (n := n) {j}ᶜ).ι q) :
    SSet.toTop.map (faceι i) p = SSet.toTop.map (faceι j) q := by
  obtain ⟨r, hi, hj⟩ := realizedFacePair_lift i j hij p q hpq
  rw [← toTop_map_homOfLE_eq_faceι i (by simp [SSet.stdSimplex.face_le_face_iff]) r p hi,
    toTop_map_homOfLE_eq_faceι j (by simp [SSet.stdSimplex.face_le_face_iff]) r q hj]

/-- Every leg of the realized boundary multicoequalizer cocone, followed by the realized inclusion
of the boundary in `Δ[n]`, is a closed embedding. -/
private lemma isClosedEmbedding_toTop_mapCocone_ι_comp (n : ℕ)
    (j : WalkingMultispan (MultispanShape.ofLinearOrder (Fin (n + 1)))) :
    Topology.IsClosedEmbedding
      ((SSet.toTop.{u}.mapCocone
        ((multicoequalizerDiagram n).multicofork.toLinearOrder.map
          Subcomplex.toSSetFunctor)).ι.app j ≫ SSet.toTop.map (SSet.boundary.{u} n).ι) := by
  cases j with
  | right i =>
    exact (toTop_map_homOfLE_comp_ι (face_singleton_compl_le_boundary i)).symm ▸
      isClosedEmbedding_realizedFaceInclusion n i
  | left p =>
    have h : SSet.stdSimplex.face (n := n) {p.1.1, p.1.2}ᶜ ≤ SSet.boundary n :=
      le_trans (by simp [SSet.stdSimplex.face_le_face_iff])
        (face_singleton_compl_le_boundary p.1.1)
    exact (toTop_map_homOfLE_comp_ι h).symm ▸ isClosedEmbedding_realizedFacePair n p.1.1 p.1.2 p.2

/-- Primary realized-boundary statement: `|∂Δ[n]| → |Δ[n]|` is a closed T1-embedding.

Finite-face gluing via the multicoequalizer `multicoequalizerDiagram n`
is preserved by `SSet.toTop` (`isColimitToTop'`), and each
`|face {i}ᶜ|` includes as the closed coordinate hyperplane `p i = 0` in
`Convexity.StdSimplex ℝ (Fin (n+1))` (isolated through `SimplexCategory.toTopHomeo`).
The topological finite gluing of closed subspaces is the generic
`TopCat.isClosedEmbedding_of_isColimit` descent: with the finite colimit
`isColimitToTop' n` and the face closed embeddings above, the union
`⋃ i, |face {i}ᶜ| = |∂Δ[n]|` includes as a closed embedding; the Hausdorff
`Convexity.StdSimplex ℝ (Fin (n+1))` then strengthens the complement to relative T1. -/
theorem closedT1Embeddings_toTop_map_ι (n : ℕ) :
    TopCat.closedT1Embeddings (SSet.toTop.{u}.map (SSet.boundary.{u} n).ι) := by
  have hinj : Function.Injective (SSet.toTop.{u}.map (SSet.boundary.{u} n).ι) := by
    intro x y h
    obtain ⟨i, p, rfl⟩ := exists_toTop_map_faceι_eq n x
    obtain ⟨j, q, rfl⟩ := exists_toTop_map_faceι_eq n y
    have hpq : SSet.toTop.map (SSet.stdSimplex.face (n := n) {i}ᶜ).ι p =
        SSet.toTop.map (SSet.stdSimplex.face (n := n) {j}ᶜ).ι q := by
      have hface (k : Fin (n + 1)) :=
        toTop_map_homOfLE_comp_ι.{u} (face_singleton_compl_le_boundary k)
      exact (ConcreteCategory.congr_hom (hface i) p).symm.trans
        (h.trans (ConcreteCategory.congr_hom (hface j) q))
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact toTop_map_faceι_eq_of_lt i j hij p q hpq
    · rw [(isClosedEmbedding_realizedFaceInclusion n i).injective hpq]
    · exact (toTop_map_faceι_eq_of_lt j i hji q p hpq.symm).symm
  have : Finite (WalkingMultispan (MultispanShape.ofLinearOrder (Fin (n + 1)))) := by
    dsimp [MultispanShape.ofLinearOrder]
    infer_instance
  have hClosed : Topology.IsClosedEmbedding (SSet.toTop.{u}.map (SSet.boundary.{u} n).ι) :=
    TopCat.isClosedEmbedding_of_isColimit _ _
      (isColimitOfPreserves (forget TopCat) (isColimitToTop' n)) hinj
      (fun j ↦ (isClosedEmbedding_toTop_mapCocone_ι_comp n j).isClosedMap)
  refine ⟨hClosed, fun y hy => ?_⟩
  let _ : T2Space (Convexity.StdSimplex ℝ (Fin (n + 1))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  let _ : T2Space (SSet.toTop.{u}.obj (SSet.stdSimplex.obj (SimplexCategory.mk n))) :=
    (SimplexCategory.toTopHomeo (SimplexCategory.mk n)).symm.t2Space
  let _ : T1Space (SSet.toTop.{u}.obj (SSet.stdSimplex.obj (SimplexCategory.mk n))) :=
    inferInstance
  exact isClosed_singleton

/-- Every leg of the realized boundary multicoequalizer cocone is a closed embedding.

Reuses the singleton/pair face closed embeddings and the right/left `homOfLE`
rewrites from `closedT1Embeddings_toTop_map_ι`, cancelling the boundary inclusion
via `Topology.IsClosedEmbedding.of_comp` with `leg ≫ boundary = face`. -/
theorem isClosedEmbedding_toTop_mapCocone_ι (n : ℕ)
    (j : WalkingMultispan (MultispanShape.ofLinearOrder (Fin (n + 1)))) :
    Topology.IsClosedEmbedding
      ((SSet.toTop.{u}.mapCocone
        ((multicoequalizerDiagram (n := n)).multicofork.toLinearOrder.map
          Subcomplex.toSSetFunctor)).ι.app j) := by
  have hbEmbed : Topology.IsEmbedding (SSet.toTop.{u}.map (SSet.boundary.{u} n).ι) :=
    (TopCat.closedT1Embeddings_le_isClosedEmbedding _
      (closedT1Embeddings_toTop_map_ι n)).isEmbedding
  exact Topology.IsClosedEmbedding.of_comp hbEmbed (isClosedEmbedding_toTop_mapCocone_ι_comp n j)

/-- Every realized boundary point lies in a codimension-one face.

From `q ∈ Set.range ⇑(toTop.map (boundary N).ι)` return a face index `j`,
a realized face point `y`, and equality under the realized face inclusion.
The `N = 0` case is vacuous via `realizedBoundaryZero_range_empty`; for
`N = n + 1` the point comes from a leg of the realized multicoequalizer
colimit `isColimitToTop'` via `Types.jointly_surjective_of_isColimit`
after preservation by `forget TopCat`, left legs reduce through the
existing `homOfLE` pattern, and the right leg factors through
`SSet.boundary.faceι_ι`. -/
theorem exists_face_of_mem_realizedBoundaryRange (N : ℕ)
    (q : SSet.toTop.obj (Δ[N] : SSet.{u}))
    (hq : q ∈ Set.range ⇑(SSet.toTop.map (SSet.boundary.{u} N).ι)) :
    ∃ (j : Fin (N + 1))
      (y : SSet.toTop.obj (SSet.stdSimplex.face (n := N) {j}ᶜ : SSet.{u})),
      SSet.toTop.map (SSet.stdSimplex.face (n := N) {j}ᶜ).ι y = q := by
  cases N with
  | zero =>
      have hEmpty : Set.range ⇑(SSet.toTop.map (SSet.boundary.{u} (0 : ℕ)).ι) = ∅ := by
        simpa using realizedBoundaryZero_range_empty
      rw [hEmpty] at hq
      simp at hq
  | succ n =>
      obtain ⟨x, rfl⟩ := hq
      obtain ⟨i, p, rfl⟩ := exists_toTop_map_faceι_eq (n + 1) x
      refine ⟨i, p, ?_⟩
      rw [← faceι_ι, Functor.map_comp]
      rfl

/-- Forward boundary lift: membership in the realized boundary range forces
a zero barycentric coordinate.

Reuses `exists_face_of_mem_realizedBoundaryRange` and
`singleton_face_coord_zero`; matches the reverse
`SSet.mem_realizedBoundary_of_zeroCoord` orientation. -/
theorem mem_zeroCoord_of_mem_realizedBoundaryRange (N : ℕ)
    (q : SSet.toTop.obj (Δ[N] : SSet.{u}))
    (hq : q ∈ Set.range ⇑(SSet.toTop.map (SSet.boundary.{u} N).ι)) :
    ∃ j : Fin (N + 1), (⦋N⦌.toTopHomeo q).weights j = 0 := by
  cases N with
  | zero =>
      have hEmpty : Set.range ⇑(SSet.toTop.map (SSet.boundary.{u} (0 : ℕ)).ι) = ∅ := by
        simpa using realizedBoundaryZero_range_empty
      rw [hEmpty] at hq
      simp at hq
  | succ n =>
      obtain ⟨j, y, hy⟩ := exists_face_of_mem_realizedBoundaryRange (n + 1) q hq
      exact ⟨j, singleton_face_coord_zero j y _ (by rw [hy])⟩

end boundary

end SSet
