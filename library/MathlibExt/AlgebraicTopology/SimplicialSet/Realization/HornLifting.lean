/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Convenient.StdSimplexMinimalFace
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.LocallyFinite
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Lifting against realized horns

If a continuous map has the right lifting property against the time-zero cylinder inclusion
`W ⟶ W ⊗ TopCat.I` for every space `W`, then it has the right lifting property against
the geometric realization of every positive-dimensional simplicial horn inclusion.
-/

@[expose] public noncomputable section

universe u

namespace SSet.HornRealization

open CategoryTheory Convexity Topology Opposite
open scoped Simplicial

private abbrev Std (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
variable {n : ℕ} (i : Fin (n + 2))

private def least (p : Std (n + 1)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => p.weights (i.succAbove j))

private theorem least_le (p : Std (n + 1)) (j : Fin (n + 2)) (hj : j ≠ i) :
    least i p ≤ p.weights j := by
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hj
  exact Finset.inf'_le _ (Finset.mem_univ a)

private theorem attained (p : Std (n + 1)) : ∃ j ≠ i, least i p = p.weights j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => p.weights (i.succAbove j))
  exact ⟨_, Fin.succAbove_ne _ _, hj⟩

private theorem continuous_least : Continuous (least i) :=
  Continuous.finset_inf'_apply _ fun j _ => StdSimplex.continuous_weights_apply ℝ (i.succAbove j)

private theorem least_mem (p : Std (n + 1)) : least i p ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨j, _, hj⟩ := attained i p
  rw [hj]
  exact ⟨p.weights_nonneg j, p.weights_apply_le_one j⟩

private def peel (p : Std (n + 1)) (t : unitInterval) : Std (n + 1) := by
  let s : ℝ := max (least i p - t) 0
  have hs : 0 ≤ s := le_max_right _ _
  have hle : s ≤ least i p := max_le (sub_le_self _ t.2.1) (least_mem i p).1
  let c (j : Fin (n + 2)) : ℝ := p.weights j - s + if j = i then (n + 2 : ℝ) * s else 0
  refine ⟨Finsupp.equivFunOnFinite.symm c, ?_, ?_⟩
  · intro j
    change 0 ≤ c j
    by_cases h : j = i
    · simp only [c, h, ↓reduceIte]
      nlinarith [p.weights_nonneg i, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hs]
    · simp only [c, ite_eq_right h, add_zero]
      exact sub_nonneg.mpr (hle.trans (least_le i p j h))
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ j, c j = 1
    simp [c, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem peel_weights (p : Std (n + 1)) (t : unitInterval) (j : Fin (n + 2)) :
    (peel i p t).weights j = p.weights j - max (least i p - t) 0 +
      if j = i then (n + 2 : ℝ) * max (least i p - t) 0 else 0 := rfl

private theorem continuous_peel :
    Continuous (fun z : Std (n + 1) × unitInterval => peel i z.1 z.2) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro j
  change Continuous fun z : Std (n + 1) × unitInterval => (peel i z.1 z.2).weights j
  simp only [peel_weights]
  have h : Continuous (fun z : Std (n + 1) × unitInterval => max (least i z.1 - z.2) 0) :=
    (((continuous_least i).comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).max continuous_const
  split <;> fun_prop (disch := assumption)

private theorem peel_self (p : Std (n + 1)) : peel i p ⟨_, least_mem i p⟩ = p := by
  ext j
  simp [peel_weights]

private theorem peel_zero_of_least_eq_zero (p : Std (n + 1)) (h : least i p = 0) :
    peel i p 0 = p := by
  have e : (⟨_, least_mem i p⟩ : unitInterval) = 0 := Subtype.ext h
  rw [← e, peel_self]

private theorem peel_zero_weight (p : Std (n + 1)) {j : Fin (n + 2)}
    (hj : j ≠ i) (h : least i p = p.weights j) :
    (peel i p 0).weights j = 0 := by
  simp [peel_weights, hj, h, p.weights_nonneg j]

end SSet.HornRealization

namespace SSet.HornRealization

open CategoryTheory SimplexCategory Opposite SSet
open scoped Simplicial
open Convexity Topology

variable {n : ℕ} {i j l : Fin (n + 2)}

private abbrev topoEval {X : SSet.{u}} {m : ℕ} (a : Δ[m] ⟶ X) :
    C(StdSimplex ℝ (Fin (m + 1)), |X|) :=
  (SSet.toTop.map a).hom.comp (ContinuousMap.ofClass ⦋m⦌.toTopHomeo.symm)

private lemma ev_map {X : SSet.{u}} {d m : ℕ} (θ : ⦋d⦌ ⟶ ⦋m⦌) (a : Δ[m] ⟶ X)
    (p : StdSimplex ℝ (Fin (d + 1))) :
    topoEval a (p.map θ) = topoEval (SSet.stdSimplex.map θ ≫ a) p := by
  change SSet.toTop.map a (⦋m⦌.toTopHomeo.symm (p.map θ)) =
    SSet.toTop.map (SSet.stdSimplex.map θ ≫ a) (⦋d⦌.toTopHomeo.symm p)
  rw [SimplexCategory.toTopHomeo_symm_naturality_apply, Functor.map_comp]
  rfl

private abbrev chart (hj : j ≠ i) : (Δ[n + 1] : SSet.{u}) ⟶ Λ[n + 1, i] :=
  SSet.stdSimplex.map (σ (Fin.predAbove 0 j)) ≫ horn.ι i j hj

private lemma chart_on_face {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n + 1⦌) (hj : j ≠ i) (hl : l ≠ i)
    (hθj : ∀ a, θ a ≠ j) (hθl : ∀ a, θ a ≠ l) :
    SSet.stdSimplex.map θ ≫ chart.{u} hj = SSet.stdSimplex.map θ ≫ chart hl := by
  rw [← cancel_mono (horn (n + 1) i).ι]
  simp only [Category.assoc, chart, horn.ι_ι]
  change SSet.stdSimplex.map θ ≫ SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map (δ j) =
    SSet.stdSimplex.map θ ≫ SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map (δ l)
  simp only [← Functor.map_comp]
  exact congrArg SSet.stdSimplex.map ((factor_δ_spec θ j hθj).trans (factor_δ_spec θ l hθl).symm)

end SSet.HornRealization

namespace SSet.HornRealization

open CategoryTheory SimplexCategory Opposite SSet
open scoped Simplicial
open Convexity Topology

variable {n : ℕ} (i : Fin (n + 2))

private lemma agree {j l : Fin (n + 2)} (hj : j ≠ i) (hl : l ≠ i) (p : Std (n + 1))
    (hzj : p.weights j = 0) (hzl : p.weights l = 0) :
    topoEval (chart.{u} hj) p = topoEval (chart hl) p := by
  obtain ⟨m, θ, hm, q, hq, he⟩ := StdSimplex.exists_support_face_mono p
  have hs := StdSimplex.range_eq_support_of_strictly_positive
    (SimplexCategory.mono_iff_injective.mp hm) hq he
  have avoids (v : Fin (n + 2)) (hv : p.weights v = 0) (b : Fin (m + 1)) : θ b ≠ v := by
    intro h
    exact (show v ∈ {a | p.weights a ≠ 0} from hs ▸ ⟨b, h⟩) hv
  change q.map θ = p at he
  rw [← he, ev_map θ, ev_map θ, chart_on_face θ hj hl (avoids j hzj) (avoids l hzl)]

private def pick (p : Std (n + 1)) := (attained i p).choose
private theorem pick_spec (p : Std (n + 1)) : pick i p ≠ i ∧ least i p = p.weights (pick i p) :=
  (attained i p).choose_spec

private def back (p : Std (n + 1)) : |(horn (n + 1) i : SSet.{u})| :=
  topoEval (chart (pick_spec i p).1) (peel i p 0)

private lemma back_eq (p : Std (n + 1)) {j : Fin (n + 2)} (hj : j ≠ i)
    (h : least i p = p.weights j) :
    back.{u} i p = topoEval (chart hj) (peel i p 0) :=
  agree i _ _ _ (peel_zero_weight i p (pick_spec i p).1 (pick_spec i p).2)
    (peel_zero_weight i p hj h)

private lemma continuous_back : Continuous (back.{u} i) := by
  let s (j : {v : Fin (n + 2) // v ≠ i}) : Set (Std (n + 1)) := {p | least i p = p.weights j.1}
  apply (locallyFinite_of_finite s).continuous
  · rw [Set.iUnion_eq_univ_iff]
    exact fun p => ⟨⟨_, (pick_spec i p).1⟩, (pick_spec i p).2⟩
  · intro j
    exact isClosed_eq (continuous_least i) (StdSimplex.continuous_weights_apply ℝ j.val)
  · intro j
    exact (((topoEval (chart j.2)).continuous.comp ((continuous_peel i).comp
      (continuous_id.prodMk continuous_const))).continuousOn).congr fun p hp => back_eq i p j.2 hp

private lemma face_chart {j : Fin (n + 2)} (hj : j ≠ i) :
    SSet.stdSimplex.map (δ j) ≫ chart.{u} hj = horn.ι i j hj := by
  apply (cancel_mono (horn (n + 1) i).ι).mp
  simp only [Category.assoc, chart, horn.ι_ι]
  change SSet.stdSimplex.map (δ j) ≫ SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map (δ j) =
    SSet.stdSimplex.map (δ j)
  simp only [← Functor.map_comp]
  exact congrArg SSet.stdSimplex.map (factor_δ_spec (δ j) j (Fin.succAbove_ne j))

private lemma least_face {j : Fin (n + 2)} (hj : j ≠ i) (q : Std n) :
    least i (q.map (δ j)) = 0 := by
  have h₀ := (StdSimplex.mem_range_map_iff (δ j) (q.map (δ j))).mp ⟨q, rfl⟩ j
    (fun ⟨a, ha⟩ => Fin.succAbove_ne j a ha)
  exact (least_le i _ j hj).trans_eq h₀ |>.antisymm (least_mem i _).1

private lemma back_face {j : Fin (n + 2)} (hj : j ≠ i) (q : Std n) :
    back.{u} i (q.map (δ j)) = topoEval (horn.ι i j hj) q := by
  have hz := least_face i hj q
  have h₀ := (StdSimplex.mem_range_map_iff (δ j) (q.map (δ j))).mp ⟨q, rfl⟩ j
    (fun ⟨a, ha⟩ => Fin.succAbove_ne j a ha)
  rw [back_eq i _ hj (hz.trans h₀.symm), peel_zero_of_least_eq_zero i _ hz,
    ev_map (δ j), face_chart]

private lemma incl_back (p : Std (n + 1)) :
    SSet.toTop.map (horn.{u} (n + 1) i).ι (back i p) = ⦋n + 1⦌.toTopHomeo.symm (peel i p 0) := by
  obtain ⟨j, hj, h⟩ := attained i p
  obtain ⟨q, he⟩ := StdSimplex.face_factor_succAbove _ j (peel_zero_weight i p hj h)
  change q.map (δ j) = peel i p 0 at he
  rw [back_eq i p hj h, ← he, ev_map (δ j), face_chart]
  change SSet.toTop.map _ (SSet.toTop.map (horn.ι i j hj) _) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, horn.ι_ι,
    SimplexCategory.toTopHomeo_symm_naturality_apply]
  rfl

end SSet.HornRealization

namespace SSet.HornRealization

open CategoryTheory SimplexCategory Opposite SSet
open scoped Simplicial
open Convexity Topology MonoidalCategory

variable {n : ℕ} (i : Fin (n + 2))
private abbrev D (n : ℕ) : TopCat.{u} := SSet.toTop.obj Δ[n + 1]
private abbrev inc := SSet.toTop.map (horn.{u} (n + 1) i).ι
private abbrev retractMap : D.{u} n ⟶ SSet.toTop.obj (horn (n + 1) i) :=
  TopCat.ofHom ⟨_, (continuous_back i).comp ⦋n + 1⦌.toTopHomeo.continuous⟩
private abbrev height (x : D.{u} n) : TopCat.I.{u} :=
  TopCat.I.homeomorph.symm ⟨_, least_mem i (⦋n + 1⦌.toTopHomeo x)⟩
private abbrev graphMap : D.{u} n ⟶ D n ⊗ TopCat.I :=
  TopCat.ofHom ⟨fun x => (x, height i x),
      continuous_id.prodMk (TopCat.I.homeomorph.symm.continuous.comp
    (((continuous_least i).comp ⦋n + 1⦌.toTopHomeo.continuous).subtype_mk _))⟩
private def squeeze : D.{u} n ⊗ TopCat.I ⟶ D n := by
  let H : C(D.{u} n × TopCat.I.{u}, Std (n + 1) × unitInterval) :=
    (ContinuousMap.ofClass ⦋n + 1⦌.toTopHomeo).prodMap (ContinuousMap.ofClass TopCat.I.homeomorph)
  let P : C(Std (n + 1) × unitInterval, Std (n + 1)) := ⟨_, continuous_peel i⟩
  exact TopCat.ofHom ((ContinuousMap.ofClass ⦋n + 1⦌.toTopHomeo.symm).comp (P.comp H))

private lemma ext_horn {Y : TopCat.{u}} (a b : SSet.toTop.obj (horn (n + 1) i) ⟶ Y)
    (h : ∀ j (hj : j ≠ i),
      SSet.toTop.map (horn.ι i j hj) ≫ a = SSet.toTop.map (horn.ι i j hj) ≫ b) :
    a = b := by
  apply (sSetTopAdj.homEquiv _ _).injective
  apply horn.hom_ext'
  intro j hj
  rw [← sSetTopAdj.homEquiv_naturality_left, ← sSetTopAdj.homEquiv_naturality_left, h j hj]

private lemma inc_retract : inc.{u} i ≫ retractMap i = 𝟙 _ := by
  apply ext_horn i
  intro j hj
  rw [← Category.assoc, ← Functor.map_comp, horn.ι_ι, Category.comp_id]
  apply TopCat.ext
  intro x
  change back i (⦋n + 1⦌.toTopHomeo (SSet.toTop.map (SSet.stdSimplex.map (δ j)) x)) = _
  rw [SimplexCategory.toTopHomeo_naturality_apply, back_face i hj]
  change SSet.toTop.map _ (⦋n⦌.toTopHomeo.symm (⦋n⦌.toTopHomeo x)) = _
  rw [Homeomorph.symm_apply_apply]

private lemma inc_graph : inc.{u} i ≫ graphMap i = inc i ≫ TopCat.ι₀ := by
  apply ext_horn i
  intro j hj
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, horn.ι_ι]
  apply TopCat.ext
  intro x
  change (_, height i (SSet.toTop.map (SSet.stdSimplex.δ j) x)) = (_, (0 : TopCat.I))
  refine Prod.ext rfl ?_
  apply TopCat.I.homeomorph.injective
  change TopCat.I.homeomorph.{u} (TopCat.I.homeomorph.symm _) = TopCat.I.homeomorph.{u} 0
  rw [Homeomorph.apply_symm_apply, TopCat.I.homeomorph_zero]
  apply Subtype.ext
  change least i (⦋n + 1⦌.toTopHomeo (SSet.toTop.map (SSet.stdSimplex.map (δ j)) x)) = 0
  rw [SimplexCategory.toTopHomeo_naturality_apply, least_face i hj]

private lemma bottom_squeeze : TopCat.ι₀ ≫ squeeze.{u} i = retractMap i ≫ inc i := by
  apply TopCat.ext
  intro x
  exact (incl_back i _).symm

private lemma graph_squeeze : graphMap.{u} i ≫ squeeze i = 𝟙 _ := by
  apply TopCat.ext
  intro x
  change ⦋n + 1⦌.toTopHomeo.symm (peel i (⦋n + 1⦌.toTopHomeo x)
    (TopCat.I.homeomorph.{u}
      (TopCat.I.homeomorph.symm ⟨_, least_mem i (⦋n + 1⦌.toTopHomeo x)⟩))) = x
  rw [Homeomorph.apply_symm_apply, peel_self, Homeomorph.symm_apply_apply]

/-- A map with the homotopy lifting property lifts against every realized horn inclusion. -/
theorem realizedHornLifts {E B : TopCat.{u}} (p : E ⟶ B)
    (hp : ∀ W : TopCat.{u}, HasLiftingProperty (TopCat.ι₀ (X := W)) p) :
    HasLiftingProperty (SSet.toTop.map (horn.{u} (n + 1) i).ι) p := by
  constructor
  intro a b sq
  have t : CommSq (retractMap i ≫ a) TopCat.ι₀ p (squeeze i ≫ b) := by
    constructor
    rw [Category.assoc, sq.w, ← Category.assoc, ← bottom_squeeze, Category.assoc]
  refine CommSq.HasLift.mk' ⟨graphMap i ≫ t.lift, ?_, ?_⟩
  · rw [← Category.assoc, inc_graph, Category.assoc, t.fac_left, ← Category.assoc, inc_retract,
      Category.id_comp]
  · rw [Category.assoc, t.fac_right, ← Category.assoc, graph_squeeze, Category.id_comp]

end SSet.HornRealization
