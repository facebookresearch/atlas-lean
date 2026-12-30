/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Combinatorics.SimpleGraph.ErdosGirthChromatic
import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare
import MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031

/-!
# Common graphs have unbounded chromatic number

The theorem `commonGraphsBoundedChromatic_refuted` proves that common graphs have unbounded
chromatic number. Starting with a triangle-free graph of large chromatic number, we adjoin copies
of a complete bipartite graph. A four-cycle estimate controls the densities near the constant
graphon, and a threshold coloring and Ramsey's theorem supply a lower bound in the other cases.

D. Kráľ, J. Volec and F. Wei, *Common graphs with arbitrary chromatic number*,
Compos. Math. 161 (2025), 594–634, arXiv:2206.05800.


## Attribution
Source: Open Problem Garden, Chromatic Number of Common Graphs (node 59952; H. Hatami, J. Hladký, D.
Kráľ, S. Norine and A. Razborov),
http://www.openproblemgarden.org/op/chromatic_number_of_common_graphs. UnsolvedMath record
UM-00003135 (`OPG-59952`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.CommonGraphsChromaticNumberOpenGardenProblem59952Wanted

open MeasureTheory

/-- A graphon, as a function on `ℝ²` of which only the values on the unit square `[0, 1]²` are
used: a jointly measurable symmetric function with values in `[0, 1]`. -/
def IsGraphon (W : ℝ → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry W) ∧ ∀ x y, W x y = W y x ∧ 0 ≤ W x y ∧ W x y ≤ 1

open Classical in
/-- The homomorphism density `t(H, W) = ∫_{[0,1]^{V(H)}} ∏_{uv ∈ E(H)} W(x_u, x_v) dx` of a graph
`H` on `Fin k` in a graphon `W` (Kráľ, Volec and Wei, equation (2)); each edge `uv` of `H` is taken
once, as the pair `(u, v)` with `u < v`. -/
noncomputable def homDensity {k : ℕ} (H : SimpleGraph (Fin k)) (W : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in Set.univ.pi (fun _ : Fin k => Set.Icc (0 : ℝ) 1),
    ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ H.Adj p.1 p.2),
      W (x p.1) (x p.2)

/-- `H` is common: `2 ^ (1 - e(H)) ≤ t(H, W) + t(H, 1 - W)` for every graphon `W` (Kráľ, Volec and
Wei, Section 2). -/
def IsCommon {k : ℕ} (H : SimpleGraph (Fin k)) : Prop :=
  ∀ W : ℝ → ℝ → ℝ, IsGraphon W →
    2 / 2 ^ H.edgeSet.ncard ≤ homDensity H W + homDensity H (fun x y => 1 - W x y)

/-- The question of Hatami, Hladký, Kráľ, Norine and Razborov, with the answer "no": common
graphs have bounded chromatic number, i.e. some `C` bounds the chromatic number of every common
graph. -/
def commonGraphsBoundedChromatic : Prop :=
  ∃ C : ℕ, ∀ (k : ℕ) (H : SimpleGraph (Fin k)), IsCommon H → H.chromaticNumber ≤ C

private noncomputable abbrev unitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc 0 1)

private instance instUnitMeasureProbability : IsProbabilityMeasure unitMeasure :=
  ⟨by simp [unitMeasure, Real.volume_Icc]⟩

private noncomputable abbrev coordinates (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi fun _ => unitMeasure

open Finset

open Classical in
private noncomputable def edgePairs {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

private lemma edgePairs_card {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    (edgePairs G).card = G.edgeSet.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  apply Finset.card_bij (fun p _ => s(p.1, p.2))
  · intro p hp
    simpa [edgePairs] using (mem_filter.mp hp).2.2
  · intro p hp q hq he
    have hlt := (mem_filter.mp hp).2.1
    have hlt' := (mem_filter.mp hq).2.1
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext h.1 h.2
    · rw [h.1, h.2] at hlt
      exact (hlt.not_gt hlt').elim
  · intro e he
    induction e using Sym2.ind with | _ a b =>
      have he' : G.Adj a b := by simpa using he
      rcases lt_or_gt_of_ne he'.ne with h | h
      · exact ⟨(a, b), by simp [edgePairs, h, he'], rfl⟩
      · exact ⟨(b, a), by simp [edgePairs, h, he'.symm], Sym2.eq_swap⟩

private noncomputable def density {V : Type*} [Fintype V]
    (E : Finset (V × V)) (W : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x, ∏ e ∈ E, W (x e.1) (x e.2) ∂coordinates V

private lemma homDensity_eq_density {k : ℕ} (G : SimpleGraph (Fin k)) (W : ℝ → ℝ → ℝ) :
    homDensity G W = density (edgePairs G) W := by
  unfold homDensity density edgePairs coordinates unitMeasure
  rw [volume_pi, Measure.restrict_pi_pi]

private lemma measurable_edgeProduct {V : Type*} (E : Finset (V × V))
    {W : ℝ → ℝ → ℝ} (hW : Measurable (Function.uncurry W)) :
    Measurable fun x : V → ℝ => ∏ e ∈ E, W (x e.1) (x e.2) := by
  refine Finset.measurable_prod _ fun e _ => ?_
  exact hW.comp (f := fun x : V → ℝ => (x e.1, x e.2))
    ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2))

private lemma integrable_bounded {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {f : A → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  memLp_one_iff_integrable.mp <| MemLp.of_bound hf.aestronglyMeasurable C
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)

private lemma integrable_edgeProduct {V : Type*} [Fintype V] (E : Finset (V × V))
    {W : ℝ → ℝ → ℝ} (hW : Measurable (Function.uncurry W))
    {C : ℝ} (hC : ∀ x y, |W x y| ≤ C) :
    Integrable (fun x : V → ℝ => ∏ e ∈ E, W (x e.1) (x e.2)) (coordinates V) := by
  apply integrable_bounded (measurable_edgeProduct E hW) (C := C ^ E.card)
  intro x
  rw [Finset.abs_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hC _ _)

private lemma density_nonneg {V : Type*} [Fintype V] (E : Finset (V × V))
    {W : ℝ → ℝ → ℝ} (hW : ∀ x y, 0 ≤ W x y) : 0 ≤ density E W :=
  integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => hW _ _

private lemma integral_coordinates_sum {A B : Type*} [Fintype A] [Fintype B]
    {f : ((A ⊕ B) → ℝ) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂coordinates (A ⊕ B)) =
      ∫ a, ∫ b, f (Sum.elim a b) ∂coordinates B ∂coordinates A := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ B => ℝ)
  have hp := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : A ⊕ B => unitMeasure)
  rw [← hp.integral_comp' f]
  exact integral_prod (fun z => f (e.symm z))
    (integrable_bounded (hf.comp e.symm.measurable) fun z => hC (e.symm z))

private lemma integral_coordinates_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : (A → ℝ) → ℝ) :
    (∫ x, f (x ∘ e) ∂coordinates B) = ∫ y, f y ∂coordinates A := by
  have h := (measurePreserving_piCongrLeft (fun _ : A => unitMeasure) e.symm).integral_comp' f
  refine Eq.trans ?_ h
  apply integral_congr_ae (.of_forall fun x => congrArg f ?_)
  funext a
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : A => ℝ) e.symm x (e a)).symm

private lemma integral_coordinates_embed {A B : Type*} [Fintype A] [Fintype B]
    (j : A ↪ B) {f : (A → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    (∫ x, f (x ∘ j) ∂coordinates B) = ∫ y, f y ∂coordinates A := by
  classical
  let e : A ⊕ {b : B // b ∉ Set.range j} ≃ B :=
    (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range j))
  have hmeas : Measurable fun x : (A ⊕ {b : B // b ∉ Set.range j}) → ℝ =>
      f (x ∘ Sum.inl) := hf.comp (Measurable.of_eval fun a => measurable_pi_apply (Sum.inl a))
  calc
    (∫ x, f (x ∘ j) ∂coordinates B) =
        ∫ x, f (x ∘ Sum.inl) ∂coordinates (A ⊕ {b : B // b ∉ Set.range j}) :=
      integral_coordinates_equiv e (fun x => f (x ∘ Sum.inl))
    _ = _ := by
      rw [integral_coordinates_sum hmeas (fun x => hC (x ∘ Sum.inl))]
      simp [Function.comp_def]

private lemma integral_coordinates_prod {A : Type*} [Fintype A]
    (S : Finset A) (f : A → ℝ → ℝ) :
    (∫ x, ∏ a ∈ S, f a (x a) ∂coordinates A) = ∏ a ∈ S, ∫ y, f a y ∂unitMeasure := by
  classical
  let g (a : A) (y : ℝ) := if a ∈ S then f a y else 1
  calc
    (∫ x, ∏ a ∈ S, f a (x a) ∂coordinates A) =
        ∫ x, ∏ a : A, g a (x a) ∂coordinates A := by simp [g]
    _ = ∏ a : A, ∫ y, g a y ∂unitMeasure := integral_fintype_prod_eq_prod g
    _ = ∏ a : A, if a ∈ S then ∫ y, f a y ∂unitMeasure else 1 :=
      prod_congr rfl fun a _ => by by_cases ha : a ∈ S <;> simp [g, ha]
    _ = _ := by simp

private noncomputable def degree (U : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, U x y ∂unitMeasure

private noncomputable def codegree (U : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ z, U p.1 z * U p.2 z ∂unitMeasure

private noncomputable def edgeMean (U : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x, degree U x ∂unitMeasure

private noncomputable def fourCycle (U : ℝ → ℝ → ℝ) : ℝ :=
  ∫ p, codegree U p ^ 2 ∂unitMeasure.prod unitMeasure

private lemma measurable_degree {U : ℝ → ℝ → ℝ} (hU : Measurable (Function.uncurry U)) :
    Measurable (degree U) :=
  hU.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_codegree {U : ℝ → ℝ → ℝ} (hU : Measurable (Function.uncurry U)) :
    Measurable (codegree U) := by
  let f (p : (ℝ × ℝ) × ℝ) := U p.1.1 p.2 * U p.1.2 p.2
  have hf : Measurable f :=
    (hU.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hU.comp (measurable_fst.snd.prodMk measurable_snd))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

private lemma abs_integral_le_const {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} {C : ℝ} (hC : ∀ a, |f a| ≤ C) :
    |∫ a, f a ∂μ| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (.of_forall fun a => by simpa only [Real.norm_eq_abs] using hC a)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

private lemma degree_bound {U : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ x y, |U x y| ≤ C) (x : ℝ) : |degree U x| ≤ C :=
  abs_integral_le_const (hC x)

private lemma codegree_bound {U : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ x y, |U x y| ≤ C) (p : ℝ × ℝ) : |codegree U p| ≤ C ^ 2 := by
  apply abs_integral_le_const
  intro z
  rw [abs_mul, sq]
  exact mul_le_mul (hC p.1 z) (hC p.2 z) (abs_nonneg _) ((abs_nonneg _).trans (hC p.1 z))

private lemma integral_pow_ge {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} (hf : Measurable f) (hn : ∀ a, 0 ≤ f a)
    {C : ℝ} (hC : ∀ a, |f a| ≤ C) (n : ℕ) :
    (∫ a, f a ∂μ) ^ n ≤ ∫ a, f a ^ n ∂μ := by
  apply (convexOn_pow n).map_integral_le (by fun_prop) isClosed_Ici
    (.of_forall hn) (integrable_bounded hf hC)
  exact integrable_bounded (μ := μ) (hf.pow_const _) fun a => by
    change |f a ^ _| ≤ _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC a) _

private lemma integral_sq_ge {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ a, |f a| ≤ C) :
    (∫ a, f a ∂μ) ^ 2 ≤ ∫ a, f a ^ 2 ∂μ := by
  apply (even_two.convexOn_pow : ConvexOn ℝ Set.univ fun x : ℝ => x ^ 2).map_integral_le
    (by fun_prop) isClosed_univ (.of_forall fun _ => Set.mem_univ _)
    (integrable_bounded hf hC)
  exact integrable_bounded (μ := μ) (hf.pow_const _) fun a => by
    change |f a ^ _| ≤ _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC a) _

private lemma prod_abs_le_one {A : Type*} (S : Finset A) (f : A → ℝ)
    (hf : ∀ a ∈ S, |f a| ≤ 1) : |∏ a ∈ S, f a| ≤ 1 := by
  rw [Finset.abs_prod, ← Finset.prod_const_one]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hf

private def bipartitePairs (a b : ℕ) : Finset ((Fin a ⊕ Fin b) × (Fin a ⊕ Fin b)) :=
  univ.map ⟨fun p : Fin a × Fin b => (Sum.inl p.1, Sum.inr p.2), by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    simpa using h⟩

private lemma bipartitePairs_card (a b : ℕ) : (bipartitePairs a b).card = a * b := by
  simp [bipartitePairs]

private noncomputable def starAverage {A : Type*} (S : Finset A) (U : ℝ → ℝ → ℝ)
    (x : A → ℝ) : ℝ :=
  ∫ z, ∏ i ∈ S, U (x i) z ∂unitMeasure

private lemma measurable_starAverage {A : Type*} (S : Finset A)
    {U : ℝ → ℝ → ℝ} (hU : Measurable (Function.uncurry U)) :
    Measurable (starAverage S U) := by
  have hm : Measurable (fun p : (A → ℝ) × ℝ => ∏ i ∈ S, U (p.1 i) p.2) :=
    Finset.measurable_prod _ fun i _ =>
      hU.comp (f := fun p : (A → ℝ) × ℝ => (p.1 i, p.2))
        (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma starAverage_bound {A : Type*} (S : Finset A) {U : ℝ → ℝ → ℝ}
    (hU : ∀ x y, |U x y| ≤ 1) (x : A → ℝ) : |starAverage S U x| ≤ 1 :=
  abs_integral_le_const (fun _ => prod_abs_le_one _ _ fun _ _ => hU _ _)

private lemma bipartite_integral (a b : ℕ) {U : ℝ → ℝ → ℝ}
    (hU : Measurable (Function.uncurry U)) (h1 : ∀ x y, |U x y| ≤ 1) :
    density (bipartitePairs a b) U =
      ∫ x, starAverage (univ : Finset (Fin a)) U x ^ b ∂coordinates (Fin a) := by
  unfold density
  rw [integral_coordinates_sum (measurable_edgeProduct _ hU)
    (fun x => prod_abs_le_one _ _ fun _ _ => h1 _ _)]
  apply integral_congr_ae (.of_forall fun x => ?_)
  have hp (y : Fin b → ℝ) :
      (∏ e ∈ bipartitePairs a b, U (Sum.elim x y e.1) (Sum.elim x y e.2)) =
        ∏ j : Fin b, ∏ i : Fin a, U (x i) (y j) := by
    rw [bipartitePairs, prod_map, ← univ_product_univ, prod_product, prod_comm]
    rfl
  simp_rw [hp]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin b => fun z => ∏ i : Fin a, U (x i) z)]
  simp [starAverage]

private lemma starMoment {A : Type*} [Fintype A] (S : Finset A)
    {U : ℝ → ℝ → ℝ} (hU : Measurable (Function.uncurry U))
    (h1 : ∀ x y, |U x y| ≤ 1) (hs : ∀ x y, U x y = U y x) :
    (∫ x, starAverage S U x ^ 2 ∂coordinates A) =
      ∫ p, codegree U p ^ S.card ∂unitMeasure.prod unitMeasure := by
  let F (x : A → ℝ) (p : ℝ × ℝ) := ∏ i ∈ S, U (x i) p.1 * U (x i) p.2
  have hm : Measurable (fun z : (A → ℝ) × (ℝ × ℝ) => F z.1 z.2) := by
    apply Finset.measurable_prod
    intro i _
    exact (hU.comp (f := fun z : (A → ℝ) × (ℝ × ℝ) => (z.1 i, z.2.1))
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd.fst)).mul
      (hU.comp (f := fun z : (A → ℝ) × (ℝ × ℝ) => (z.1 i, z.2.2))
        (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd.snd))
  have hb (z : (A → ℝ) × (ℝ × ℝ)) : |F z.1 z.2| ≤ 1 :=
    prod_abs_le_one _ _ fun _ _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h1 _ _)).trans (h1 _ _)
  calc
    (∫ x, starAverage S U x ^ 2 ∂coordinates A) =
        ∫ x, ∫ p, F x p ∂unitMeasure.prod unitMeasure ∂coordinates A := by
      apply integral_congr_ae (.of_forall fun x => ?_)
      rw [starAverage, sq, ← integral_prod_mul]
      exact integral_congr_ae (.of_forall fun p => (prod_mul_distrib ..).symm)
    _ = ∫ p, ∫ x, F x p ∂coordinates A ∂unitMeasure.prod unitMeasure :=
      integral_integral_swap (integrable_bounded hm hb)
    _ = _ := by
      apply integral_congr_ae (.of_forall fun p => ?_)
      change (∫ x, ∏ i ∈ S, U (x i) p.1 * U (x i) p.2 ∂coordinates A) = _
      rw [integral_coordinates_prod S (fun _ z => U z p.1 * U z p.2), ← prod_const]
      apply prod_congr rfl
      intro i _
      unfold codegree
      exact integral_congr_ae (.of_forall fun z => by simp only [hs z p.1, hs z p.2])

private lemma fourCycle_nonneg (U : ℝ → ℝ → ℝ) : 0 ≤ fourCycle U :=
  integral_nonneg fun _ => sq_nonneg _

-- A complete bipartite graph with even parts amplifies the four-cycle density.
private lemma bipartite_ge_fourCycle (n : ℕ) {U : ℝ → ℝ → ℝ}
    (hU : Measurable (Function.uncurry U)) (h1 : ∀ x y, |U x y| ≤ 1) (hs : ∀ x y, U x y = U y x) :
    fourCycle U ^ (n * n) ≤ density (bipartitePairs (2 * n) (2 * n)) U := by
  rw [bipartite_integral _ _ hU h1]
  let S : Finset (Fin (2 * n)) := univ
  have hstar := starMoment S hU h1 hs
  have hleft : fourCycle U ^ n ≤ ∫ x, starAverage S U x ^ 2 ∂coordinates (Fin (2 * n)) := by
    rw [hstar, show S.card = 2 * n by simp [S]]
    have hb (p : ℝ × ℝ) : |codegree U p ^ 2| ≤ 1 := by
      rw [abs_pow]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (codegree_bound h1 p) 2
    simpa only [fourCycle, pow_mul] using integral_pow_ge
      (μ := unitMeasure.prod unitMeasure) ((measurable_codegree hU).pow_const 2)
      (fun p => sq_nonneg (codegree U p)) hb n
  have hb (x : Fin (2 * n) → ℝ) : |starAverage S U x ^ 2| ≤ 1 := by
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (starAverage_bound S h1 x) 2
  have hright := integral_pow_ge (μ := coordinates (Fin (2 * n)))
    ((measurable_starAverage S hU).pow_const 2) (fun x => sq_nonneg (starAverage S U x)) hb n
  rw [pow_mul]
  simpa only [S, pow_mul] using
    (pow_le_pow_left₀ (pow_nonneg (fourCycle_nonneg U) _) hleft n).trans hright

private lemma integral_coordinates_update {A : Type*} [Fintype A] [DecidableEq A]
    (i : A) {f : (A → ℝ) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂coordinates A) =
      ∫ x, ∫ y, f (Function.update x i y) ∂unitMeasure ∂coordinates A := by
  have hp : MeasurePreserving (fun p : (A → ℝ) × ℝ => Function.update p.1 i p.2)
      ((coordinates A).prod unitMeasure) (coordinates A) :=
    MathlibExt.GameTheory.MechanismDesign.SingleParameter.measurePreserving_update_pi
      (fun _ : A => unitMeasure) i
  calc
    (∫ x, f x ∂coordinates A) =
        ∫ p : (A → ℝ) × ℝ, f (Function.update p.1 i p.2) ∂(coordinates A).prod unitMeasure := by
      conv_lhs => rw [← hp.map_eq]
      exact integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable
    _ = _ := integral_prod _ (hp.integrable_comp_of_integrable (integrable_bounded hf hC))

private def incident {A : Type*} [DecidableEq A] (u : A) (e : A × A) : Prop :=
  e.1 = u ∨ e.2 = u

private instance instDecidableIncident {A : Type*} [DecidableEq A] (u : A) (e : A × A) :
    Decidable (incident u e) :=
  inferInstanceAs (Decidable (e.1 = u ∨ e.2 = u))

private def otherEnd {A : Type*} [DecidableEq A] (u : A) (e : A × A) : A :=
  if e.1 = u then e.2 else e.1

private def incidentNeighbors {A : Type*} [DecidableEq A] (E : Finset (A × A)) (u : A) :
    Finset A :=
  (E.filter (incident u)).image (otherEnd u)

private lemma otherEnd_ne {A : Type*} [LinearOrder A] {u : A} {e : A × A}
    (ho : e.1 < e.2) (he : incident u e) : otherEnd u e ≠ u := by
  rcases he with h | h
  · simp [otherEnd, h, ne_of_gt (h ▸ ho)]
  · have hn : e.1 ≠ u := h ▸ ho.ne
    simp [otherEnd, hn]

private lemma otherEnd_inj {A : Type*} [LinearOrder A] {u : A} {e f : A × A}
    (he : incident u e) (hf : incident u f) (helt : e.1 < e.2) (hflt : f.1 < f.2)
    (h : otherEnd u e = otherEnd u f) : e = f := by
  have he' : e = (min u (otherEnd u e), max u (otherEnd u e)) := by
    rcases he with hh | hh
    · simp only [otherEnd, hh, ite_true]
      exact Prod.ext (hh.trans (min_eq_left (hh ▸ helt.le)).symm)
        (max_eq_right (hh ▸ helt.le)).symm
    · have hn : e.1 ≠ u := hh ▸ helt.ne
      simp only [otherEnd, hn, ite_false]
      exact Prod.ext (min_eq_right (hh ▸ helt.le)).symm
        (hh.trans (max_eq_left (hh ▸ helt.le)).symm)
  have hf' : f = (min u (otherEnd u f), max u (otherEnd u f)) := by
    rcases hf with hh | hh
    · simp only [otherEnd, hh, ite_true]
      exact Prod.ext (hh.trans (min_eq_left (hh ▸ hflt.le)).symm)
        (max_eq_right (hh ▸ hflt.le)).symm
    · have hn : f.1 ≠ u := hh ▸ hflt.ne
      simp only [otherEnd, hn, ite_false]
      exact Prod.ext (min_eq_right (hh ▸ hflt.le)).symm
        (hh.trans (max_eq_left (hh ▸ hflt.le)).symm)
  rw [he', hf', h]

private lemma factor_at_vertex {A : Type*} [LinearOrder A] (E : Finset (A × A))
    (hE : ∀ e ∈ E, e.1 < e.2) (u : A) (x : A → ℝ) (z : ℝ)
    {U : ℝ → ℝ → ℝ} (hs : ∀ a b, U a b = U b a) :
    (∏ e ∈ E, U (Function.update x u z e.1) (Function.update x u z e.2)) =
      (∏ j ∈ incidentNeighbors E u, U (x j) z) *
        ∏ e ∈ E.filter (fun e => ¬ incident u e), U (x e.1) (x e.2) := by
  rw [← prod_filter_mul_prod_filter_not E (incident u), incidentNeighbors]
  have hi (e : A × A) (he : e ∈ E.filter (incident u)) :
      U (Function.update x u z e.1) (Function.update x u z e.2) =
        U (x (otherEnd u e)) z := by
    obtain ⟨hem, hu⟩ := mem_filter.mp he
    have hn := otherEnd_ne (hE e hem) hu
    rcases hu with h | h
    · simp only [otherEnd, h, ite_true] at hn ⊢
      rw [Function.update_self, Function.update_of_ne hn, hs z]
    · have hn' : e.1 ≠ u := h ▸ (hE e hem).ne
      simp [otherEnd, h, hn', Function.update_of_ne]
  rw [prod_image (fun e he f hf h =>
    otherEnd_inj (mem_filter.mp he).2 (mem_filter.mp hf).2
      (hE e (mem_filter.mp he).1) (hE f (mem_filter.mp hf).1) h)]
  congr 1
  · exact prod_congr rfl hi
  · refine prod_congr rfl fun e he => ?_
    have h := (mem_filter.mp he).2
    rw [Function.update_of_ne (fun he' => h (Or.inl he')),
      Function.update_of_ne (fun he' => h (Or.inr he'))]

private lemma integral_at_vertex {A : Type*} [LinearOrder A] (E : Finset (A × A))
    (hE : ∀ e ∈ E, e.1 < e.2) (u : A) (x : A → ℝ)
    {U : ℝ → ℝ → ℝ} (hs : ∀ a b, U a b = U b a) :
    (∫ z, ∏ e ∈ E, U (Function.update x u z e.1) (Function.update x u z e.2) ∂unitMeasure) =
      starAverage (incidentNeighbors E u) U x *
        ∏ e ∈ E.filter (fun e => ¬ incident u e), U (x e.1) (x e.2) := by
  simp_rw [factor_at_vertex E hE u x _ hs]
  rw [integral_mul_const]
  rfl

private noncomputable def starError (U : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x, degree U x ^ 2 ∂unitMeasure) + fourCycle U

private lemma starError_nonneg (U : ℝ → ℝ → ℝ) : 0 ≤ starError U :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (fourCycle_nonneg U)

private lemma starMoment_le {A : Type*} [Fintype A] (S : Finset A) (hS : S.Nonempty)
    {U : ℝ → ℝ → ℝ} (hU : Measurable (Function.uncurry U))
    (h1 : ∀ x y, |U x y| ≤ 1) (hs : ∀ x y, U x y = U y x) :
    (∫ x, starAverage S U x ^ 2 ∂coordinates A) ≤ starError U := by
  classical
  by_cases h : S.card = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h
    have heq :
        (∫ x : A → ℝ, starAverage {a} U x ^ 2 ∂coordinates A) =
          ∫ x, degree U x ^ 2 ∂unitMeasure := by
      simpa [starAverage, degree] using integral_coordinates_prod ({a} : Finset A)
        (fun _ x => degree U x ^ 2)
    rw [heq, starError]
    exact le_add_of_nonneg_right (fourCycle_nonneg U)
  · have h2 : 2 ≤ S.card := by have := hS.card_pos; omega
    rw [starMoment S hU h1 hs]
    refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
    unfold fourCycle
    have hb (p : ℝ × ℝ) : |codegree U p| ≤ 1 := by simpa using codegree_bound h1 p
    have hp (n : ℕ) : Integrable (fun p => codegree U p ^ n)
        (unitMeasure.prod unitMeasure) :=
      integrable_bounded ((measurable_codegree hU).pow_const _) (C := 1) fun p => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hb p)
    apply integral_mono (hp _) (hp 2)
    intro p
    calc
      codegree U p ^ S.card ≤ |codegree U p| ^ S.card := by rw [← abs_pow]; exact le_abs_self _
      _ ≤ |codegree U p| ^ 2 := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h2
        rw [hj, pow_add]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (hb p))
      _ = codegree U p ^ 2 := by rw [← abs_pow, abs_of_nonneg (sq_nonneg _)]

private def adjacent {A : Type*} [DecidableEq A] (E : Finset (A × A)) (a b : A) : Prop :=
  (a, b) ∈ E ∨ (b, a) ∈ E

private lemma adjacent_otherEnd {A : Type*} [DecidableEq A] {E : Finset (A × A)}
    {u : A} {e : A × A} (he : e ∈ E) (hu : incident u e) :
    adjacent E u (otherEnd u e) := by
  rcases e with ⟨a, b⟩
  rcases hu with rfl | rfl
  · exact Or.inl (by simpa [otherEnd] using he)
  · by_cases h : a = b
    · subst b; exact Or.inl (by simpa [otherEnd] using he)
    · exact Or.inr (by simpa [otherEnd, h] using he)

private lemma nonadjacent_active_vertices {A : Type*} [LinearOrder A] {E : Finset (A × A)}
    (hE : ∀ e ∈ E, e.1 < e.2)
    (htri : ∀ a b c, adjacent E a b → adjacent E b c → adjacent E c a → False)
    (hcard : 2 ≤ E.card) :
    ∃ u v, u ≠ v ∧ ¬ adjacent E u v ∧
      (∃ e ∈ E, incident u e) ∧ (∃ e ∈ E, incident v e) := by
  classical
  obtain ⟨⟨a, b⟩, hab, ⟨c, d⟩, hcd, hne⟩ := Finset.one_lt_card.mp hcard
  have hab' : a < b := hE _ hab
  have hcd' : c < d := hE _ hcd
  have hfresh : ∃ v, v ≠ a ∧ v ≠ b ∧ ∃ e ∈ E, incident v e := by
    by_cases hc : c = a ∨ c = b
    · by_cases hd : d = a ∨ d = b
      · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> exact False.elim (by grind)
      · exact ⟨d, fun h => hd (Or.inl h), fun h => hd (Or.inr h), (c, d), hcd, Or.inr rfl⟩
    · exact ⟨c, fun h => hc (Or.inl h), fun h => hc (Or.inr h), (c, d), hcd, Or.inl rfl⟩
  obtain ⟨v, hva, hvb, hv⟩ := hfresh
  by_cases hav : adjacent E v a
  · refine ⟨b, v, hvb.symm, ?_, ⟨(a, b), hab, Or.inr rfl⟩, hv⟩
    exact fun hbv => htri a b v (Or.inl hab) hbv hav
  · exact ⟨v, a, hva, hav, hv, ⟨(a, b), hab, Or.inl rfl⟩⟩

-- Integrate independently at two nonadjacent vertices and use twice the inequality 2ab ≤ a²+b².
private lemma density_abs_le_starError {A : Type*} [Fintype A] [LinearOrder A]
    (E : Finset (A × A)) (hE : ∀ e ∈ E, e.1 < e.2)
    (htri : ∀ a b c, adjacent E a b → adjacent E b c → adjacent E c a → False)
    (hcard : 2 ≤ E.card) {U : ℝ → ℝ → ℝ}
    (hU : Measurable (Function.uncurry U)) (hs : ∀ x y, U x y = U y x)
    (hb : ∀ x y, |U x y| ≤ 1) : |density E U| ≤ starError U := by
  classical
  obtain ⟨u, v, huv, hn, ⟨eu, heu, hu⟩, ⟨ev, hev, hv⟩⟩ :=
    nonadjacent_active_vertices hE htri hcard
  let R := E.filter (fun e => ¬ incident u e)
  let T := R.filter (fun e => ¬ incident v e)
  let f := starAverage (incidentNeighbors E u) U
  let g := starAverage (incidentNeighbors R v) U
  have hRu : ∀ e ∈ R, e.1 < e.2 := fun e he => hE e (mem_filter.mp he).1
  have hfu : Measurable f := measurable_starAverage _ hU
  have hgv : Measurable g := measurable_starAverage _ hU
  have hbE (S : Finset (A × A)) (x : A → ℝ) : |∏ e ∈ S, U (x e.1) (x e.2)| ≤ 1 :=
    prod_abs_le_one _ _ fun _ _ => hb _ _
  have hvN : v ∉ incidentNeighbors E u := by
    intro h
    obtain ⟨e, he, hv'⟩ := mem_image.mp h
    have h := adjacent_otherEnd (mem_filter.mp he).1 (mem_filter.mp he).2
    rw [hv'] at h
    exact hn h
  have hvR : ev ∈ R := by
    refine mem_filter.mpr ⟨hev, fun h => ?_⟩
    rcases h with h | h <;> rcases hv with h' | h'
    · exact huv (h.symm.trans h')
    · exact hn (Or.inl (by simpa [← h, ← h'] using hev))
    · exact hn (Or.inr (by simpa [← h, ← h'] using hev))
    · exact huv (h.symm.trans h')
  have hfupdate (x : A → ℝ) (y : ℝ) : f (Function.update x v y) = f x := by
    unfold f starAverage
    apply integral_congr_ae (.of_forall fun z => ?_)
    refine prod_congr rfl fun j hj => ?_
    have hne : j ≠ v := fun h => hvN (h ▸ hj)
    rw [Function.update_of_ne hne]
  have hm (S : Finset (A × A)) := measurable_edgeProduct S hU
  have heq : density E U = ∫ x, f x * (g x * ∏ e ∈ T, U (x e.1) (x e.2)) ∂coordinates A := by
    unfold density
    rw [integral_coordinates_update u (hm E) (hbE E)]
    simp_rw [integral_at_vertex E hE u _ hs]
    have hfm : Measurable (fun x => f x * ∏ e ∈ R, U (x e.1) (x e.2)) :=
      hfu.mul (hm R)
    rw [integral_coordinates_update v hfm (C := 1) (fun x => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (starAverage_bound _ hb x)).trans (hbE R x))]
    apply integral_congr_ae (.of_forall fun x => ?_)
    simp_rw [hfupdate, integral_const_mul, integral_at_vertex R hRu v x hs]
    rfl
  rw [heq]
  have hpoint (x : A → ℝ) :
      |f x * (g x * ∏ e ∈ T, U (x e.1) (x e.2))| ≤ (f x ^ 2 + g x ^ 2) / 2 := by
    rw [abs_mul, abs_mul, ← mul_assoc]
    refine (mul_le_of_le_one_right (by positivity) (hbE T x)).trans ?_
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  have hfi : Integrable (fun x => f x ^ 2) (coordinates A) :=
    integrable_bounded (hfu.pow_const 2) (C := 1) fun x => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (starAverage_bound _ hb x)
  have hgi : Integrable (fun x => g x ^ 2) (coordinates A) :=
    integrable_bounded (hgv.pow_const 2) (C := 1) fun x => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (starAverage_bound _ hb x)
  have hfstar := starMoment_le (incidentNeighbors E u)
    ⟨otherEnd u eu, mem_image_of_mem _ (mem_filter.mpr ⟨heu, hu⟩)⟩ hU hb hs
  have hgstar := starMoment_le (incidentNeighbors R v)
    ⟨otherEnd v ev, mem_image_of_mem _ (mem_filter.mpr ⟨hvR, hv⟩)⟩ hU hb hs
  calc
    _ ≤ ∫ x, |f x * (g x * ∏ e ∈ T, U (x e.1) (x e.2))| ∂coordinates A := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := coordinates A)
          (f := fun x => f x * (g x * ∏ e ∈ T, U (x e.1) (x e.2))))
    _ ≤ ∫ x, (f x ^ 2 + g x ^ 2) / 2 ∂coordinates A := by
      have hmabs := continuous_abs.measurable.comp (hfu.mul (hgv.mul (hm T)))
      refine integral_mono (integrable_bounded hmabs (C := 1) ?_)
        ((hfi.add hgi).div_const 2) hpoint
      intro x
      rw [abs_abs, abs_mul, abs_mul, ← mul_assoc]
      refine (mul_le_of_le_one_right (by positivity) (hbE T x)).trans ?_
      exact (mul_le_of_le_one_left (abs_nonneg _) (starAverage_bound _ hb x)).trans
        (starAverage_bound _ hb x)
    _ ≤ starError U := by
      rw [integral_div, integral_add hfi hgi]
      change (∫ x, f x ^ 2 ∂coordinates A) ≤ starError U at hfstar
      change (∫ x, g x ^ 2 ∂coordinates A) ≤ starError U at hgstar
      linarith

private lemma density_singleton {A : Type*} [Fintype A]
    {a b : A} (hab : a ≠ b) {U : ℝ → ℝ → ℝ} (hU : Measurable (Function.uncurry U))
    (h1 : ∀ x y, |U x y| ≤ 1) : density {(a, b)} U = edgeMean U := by
  classical
  unfold density
  rw [integral_coordinates_update b (measurable_edgeProduct _ hU)
    (C := 1) (fun x => by simpa using h1 (x a) (x b))]
  simp only [prod_singleton, Function.update_self, Function.update_of_ne hab]
  simpa [degree, edgeMean] using integral_coordinates_prod ({a} : Finset A) (fun _ z => degree U z)

private lemma graphon_abs_le_one {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (x y : ℝ) :
    |W x y| ≤ 1 := by
  rw [abs_of_nonneg ((hW.2 x y).2).1]
  exact ((hW.2 x y).2).2

private lemma graphon_complement {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) :
    IsGraphon (fun x y => 1 - W x y) := by
  refine ⟨measurable_const.sub hW.1, fun x y => ⟨by simp only [(hW.2 x y).1], ?_, ?_⟩⟩
  · linarith [((hW.2 x y).2).2]
  · linarith [((hW.2 x y).2).1]

private lemma degree_sub_const {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (p x : ℝ) :
    degree (fun x y => W x y - p) x = degree W x - p := by
  have hWi : Integrable (W x) unitMeasure := integrable_bounded
    (hW.1.comp (measurable_const.prodMk measurable_id)) (graphon_abs_le_one hW x)
  unfold degree
  rw [integral_sub hWi (integrable_const _)]
  simp

private lemma edgeMean_mem {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) : edgeMean W ∈ Set.Icc 0 1 := by
  constructor
  · exact integral_nonneg fun x => integral_nonneg fun y => ((hW.2 x y).2).1
  · exact (le_abs_self _).trans (abs_integral_le_const (degree_bound (graphon_abs_le_one hW)))

private lemma edgeMean_complement {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) :
    edgeMean (fun x y => 1 - W x y) = 1 - edgeMean W := by
  have hdeg (x : ℝ) : degree (fun x y => 1 - W x y) x = 1 - degree W x := by
    have hWi : Integrable (W x) unitMeasure := integrable_bounded
      (hW.1.comp (measurable_const.prodMk measurable_id)) (graphon_abs_le_one hW x)
    unfold degree
    change (∫ y, 1 - W x y ∂unitMeasure) = _
    rw [integral_sub (integrable_const _) hWi]
    simp
  simp only [edgeMean, hdeg]
  rw [integral_sub (integrable_const _)
    (integrable_bounded (measurable_degree hW.1) (degree_bound (graphon_abs_le_one hW)))]
  simp

private lemma centered_mean_zero {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) :
    edgeMean (fun x y => W x y - edgeMean W) = 0 := by
  let p := edgeMean W
  unfold edgeMean at ⊢
  simp_rw [degree_sub_const hW]
  rw [integral_sub (integrable_bounded (measurable_degree hW.1)
    (degree_bound (graphon_abs_le_one hW))) (integrable_const _)]
  simp

private lemma density_expand_at {A : Type*} [Fintype A] (E : Finset (A × A))
    {U : ℝ → ℝ → ℝ} (hU : Measurable (Function.uncurry U)) (hb : ∀ x y, |U x y| ≤ 1)
    (p : ℝ) :
    density E (fun x y => p + U x y) =
      ∑ F ∈ E.powerset, p ^ (E.card - F.card) * density F U := by
  classical
  unfold density
  have hp (x : A → ℝ) :
      (∏ e ∈ E, (p + U (x e.1) (x e.2))) =
        ∑ F ∈ E.powerset, p ^ (E.card - F.card) * ∏ e ∈ F, U (x e.1) (x e.2) := by
    simp_rw [add_comm p]
    rw [Finset.prod_add]
    refine sum_congr rfl fun F hF => ?_
    rw [prod_const, card_sdiff_of_subset (mem_powerset.mp hF), mul_comm]
  simp_rw [hp]
  rw [integral_finsetSum E.powerset fun F _ =>
    (integrable_edgeProduct F hU hb).const_mul _]
  simp only [integral_const_mul]

private lemma density_ge_centered {A : Type*} [Fintype A] [LinearOrder A]
    (E : Finset (A × A)) (ho : ∀ e ∈ E, e.1 < e.2)
    (ht : ∀ a b c, adjacent E a b → adjacent E b c → adjacent E c a → False)
    {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) :
    edgeMean W ^ E.card - (2 : ℝ) ^ E.card * starError (fun x y => W x y - edgeMean W)
      ≤ density E W := by
  classical
  let p := edgeMean W
  let U (x y : ℝ) := W x y - p
  have hp : p ∈ Set.Icc 0 1 := edgeMean_mem hW
  have hu : Measurable (Function.uncurry U) := hW.1.sub measurable_const
  have hb (x y : ℝ) : |U x y| ≤ 1 := by
    apply abs_le.mpr
    have hw := (hW.2 x y).2
    exact ⟨by dsimp [U]; linarith [hp.2, hw.1], by dsimp [U]; linarith [hp.1, hw.2]⟩
  have hs (x y : ℝ) : U x y = U y x := by simp [U, (hW.2 x y).1]
  have hz : 0 ≤ starError U := starError_nonneg _
  have hw : W = fun x y => p + U x y := by ext x y; simp [U]
  conv_rhs => rw [hw, density_expand_at E hu hb p]
  change p ^ E.card - (2 : ℝ) ^ E.card * starError U ≤ _
  rw [← add_sum_erase _ _ (empty_mem_powerset E)]
  have hempty : density (∅ : Finset (A × A)) U = 1 := by simp [density]
  rw [hempty, card_empty, Nat.sub_zero, mul_one]
  have hsum :
      -((E.powerset.erase ∅).card : ℝ) * starError U ≤
        ∑ F ∈ E.powerset.erase ∅, p ^ (E.card - F.card) * density F U := by
    rw [neg_mul, ← mul_neg, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun F hF => ?_
    have hl : -starError U ≤ density F U := by
      by_cases hF1 : F.card = 1
      · obtain ⟨⟨a, b⟩, rfl⟩ := card_eq_one.mp hF1
        have hab : a < b := ho _ (mem_powerset.mp (mem_of_mem_erase hF) (mem_singleton_self _))
        rw [density_singleton hab.ne hu hb, centered_mean_zero hW]
        linarith
      · have hFpos : 0 < F.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hF))
        have hsub := mem_powerset.mp (mem_of_mem_erase hF)
        have hbound := density_abs_le_starError F (fun e he => ho e (hsub he))
          (fun a b c hab hbc hca => ht a b c
            (hab.imp (fun h => hsub h) (fun h => hsub h))
            (hbc.imp (fun h => hsub h) (fun h => hsub h))
            (hca.imp (fun h => hsub h) (fun h => hsub h)))
          (by omega) hu hs hb
        exact (abs_le.mp hbound).1
    have hc0 : 0 ≤ p ^ (E.card - F.card) := pow_nonneg hp.1 _
    have hc1 : p ^ (E.card - F.card) ≤ 1 := pow_le_one₀ hp.1 hp.2
    calc
      -starError U ≤ p ^ (E.card - F.card) * (-starError U) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hc0
  have hc : ((E.powerset.erase ∅).card : ℝ) ≤ 2 ^ E.card := by
    exact_mod_cast (card_erase_le.trans_eq (card_powerset E) :
      (E.powerset.erase ∅).card ≤ 2 ^ E.card)
  nlinarith [mul_le_mul_of_nonneg_right hc hz]

private lemma integrable_sq_bounded {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {f : A → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun x => f x ^ 2) μ :=
  integrable_bounded (hf.pow_const 2) fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2

private lemma integral_sub_const_sq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {f : A → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (c : ℝ) :
    (∫ x, (f x - c) ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + c ^ 2 := by
  have h (x : A) : (f x - c) ^ 2 = (f x ^ 2 - (2 * c) * f x) + c ^ 2 := by ring
  simp_rw [h]
  have hfi := integrable_bounded (μ := μ) hf hC
  have hsq := integrable_sq_bounded (μ := μ) hf hC
  have hmul : Integrable (fun x => (2 * c) * f x) μ := hfi.const_mul _
  have hsub : Integrable (fun x => f x ^ 2 - (2 * c) * f x) μ := hsq.sub hmul
  rw [integral_add hsub (integrable_const _), integral_sub hsq hmul, integral_const_mul]
  simp

private lemma integral_codegree {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) :
    (∫ q, codegree W q ∂unitMeasure.prod unitMeasure) = ∫ z, degree W z ^ 2 ∂unitMeasure := by
  let F (q : ℝ × ℝ) (z : ℝ) := W q.1 z * W q.2 z
  have hm : Measurable (fun r : (ℝ × ℝ) × ℝ => F r.1 r.2) :=
    (hW.1.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hW.1.comp (measurable_fst.snd.prodMk measurable_snd))
  have hb (r : (ℝ × ℝ) × ℝ) : |F r.1 r.2| ≤ 1 := by
    rw [show F r.1 r.2 = W r.1.1 r.2 * W r.1.2 r.2 from rfl, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (graphon_abs_le_one hW _ _)).trans
      (graphon_abs_le_one hW _ _)
  unfold codegree
  rw [integral_integral_swap (integrable_bounded hm hb)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change (∫ q : ℝ × ℝ, W q.1 z * W q.2 z ∂unitMeasure.prod unitMeasure) = degree W z ^ 2
  have he (q : ℝ × ℝ) : W q.1 z * W q.2 z = W z q.1 * W z q.2 := by
    rw [(hW.2 q.1 z).1, (hW.2 q.2 z).1]
  simp_rw [he]
  rw [integral_prod_mul, sq, degree]

private lemma codegree_centered {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) (p : ℝ) (q : ℝ × ℝ) :
    codegree (fun x y => W x y - p) q =
      codegree W q - p ^ 2 - p * (degree W q.1 - p) - p * (degree W q.2 - p) := by
  have hint (x : ℝ) : Integrable (W x) unitMeasure :=
    integrable_bounded (hW.1.comp (measurable_const.prodMk measurable_id))
      (graphon_abs_le_one hW x)
  have hmul : Integrable (fun z => W q.1 z * W q.2 z) unitMeasure :=
    integrable_bounded ((hW.1.comp (measurable_const.prodMk measurable_id)).mul
      (hW.1.comp (measurable_const.prodMk measurable_id))) (C := 1) (fun z => by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (graphon_abs_le_one hW _ _)).trans
          (graphon_abs_le_one hW _ _))
  have hid (z : ℝ) :
      (W q.1 z - p) * (W q.2 z - p) =
        ((W q.1 z * W q.2 z - p * W q.1 z) - p * W q.2 z) + p ^ 2 := by ring
  unfold codegree degree
  simp_rw [hid]
  have h₁ : Integrable (fun z => p * W q.1 z) unitMeasure := (hint _).const_mul _
  have h₂ : Integrable (fun z => p * W q.2 z) unitMeasure := (hint _).const_mul _
  have h₃ : Integrable (fun z => W q.1 z * W q.2 z - p * W q.1 z) unitMeasure := hmul.sub h₁
  have h₄ : Integrable (fun z => W q.1 z * W q.2 z - p * W q.1 z - p * W q.2 z)
      unitMeasure := h₃.sub h₂
  rw [integral_add h₄ (integrable_const _), integral_sub h₃ h₂, integral_sub hmul h₁]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

private lemma fourCycle_ge {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) :
    edgeMean W ^ 4 ≤ fourCycle W := by
  have hdeg := integral_sq_ge (μ := unitMeasure) (measurable_degree hW.1)
    (degree_bound (graphon_abs_le_one hW))
  have hcode := integral_sq_ge (μ := unitMeasure.prod unitMeasure) (measurable_codegree hW.1)
    (codegree_bound (graphon_abs_le_one hW))
  rw [integral_codegree hW] at hcode
  change (edgeMean W) ^ 2 ≤ _ at hdeg
  exact (by simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hdeg 2 :
    edgeMean W ^ 4 ≤ (∫ z, degree W z ^ 2 ∂unitMeasure) ^ 2).trans hcode

private lemma centered_error_le {W : ℝ → ℝ → ℝ} (hW : IsGraphon W)
    (hp : 1 / 4 ≤ edgeMean W) :
    starError (fun x y => W x y - edgeMean W) ≤ 11 * (fourCycle W - edgeMean W ^ 4) := by
  let p := edgeMean W
  let D (x : ℝ) := degree W x - p
  let d := ∫ x, D x ^ 2 ∂unitMeasure
  let B (q : ℝ × ℝ) := codegree W q - p ^ 2
  let e := ∫ q, B q ^ 2 ∂unitMeasure.prod unitMeasure
  have hd : 0 ≤ d := integral_nonneg fun _ => sq_nonneg _
  have he : 0 ≤ e := integral_nonneg fun _ => sq_nonneg _
  have hdform : (∫ x, degree W x ^ 2 ∂unitMeasure) = p ^ 2 + d := by
    have h := integral_sub_const_sq (μ := unitMeasure) (measurable_degree hW.1)
      (degree_bound (graphon_abs_le_one hW)) p
    change d = (∫ x, degree W x ^ 2 ∂unitMeasure) - 2 * p * p + p ^ 2 at h
    change ∫ x, degree W x ^ 2 ∂unitMeasure = _
    linear_combination -h
  have heform : e = fourCycle W - p ^ 4 - 2 * p ^ 2 * d := by
    have h := integral_sub_const_sq (μ := unitMeasure.prod unitMeasure)
      (measurable_codegree hW.1) (codegree_bound (graphon_abs_le_one hW)) (p ^ 2)
    rw [integral_codegree hW, hdform] at h
    change e = fourCycle W - 2 * p ^ 2 * (p ^ 2 + d) + (p ^ 2) ^ 2 at h
    linear_combination h
  have hpsq : 1 / 16 ≤ p ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hp 2
    simpa only [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] using h
  have hdle : d ≤ 8 * (fourCycle W - p ^ 4) := by
    nlinarith [mul_le_mul_of_nonneg_right hpsq hd]
  have hc (q : ℝ × ℝ) :
      codegree (fun x y => W x y - p) q = B q - p * D q.1 - p * D q.2 :=
    codegree_centered hW p q
  have hp01 := edgeMean_mem hW
  have hbD (x : ℝ) : |D x| ≤ 2 := by
    have hp' : |p| ≤ 1 := by simpa [abs_of_nonneg hp01.1, p] using hp01.2
    exact (abs_sub _ _).trans (by linarith [degree_bound (graphon_abs_le_one hW) x])
  have hbB (q : ℝ × ℝ) : |B q| ≤ 2 := by
    have hp' : |p ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ hp01.1 hp01.2
    exact (abs_sub _ _).trans (by
      have h := codegree_bound (graphon_abs_le_one hW) q
      norm_num at h
      linarith)
  have hDm : Measurable D := (measurable_degree hW.1).sub measurable_const
  have hBm : Measurable B := (measurable_codegree hW.1).sub measurable_const
  have hDi := integrable_sq_bounded (μ := unitMeasure) hDm hbD
  have hBi := integrable_sq_bounded (μ := unitMeasure.prod unitMeasure) hBm hbB
  have hD₁ : Integrable (fun q : ℝ × ℝ => D q.1 ^ 2)
      (unitMeasure.prod unitMeasure) :=
    integrable_sq_bounded (hDm.comp measurable_fst) fun q => hbD q.1
  have hD₂ : Integrable (fun q : ℝ × ℝ => D q.2 ^ 2)
      (unitMeasure.prod unitMeasure) :=
    integrable_sq_bounded (hDm.comp measurable_snd) fun q => hbD q.2
  have hval₁ : (∫ q : ℝ × ℝ, D q.1 ^ 2 ∂unitMeasure.prod unitMeasure) = d := by
    rw [integral_prod _ hD₁]
    simp [d]
  have hval₂ : (∫ q : ℝ × ℝ, D q.2 ^ 2 ∂unitMeasure.prod unitMeasure) = d := by
    rw [integral_prod _ hD₂]
    simp [d]
  have hUm : Measurable (Function.uncurry fun x y => W x y - p) := hW.1.sub measurable_const
  have hbU (x y : ℝ) : |W x y - p| ≤ 1 := by
    have h := (hW.2 x y).2
    exact abs_le.mpr ⟨by linarith [hp01.2], by linarith [hp01.1]⟩
  have hcole : fourCycle (fun x y => W x y - p) ≤ 3 * (e + p ^ 2 * d + p ^ 2 * d) := by
    unfold fourCycle
    calc
      _ ≤ ∫ q : ℝ × ℝ, 3 * (B q ^ 2 + p ^ 2 * D q.1 ^ 2 + p ^ 2 * D q.2 ^ 2)
          ∂unitMeasure.prod unitMeasure := by
        refine integral_mono (integrable_sq_bounded (measurable_codegree hUm)
          (codegree_bound hbU)) (((hBi.add (hD₁.const_mul _)).add (hD₂.const_mul _)).const_mul _) ?_
        intro q
        simp only [hc]
        nlinarith [sq_nonneg (B q + p * D q.1), sq_nonneg (B q + p * D q.2),
          sq_nonneg (p * D q.1 - p * D q.2)]
      _ = _ := by
        have hi₁ : Integrable (fun a : ℝ × ℝ => p ^ 2 * D a.1 ^ 2)
            (unitMeasure.prod unitMeasure) := hD₁.const_mul _
        have hi₂ : Integrable (fun a : ℝ × ℝ => p ^ 2 * D a.2 ^ 2)
            (unitMeasure.prod unitMeasure) := hD₂.const_mul _
        have hi₃ : Integrable (fun a : ℝ × ℝ => B a ^ 2 + p ^ 2 * D a.1 ^ 2)
            (unitMeasure.prod unitMeasure) := hBi.add hi₁
        rw [integral_const_mul, integral_add hi₃ hi₂, integral_add hBi hi₁]
        simp only [integral_const_mul, hval₁, hval₂, e]
  unfold starError
  simp_rw [degree_sub_const hW]
  change d + fourCycle (fun x y => W x y - p) ≤ _
  rw [heform] at hcole
  change _ ≤ 11 * (fourCycle W - p ^ 4)
  linarith

private lemma centered_error_complement {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) :
    starError (fun x y => (1 - W x y) - edgeMean (fun x y => 1 - W x y)) =
      starError (fun x y => W x y - edgeMean W) := by
  let U (x y : ℝ) := W x y - edgeMean W
  have he : (fun x y => (1 - W x y) - edgeMean (fun x y => 1 - W x y)) =
      fun x y => -U x y := by
    ext x y
    rw [edgeMean_complement hW]
    dsimp [U]
    ring
  rw [he]
  simp only [starError, fourCycle, codegree, degree, neg_mul_neg, integral_neg, neg_sq, U]

private lemma embed_in_clique {N : ℕ} {A : Type*} [Fintype A] {R : SimpleGraph (Fin N)}
    {S : Finset (Fin N)} (hcard : S.card = Fintype.card A)
    (hS : R.IsClique (S : Set (Fin N))) :
    ∃ j : A ↪ Fin N, ∀ a b, a ≠ b → R.Adj (j a) (j b) := by
  classical
  let e : A ≃ S := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let j := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  exact ⟨j, fun a b hn => hS (e a).2 (e b).2 (j.injective.ne hn)⟩

private lemma measurable_coordinate_restriction {A B : Type*} (j : A → B) :
    Measurable (fun x : B → ℝ => x ∘ j) :=
  Measurable.of_eval fun a => measurable_pi_apply (j a)

-- A threshold coloring of a finite sample forces a copy with every weight above its threshold.
private lemma ramsey_density {A B : Type*} [Fintype A] [Fintype B]
    (E : Finset (A × A)) (F : Finset (B × B))
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (hF : ∀ e ∈ F, e.1 ≠ e.2)
    {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) :
    let N := (Fintype.card A + Fintype.card B).choose (Fintype.card A)
    1 ≤ (4 : ℝ) ^ E.card * (N : ℝ) ^ Fintype.card A * density E W +
      (4 / 3 : ℝ) ^ F.card * (N : ℝ) ^ Fintype.card B * density F (fun x y => 1 - W x y) := by
  classical
  dsimp only
  let N := (Fintype.card A + Fintype.card B).choose (Fintype.card A)
  let V (x y : ℝ) := 1 - W x y
  have hV : IsGraphon V := graphon_complement hW
  let red (j : A ↪ Fin N) (x : Fin N → ℝ) := ∏ e ∈ E, W (x (j e.1)) (x (j e.2))
  let blue (j : B ↪ Fin N) (x : Fin N → ℝ) := ∏ e ∈ F, V (x (j e.1)) (x (j e.2))
  have point (x : Fin N → ℝ) :
      1 ≤ (4 : ℝ) ^ E.card * (∑ j, red j x) + (4 / 3 : ℝ) ^ F.card * (∑ j, blue j x) := by
    let R : SimpleGraph (Fin N) :=
      { Adj := fun i j => i ≠ j ∧ 1 / 4 ≤ W (x i) (x j)
        symm := ⟨fun i j h => ⟨h.1.symm, by
          rw [(hW.2 (x j) (x i)).1]
          exact h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have hred0 (j : A ↪ Fin N) : 0 ≤ red j x := prod_nonneg fun _ _ => (hW.2 _ _).2.1
    have hblue0 (j : B ↪ Fin N) : 0 ≤ blue j x := prod_nonneg fun _ _ => (hV.2 _ _).2.1
    open MathlibExt.GraphTheory.RamseyGraphRegularInducedErdosProblem1031Wanted in
    rcases exists_clique_or_indep R (Fintype.card A) (Fintype.card B) univ (by simp [N]) with
      ⟨S, -, hc, hs⟩ | ⟨S, -, hc, hs⟩
    · obtain ⟨j, hj⟩ := embed_in_clique (A := A) hc hs
      have hle : (1 / 4 : ℝ) ^ E.card ≤ red j x := by
        rw [← prod_const]
        exact prod_le_prod₀ (fun _ _ => by norm_num) fun e he => (hj _ _ (hE e he)).2
      have hpos := mul_le_mul_of_nonneg_left
        (hle.trans (single_le_sum (fun j _ => hred0 j) (mem_univ j)))
        (pow_nonneg (by norm_num : 0 ≤ (4 : ℝ)) E.card)
      rw [← mul_pow] at hpos
      norm_num at hpos
      exact hpos.trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (sum_nonneg fun j _ => hblue0 j)))
    · have hs' : Rᶜ.IsClique (S : Set (Fin N)) := by
        intro i hi j hj hn
        exact ⟨hn, hs hi hj hn⟩
      obtain ⟨j, hj⟩ := embed_in_clique (A := B) hc hs'
      have hle : (3 / 4 : ℝ) ^ F.card ≤ blue j x := by
        rw [← prod_const]
        refine prod_le_prod₀ (fun _ _ => by norm_num) fun e he => ?_
        have ha := hj _ _ (hF e he)
        have hn : j e.1 ≠ j e.2 := j.injective.ne (hF e he)
        have hlt : W (x (j e.1)) (x (j e.2)) < 1 / 4 :=
          not_le.mp (fun h => ha.2 ⟨hn, h⟩)
        dsimp [V]
        linarith
      have hpos := mul_le_mul_of_nonneg_left
        (hle.trans (single_le_sum (fun j _ => hblue0 j) (mem_univ j)))
        (pow_nonneg (by norm_num : 0 ≤ (4 / 3 : ℝ)) F.card)
      rw [← mul_pow] at hpos
      norm_num at hpos
      exact hpos.trans (le_add_of_nonneg_left
        (mul_nonneg (by positivity) (sum_nonneg fun j _ => hred0 j)))
  have redMeas (j : A ↪ Fin N) : Measurable (red j) :=
    (measurable_edgeProduct E hW.1).comp (measurable_coordinate_restriction j)
  have blueMeas (j : B ↪ Fin N) : Measurable (blue j) :=
    (measurable_edgeProduct F hV.1).comp (measurable_coordinate_restriction j)
  have redBound (j : A ↪ Fin N) (x : Fin N → ℝ) : |red j x| ≤ 1 :=
    prod_abs_le_one _ _ fun _ _ => graphon_abs_le_one hW _ _
  have blueBound (j : B ↪ Fin N) (x : Fin N → ℝ) : |blue j x| ≤ 1 :=
    prod_abs_le_one _ _ fun _ _ => graphon_abs_le_one hV _ _
  have redInt (j : A ↪ Fin N) : Integrable (red j) (coordinates (Fin N)) :=
    integrable_bounded (redMeas j) (redBound j)
  have blueInt (j : B ↪ Fin N) : Integrable (blue j) (coordinates (Fin N)) :=
    integrable_bounded (blueMeas j) (blueBound j)
  have hr (j : A ↪ Fin N) : (∫ x, red j x ∂coordinates (Fin N)) = density E W :=
    integral_coordinates_embed j (measurable_edgeProduct E hW.1)
      (fun x => prod_abs_le_one _ _ fun _ _ => graphon_abs_le_one hW _ _)
  have hb (j : B ↪ Fin N) : (∫ x, blue j x ∂coordinates (Fin N)) = density F V :=
    integral_coordinates_embed j (measurable_edgeProduct F hV.1)
      (fun x => prod_abs_le_one _ _ fun _ _ => graphon_abs_le_one hV _ _)
  have hir := (integrable_finsetSum univ (fun j _ => redInt j)).const_mul ((4 : ℝ) ^ E.card)
  have hib := (integrable_finsetSum univ (fun j _ => blueInt j)).const_mul ((4 / 3 : ℝ) ^ F.card)
  have hi : Integrable (fun x => (4 : ℝ) ^ E.card * (∑ j, red j x) +
      (4 / 3 : ℝ) ^ F.card * (∑ j, blue j x)) (coordinates (Fin N)) := hir.add hib
  have h := integral_mono (integrable_const 1) hi point
  rw [integral_add hir hib] at h
  simp_rw [integral_const_mul, integral_finsetSum _ (fun j _ => redInt j),
    integral_finsetSum _ (fun j _ => blueInt j), hr, hb] at h
  simp only [integral_const, probReal_univ, one_smul, sum_const, card_univ, nsmul_eq_mul] at h
  have haN : (Fintype.card (A ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ Fintype.card A := by
    have hn : Fintype.card (A ↪ Fin N) ≤ N ^ Fintype.card A := by
      simpa using Fintype.card_le_of_injective (fun j : A ↪ Fin N => (j : A → Fin N))
        (fun j k h => Function.Embedding.ext (congrFun h))
    exact_mod_cast hn
  have hbN : (Fintype.card (B ↪ Fin N) : ℝ) ≤ (N : ℝ) ^ Fintype.card B := by
    have hn : Fintype.card (B ↪ Fin N) ≤ N ^ Fintype.card B := by
      simpa using Fintype.card_le_of_injective (fun j : B ↪ Fin N => (j : B → Fin N))
        (fun j k h => Function.Embedding.ext (congrFun h))
    exact_mod_cast hn
  refine h.trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right haN (density_nonneg _ fun x y => (hW.2 x y).2.1)) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbN (density_nonneg _ fun x y => (hV.2 x y).2.1)) (by positivity)

open Filter Topology

private lemma exists_bipartite_size (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧
      4 * (((k + (2 * n + 2 * n)).choose k : ℕ) : ℝ) ^ (2 * n + 2 * n) ≤
        (3 / 2 : ℝ) ^ ((2 * n) * (2 * n)) := by
  let C : ℝ := 4 * ((k : ℝ) + 4) ^ (2 * k)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt (2 * k)
    (by norm_num : (1 : ℝ) < 3 / 2)).const_mul C
  have hlim : Tendsto (fun n : ℕ => C * ((n : ℝ) ^ (2 * k) / (3 / 2 : ℝ) ^ n))
      atTop (𝓝 0) := by simpa using ht
  obtain ⟨n, hexp, hn⟩ := ((hlim.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop 1)).exists
  refine ⟨n, by omega, ?_⟩
  let R : ℕ := (k + (2 * n + 2 * n)).choose k
  change 4 * (R : ℝ) ^ (2 * n + 2 * n) ≤ _
  have hb : (R : ℝ) ≤ (((k : ℝ) + 4) * (n : ℝ)) ^ k := by
    have h1 : (R : ℝ) ≤ ((k : ℝ) + (2 * (n : ℝ) + 2 * (n : ℝ))) ^ k := by
      exact_mod_cast Nat.choose_le_pow (k + (2 * n + 2 * n)) k
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact h1.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) k)
  have hR : 4 * (R : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ n := by
    have hh : C * (n : ℝ) ^ (2 * k) ≤ (3 / 2 : ℝ) ^ n := by
      rw [← mul_div_assoc] at hexp
      simpa only [one_mul] using
        ((div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3 / 2) n)).mp hexp).le
    have hR2 := pow_le_pow_left₀ (by positivity) hb 2
    refine (mul_le_mul_of_nonneg_left hR2 (by norm_num)).trans ?_
    dsimp [C] at hh
    rwa [← pow_mul, Nat.mul_comm k 2, mul_pow, ← mul_assoc]
  have hR' : 4 * (R : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ (2 * n) :=
    hR.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hs : 4 ≤ (4 : ℝ) ^ (2 * n) := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4)
      (by omega : 1 ≤ 2 * n))
  calc
    4 * (R : ℝ) ^ (2 * n + 2 * n) ≤ (4 * (R : ℝ) ^ 2) ^ (2 * n) := by
      rw [mul_pow, ← pow_mul, show 2 * n + 2 * n = 2 * (2 * n) by omega]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ (3 / 2 : ℝ) ^ ((2 * n) * (2 * n)) := by
      rw [pow_mul (3 / 2 : ℝ)]
      exact pow_le_pow_left₀ (by positivity) hR' _

private lemma bipartite_ne (a b : ℕ) (e : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b))
    (he : e ∈ bipartitePairs a b) : e.1 ≠ e.2 := by
  obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_map.mp he
  exact Sum.inl_ne_inr

private lemma ramsey_switch {k n : ℕ} (E : Finset (Fin k × Fin k))
    (hE : ∀ e ∈ E, e.1 ≠ e.2)
    (hsize : 4 * (((k + (2 * n + 2 * n)).choose k : ℕ) : ℝ) ^ (2 * n + 2 * n) ≤
      (3 / 2 : ℝ) ^ ((2 * n) * (2 * n))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ W, IsGraphon W → density E W < δ →
      δ ≤ density E (fun x y => 1 - W x y) ∧
      2 * (1 / 2 : ℝ) ^ ((2 * n) * (2 * n)) ≤
        density (bipartitePairs (2 * n) (2 * n)) (fun x y => 1 - W x y) := by
  let N := (k + (2 * n + 2 * n)).choose k
  let M := (k + k).choose k
  let A : ℝ := 4 ^ E.card * (N : ℝ) ^ k
  let B : ℝ := 4 ^ E.card * (M : ℝ) ^ k
  let C : ℝ := (4 / 3) ^ E.card * (M : ℝ) ^ k
  let δ : ℝ := 1 / (2 * (1 + A + B + C))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hden : 0 < 2 * (1 + A + B + C) := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδA : A * δ ≤ 1 / 2 := by dsimp [δ]; rw [mul_one_div, div_le_iff₀ hden]; linarith
  have hδB : B * δ ≤ 1 / 2 := by dsimp [δ]; rw [mul_one_div, div_le_iff₀ hden]; linarith
  have hδC : C * δ ≤ 1 / 2 := by dsimp [δ]; rw [mul_one_div, div_le_iff₀ hden]; linarith
  refine ⟨δ, hδ, fun W hW hsmall => ?_⟩
  let V (x y : ℝ) := 1 - W x y
  have h := ramsey_density E E hE hE hW
  simp only [Fintype.card_fin] at h
  change 1 ≤ B * density E W + C * density E V at h
  have h1 := (mul_le_mul_of_nonneg_left hsmall.le hB).trans hδB
  refine ⟨le_of_not_gt (fun hlt => ?_), ?_⟩
  · have hCpos : 0 < C := by
      nlinarith [density_nonneg E fun x y => ((graphon_complement hW).2 x y).2.1]
    have hh := (mul_lt_mul_of_pos_left hlt hCpos).trans_le hδC
    linarith
  · let F := bipartitePairs (2 * n) (2 * n)
    let m := (2 * n) * (2 * n)
    let D : ℝ := (4 / 3) ^ m * (N : ℝ) ^ (2 * n + 2 * n)
    have h' := ramsey_density E F hE (bipartite_ne _ _) hW
    simp only [F, bipartitePairs_card, Fintype.card_fin, Fintype.card_sum] at h'
    change 1 ≤ A * density E W + D * density F V at h'
    have hA' := (mul_le_mul_of_nonneg_left hsmall.le hA).trans hδA
    have hpoint : 1 / 2 ≤ D * density F V := by linarith
    have hDpos : 0 < D := by
      have hN : 0 < N := Nat.choose_pos (by omega)
      dsimp [D]
      positivity
    apply le_of_mul_le_mul_left _ hDpos
    refine le_trans ?_ hpoint
    have hle : 4 * D * (1 / 2 : ℝ) ^ m ≤ 1 := by
      calc
        _ = (4 * (N : ℝ) ^ (2 * n + 2 * n)) * (2 / 3 : ℝ) ^ m := by
          dsimp [D]
          rw [← show (4 / 3 : ℝ) * (1 / 2) = 2 / 3 by norm_num, mul_pow]
          ring
        _ ≤ (3 / 2 : ℝ) ^ m * (2 / 3 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hsize (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    linarith

private lemma pow_midpoint (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (m : ℕ) : 2 * (1 / 2 : ℝ) ^ m ≤ p ^ m + q ^ m := by
  have h := (convexOn_pow (𝕜 := ℝ) m).2 hp hq
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  change ((1 / 2 : ℝ) * p + (1 / 2 : ℝ) * q) ^ m ≤
    (1 / 2 : ℝ) * p ^ m + (1 / 2 : ℝ) * q ^ m at h
  rw [← mul_add, hs, mul_one] at h
  linarith

private lemma density_with_padding_near {k n N : ℕ} (E : Finset (Fin k × Fin k))
    (ho : ∀ e ∈ E, e.1 < e.2)
    (ht : ∀ a b c, adjacent E a b → adjacent E b c → adjacent E c a → False)
    {W : ℝ → ℝ → ℝ} (hW : IsGraphon W)
    (hp : 1 / 4 ≤ edgeMean W)
    (hN : 22 * (8 : ℝ) ^ E.card ≤ (n * n * N : ℕ))
    (hsmall : (8 : ℝ) ^ E.card * starError (fun x y => W x y - edgeMean W) ≤ 1 / 2) :
    edgeMean W ^ (E.card + (2 * n) * (2 * n) * N) ≤
      density E W * density (bipartitePairs (2 * n) (2 * n)) W ^ N := by
  let p := edgeMean W
  let d := starError (fun x y => W x y - p)
  let A : ℝ := 8 ^ E.card
  let m := n * n * N
  have hp01 := edgeMean_mem hW
  have hd : 0 ≤ d := starError_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlow := density_ge_centered E ho ht hW
  have hscale : (2 : ℝ) ^ E.card ≤ p ^ E.card * A := by
    rw [show A = (8 : ℝ) ^ E.card by rfl, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hG : p ^ E.card * (1 - A * d) ≤ density E W := by
    have h := mul_le_mul_of_nonneg_right hscale hd
    change p ^ E.card - (2 : ℝ) ^ E.card * d ≤ _ at hlow
    nlinarith only [h, hlow]
  have hD := centered_error_le hW hp
  change d ≤ 11 * (fourCycle W - p ^ 4) at hD
  have h4 : p ^ 4 * (1 + d / 11) ≤ fourCycle W := by
    have hp4 : p ^ 4 ≤ 1 := pow_le_one₀ hp01.1 hp01.2
    nlinarith [mul_le_mul_of_nonneg_right hp4 hd]
  have hQ := bipartite_ge_fourCycle n hW.1 (graphon_abs_le_one hW) (fun x y => (hW.2 x y).1)
  have hb := (pow_le_pow_left₀ (pow_nonneg (fourCycle_nonneg W) _) hQ N)
  rw [← pow_mul] at hb
  have hb' : p ^ ((2 * n) * (2 * n) * N) * (1 + d / 11) ^ m ≤
      density (bipartitePairs (2 * n) (2 * n)) W ^ N := by
    have h := (pow_le_pow_left₀ (by positivity) h4 m).trans hb
    rw [mul_pow, ← pow_mul] at h
    have he : 4 * m = (2 * n) * (2 * n) * N := by dsimp [m]; ring
    rwa [he] at h
  have hbbern : 1 + 2 * (A * d) ≤ (1 + d / 11) ^ m := by
    have h := one_add_mul_le_pow (a := d / 11) (by linarith) m
    have h' : 22 * A ≤ (m : ℝ) := hN
    refine le_trans ?_ h
    nlinarith [mul_le_mul_of_nonneg_right h' hd]
  have hGpos : 0 ≤ 1 - A * d := by
    change A * d ≤ 1 / 2 at hsmall
    linarith
  have hprod : 1 ≤ (1 - A * d) * (1 + 2 * (A * d)) := by
    change A * d ≤ 1 / 2 at hsmall
    nlinarith [mul_nonneg hA hd, mul_nonneg (mul_nonneg hA hd)
      (show 0 ≤ 1 - 2 * (A * d) by linarith)]
  have hQ' := (mul_le_mul_of_nonneg_left hbbern (pow_nonneg hp01.1 _)).trans hb'
  change p ^ _ ≤ _
  rw [pow_add]
  calc
    _ ≤ p ^ E.card * p ^ ((2 * n) * (2 * n) * N) *
        ((1 - A * d) * (1 + 2 * (A * d))) :=
      le_mul_of_one_le_right (by positivity) hprod
    _ = (p ^ E.card * (1 - A * d)) *
        (p ^ ((2 * n) * (2 * n) * N) * (1 + 2 * (A * d))) := by ring
    _ ≤ _ := mul_le_mul hG hQ' (by positivity)
      (density_nonneg _ fun x y => (hW.2 x y).2.1)

-- A power of the bipartite density absorbs the error near the constant coloring.
-- Away from it, a fixed surplus in one color grows exponentially.
private lemma exists_common_padding {k : ℕ} (E : Finset (Fin k × Fin k))
    (ho : ∀ e ∈ E, e.1 < e.2)
    (ht : ∀ a b c, adjacent E a b → adjacent E b c → adjacent E c a → False) :
    ∃ n N : ℕ, ∀ W, IsGraphon W →
      2 * (1 / 2 : ℝ) ^ (E.card + (2 * n) * (2 * n) * N) ≤
        density E W * density (bipartitePairs (2 * n) (2 * n)) W ^ N +
        density E (fun x y => 1 - W x y) *
          density (bipartitePairs (2 * n) (2 * n)) (fun x y => 1 - W x y) ^ N := by
  obtain ⟨n, hn, hsize⟩ := exists_bipartite_size k
  obtain ⟨δ, hδ, hswitch⟩ := ramsey_switch E (fun e he => (ho e he).ne) hsize
  let f := (2 * n) * (2 * n)
  let Q := bipartitePairs (2 * n) (2 * n)
  let A : ℝ := 8 ^ E.card
  let η : ℝ := 1 / (100 * A)
  let r : ℝ := min 2 (1 + 16 * η)
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηA : A * η = 1 / 100 := by dsimp [η]; field_simp
  have hηle : η ≤ 1 / 100 := by nlinarith
  have hr : 1 < r := lt_min (by norm_num) (by linarith)
  have hr0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨T, hT⟩ := exists_nat_ge (22 * A)
  have htend := (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hδ
  obtain ⟨N, hN, hgrow⟩ := ((eventually_ge_atTop T).and
    (htend.eventually_ge_atTop (2 * (1 / 2 : ℝ) ^ E.card))).exists
  have hNe : 22 * A ≤ (n * n * N : ℕ) := hT.trans (by
    exact_mod_cast (show T ≤ n * n * N by
      have hn2 : 1 ≤ n * n := Nat.mul_pos hn hn
      exact hN.trans (by simpa using Nat.mul_le_mul_right N hn2)))
  refine ⟨n, N, fun W hW => ?_⟩
  let V (x y : ℝ) := 1 - W x y
  have hV : IsGraphon V := graphon_complement hW
  let p := edgeMean W
  let q := edgeMean V
  have hpq : p + q = 1 := by dsimp [p, q, V]; rw [edgeMean_complement hW]; ring
  have hWp0 : 0 ≤ p := (edgeMean_mem hW).1
  have hVq0 : 0 ≤ q := (edgeMean_mem hV).1
  let M (U : ℝ → ℝ → ℝ) := density E U * density Q U ^ N
  change 2 * (1 / 2 : ℝ) ^ (E.card + f * N) ≤ M W + M V
  have hM0 (U : ℝ → ℝ → ℝ) (hU : IsGraphon U) : 0 ≤ M U :=
    mul_nonneg (density_nonneg _ fun x y => (hU.2 x y).2.1)
      (pow_nonneg (density_nonneg _ fun x y => (hU.2 x y).2.1) _)
  have hlarge {U : ℝ → ℝ → ℝ} (hU : IsGraphon U)
      (hE : δ ≤ density E U) (hQ : (1 / 2 : ℝ) ^ f * r ≤ density Q U) :
      2 * (1 / 2 : ℝ) ^ (E.card + f * N) ≤ M U := by
    calc
      _ = (2 * (1 / 2 : ℝ) ^ E.card) * ((1 / 2 : ℝ) ^ f) ^ N := by
        rw [pow_add, pow_mul]; ring
      _ ≤ (δ * r ^ N) * ((1 / 2 : ℝ) ^ f) ^ N :=
        mul_le_mul_of_nonneg_right (by rwa [mul_comm δ (r ^ N)]) (by positivity)
      _ = δ * (((1 / 2 : ℝ) ^ f * r) ^ N) := by rw [mul_pow]; ring
      _ ≤ M U := mul_le_mul hE (pow_le_pow_left₀ (by positivity) hQ N) (by positivity)
        (density_nonneg _ fun x y => (hU.2 x y).2.1)
  have hlargeCycle {U : ℝ → ℝ → ℝ} (hU : IsGraphon U)
      (hc : 1 / 16 + η ≤ fourCycle U) : (1 / 2 : ℝ) ^ f * r ≤ density Q U := by
    have hcut : (1 / 2 : ℝ) ^ 4 * (1 + 16 * η) ≤ fourCycle U := by
      nlinarith
    have hQ := bipartite_ge_fourCycle n hU.1 (graphon_abs_le_one hU) (fun x y => (hU.2 x y).1)
    have hbase : 0 ≤ (1 / 2 : ℝ) ^ 4 * (1 + 16 * η) := by positivity
    have hh := (pow_le_pow_left₀ hbase hcut (n * n)).trans hQ
    rw [mul_pow, ← pow_mul, show 4 * (n * n) = f by dsimp [f]; ring] at hh
    refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity)).trans hh
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 1 + 16 * η)
      (show 1 ≤ n * n from Nat.mul_pos hn hn)
  have hswap : (fun x y => 1 - V x y) = W := by ext x y; simp [V]
  by_cases hwsmall : density E W < δ
  · obtain ⟨hEV, hQV⟩ := hswitch W hW hwsmall
    have hq' : (1 / 2 : ℝ) ^ f * r ≤ density Q V :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
        (by rw [mul_comm ((1 / 2 : ℝ) ^ f) 2]; exact hQV)
    exact (hlarge hV hEV hq').trans (le_add_of_nonneg_left (hM0 W hW))
  by_cases hvsmall : density E V < δ
  · obtain ⟨hEW, hQW⟩ := hswitch V hV hvsmall
    rw [hswap] at hEW hQW
    have hq' : (1 / 2 : ℝ) ^ f * r ≤ density Q W :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
        (by rw [mul_comm ((1 / 2 : ℝ) ^ f) 2]; exact hQW)
    exact (hlarge hW hEW hq').trans (le_add_of_nonneg_right (hM0 V hV))
  by_cases hwcycle : 1 / 16 + η ≤ fourCycle W
  · exact (hlarge hW (le_of_not_gt hwsmall) (hlargeCycle hW hwcycle)).trans
      (le_add_of_nonneg_right (hM0 V hV))
  by_cases hvcycle : 1 / 16 + η ≤ fourCycle V
  · exact (hlarge hV (le_of_not_gt hvsmall) (hlargeCycle hV hvcycle)).trans
      (le_add_of_nonneg_left (hM0 W hW))
  have hupper {U : ℝ → ℝ → ℝ} (hU : IsGraphon U) (hc : fourCycle U < 1 / 16 + η) :
      edgeMean U ≤ 3 / 4 := by
    by_contra! h
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) h.le 4
    nlinarith [fourCycle_ge hU]
  have hp : 1 / 4 ≤ p := by linarith [hupper hV (lt_of_not_ge hvcycle)]
  have hq : 1 / 4 ≤ q := by linarith [hupper hW (lt_of_not_ge hwcycle)]
  have hloc {U : ℝ → ℝ → ℝ} (hU : IsGraphon U) (hp : 1 / 2 ≤ edgeMean U)
      (hc : fourCycle U < 1 / 16 + η) :
      A * starError (fun x y => U x y - edgeMean U) ≤ 1 / 2 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hp 4
    have hstar := centered_error_le hU (by linarith)
    have hD : starError (fun x y => U x y - edgeMean U) ≤ 11 * η := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hD (zero_le_one.trans hA)]
  have he := centered_error_complement hW
  have hcases :
      A * starError (fun x y => W x y - p) ≤ 1 / 2 ∧
        A * starError (fun x y => V x y - q) ≤ 1 / 2 := by
    rcases le_total (1 / 2 : ℝ) p with h | h
    · have h' := hloc hW h (lt_of_not_ge hwcycle)
      exact ⟨h', by simpa only [V, q, he] using h'⟩
    · have h' := hloc hV (by linarith) (lt_of_not_ge hvcycle)
      exact ⟨by simpa only [V, q, he] using h', h'⟩
  exact (pow_midpoint p q hWp0 hVq0 hpq _).trans
    (add_le_add (density_with_padding_near E ho ht hW hp hNe hcases.1)
      (density_with_padding_near E ho ht hV hq hNe hcases.2))

private def oneOrientation {A : Type*} (E : Finset (A × A)) : Prop :=
  ∀ e ∈ E, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

private def pairEmbedding {A B : Type*} (j : A ↪ B) : (A × A) ↪ (B × B) :=
  ⟨fun p => (j p.1, j p.2), fun _ _ h =>
    Prod.ext (j.injective (congrArg Prod.fst h)) (j.injective (congrArg Prod.snd h))⟩

private def disjointPairs {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × A)) (F : Finset (B × B)) : Finset ((A ⊕ B) × (A ⊕ B)) :=
  E.map (pairEmbedding Function.Embedding.inl) ∪ F.map (pairEmbedding Function.Embedding.inr)

private lemma inl_mem_disjointPairs {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × A)) (F : Finset (B × B)) (a b : A) :
    (Sum.inl a, Sum.inl b) ∈ disjointPairs E F ↔ (a, b) ∈ E := by
  simp [disjointPairs, Finset.mem_map, pairEmbedding, Prod.ext_iff]

private lemma inr_mem_disjointPairs {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × A)) (F : Finset (B × B)) (a b : B) :
    (Sum.inr a, Sum.inr b) ∈ disjointPairs E F ↔ (a, b) ∈ F := by
  simp [disjointPairs, Finset.mem_map, pairEmbedding, Prod.ext_iff]

private lemma disjointPairs_disjoint {A B : Type*} (E : Finset (A × A))
    (F : Finset (B × B)) :
    Disjoint (E.map (pairEmbedding (Function.Embedding.inl : A ↪ A ⊕ B)))
      (F.map (pairEmbedding (Function.Embedding.inr : B ↪ A ⊕ B))) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨a, -, rfl⟩ := mem_map.mp hp
  obtain ⟨b, -, h⟩ := mem_map.mp hq
  exact Sum.inr_ne_inl (congrArg Prod.fst h)

private lemma disjointPairs_orientation {A B : Type*} [DecidableEq A] [DecidableEq B]
    {E : Finset (A × A)} {F : Finset (B × B)} (hE : oneOrientation E) (hF : oneOrientation F) :
    oneOrientation (disjointPairs E F) := by
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨⟨a, b⟩, he, rfl⟩ := mem_map.mp hp
    exact ⟨Sum.inl_injective.ne (hE _ he).1,
      fun h => (hE _ he).2 ((inl_mem_disjointPairs E F b a).mp h)⟩
  · obtain ⟨⟨a, b⟩, hf, rfl⟩ := mem_map.mp hp
    exact ⟨Sum.inr_injective.ne (hF _ hf).1,
      fun h => (hF _ hf).2 ((inr_mem_disjointPairs E F b a).mp h)⟩

private lemma disjointPairs_card {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × A)) (F : Finset (B × B)) :
    (disjointPairs E F).card = E.card + F.card := by
  simp only [disjointPairs, card_union_of_disjoint (disjointPairs_disjoint E F), card_map]

private lemma density_disjointPairs {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (E : Finset (A × A)) (F : Finset (B × B))
    {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) :
    density (disjointPairs E F) W = density E W * density F W := by
  unfold density
  rw [integral_coordinates_sum (measurable_edgeProduct _ hW.1)
    (fun x => prod_abs_le_one _ _ fun _ _ => graphon_abs_le_one hW _ _)]
  have h (a : A → ℝ) (b : B → ℝ) :
      (∏ e ∈ disjointPairs E F, W (Sum.elim a b e.1) (Sum.elim a b e.2)) =
        (∏ e ∈ E, W (a e.1) (a e.2)) * ∏ e ∈ F, W (b e.1) (b e.2) := by
    rw [disjointPairs, prod_union (disjointPairs_disjoint E F), prod_map, prod_map]
    rfl
  simp_rw [h, integral_const_mul, integral_mul_const]

private lemma bipartite_orientation (a b : ℕ) : oneOrientation (bipartitePairs a b) := by
  intro p hp
  obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_map.mp hp
  refine ⟨Sum.inl_ne_inr, fun h => ?_⟩
  obtain ⟨⟨k, l⟩, -, h'⟩ := mem_map.mp h
  exact Sum.inl_ne_inr (congrArg Prod.fst h')

private lemma exists_padding_pairs (n N : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (P : Finset (A × A)),
      oneOrientation P ∧ P.card = (2 * n) * (2 * n) * N ∧
        ∀ W, IsGraphon W → density P W = density (bipartitePairs (2 * n) (2 * n)) W ^ N := by
  induction N with
  | zero =>
    refine ⟨Fin 0, inferInstance, inferInstance, ∅, ?_, by simp, ?_⟩
    · simp [oneOrientation]
    · intro W _
      simp [density]
  | succ N ih =>
    obtain ⟨A, _, _, P, hP, hc, hd⟩ := ih
    let Q := bipartitePairs (2 * n) (2 * n)
    refine ⟨A ⊕ (Fin (2 * n) ⊕ Fin (2 * n)), inferInstance, inferInstance,
      disjointPairs P Q, disjointPairs_orientation hP (bipartite_orientation _ _), ?_, ?_⟩
    · rw [disjointPairs_card, hc, bipartitePairs_card, Nat.mul_succ]
    · intro W hW
      rw [density_disjointPairs P Q hW, hd W hW, pow_succ]

private def graphOfPairs {A : Type*} [DecidableEq A] (E : Finset (A × A))
    (hE : oneOrientation E) : SimpleGraph A where
  Adj := adjacent E
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun a h => (hE (a, a) (h.elim id id)).1 rfl⟩

private def sortedImage {A B : Type*} [LinearOrder B] (e : A ≃ B) (p : A × A) : B × B :=
  if e p.1 < e p.2 then (e p.1, e p.2) else (e p.2, e p.1)

private lemma sortedImage_inj {A B : Type*} [LinearOrder B] (e : A ≃ B)
    {E : Finset (A × A)} (hE : oneOrientation E) : Set.InjOn (sortedImage e) E := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  simp only [sortedImage] at he
  split_ifs at he <;> simp only [Prod.mk.injEq, e.injective.eq_iff] at he
  · exact Prod.ext he.1 he.2
  · exact False.elim ((hE (a, b) hab).2 (by rwa [he.2, he.1]))
  · exact False.elim ((hE (a, b) hab).2 (by rwa [he.2, he.1]))
  · exact Prod.ext he.2 he.1

private lemma edgePairs_graphOfPairs {A B : Type*} [DecidableEq A] [Fintype B] [LinearOrder B]
    (e : A ≃ B) {E : Finset (A × A)} (hE : oneOrientation E) :
    edgePairs ((graphOfPairs E hE).comap e.symm) = E.image (sortedImage e) := by
  classical
  ext p
  rcases p with ⟨a, b⟩
  simp only [edgePairs, mem_filter, mem_univ, true_and, mem_image]
  change (a < b ∧ adjacent E (e.symm a) (e.symm b)) ↔ _
  constructor
  · rintro ⟨hab, h | h⟩
    · exact ⟨(e.symm a, e.symm b), h, by simp [sortedImage, hab]⟩
    · exact ⟨(e.symm b, e.symm a), h, by simp [sortedImage, hab.not_gt]⟩
  · rintro ⟨⟨c, d⟩, hcd, he⟩
    have hne : e c ≠ e d := e.injective.ne (hE _ hcd).1
    by_cases hlt : e c < e d
    · simp only [sortedImage, hlt, ite_true] at he
      cases he
      simp only [Equiv.symm_apply_apply, adjacent]
      exact ⟨hlt, Or.inl hcd⟩
    · have hgt : e d < e c := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      simp only [sortedImage, hlt, ite_false] at he
      cases he
      simp only [Equiv.symm_apply_apply, adjacent]
      exact ⟨hgt, Or.inr hcd⟩

private lemma density_graphOfPairs {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ}
    (e : A ≃ Fin k) {E : Finset (A × A)} (hE : oneOrientation E)
    {W : ℝ → ℝ → ℝ} (hs : ∀ x y, W x y = W y x) :
    homDensity ((graphOfPairs E hE).comap e.symm) W = density E W := by
  classical
  rw [homDensity_eq_density, edgePairs_graphOfPairs e hE]
  unfold density
  simp_rw [prod_image (sortedImage_inj e hE)]
  refine Eq.trans ?_ (integral_coordinates_equiv e _)
  apply integral_congr_ae (.of_forall fun x => ?_)
  refine prod_congr rfl fun p _ => ?_
  unfold sortedImage
  split_ifs
  · rfl
  · exact hs _ _

private lemma adjacent_edgePairs {k : ℕ} (G : SimpleGraph (Fin k)) (a b : Fin k) :
    adjacent (edgePairs G) a b ↔ G.Adj a b := by
  change ((a, b) ∈ edgePairs G ∨ (b, a) ∈ edgePairs G) ↔ _
  simp only [edgePairs, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact h.symm
  · intro h
    rcases lt_or_gt_of_ne h.ne with hlt | hgt
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr ⟨hgt, h.symm⟩

private lemma exists_common_extension {k : ℕ} (G : SimpleGraph (Fin k))
    (ht : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) :
    ∃ l : ℕ, ∃ H : SimpleGraph (Fin l), IsCommon H ∧ G.chromaticNumber ≤ H.chromaticNumber := by
  classical
  let E := edgePairs G
  have ho (p : Fin k × Fin k) (hp : p ∈ E) : p.1 < p.2 := (mem_filter.mp hp).2.1
  have hE : oneOrientation E :=
    fun p hp => ⟨(ho p hp).ne, fun hr => (ho p hp).not_gt (ho _ hr)⟩
  obtain ⟨n, N, hi⟩ := exists_common_padding E ho (fun a b c hab hbc hca => ht a b c
    ((adjacent_edgePairs G a b).mp hab) ((adjacent_edgePairs G b c).mp hbc)
    ((adjacent_edgePairs G c a).mp hca))
  obtain ⟨A, _, _, P, hP, hc, hd⟩ := exists_padding_pairs n N
  let F := disjointPairs E P
  let hF : oneOrientation F := disjointPairs_orientation hE hP
  let l := Fintype.card (Fin k ⊕ A)
  let f : (Fin k ⊕ A) ≃ Fin l := Fintype.equivFin _
  let H := (graphOfPairs F hF).comap f.symm
  have hhom : G →g H := ⟨fun a => f (Sum.inl a), by
    intro a b h
    have h' := (adjacent_edgePairs G a b).mpr h
    change adjacent F (f.symm (f (Sum.inl a))) (f.symm (f (Sum.inl b)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact h'.imp ((inl_mem_disjointPairs E P a b).mpr) ((inl_mem_disjointPairs E P b a).mpr)⟩
  refine ⟨l, H, fun W hW => ?_, SimpleGraph.chromaticNumber_mono_of_hom hhom⟩
  let V (x y : ℝ) := 1 - W x y
  have hV : IsGraphon V := graphon_complement hW
  have he : H.edgeSet.ncard = E.card + (2 * n) * (2 * n) * N := by
    rw [← edgePairs_card, show H = (graphOfPairs F hF).comap f.symm by rfl,
      edgePairs_graphOfPairs f hF, card_image_of_injOn (sortedImage_inj f hF)]
    exact (disjointPairs_card E P).trans (by rw [hc])
  rw [he, density_graphOfPairs f hF (fun x y => (hW.2 x y).1),
    density_graphOfPairs f hF (fun x y => (hV.2 x y).1),
    density_disjointPairs E P hW, density_disjointPairs E P hV, hd W hW, hd V hV]
  simpa only [div_pow, one_pow, mul_one_div] using hi W hW

/--
Resolved false: Kráľ, Volec and Wei constructed, for every `ℓ`, a connected common graph with
chromatic number `ℓ`, so no bound on the chromatic number of common graphs exists. Source: Open
Problem Garden, Chromatic Number of Common Graphs (node 59952; H. Hatami, J. Hladký, D. Kráľ, S.
Norine and A. Razborov), http://www.openproblemgarden.org/op/chromatic_number_of_common_graphs;
resolution: D. Kráľ, J. Volec and F. Wei, Common graphs with arbitrary chromatic number, Compos.
Math. 161 (2025), 594-634, doi:10.1112/S0010437X24007681; arXiv:2206.05800, Theorem 1: for every ℓ ∈
N there exists a connected common graph with chromatic number ℓ; the abstract says this answers the
question of Hatami, Hladký, Kráľ, Norine and Razborov and Problem 2.28 of Conlon, Fox and Sudakov,
https://doi.org/10.1112/S0010437X24007681.
-/
public theorem commonGraphsBoundedChromatic_refuted : ¬ commonGraphsBoundedChromatic
    := by
  rintro ⟨C, hC⟩
  classical
  obtain ⟨A, _, _, G, hg, hχ⟩ :=
    MathlibExt.Combinatorics.SimpleGraph.ErdosGirthChromaticWanted.erdos_high_girth_chromatic
      (C + 1) 4 (by decide)
  let k := Fintype.card A
  let e : A ≃ Fin k := Fintype.equivFin A
  let G' := G.comap e.symm
  have ht (a b c : Fin k) (hab : G'.Adj a b) (hbc : G'.Adj b c) (hca : G'.Adj c a) : False := by
    have hab' : G.Adj (e.symm a) (e.symm b) := hab
    have hbc' : G.Adj (e.symm b) (e.symm c) := hbc
    have hca' : G.Adj (e.symm c) (e.symm a) := hca
    let p := SimpleGraph.Walk.cons hab' (.cons hbc' (.cons hca' .nil))
    have hp : p.IsCycle := by
      apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, by simp [p]⟩
      change [e.symm b, e.symm c, e.symm a].Nodup
      simp [hab'.ne.symm, hbc'.ne, hca'.ne]
    have hle : G.girth ≤ 3 := by simpa [p] using hp.girth_le_length
    omega
  have hm : G →g G' := ⟨e, by
    intro a b h
    change G.Adj (e.symm (e a)) (e.symm (e b))
    simpa using h⟩
  obtain ⟨l, H, hH, hle⟩ := exists_common_extension G' ht
  have h := hχ.trans ((SimpleGraph.chromaticNumber_mono_of_hom hm).trans (hle.trans (hC l H hH)))
  exact Nat.not_succ_le_self C (by exact_mod_cast h)

end MathlibExt.GraphTheory.CommonGraphsChromaticNumberOpenGardenProblem59952Wanted
