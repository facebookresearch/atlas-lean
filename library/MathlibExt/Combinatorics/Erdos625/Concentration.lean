/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.VertexExposure
public import MathlibExt.Probability.Concentration.McDiarmidPi
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.UniformOn

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {n : ℕ}

private abbrev Row (i : Fin n) := Fin i.val → Bool

-- One fair bit per unordered pair, in the row of its larger endpoint.
private def rowsGraph (x : ∀ i : Fin n, Row i) : SimpleGraph (Fin n) where
  Adj a b := (∃ h : a < b, x b ⟨a.val, h⟩ = true) ∨ (∃ h : b < a, x a ⟨b.val, h⟩ = true)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ ha => by simp at ha⟩

open scoped Classical in
private noncomputable def graphRows (G : SimpleGraph (Fin n)) (i : Fin n) : Row i :=
  fun j => decide (G.Adj ⟨j.val, j.isLt.trans i.isLt⟩ i)

private theorem rowsGraph_adj_of_lt {x : ∀ i : Fin n, Row i} {a b : Fin n} (h : a < b) :
    (rowsGraph x).Adj a b ↔ x b ⟨a.val, h⟩ = true := by
  simp [rowsGraph, h, not_lt_of_gt h]

private noncomputable def rowsEquiv (n : ℕ) : (∀ i : Fin n, Row i) ≃ SimpleGraph (Fin n) where
  toFun := rowsGraph
  invFun := graphRows
  left_inv x := by
    funext i j
    have h : (⟨j.val, j.isLt.trans i.isLt⟩ : Fin n) < i := j.isLt
    simp [graphRows, rowsGraph_adj_of_lt (x := x) h]
  right_inv G := by
    ext a b
    rcases lt_trichotomy a b with h | rfl | h
    · simp [rowsGraph_adj_of_lt h, graphRows]
    · simp
    · rw [adj_comm, G.adj_comm, rowsGraph_adj_of_lt h]
      simp [graphRows]

-- A change in row i leaves the induced graph away from i unchanged.
private theorem rowsGraph_update_adj {x : ∀ i : Fin n, Row i} (i : Fin n) (z : Row i)
    {a b : Fin n} (ha : a ≠ i) (hb : b ≠ i) :
    (rowsGraph x).Adj a b ↔ (rowsGraph (Function.update x i z)).Adj a b := by
  simp [rowsGraph, Function.update_of_ne ha, Function.update_of_ne hb]

-- Bounded differences for the cochromatic number as a real random variable.
private theorem abs_cochromaticNumber_update_le_one (x : ∀ i : Fin n, Fin i.val → Bool)
    (i : Fin n) (z : Fin i.val → Bool) :
    |(((rowsGraph (Function.update x i z)).cochromaticNumber.toNat : ℕ) : ℝ) -
      (rowsGraph x).cochromaticNumber.toNat| ≤ 1 := by
  have he (a b : Fin n) := @rowsGraph_update_adj n x i z a b
  have hi := cochromaticNumber_change_vertex_le i he
  have hj := cochromaticNumber_change_vertex_le i fun a b ha hb => (he a b ha hb).symm
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add']
  constructor
  · linarith only [(Nat.cast_le (α := ℝ)).mpr hj, Nat.cast_add_one (R := ℝ)
      (rowsGraph (Function.update x i z)).cochromaticNumber.toNat]
  · exact_mod_cast hi

private noncomputable abbrev rowLaw (i : Fin n) := uniformOn (Set.univ : Set (Row i))

private local instance graphSingletons : MeasurableSingletonClass (SimpleGraph (Fin n)) where
  measurableSet_singleton G := by
    convert! measurable_edgeSet (measurableSet_singleton G.edgeSet) using 1
    ext H
    simp

private noncomputable def rowsMeasEquiv (n : ℕ) : (∀ i : Fin n, Row i) ≃ᵐ SimpleGraph (Fin n) where
  toEquiv := rowsEquiv n
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

-- The independent uniform rows give the uniform measure on labelled graphs.
private theorem rows_preserving (n : ℕ) : MeasurePreserving (rowsMeasEquiv n)
    (Measure.pi rowLaw) (uniformOn Set.univ) := by
  classical
  refine ⟨(rowsMeasEquiv n).measurable, Measure.ext_of_singleton fun G => ?_⟩
  have hpre : (rowsMeasEquiv n) ⁻¹' {G} = {(rowsMeasEquiv n).symm G} := by
    ext x
    exact (rowsMeasEquiv n).toEquiv.eq_symm_apply.symm
  rw [Measure.map_apply (rowsMeasEquiv n).measurable (measurableSet_singleton _), hpre,
    Measure.pi_singleton]
  simp only [rowLaw, uniformOn_univ, Measure.count_singleton, one_div]
  rw [← Fintype.card_congr (rowsEquiv n), Fintype.card_pi, Nat.cast_prod]
  exact (ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (by simp))).symm

/-- **Concentration of the cochromatic number.** For a uniformly random simple graph $G$ on $n$
labeled vertices, let $m=\mathbb E\zeta(G)$, where $\zeta$ is the minimum number of independent
sets or cliques partitioning the vertices. For every real $r\ge0$, both $\Pr[\zeta(G)-m\ge r]$ and
$\Pr[m-\zeta(G)\ge r]$ are at most $\exp(-2r^2/n)$, read as $1$ when $n=0$.

Source: [ATLAS contributors, *ATLAS mathematics library* (McDiarmid's inequality for product
probability measures, upper and lower tails)][atlasFiniteGraphProbability].
The coordinates used here are rows of independent edge bits. -/
public theorem cochromaticNumber_tail_bounds (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    let μ := uniformOn (Set.univ : Set (SimpleGraph (Fin n)))
    let f := fun G : SimpleGraph (Fin n) => (G.cochromaticNumber.toNat : ℝ)
    let m := ∫ G, f G ∂μ
    μ.real {G | r ≤ f G - m} ≤ Real.exp (-2 * r ^ 2 / n) ∧
      μ.real {G | r ≤ m - f G} ≤ Real.exp (-2 * r ^ 2 / n) := by
  classical
  dsimp only
  let e := rowsMeasEquiv n
  let f (G : SimpleGraph (Fin n)) : ℝ := G.cochromaticNumber.toNat
  let μ := uniformOn (Set.univ : Set (SimpleGraph (Fin n)))
  let m := ∫ G, f G ∂μ
  have hp := rows_preserving n
  have hm : (∫ x, f (e x) ∂Measure.pi rowLaw) = m := hp.integral_comp' f
  have hdiff (x : ∀ i : Fin n, Row i) (i : Fin n) (y : Row i) :
      |f (e (Function.update x i y)) - f (e x)| ≤ ((1 : ℝ≥0) : ℝ) :=
    abs_cochromaticNumber_update_le_one x i y
  have transLaw (S : Set (SimpleGraph (Fin n))) : μ.real S = (Measure.pi rowLaw).real (e ⁻¹' S) :=
    congrArg ENNReal.toReal
      (hp.measure_preimage (Set.toFinite S).measurableSet.nullMeasurableSet).symm
  change μ.real {G | r ≤ f G - m} ≤ _ ∧ μ.real {G | r ≤ m - f G} ≤ _
  rw [transLaw, transLaw, ← hm]
  constructor
  · simpa using measureReal_sub_integral_ge_le_of_bounded_differences (μ := rowLaw)
      (c := fun _ => 1) (measurable_of_finite _) hdiff hr
  · simpa using measureReal_integral_sub_ge_le_of_bounded_differences (μ := rowLaw)
      (c := fun _ => 1) (measurable_of_finite _) hdiff hr

/-- **Concentration from a lower-probability witness.** Let $G$ be a uniformly random simple graph
on $n>0$ labeled vertices, let $\zeta$ be its cochromatic number, and let $m=\mathbb E\zeta$. For
real $k$ and $Q\ge0$, if $\Pr[\zeta\le k]\ge e^{-Q}$, then
$m\le k+\sqrt{2n(Q+\log 4)}$ and $\Pr[\zeta>m+\sqrt{4n\log n}]\le n^{-2}$.

Source: [ATLAS contributors, *ATLAS mathematics library* (McDiarmid's inequality for product
probability measures, upper and lower tails)][atlasFiniteGraphProbability]. -/
public theorem cochromaticNumber_from_lower_probability {n : ℕ} (hn : 0 < n)
    (k Q : ℝ) (hQ : 0 ≤ Q) :
    let μ := uniformOn (Set.univ : Set (SimpleGraph (Fin n)))
    let f := fun G : SimpleGraph (Fin n) => (G.cochromaticNumber.toNat : ℝ)
    let m := ∫ G, f G ∂μ
    Real.exp (-Q) ≤ μ.real {G | f G ≤ k} →
      m ≤ k + Real.sqrt (2 * n * (Q + Real.log 4)) ∧
        μ.real {G | m + Real.sqrt (4 * n * Real.log n) < f G} ≤ ((n : ℝ) ^ 2)⁻¹ := by
  classical
  intro μ f m hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn1
  constructor
  · by_cases hk : m ≤ k
    · linarith [Real.sqrt_nonneg (2 * n * (Q + Real.log 4))]
    have h := (cochromaticNumber_tail_bounds n (r := m - k) (by linarith)).2
    change μ.real {G | m - k ≤ m - f G} ≤ _ at h
    have he := hp.trans ((measureReal_mono (μ := μ) (show {G | f G ≤ k} ⊆
      {G | m - k ≤ m - f G} from fun G hG => sub_le_sub_left hG m)).trans h)
    have hb := (le_div_iff₀ hn').mp (Real.exp_le_exp.mp he)
    have hpos := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    have hrad : 0 ≤ 2 * (n : ℝ) * (Q + Real.log 4) := by positivity
    have hsq := Real.sq_sqrt hrad
    nlinarith [sq_nonneg (m - k), mul_nonneg hn'.le hQ, mul_nonneg hn'.le hpos,
      Real.sqrt_nonneg (2 * (n : ℝ) * (Q + Real.log 4))]
  · let r := Real.sqrt (4 * (n : ℝ) * Real.log n)
    have h := (cochromaticNumber_tail_bounds n (r := r) (Real.sqrt_nonneg _)).1
    change μ.real {G | r ≤ f G - m} ≤ _ at h
    refine ((measureReal_mono (μ := μ) (show {G | m + r < f G} ⊆ {G | r ≤ f G - m} from
      fun G hG => by change m + r < f G at hG; change r ≤ f G - m; linarith)).trans h).trans ?_
    have hsq : r ^ 2 = 4 * (n : ℝ) * Real.log n := Real.sq_sqrt (by positivity)
    calc
      Real.exp (-2 * r ^ 2 / n) ≤ Real.exp (-(↑(2 : ℕ) * Real.log n)) := by
        apply Real.exp_le_exp.mpr
        rw [hsq, div_le_iff₀ hn']
        norm_num
        nlinarith [mul_nonneg hn'.le hlog]
      _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn']

/-- **Uniform graph probabilities are labeled-graph proportions.** For every predicate $p$
on simple graphs with $n$ labeled vertices, its real probability under the uniform law is
$|\{G:p(G)\}|/|\{G\}|$, including the empty vertex set.

Source: [The mathlib Community, *The mathlib4 Library*
(Probability/UniformOn, uniform law on the full finite space)][mathlibFiniteProbability436]. -/
public theorem uniformGraph_real (n : ℕ) (p : SimpleGraph (Fin n) → Prop) :
    (uniformOn (Set.univ : Set (SimpleGraph (Fin n)))).real {G | p G} =
      (Nat.card {G // p G} : ℝ) / Nat.card (SimpleGraph (Fin n)) := by
  classical
  rw [measureReal_def, uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
    Set.Finite.card_toFinset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp only [Nat.card_eq_fintype_card]; rfl

end SimpleGraph
