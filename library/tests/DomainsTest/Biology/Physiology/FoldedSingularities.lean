/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.FoldedSingularities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests of the folded-singularity analysis

A model with positive capacitance, time constants and conductances tests the layer,
chart and reduced equations at an ordinary equilibrium. Further corollaries test the
sheet, fold and eigenvalue classification branches without assuming that every
admissible model has a folded singularity.
-/

open WantedExt.Biology.FoldedSingularitiesWanted

noncomputable section

private def model : Parameters where
  Cm := 2
  τf := 3
  τx := 5
  GCa := 1
  GK := 1 / 2
  ECa := 1
  EK := -1
  VTd := 0
  VTf := 0
  VTx := 0
  kd := 1
  kf := 2
  kx := -1

private theorem analysis :
    (∀ s : State, model.Cm • fullField model s = fastField model model.Cm s) ∧
    (∀ s : State,
      Filter.Tendsto (fun ε : ℝ => fastField model ε s) (nhds 0) (nhds (layerField model s))) ∧
    (∀ s : State, layerField model s = ![current model s, 0, 0] ∧
      (layerField model s = 0 ↔ s ∈ criticalManifold model)) ∧
    (∀ (V f x : ℝ), V ≠ model.ECa →
      (current model ![V, f, x] = 0 ↔ f = criticalGraph model ![V, x])) ∧
    (∀ s : State,
      (s ∈ attractingPart model ↔ current model s = 0 ∧ hV model s < 0) ∧
      (s ∈ repellingPart model ↔ current model s = 0 ∧ 0 < hV model s) ∧
      (s ∈ foldSet model ↔ current model s = 0 ∧ hV model s = 0 ∧ hVV model s ≠ 0)) ∧
    (∀ (q : ℝ → Chart) (v : Chart) (t : ℝ),
      q t 0 ≠ model.ECa → HasDerivAt q v t →
      ((HasDerivAt (fun u => criticalGraph model (q u)) (slowF model (graphPoint model (q t))) t ∧
          v 1 = slowX model (graphPoint model (q t))) ↔
        (-hV model (graphPoint model (q t)) * v 0 = numerator model (q t) ∧
          v 1 = slowX model (graphPoint model (q t))))) ∧
    (∀ q : Chart, q 0 ≠ model.ECa →
      DifferentiableAt ℝ (desingularizedField model) q ∧
      desingularizedField model q =
        ![hF model (graphPoint model q) * slowF model (graphPoint model q) +
            hX model (graphPoint model q) * slowX model (graphPoint model q),
          -hV model (graphPoint model q) * slowX model (graphPoint model q)]) ∧
    (∀ q : Chart, q 0 ≠ model.ECa →
      (IsOrdinary model q ↔ current model (graphPoint model q) = 0 ∧
        slowF model (graphPoint model q) = 0 ∧ slowX model (graphPoint model q) = 0) ∧
      (IsOrdinary model q ↔ fullField model (graphPoint model q) = 0) ∧
      (IsOrdinary model q → desingularizedField model q = 0) ∧
      (IsFolded model q ↔ graphPoint model q ∈ foldSet model ∧ numerator model q = 0) ∧
      (IsFolded model q → desingularizedField model q = 0)) ∧
    (∀ q : Chart,
      (IsFoldedNode model q ↔ IsFolded model q ∧ ∃ l₁ l₂ : ℝ,
        IsEigenvaluePair (chartJacobian model q) l₁ l₂ ∧ 0 < l₁ * l₂) ∧
      (IsFoldedSaddle model q ↔ IsFolded model q ∧ ∃ l₁ l₂ : ℝ,
        IsEigenvaluePair (chartJacobian model q) l₁ l₂ ∧ l₁ * l₂ < 0) ∧
      (IsFoldedFocus model q ↔ IsFolded model q ∧ ∃ z : ℂ,
        IsEigenvaluePair (chartJacobian model q) z (star z) ∧ z.im ≠ 0) ∧
      ¬ (IsFoldedNode model q ∧ IsFoldedSaddle model q) ∧
      ¬ (IsFoldedNode model q ∧ IsFoldedFocus model q) ∧
      ¬ (IsFoldedSaddle model q ∧ IsFoldedFocus model q)) :=
  folded_singularities model
  (by norm_num [model]) (by norm_num [model]) (by norm_num [model])
  (by norm_num [model]) (by norm_num [model]) (by norm_num [model]) (by norm_num [model])

private def equilibrium : Chart := ![0, 1 / 2]

private lemma equilibrium_chart : equilibrium 0 ≠ model.ECa := by
  norm_num [equilibrium, model]

private lemma equilibrium_rates :
    current model (graphPoint model equilibrium) = 0 ∧
    slowF model (graphPoint model equilibrium) = 0 ∧
    slowX model (graphPoint model equilibrium) = 0 := by
  norm_num [current, slowF, slowX, graphPoint, criticalGraph, gate, model, equilibrium]

-- Capacitance rescales all three coordinates, and the fast fields converge to the layer field.
example : (2 : ℝ) • fullField model ![0, 1 / 2, 1 / 2] =
    fastField model 2 ![0, 1 / 2, 1 / 2] :=
  analysis.1 _

example : Filter.Tendsto (fun ε : ℝ => fastField model ε ![2, 1 / 3, 2 / 3])
    (nhds 0) (nhds (layerField model ![2, 1 / 3, 2 / 3])) :=
  analysis.2.1 _

-- Both directions of the layer-equilibrium equivalence, and its coordinate description.
example (s : State) : layerField model s = ![current model s, 0, 0] :=
  (analysis.2.2.1 s).1

example : layerField model (graphPoint model equilibrium) = 0 :=
  (analysis.2.2.1 _).2.mpr equilibrium_rates.1

example (s : State) (h : layerField model s = 0) : s ∈ criticalManifold model :=
  (analysis.2.2.1 s).2.mp h

-- At voltage zero the graph is f = x, with both conductances nonzero.
example (f x : ℝ) : current model ![0, f, x] = 0 ↔ f = x := by
  have h := analysis.2.2.2.1 0 f x (by norm_num [model])
  norm_num [criticalGraph, gate, model] at h
  exact h

-- The attracting, repelling and nondegenerate fold conditions exclude each other.
example (s : State) :
    ¬ (s ∈ attractingPart model ∧ s ∈ repellingPart model) ∧
    (s ∈ foldSet model → s ∉ attractingPart model ∧ s ∉ repellingPart model) := by
  obtain ⟨ha, hr, hf⟩ := analysis.2.2.2.2.1 s
  constructor
  · rintro ⟨hsa, hsr⟩
    have hneg := (ha.mp hsa).2
    have hpos := (hr.mp hsr).2
    linarith
  · intro hfold
    have hz := (hf.mp hfold).2.1
    constructor
    · intro hsa
      have hneg := (ha.mp hsa).2
      linarith
    · intro hsr
      have hpos := (hr.mp hsr).2
      linarith

example (s : State) (hc : current model s = 0) :
    (hV model s < 0 → s ∈ attractingPart model) ∧
    (0 < hV model s → s ∈ repellingPart model) ∧
    (hV model s = 0 → hVV model s ≠ 0 → s ∈ foldSet model) := by
  obtain ⟨ha, hr, hf⟩ := analysis.2.2.2.2.1 s
  exact ⟨fun h => ha.mpr ⟨hc, h⟩, fun h => hr.mpr ⟨hc, h⟩,
    fun hV hVV => hf.mpr ⟨hc, hV, hVV⟩⟩

-- Differentiating the constant equilibrium curve gives the reduced equations, in both directions.
example : -hV model (graphPoint model equilibrium) * 0 = numerator model equilibrium ∧
    0 = slowX model (graphPoint model equilibrium) := by
  have h := analysis.2.2.2.2.2.1 (fun _ : ℝ => equilibrium) 0 0 equilibrium_chart
    (hasDerivAt_const 0 equilibrium)
  apply h.mp
  constructor
  · rw [equilibrium_rates.2.1]
    exact hasDerivAt_const 0 _
  · exact equilibrium_rates.2.2.symm

example : HasDerivAt (fun _ : ℝ => criticalGraph model equilibrium)
    (slowF model (graphPoint model equilibrium)) 0 ∧
    (0 : Chart) 1 = slowX model (graphPoint model equilibrium) := by
  have h := analysis.2.2.2.2.2.1 (fun _ : ℝ => equilibrium) 0 0 equilibrium_chart
    (hasDerivAt_const 0 equilibrium)
  apply h.mpr
  simp [numerator, equilibrium_rates.2.1, equilibrium_rates.2.2]

-- The chart field is differentiable away from the excluded voltage, and has the stated coordinates.
example : DifferentiableAt ℝ (desingularizedField model) ![0, 1 / 4] ∧
    desingularizedField model ![0, 1 / 4] =
      ![hF model (graphPoint model ![0, 1 / 4]) * slowF model (graphPoint model ![0, 1 / 4]) +
          hX model (graphPoint model ![0, 1 / 4]) * slowX model (graphPoint model ![0, 1 / 4]),
        -hV model (graphPoint model ![0, 1 / 4]) * slowX model (graphPoint model ![0, 1 / 4])] :=
  analysis.2.2.2.2.2.2.1 _ (by norm_num [model])

private lemma ordinary_equilibrium : IsOrdinary model equilibrium :=
  (analysis.2.2.2.2.2.2.2.1 equilibrium equilibrium_chart).1.mpr equilibrium_rates

example : fullField model (graphPoint model equilibrium) = 0 :=
  (analysis.2.2.2.2.2.2.2.1 equilibrium equilibrium_chart).2.1.mp ordinary_equilibrium

example (q : Chart) (hq : q 0 ≠ model.ECa) (h : fullField model (graphPoint model q) = 0) :
    IsOrdinary model q :=
  (analysis.2.2.2.2.2.2.2.1 q hq).2.1.mpr h

example : desingularizedField model equilibrium = 0 :=
  (analysis.2.2.2.2.2.2.2.1 equilibrium equilibrium_chart).2.2.1 ordinary_equilibrium

example (q : Chart) (hq : q 0 ≠ model.ECa)
    (hf : graphPoint model q ∈ foldSet model) (hn : numerator model q = 0) :
    IsFolded model q ∧ desingularizedField model q = 0 := by
  have h := analysis.2.2.2.2.2.2.2.1 q hq
  have hfold := h.2.2.2.1.mpr ⟨hf, hn⟩
  exact ⟨hfold, h.2.2.2.2 hfold⟩

example (q : Chart) (hq : q 0 ≠ model.ECa) (h : IsFolded model q) :
    graphPoint model q ∈ foldSet model ∧ numerator model q = 0 :=
  (analysis.2.2.2.2.2.2.2.1 q hq).2.2.2.1.mp h

-- All three classification equivalences retain the full characteristic polynomial.
example (q : Chart) : IsFoldedNode model q ↔ IsFolded model q ∧ ∃ a b : ℝ,
    IsEigenvaluePair (chartJacobian model q) a b ∧ 0 < a * b :=
  (analysis.2.2.2.2.2.2.2.2 q).1

example (q : Chart) : IsFoldedSaddle model q ↔ IsFolded model q ∧ ∃ a b : ℝ,
    IsEigenvaluePair (chartJacobian model q) a b ∧ a * b < 0 :=
  (analysis.2.2.2.2.2.2.2.2 q).2.1

example (q : Chart) : IsFoldedFocus model q ↔ IsFolded model q ∧ ∃ z : ℂ,
    IsEigenvaluePair (chartJacobian model q) z (star z) ∧ z.im ≠ 0 :=
  (analysis.2.2.2.2.2.2.2.2 q).2.2.1

-- Each pairwise exclusion is used to derive a classification corollary.
example (q : Chart) (h : IsFoldedNode model q) :
    ¬ IsFoldedSaddle model q ∧ ¬ IsFoldedFocus model q := by
  have hc := analysis.2.2.2.2.2.2.2.2 q
  exact ⟨fun hs => hc.2.2.2.1 ⟨h, hs⟩, fun hf => hc.2.2.2.2.1 ⟨h, hf⟩⟩

example (q : Chart) (h : IsFoldedSaddle model q) : ¬ IsFoldedFocus model q := by
  have hc := analysis.2.2.2.2.2.2.2.2 q
  exact fun hf => hc.2.2.2.2.2 ⟨h, hf⟩
