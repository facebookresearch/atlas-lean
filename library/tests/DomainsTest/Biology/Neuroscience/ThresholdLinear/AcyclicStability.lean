/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.ThresholdLinear.AcyclicStability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Boundary cases for the acyclic threshold-linear rate equations. -/

open Domains.Biology.Neuroscience.ThresholdLinear Real Set

namespace DomainsTest.Biology.Neuroscience.ThresholdLinear

private def isolated : Digraph (Fin 1) where Adj _ _ := False

private theorem isolate_eq (e : Fin 1 → ℝ) :
    field (signedWeights isolated (fun _ => false) (fun _ _ => 1)) (fun _ => -2) e = 0 ↔
      e = 0 := by
  constructor
  · intro h
    funext i
    simpa [field, drive, signedWeights, isolated] using congrFun h i
  · rintro rfl
    funext i
    norm_num [field, drive, signedWeights, isolated]

private def chain : Digraph (Fin 3) where Adj j i := j.val + 1 = i.val
private def inh (j : Fin 3) : Bool := j == 1
private noncomputable def mag (_ : Fin 3) (j : Fin 3) : ℝ := if j = 0 then 2 else 3
private noncomputable def bias : Fin 3 → ℝ := ![1, -1, 2]
private noncomputable def eqRates : Fin 3 → ℝ := ![1, 1, 0]

private theorem chain_dag : chain.IsAcyclic := by
  apply Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 3).symm)
  intro j i h
  change j.val + 1 = i.val at h
  change j.val < i.val
  omega

private theorem signed_chain_fixed : field (signedWeights chain inh mag) bias eqRates = 0 := by
  funext i
  fin_cases i <;> norm_num [field, drive, signedWeights, chain, inh, mag, bias, eqRates,
    Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]

private theorem signed_chain_attracts {x : ℝ → Fin 3 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => field (signedWeights chain inh mag) bias) (Ici 0)) :
    Filter.Tendsto x Filter.atTop (nhds eqRates) := by
  obtain ⟨_, e, he, uniq⟩ := signed_acyclic_network chain_dag inh mag
    (fun i j _ => by unfold mag; split <;> norm_num) bias
  rw [uniq _ signed_chain_fixed]
  exact he.2.2 x hx

private noncomputable def gain : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if i = 1 ∧ j = 0 then 2 else 0
private noncomputable def transient (t : ℝ) : Fin 2 → ℝ := ![exp (-t), 2 * t * exp (-t)]

private theorem gain_two_path : IsIntegralCurveOn transient (fun _ => field gain 0) (Ici 0) := by
  intro t _
  apply hasDerivWithinAt_pi.mpr
  intro i
  have he : HasDerivAt (fun s : ℝ => exp (-s)) (-exp (-t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  fin_cases i
  · simpa [field, drive, gain, transient, Fin.sum_univ_succ] using he.hasDerivWithinAt (s := Ici 0)
  · have hh := (((hasDerivAt_id' t).const_mul 2).mul he).hasDerivWithinAt (s := Ici 0)
    have hn : 0 ≤ 2 * exp (-t) := by positivity
    change HasDerivWithinAt (fun s => 2 * s * exp (-s)) (field gain 0 (transient t) 1) (Ici 0) t
    have hv : field gain 0 (transient t) 1 = 2 * 1 * exp (-t) + 2 * t * -exp (-t) := by
      simp [field, drive, gain, transient, max_eq_right hn]
      ring
    rw [hv]
    exact hh

private theorem gain_two_never_settles (t : ℝ) (ht : 0 < t) :
    transient 0 = ![1, 0] ∧ 0 < transient t 0 ∧ 0 < transient t 1 := by
  simp [transient, ht, exp_pos]

private theorem transient_tends_to_zero : Filter.Tendsto transient Filter.atTop (nhds 0) := by
  let G : Digraph (Fin 2) := ⟨fun j i => j = 0 ∧ i = 1⟩
  have hg : G.IsAcyclic := by
    apply Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 2).symm)
    rintro j i ⟨rfl, rfl⟩
    decide
  have hs (i j) (h : ¬ G.Adj j i) : gain i j = 0 := by
    simp only [G] at h
    simp [gain, and_comm, h]
  obtain ⟨e, he, uniq⟩ := acyclic_stability hg hs 0
  have hz : field gain 0 0 = 0 := by funext i; simp [field, drive]
  rw [uniq _ hz]
  exact he.2.2 _ gain_two_path

private theorem forward_iff_coordinates {V : Type*} [Fintype V] (W : Matrix V V ℝ)
    (b : V → ℝ) (x : ℝ → V → ℝ) :
    IsIntegralCurveOn x (fun _ => field W b) (Ici 0) ↔
      ∀ t ∈ Ici (0 : ℝ), ∀ i,
        HasDerivWithinAt (fun s => x s i) (field W b (x t) i) (Ici 0) t :=
  ⟨fun h t ht => hasDerivWithinAt_pi.mp (h t ht),
    fun h t ht => hasDerivWithinAt_pi.mpr (h t ht)⟩

private theorem empty_populations (G : Digraph (Fin 0)) (inh : Fin 0 → Bool)
    (w : Matrix (Fin 0) (Fin 0) ℝ) (b a : Fin 0 → ℝ) :
    let W := signedWeights G inh w
    (∃ x, x 0 = a ∧ IsIntegralCurveOn x (fun _ => field W b) (Ici 0) ∧
      ∀ y, y 0 = a → IsIntegralCurveOn y (fun _ => field W b) (Ici 0) → EqOn y x (Ici 0)) ∧
      GloballyStableEquilibrium W b 0 := by
  intro W
  obtain ⟨paths, e, he, _⟩ := signed_acyclic_network (G := G) (fun i => i.elim0) inh w
    (fun i => i.elim0) b
  obtain ⟨x, h₀, hx, _, hu⟩ := paths a
  exact ⟨⟨x, h₀, hx, hu⟩, Subsingleton.elim e 0 ▸ he⟩

end DomainsTest.Biology.Neuroscience.ThresholdLinear
