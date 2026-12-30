/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.FirstExitBK

/-! # The finite-window first-exit probability inequality -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory
open scoped NNReal

/-- **Single-coordinate marginal.** The probability that a given coordinate of a Bernoulli
product configuration is open equals the density $p$.

Source: Local proof for the first-exit argument for finite susceptibility; see [H. Duminil-Copin
and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation
and the Ising model* (§1.4, Lemma 1.5)][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
theorem open_coordinate_prob {E : Type*} (p : ℝ≥0) (hp : p ≤ 1) (e : E) :
    (bernoulliProductMeasure (E := E) p hp).real {ω | ω e = true} = p := by
  let μ := bernoulliProductMeasure (E := E) p hp
  have hev : μ.map (fun ω => ω e) = StatMech.bernoulliMeasure p hp :=
    Measure.infinitePi_map_eval (fun _ : E => StatMech.bernoulliMeasure p hp) e
  have hmeas : Measurable (fun ω : ConfigSpace E => ω e) := measurable_pi_apply e
  calc μ.real {ω | ω e = true} = (μ.map (fun ω => ω e)).real {true} := by
         rw [Measure.real, Measure.real, Measure.map_apply hmeas (measurableSet_singleton true)]
         rfl
       _ = p := by
         rw [hev]
         exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
           (measurableSet_singleton true) rfl (by simp)

/-- **First-exit probability bound.** On a countable locally finite graph, if $o\in S$ and
$t\notin S$, the probability of connecting $o$ to $t$ in a finite edge window is at most
the sum over edges leaving $S$ of three factors: the connection probability inside $S$ to
the tail, the bond density, and the window connection probability from the head to $t$.

Source: Finite-window form of [H. Duminil-Copin and V. Tassion, *A new proof of the sharpness of
the phase transition for Bernoulli percolation and the Ising model* (§1.4, Lemma
1.5)][DuminilCopinTassion2016Sharpness], proved here for independent bonds. -/
theorem first_exit_windowProb {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (p : ℝ≥0) (hp : p ≤ 1) (F : Finset (Sym2 V)) (S : Finset V) {o t : V} (ho : o ∈ S)
    (ht : t ∉ S) : windowProb G p hp F o t ≤ ∑ e ∈ boundaryPairs G S,
      (windowProb G p hp S.sym2 o e.1 * p) * windowProb G p hp F e.2 t := by
  classical
  let B := boundaryPairs G S
  let D := (S.sym2 ∪ F) ∪ B.image (fun e => s(e.1, e.2))
  let P (e : V × V) := windowConnection G S.sym2 o e.1
  let Q (e : V × V) := {ω : Sym2 V → Bool | ω s(e.1, e.2) = true}
  let R (e : V × V) := windowConnection G F e.2 t
  have hq (e : V × V) (he : e ∈ B) : StatMech.DependsOn (Q e) (D : Set (Sym2 V)) := by
    intro ω η h
    have heD : s(e.1,e.2) ∈ D := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    exact (congrArg (· = true) (h _ heD)).symm.to_iff
  have hqu (e : V × V) : IsIncreasing (Q e) := by
    intro ω η h he
    have he' := h s(e.1,e.2)
    change ω s(e.1,e.2) = true at he
    rw [he] at he'
    exact le_antisymm (Bool.le_true _) he'
  have h := ibk_criterion_of_finite_dependsOn hp B P Q R D
    (fun e _ => (windowConnection_dependsOn G _ o e.1).mono
      (fun _ he => Finset.mem_union_left _ (Finset.mem_union_left _ he))) hq
    (fun e _ => (windowConnection_dependsOn G _ e.2 t).mono
      (fun _ he => Finset.mem_union_left _ (Finset.mem_union_right _ he)))
    (fun e _ => windowConnection_increasing G _ o e.1) (fun e _ => hqu e)
    (fun e _ => windowConnection_increasing G _ e.2 t) (first_exit_disjoint G F S ho ht)
  simpa only [windowProb, P, Q, R, open_coordinate_prob] using h

end MathlibExt.Probability.PercolationLocality
