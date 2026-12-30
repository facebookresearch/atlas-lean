/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.InfiniteEscape
public import MathlibExt.Probability.Percolation.SharpnessFromInputs
import Mathlib.Tactic.Positivity

/-! # The supercritical mean-field inequality from the finite-size threshold -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory Filter Set Topology
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **A certificate bounds the finite-size threshold.** A finite set containing $o$ of flux
strictly below one at $p$ certifies $p\le\widetilde p_c(o)$.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem le_fluxThreshold_of_witness {o : V} (p : ℝ≥0) (hp : p ≤ 1) (S : Finset V) (ho : o ∈ S)
    (hφ : boundaryFlux G p hp o S < 1) : (p : ℝ) ≤ fluxThreshold G o := by
  unfold fluxThreshold
  apply le_csSup
  · exact ⟨1, fun _ ⟨_, h, _⟩ => h⟩
  · exact ⟨p.2, hp, S, ho, hφ⟩

/-- **The finite-size threshold is positive.** In a locally finite graph a singleton root has
flux below $1$ at some strictly positive density.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem fluxThreshold_pos (o : V) : 0 < fluxThreshold G o := by
  classical
  let S := ({o} : Finset V)
  let C := (boundaryPairs G S).card
  let p : ℝ≥0 := 1 / ((C : ℝ≥0) + 1)
  have hp₀ : 0 < p := by positivity
  have hp : p ≤ 1 := by
    change 1 / ((C : ℝ≥0) + 1) ≤ 1
    rw [div_le_one (by positivity)]; exact le_add_of_nonneg_left zero_le
  have hφ : boundaryFlux G p hp o S < 1 := by
    calc boundaryFlux G p hp o S ≤ ∑ _e ∈ boundaryPairs G S, (1 : ℝ) * p :=
           Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right measureReal_le_one p.2
         _ = (C : ℝ) / (C + 1) := by simp [p, nsmul_eq_mul, C, div_eq_mul_inv]
         _ < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
  exact (show (0 : ℝ) < p from hp₀).trans_le
    (le_fluxThreshold_of_witness G p hp S (Finset.mem_singleton_self _) hφ)

/-- **Finite-volume mean-field bound.** In a countable locally finite graph at any bond density
strictly between the finite-size threshold and one, the escape probability from $o$ out of
any finite volume is at least $(p-\widetilde p_c)/(p(1-\widetilde p_c))$.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem meanField_escape [Countable V] (L : Finset V) (o : V) (p : ℝ)
    (ha : fluxThreshold G o < p) (hp : p < 1) :
    (p - fluxThreshold G o) / (p * (1 - fluxThreshold G o)) ≤ escapePoly G L o p := by
  classical
  let a := fluxThreshold G o
  have ha₀ := fluxThreshold_pos G o
  let F := escapeWindow G L
  let A := windowEscape G F L o
  have hdiff : Differentiable ℝ (escapePoly G L o) :=
    fun x => (hasDerivAt_prob (ih_section A F) x).differentiableAt
  refine StatMech.Percolation.gronwall_dct _ (deriv (escapePoly G L o)) a p ha₀ ha hp
    hdiff.continuous.continuousOn ?_ (fun t _ => (hdiff t).hasDerivAt) ?_
  · have ha₁ : (⟨a, ha₀.le⟩ : ℝ≥0) ≤ 1 := le_of_lt (ha.trans hp)
    exact measureReal_nonneg.trans_eq (escapePoly_eq G L o ⟨a, ha₀.le⟩ ha₁).symm
  · intro t ht
    let q : ℝ≥0 := ⟨t, (ha₀.trans ht.1).le⟩
    have hq : q ≤ 1 := (ht.2.trans hp).le
    apply escape_deriv_ge G L o q hq (ha₀.trans ht.1) (ht.2.trans hp)
    intro S _ ho
    exact le_of_not_gt (fun h => ht.1.not_ge (le_fluxThreshold_of_witness G q hq S ho h))

/-- **Infinite-volume mean-field bound at the finite-size threshold.** On a countable locally
finite graph, a density $\widetilde p_c(o)<p<1$ gives root survival probability at least
$(p-\widetilde p_c(o))/(p(1-\widetilde p_c(o)))$.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem meanField_at_fluxThreshold [Countable V] (o : V) (p : ℝ≥0) (hp : (p : ℝ) < 1)
    (ha : fluxThreshold G o < p) :
    ((p : ℝ) - fluxThreshold G o) / (p * (1 - fluxThreshold G o)) ≤ rootSurvival G p hp.le o := by
  exact ge_of_tendsto (tendsto_escapePoly G p hp.le o)
    (Eventually.of_forall fun L => meanField_escape G L o p ha hp)

end MathlibExt.Probability.PercolationLocality
