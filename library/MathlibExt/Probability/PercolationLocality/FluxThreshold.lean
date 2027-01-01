/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.FluxIsomorphism
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # The finite-size subcritical threshold and the frozen percolation threshold -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation MeasureTheory Filter
open scoped NNReal ENNReal

variable {V : Type*} (G : SimpleGraph V)

/-- **Finite clusters from finite susceptibility.** On a countable graph, if the two-point
function at $o$ is summable, the cluster at $o$ is almost surely finite.

Source: Local proof for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion, *A
new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*
(§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding result. -/
theorem ae_finite_of_summable [Countable V] (p : ℝ≥0) (hp : p ≤ 1) (o : V)
    (hs : Summable (twoPoint G p hp o)) :
    ∀ᵐ ω ∂(gbernoulliLaw (V := V) (p : ℝ) p.2 hp), (gcluster G ω o).Finite := by
  let μ := StatMech.bernoulliProductMeasure (E := Sym2 V) p hp
  let E (y : V) := {ω | y ∈ gcluster G ω o}
  have hf (y : V) : ENNReal.ofReal (twoPoint G p hp o y) = μ (E y) :=
    ENNReal.ofReal_toReal (measure_ne_top μ _)
  have h := hs.tsum_ofReal_ne_top
  simp only [hf] at h
  exact ae_finite_setOfPred_mem (s := E) h

/-- **A flux certificate rules out percolation.** At a density with a finite set $S$ of subunit
flux on a countable locally finite vertex-transitive graph, the event that *some* cluster is
infinite has zero probability.

Source: Local proof for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion, *A
new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*
(§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding result. -/
theorem no_infinite_cluster_of_flux [Countable V] [G.LocallyFinite] (ht : G.IsVertexTransitive)
    (p : ℝ≥0) (hp : p ≤ 1) {o : V} (S : Finset V) (ho : o ∈ S) (hφ : boundaryFlux G p hp o S < 1) :
    gbernoulliLaw (p : ℝ) p.2 hp {ω | ∃ x : V, (gcluster G ω x).Infinite} = 0 := by
  have hroot (x : V) : ∀ᵐ ω ∂(gbernoulliLaw (V := V) (p : ℝ) p.2 hp), (gcluster G ω x).Finite := by
    obtain ⟨e, he⟩ := ht o x
    subst x
    apply ae_finite_of_summable G p hp
    apply summable_twoPoint_of_flux_lt_one ht p hp (S.map e.toEquiv.toEmbedding)
      (Finset.mem_map_of_mem _ ho)
    exact (boundaryFlux_iso e p hp o S).symm.trans_lt hφ
  have h := ae_iff.mp (ae_all_iff.mpr hroot)
  simpa only [Set.Infinite, not_forall] using h

/-- **Subcritical certificate for the critical probability.** On a countable locally finite
vertex-transitive graph, if a finite set containing $o$ has flux below one at density $p$,
then $p\le p_c(G)$ for the threshold defined by existence of an infinite cluster.

Source: Local proof for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion, *A
new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*
(§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding result. -/
theorem le_criticalProb_of_flux_lt_one [Countable V] [G.LocallyFinite] (ht : G.IsVertexTransitive)
    (p : ℝ≥0) (hp : p ≤ 1) {o : V} (S : Finset V) (ho : o ∈ S) (hφ : boundaryFlux G p hp o S < 1) :
    (p : ℝ) ≤ criticalProb G := by
  apply le_csInf ⟨1, Set.mem_insert _ _⟩
  intro q hq
  rcases Set.mem_insert_iff.mp hq with rfl | ⟨hq₀, hq₁, hpositive⟩
  · exact hp
  · by_contra! hlt
    let t : ℝ≥0 := ⟨q, hq₀⟩
    have ht₁ : t ≤ 1 := hq₁
    have hsmall := (boundaryFlux_mono G ht₁ hp (show t ≤ p from hlt.le) o S).trans_lt hφ
    exact hpositive.ne' (no_infinite_cluster_of_flux G ht t ht₁ S ho hsmall)

/-- **Finite-size threshold.** The supremum of densities in $[0,1]$ at which some finite set
containing $o$ has flux strictly below one.

Source: Local definition for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion,
*A new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising
model* (§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding
result. -/
noncomputable def fluxThreshold [G.LocallyFinite] (o : V) : ℝ :=
  sSup {q : ℝ | ∃ h₀ : 0 ≤ q, ∃ h₁ : (⟨q, h₀⟩ : ℝ≥0) ≤ 1, ∃ S : Finset V,
    o ∈ S ∧ boundaryFlux G ⟨q, h₀⟩ h₁ o S < 1}

/-- **Certificate below the finite-size threshold.** On a countable locally finite graph, every
density strictly below the finite-size threshold has a finite witness $S$ with flux
$\varphi_p(S)<1$.

Source: Local proof for the finite-set flux criterion; see [H. Duminil-Copin and V. Tassion, *A
new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*
(§1.1, equations (1.1)–(1.2))][DuminilCopinTassion2016Sharpness] for the surrounding result. -/
theorem exists_flux_lt_one_of_lt_threshold [Countable V] [G.LocallyFinite] (o : V)
    (p : ℝ≥0) (hp : p ≤ 1) (hlt : (p : ℝ) < fluxThreshold G o) :
    ∃ S : Finset V, o ∈ S ∧ boundaryFlux G p hp o S < 1 := by
  have hzero : ∃ (h₀ : 0 ≤ (0 : ℝ)) (h₁ : (⟨0, h₀⟩ : ℝ≥0) ≤ 1) (S : Finset V),
      o ∈ S ∧ boundaryFlux G ⟨0, h₀⟩ h₁ o S < 1 :=
    ⟨le_rfl, zero_le_one, {o}, Finset.mem_singleton_self _, by
      change boundaryFlux G 0 zero_le_one o {o} < 1
      simp [boundaryFlux]⟩
  obtain ⟨q, ⟨hq₀, hq₁, S, ho, hs⟩, hpq⟩ := exists_lt_of_lt_csSup (s := {q : ℝ |
    ∃ h₀ : 0 ≤ q, ∃ h₁ : (⟨q, h₀⟩ : ℝ≥0) ≤ 1, ∃ S : Finset V,
      o ∈ S ∧ boundaryFlux G ⟨q, h₀⟩ h₁ o S < 1}) ⟨0, hzero⟩ hlt
  exact ⟨S, ho, (boundaryFlux_mono G hp hq₁ hpq.le o S).trans_lt hs⟩

end MathlibExt.Probability.PercolationLocality
