/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gene flow after a single admixture pulse

In the first-order single-pulse model, recombination moves a donor neutral allele off a
selected background before viability selection. Solving the two linear recurrences gives the
autosomal and non-pseudoautosomal X factors and the long-run autosomal factor. The result is
exact for these recurrences; it does not approximate a full diploid model with an error bound.

## References

* Ivan Juric, Simon Aeschbacher, and Graham Coop, *The Strength of Selection against
  Neanderthal Introgression*, PLOS Genetics 12 (2016), e1006340, Methods, “Model”,
  equations (1)–(3), https://doi.org/10.1371/journal.pgen.1006340. The recurrence and
  geometric-series derivation follow S1 Text, pp. 1–4, equations (2a)–(8) and (9a)–(12).
* Kelley Harris and Rasmus Nielsen, *The Genetic Cost of Neanderthal Introgression*,
  Genetics 203 (2016), 881–891, equations (1)–(2), https://doi.org/10.1534/genetics.116.186890,
  gives the related continuous-time model, which is not used here.
-/

public section

open Filter Topology

namespace Domains.Biology.PopulationGenetics.Classical.IntrogressedGeneFlow

private theorem pulse_total (p c q : ℝ) (linked escaped : ℕ → ℝ)
    (h₀ : linked 0 = p ∧ escaped 0 = 0)
    (hstep : ∀ t, linked (t + 1) = c * linked t ∧ escaped (t + 1) = escaped t + q * linked t)
    (t : ℕ) : linked t + escaped t = p * (c ^ t + q * ∑ i ∈ Finset.range t, c ^ i) := by
  have h : ∀ n, linked n = p * c ^ n ∧ escaped n = p * q * ∑ i ∈ Finset.range n, c ^ i := by
    intro n
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      rcases hstep n with ⟨hlinked, hescaped⟩
      constructor
      · rw [hlinked, ih.1, pow_succ]
        ring
      · rw [hescaped, ih.1, ih.2, Finset.sum_range_succ]
        ring
  rw [(h t).1, (h t).2]
  ring

private theorem pulse_retention_mem_Ico {q s : ℝ} (hq : q ∈ Set.Icc 0 (1 / 2))
    (hs : s ∈ Set.Ico 0 1) (h : 0 < q + s) : (1 - s) * (1 - q) ∈ Set.Ico 0 1 := by
  refine ⟨mul_nonneg (sub_nonneg.mpr hs.2.le) (by linarith [hq.2]), ?_⟩
  nlinarith [mul_nonneg hs.1 (show 0 ≤ 1 / 2 - q by linarith [hq.2]), hq.1, hs.1]

/-- **Gene flow factor after a single admixture pulse.** The pre-pulse donor is fixed for the
neutral allele $N_1$ and linked selected allele $S_1$, and the recipient for $N_2$ and $S_2$.
The pulse at generation zero places all $N_1$ copies on $S_1$, at frequency $p_0 \in [0,1]$,
with none yet on $S_2$. There is no further donor input. The first-order model tracks just
these two backgrounds for $N_1$, ignoring rare $S_1S_1$ homozygotes: recombination transfers
$q$ of the linked copies to the escaped class each generation, only the copies remaining
linked experience the viability factor $1-s$ ($0 \le s < 1$), and escaped copies are retained
without selection. The autosomal recombination fraction is $q=r\in[0,1/2]$. In the
non-pseudoautosomal X approximation, carrier females (heterozygous) and males (hemizygous)
have equal viability $1-s$; recombination is female-only at fraction $r$, and two thirds of
transmission is through females, giving $q_X=2r/3$.

At each natural-number generation $t$, the total frequency $x_t+y_t$ of $N_1$ is $p_0$ times
the factor for that chromosome. If $r=s=0$, both factors are defined to be $1$, including
when $p_0=0$; the factors are not defined by dividing by $p_0$. Otherwise $r+s>0$ and both
retention factors $c_A=(1-s)(1-r)$ and $c_X=(1-s)(1-q_X)$ are less than one. The autosomal
factor is $c_A^t+r(1-c_A^t)/(1-c_A)=(c_A^t(1-r-c_A)+r)/(1-c_A)$ and the X factor is
$(s(1-q_X)^{t+1}(1-s)^t+q_X)/(1-c_X)$. For $r+s>0$ the autosomal factor tends to
$r/(1-c_A)=r/(r+s-rs)$ as $t\to\infty$. These are exact identities in the stipulated
first-order recurrences, not assertions about full diploid dynamics.

See Juric, Aeschbacher, and Coop, *The Strength of Selection against Neanderthal
Introgression*, Methods, “Model”, equations (1)–(3), and S1 Text, equations (2a)–(8) and
(9a)–(12). -/
theorem single_pulse_gene_flow (p₀ r s : ℝ) (_hp₀ : p₀ ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 (1 / 2)) (hs : s ∈ Set.Ico 0 1)
    (linkedAutosome escapedAutosome linkedNonparX escapedNonparX : ℕ → ℝ)
    -- The single pulse introduces N₁S₁, not N₁S₂.
    (hPulseAutosome : linkedAutosome 0 = p₀ ∧ escapedAutosome 0 = 0)
    (hPulseNonparX : linkedNonparX 0 = p₀ ∧ escapedNonparX 0 = 0)
    -- No further input or homozygote terms; only the linked class pays the viability cost.
    (hFirstOrderAutosome : ∀ t,
      linkedAutosome (t + 1) = (1 - s) * (1 - r) * linkedAutosome t ∧
      escapedAutosome (t + 1) = escapedAutosome t + r * linkedAutosome t)
    (hFirstOrderNonparX : ∀ t,
      let qX := (2 / 3 : ℝ) * r -- Female transmission weight 2/3, male recombination zero.
      -- Both sexes use the same carrier viability 1 - s.
      linkedNonparX (t + 1) = (1 - s) * (1 - qX) * linkedNonparX t ∧
      escapedNonparX (t + 1) = escapedNonparX t + qX * linkedNonparX t) :
    let qX := (2 / 3 : ℝ) * r
    let cA := (1 - s) * (1 - r)
    let cX := (1 - s) * (1 - qX)
    let fA := fun t : ℕ => if r + s = 0 then 1 else cA ^ t + r * ((1 - cA ^ t) / (1 - cA))
    let fX := fun t : ℕ => if r + s = 0 then 1 else
      (s * (1 - qX) ^ (t + 1) * (1 - s) ^ t + qX) / (1 - cX)
    (∀ t, linkedAutosome t + escapedAutosome t = p₀ * fA t ∧
      linkedNonparX t + escapedNonparX t = p₀ * fX t) ∧
    (0 < r + s → cA < 1 ∧ cX < 1 ∧
      (∀ t, fA t = (cA ^ t * (1 - r - cA) + r) / (1 - cA)) ∧
      Tendsto fA atTop (𝓝 (r / (1 - cA))) ∧ r / (1 - cA) = r / (r + s - r * s)) := by
  dsimp only
  set qX : ℝ := 2 / 3 * r with hqX
  set cA : ℝ := (1 - s) * (1 - r) with hcA
  set cX : ℝ := (1 - s) * (1 - qX) with hcX
  have ha := pulse_total p₀ cA r linkedAutosome escapedAutosome hPulseAutosome hFirstOrderAutosome
  have hx := pulse_total p₀ cX qX linkedNonparX escapedNonparX hPulseNonparX hFirstOrderNonparX
  by_cases h : r + s = 0
  · have hr₀ : r = 0 := by linarith [hr.1, hs.1]
    have hs₀ : s = 0 := by linarith
    refine ⟨fun t => ?_, fun hpos => (hpos.ne' h).elim⟩
    rw [ha t, hx t]
    simp [hcA, hcX, hqX, hr₀, hs₀]
  have hpos : 0 < r + s := lt_of_le_of_ne (add_nonneg hr.1 hs.1) (Ne.symm h)
  have hq : qX ∈ Set.Icc 0 (1 / 2) := by
    rw [hqX]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hqpos : 0 < qX + s := by rw [hqX]; linarith [hs.1]
  have hA : cA ∈ Set.Ico 0 1 := pulse_retention_mem_Ico hr hs hpos
  have hX : cX ∈ Set.Ico 0 1 := pulse_retention_mem_Ico hq hs hqpos
  simp only [ite_eq_right h]
  refine ⟨fun t => ?_, fun _ => ⟨hA.2, hX.2, ?_, ?_, ?_⟩⟩
  · rw [ha t, hx t]
    simp only [Finset.range_eq_Ico, geom_sum_Ico' hA.2.ne (Nat.zero_le t),
      geom_sum_Ico' hX.2.ne (Nat.zero_le t), pow_zero]
    refine ⟨trivial, congrArg (p₀ * ·) ?_⟩
    have hden : 1 - cX ≠ 0 := sub_ne_zero.mpr hX.2.ne'
    field_simp
    rw [hcX, mul_pow, pow_succ (1 - qX)]
    ring
  · intro t
    have hden : 1 - cA ≠ 0 := sub_ne_zero.mpr hA.2.ne'
    field_simp
    ring
  · have hpows : Tendsto (fun t : ℕ => cA ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hA.1 hA.2
    have hescape : Tendsto (fun t : ℕ => r * ((1 - cA ^ t) / (1 - cA))) atTop
        (𝓝 (r * ((1 - 0) / (1 - cA)))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub hpows).div_const (1 - cA))
    simpa only [zero_add, sub_zero, div_eq_mul_inv, mul_one, one_mul] using hpows.add hescape
  · congr 1
    rw [hcA]
    ring

end Domains.Biology.PopulationGenetics.Classical.IntrogressedGeneFlow
