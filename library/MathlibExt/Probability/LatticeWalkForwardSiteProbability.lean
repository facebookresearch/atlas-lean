/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChainChapmanKolmogorov

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainChapmanKolmogorov

/-!
# Forward site probability of a lattice walk with possible holding

Proves the one-step forward recurrence (Kolmogorov forward equation) for a lazy nearest-neighbor
Markov walk on `ℤ` using the forward Chapman–Kolmogorov identity
`IsMarkovChain.map_eq_bind_pow`.

## Main results

* `WantedExt.Probability.LatticeWalkForwardSiteProbabilityWanted.forward_site_probability`:
  the one-step update `p (m + 1) n = qR * p m (n - 1) + (1 - qL - qR) * p m n + qL * p m (n + 1)`.

## Implementation notes

The binders `h`, `_hh : 0 < h`, `τ`, `_hτ : 0 < τ`, `_hqL : 0 ≤ qL`, `_hqR : 0 ≤ qR`, and
`_hqq : qL + qR ≤ 1` are retained to match the original wanted theorem signature verbatim and
are not used in the proof. The namespace
`WantedExt.Probability.LatticeWalkForwardSiteProbabilityWanted` is likewise preserved verbatim.

## References

* [V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, Appendix 3.A,
  forward update (3.A.1), p. 114][ivrii2026pde]
-/

namespace WantedExt.Probability.LatticeWalkForwardSiteProbabilityWanted

/-- **Forward site probability of a lattice walk with possible holding.** Consider the Markov walk
on the lattice $h\mathbb{Z}$ with spacing $h > 0$ and time step $\tau > 0$: from each site the
walk moves one step left with probability $q_L$, one step right with probability $q_R$, and
otherwise stays where it is, where $q_L, q_R \ge 0$ and $q_L + q_R \le 1$. Sites are indexed by
integers $n$, with site $n$ at position $nh$, and $p_n^m$ is the probability of being at site
$nh$ after $m$ steps. Then, for every $m$ and $n$,
$$p_n^{m+1} = q_R p_{n-1}^m + (1 - q_L - q_R) p_n^m + q_L p_{n+1}^m.$$ The conditions $h>0$,
$\tau>0$, $q_L,q_R\ge0$ and $q_L+q_R\le1$ are the source's setting; the specification does not use
them.

Source: [V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, Appendix 3.A,
forward update (3.A.1), p. 114][ivrii2026pde]. Unused binders retained verbatim from the wanted
statement: `h`, `_hh`, `τ`, `_hτ`, `_hqL`, `_hqR`, and `_hqq`. -/
theorem forward_site_probability
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℕ → Ω → ℤ) (ℱ : Filtration ℕ mΩ) (κ : Kernel ℤ ℤ) [IsMarkovKernel κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : ℝ) (_hh : 0 < h) (τ : ℝ) (_hτ : 0 < τ)
    (qL qR : ℝ) (_hqL : 0 ≤ qL) (_hqR : 0 ≤ qR) (_hqq : qL + qR ≤ 1)
    (hMC : IsMarkovChain X ℱ κ μ)
    (hkernel : ∀ i j : ℤ, (κ i {j}).toReal =
      if j = i - 1 then qL
      else if j = i then 1 - qL - qR
      else if j = i + 1 then qR else 0) :
    let p : ℕ → ℤ → ℝ := fun m n => ((μ.map (X m)) {n}).toReal
    ∀ (m : ℕ) (n : ℤ),
      p (m + 1) n = qR * p m (n - 1) + (1 - qL - qR) * p m n + qL * p m (n + 1) := by
  intro p m n
  have hlaw : μ.map (X (m + 1)) = (μ.map (X m)).bind (fun x => κ x) := by
    have hck := hMC.map_eq_bind_pow m 1
    simpa [pow_one] using hck
  have hmeas_n : MeasurableSet ({n} : Set ℤ) := measurableSet_singleton n
  have hbind : (μ.map (X (m + 1))) {n} = ∫⁻ i : ℤ, κ i {n} ∂(μ.map (X m)) := by
    rw [hlaw, Measure.bind_apply hmeas_n (Kernel.aemeasurable κ)]
  have hlin : ∫⁻ i : ℤ, κ i {n} ∂(μ.map (X m)) =
      ∑' i : ℤ, κ i {n} * (μ.map (X m)) {i} :=
    lintegral_countable' (fun i => κ i {n})
  have hzero : ∀ i : ℤ, i ∉ ({n - 1, n, n + 1} : Finset ℤ) → κ i {n} = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have h1 : n ≠ i - 1 := by omega
    have h2 : n ≠ i := by omega
    have h3 : n ≠ i + 1 := by omega
    have htr : (κ i {n}).toReal = 0 := by
      simp [hkernel i n, h1, h2, h3]
    exact (ENNReal.toReal_eq_zero_iff (κ i {n})).mp htr |>.resolve_right (measure_ne_top _ _)
  have htsum : (∑' i : ℤ, κ i {n} * (μ.map (X m)) {i}) =
      ∑ i ∈ ({n - 1, n, n + 1} : Finset ℤ), κ i {n} * (μ.map (X m)) {i} := by
    refine tsum_eq_sum fun i hi => ?_
    rw [hzero i hi, zero_mul]
  have hne1 : n - 1 ≠ n := by omega
  have hne2 : n - 1 ≠ n + 1 := by omega
  have hne3 : n ≠ n + 1 := by omega
  have hsum : (∑ i ∈ ({n - 1, n, n + 1} : Finset ℤ), κ i {n} * (μ.map (X m)) {i}) =
      κ (n - 1) {n} * (μ.map (X m)) {n - 1} +
      κ n {n} * (μ.map (X m)) {n} +
      κ (n + 1) {n} * (μ.map (X m)) {n + 1} := by
    simp [Finset.sum_insert, hne1, hne2, hne3, add_assoc]
  have hfin_k : ∀ i : ℤ, κ i {n} ≠ ⊤ := fun i => measure_ne_top _ _
  have hfin_p : ∀ i : ℤ, (μ.map (X m)) {i} ≠ ⊤ := fun i => measure_ne_top _ _
  have htoReal : p (m + 1) n =
      (κ (n - 1) {n}).toReal * p m (n - 1) +
      (κ n {n}).toReal * p m n +
      (κ (n + 1) {n}).toReal * p m (n + 1) := by
    change ((μ.map (X (m + 1))) {n}).toReal = _
    rw [hbind, hlin, htsum, hsum]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
          ⟨ENNReal.mul_ne_top (hfin_k _) (hfin_p _),
           ENNReal.mul_ne_top (hfin_k _) (hfin_p _)⟩)
        (ENNReal.mul_ne_top (hfin_k _) (hfin_p _))]
    rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top (hfin_k _) (hfin_p _))
        (ENNReal.mul_ne_top (hfin_k _) (hfin_p _))]
    simp only [ENNReal.toReal_mul, p]
  have hkL : (κ (n - 1) {n}).toReal = qR := by
    have h1 : n ≠ n - 1 - 1 := by omega
    have h2 : n ≠ n - 1 := by omega
    have h3 : n = n - 1 + 1 := by omega
    rw [hkernel (n - 1) n, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  have hkC : (κ n {n}).toReal = 1 - qL - qR := by
    have h1 : n ≠ n - 1 := by omega
    rw [hkernel n n, ite_eq_right h1, ite_eq_left rfl]
  have hkR : (κ (n + 1) {n}).toReal = qL := by
    have h1 : n = n + 1 - 1 := by omega
    rw [hkernel (n + 1) n, ite_eq_left h1]
  rw [htoReal, hkL, hkC, hkR]

end WantedExt.Probability.LatticeWalkForwardSiteProbabilityWanted
