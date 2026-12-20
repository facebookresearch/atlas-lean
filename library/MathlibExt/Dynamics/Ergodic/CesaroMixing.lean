/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.KingmanSigned.BirkhoffPointwise
import Mathlib.Dynamics.BirkhoffSum.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.TFAE
import MathlibExt.Dynamics.Ergodic.ErgodicStructure
import MathlibExt.Probability.BirkhoffErgodicL1

/-!
# Ergodicity as Cesàro mixing of events

Let `T` be a measurable map that preserves a probability measure `μ`. Then `T` is ergodic exactly
when, for all measurable sets `A` and `B`, the averages `(1/n) ∑_{k<n} μ(T^{-k} A ∩ B)` tend to
`μ(A) μ(B)`, and also exactly when this holds in the case `B = A`.

## Main results

* `MathlibExt.Dynamics.Ergodic.tfae_cesaro_mixing`: the equivalence of these three conditions, with
  ergodicity stated as the triviality of the measurable `T`-invariant sets.

## Implementation notes

For `1 ⇒ 2`, the condition on invariant sets makes `T` ergodic in the sense of Mathlib's `Ergodic`
(`StatMech.ErgodicStructure.ergodic_iff_invariantsTrivial`). The average in `2` is the integral
over `B` of the `n`-th Birkhoff average of the indicator function of `A`, and these Birkhoff
averages converge in `L¹(μ)` to the constant `μ(A)`
(`MathlibExt.Probability.BirkhoffErgodicL1.birkhoff_ergodic_theorem_L1`), so their integrals over
`B` tend to `μ(A) μ(B)`. `2 ⇒ 3` is the case `B = A`. For `3 ⇒ 1`, an invariant set `A` is invariant
under every iterate of `T` (`StatMech.BirkhoffAE.IsInvariantSet.iterate`), so every term of the
average in `3` equals `μ(A)`, and `μ(A) = μ(A)²` follows.

The measures of sets enter the averages as real numbers (`MeasureTheory.Measure.real`), which loses
nothing for a probability measure.

## References

* [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et
  différentiables* (not read; unverified)][paulin2026ergodic]
-/

@[expose] public section

open MeasureTheory Filter Finset StatMech.BirkhoffAE
open scoped Topology

namespace MathlibExt.Dynamics.Ergodic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- **Ergodicity as Cesàro mixing of events.** Let $(X, \mathcal{B}, \mu)$ be a probability space
and $T : X \to X$ a measurable map that preserves $\mu$. The following are equivalent.

1. $T$ is ergodic: every $A \in \mathcal{B}$ that is invariant under $T$, that is, with
   $x \in A \iff T x \in A$ for every $x \in X$ (equivalently $T^{-1}A = A$), has $\mu(A) = 0$ or
   $\mu(A) = 1$.
2. For all $A, B \in \mathcal{B}$,
   $$\lim_{n \to \infty} \frac{1}{n} \sum_{k=0}^{n-1} \mu(T^{-k}A \cap B) = \mu(A)\,\mu(B).$$
3. For every $A \in \mathcal{B}$,
   $$\lim_{n \to \infty} \frac{1}{n} \sum_{k=0}^{n-1} \mu(T^{-k}A \cap A) = \mu(A)^2.$$

Here $T^{-k}A$ is the preimage of $A$ under the $k$-th iterate of $T$, and the measures of sets are
real numbers.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et
différentiables* (§2.1, p. 39; exercise E.13, assertions (1), (4) and (5), p. 66; its solution,
pp. 71–72) (not read; unverified)][paulin2026ergodic]. -/
theorem tfae_cesaro_mixing [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    List.TFAE [
      ∀ A : Set α, MeasurableSet A → IsInvariantSet T A → μ A = 0 ∨ μ A = 1,
      ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
        Tendsto (fun n : ℕ => (∑ k ∈ range n, μ.real (T^[k] ⁻¹' A ∩ B)) / n) atTop
          (𝓝 (μ.real A * μ.real B)),
      ∀ A : Set α, MeasurableSet A →
        Tendsto (fun n : ℕ => (∑ k ∈ range n, μ.real (T^[k] ⁻¹' A ∩ A)) / n) atTop
          (𝓝 (μ.real A ^ 2))] := by
  tfae_have 1 → 2 := by
    intro h A B hA hB
    -- Under `1`, `T` is ergodic in the sense of Mathlib's `Ergodic`.
    have hE : Ergodic T μ :=
      StatMech.ErgodicStructure.ergodic_iff_invariantsTrivial.2 ⟨hT, fun S hS => by
        obtain ⟨hSm, hST⟩ := MeasurableSpace.measurableSet_invariants.1 hS
        exact h S hSm (isInvariantSet_iff_preimage_eq.2 hST)⟩
    set g : α → ℝ := A.indicator 1 with hg
    have hgi : Integrable g μ := (integrable_const (1 : ℝ)).indicator hA
    have hint : ∫ y, g y ∂μ = μ.real A := integral_indicator_one hA
    have hL1 := MathlibExt.Probability.BirkhoffErgodicL1.birkhoff_ergodic_theorem_L1 hE hgi
    rw [hint] at hL1
    -- The averages in `2` are the integrals over `B` of the Birkhoff averages of `g`.
    have hk : ∀ k, ∫ x in B, g (T^[k] x) ∂μ = μ.real (T^[k] ⁻¹' A ∩ B) := by
      intro k
      have hAk : MeasurableSet (T^[k] ⁻¹' A) := (hT.measurable.iterate k) hA
      have hfun : (fun x => g (T^[k] x)) = (T^[k] ⁻¹' A).indicator 1 := by
        funext x
        rw [hg]
        by_cases hx : T^[k] x ∈ A
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ T^[k] ⁻¹' A from hx)]
          rfl
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ T^[k] ⁻¹' A from hx)]
      rw [hfun, integral_indicator_one hAk, measureReal_restrict_apply hAk]
    have hrepr : ∀ n : ℕ, (∑ k ∈ range n, μ.real (T^[k] ⁻¹' A ∩ B)) / n
        = ∫ x in B, birkhoffAverage ℝ T g n x ∂μ := by
      intro n
      have hint_k : ∀ k ∈ range n, Integrable (fun x => g (T^[k] x)) (μ.restrict B) :=
        fun k _ => ((hT.iterate k).integrable_comp_of_integrable hgi).restrict
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      rw [integral_const_mul, integral_finsetSum _ hint_k]
      simp only [hk]
      rw [div_eq_inv_mul]
    simp only [hrepr]
    -- Their distance to `μ(A) μ(B)` is at most the `L¹` distance from the Birkhoff average to
    -- the constant `μ(A)`.
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hL1
    have hai : Integrable (birkhoffAverage ℝ T g n) μ := integrable_birkhoffAverage hT hgi
    calc ‖∫ x in B, birkhoffAverage ℝ T g n x ∂μ - μ.real A * μ.real B‖
        = ‖∫ x in B, (birkhoffAverage ℝ T g n x - μ.real A) ∂μ‖ := by
          rw [integral_sub hai.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
            mul_comm (μ.real B)]
      _ ≤ ∫ x in B, ‖birkhoffAverage ℝ T g n x - μ.real A‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖birkhoffAverage ℝ T g n x - μ.real A‖ ∂μ :=
          setIntegral_le_integral (hai.sub (integrable_const _)).norm
            (Eventually.of_forall fun _ => norm_nonneg _)
  tfae_have 2 → 3 := by
    intro h A hA
    rw [sq]
    exact h A A hA hA
  tfae_have 3 → 1 := by
    intro h A hA hinv
    -- Every term of the average in `3` equals `μ(A)`, so `μ(A) = μ(A)²`.
    have hpre : ∀ k, T^[k] ⁻¹' A = A := fun k => Set.ext fun x => (hinv.iterate k x).symm
    have h3 := h A hA
    simp only [hpre, Set.inter_self, sum_const, card_range, nsmul_eq_mul] at h3
    have hconst : Tendsto (fun n : ℕ => (n : ℝ) * μ.real A / n) atTop (𝓝 (μ.real A)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp
    have heq : μ.real A = μ.real A ^ 2 := tendsto_nhds_unique hconst h3
    have hprod : μ.real A * (μ.real A - 1) = 0 := by rw [mul_sub, mul_one, ← sq, ← heq, sub_self]
    rcases mul_eq_zero.1 hprod with h0 | h1
    · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top μ A)).1 h0)
    · right
      have hreal : μ.real A = 1 := by linarith
      rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at hreal
  tfae_finish

end MathlibExt.Dynamics.Ergodic

end
