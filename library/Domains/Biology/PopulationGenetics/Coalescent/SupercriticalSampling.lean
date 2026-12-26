/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.Cannings
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The supercritical sampling model

In each generation, the `N` individuals of a haploid population independently produce numbers
`X_1, …, X_N` of *potential offspring*, i.i.d. with a law `p` on `ℕ` (`offspringLaw p N`), and
`S_N = X_1 + ⋯ + X_N`. If `S_N ≥ N`, then `N` of the potential offspring, sampled uniformly at
random without replacement, form the next generation and the others perish (Schweinsberg 2003,
Section 1.3). If `S_N < N`, the population is unchanged over the generation (Eldon 2026,
Definition 2.8). Schweinsberg leaves the family sizes arbitrary in that case (p. 113, after
Eq. (10)): when `E X_1 > 1`, the event `S_N ≤ N` has probability at most `A ^ N` for some
`A < 1` (his Lemma 5), and the choice does not affect his limit theorems.

As a Cannings model (`Cannings.CanningsModel`), one generation is the law of the parent map
`f : Fin N → Fin N`, child `c` descending from parent `f c`, with the children listed in
uniformly random order. Given the potential offspring numbers `x`, with `S = ∑ i, x i ≥ N`, the
children are an ordered sample of `N` distinct potential offspring, uniform among the
`(S)_N = S (S - 1) ⋯ (S - N + 1)` such samples, and exactly `∏_i (x_i)_{ν_i}` of these samples
give the parent map `f`, where `ν_i = #{c | f c = i}` (`CanningsModel.offspring f i`) and `(x)_m`
is the falling factorial (`Nat.descFactorial`). So given `x` the parent map is `f` with
probability `∏_i (x_i)_{ν_i} / (S)_N` (`sampleWeight`). When `S < N` every individual is its
own parent, so with the children in uniformly random order the parent map is a uniformly random
bijection, each with probability `1 / N!`. The weights sum to `1` (`sum_sampleWeight`) by the
falling-factorial multinomial theorem `∑_g ∏_i (x_i)_{#g⁻¹(i)} = (∑_i x_i)_m`, the sum over the
maps `g : Fin m → Fin N`.

The model `supercriticalSampling p N` averages the weights over `offspringLaw p N`:
the parent map `f` has probability `∑' x, (∏ i, p (x i)) * sampleWeight x f`
(`supercriticalSampling_law_apply`). It is exchangeable in the children because the weights
depend on `f` only through the offspring numbers (`sampleWeight_comp_perm`), and in the parents
because the potential offspring numbers are i.i.d. (`sampleWeight_perm_comp`,
`offspringLaw_apply_comp_perm`).

## Main definitions

* `SupercriticalSampling.offspringLaw p N`: the law of the potential offspring numbers.
* `SupercriticalSampling.sampleWeight x f`: the probability of the parent map `f` given the
  potential offspring numbers `x`.
* `SupercriticalSampling.supercriticalSampling p N`: the model, as a Cannings model.

## References

* J. Schweinsberg, "Coalescent processes obtained from supercritical Galton–Watson processes",
  Stochastic Process. Appl. 106 (2003), 107–139, Section 1.3 and Lemma 5.
* B. Eldon, "Gene genealogies in haploid populations evolving according to sweepstakes
  reproduction", Bull. Math. Biol. 88 (2026), article 166; Definition 2.8 in the preprint
  arXiv:2601.09537v2.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.Coalescent.SupercriticalSampling

open MathlibExt.Biology.PopulationGenetics.Coalescent.Cannings
open MathlibExt.Biology.PopulationGenetics.Coalescent.Cannings.CanningsModel

variable {N : ℕ}

/-- **The potential offspring numbers** `(X_1, …, X_N)` of the `N` individuals of a generation:
i.i.d. with law `p`. It is the product measure, so the probability of `x` is `∏ i, p (x i)`
(`offspringLaw_apply`). -/
noncomputable def offspringLaw (p : PMF ℕ) (N : ℕ) : PMF (Fin N → ℕ) :=
  (Measure.pi fun _ : Fin N => p.toMeasure).toPMF

-- The probability of the potential offspring numbers `x` is `∏ i, p (x i)`.
theorem offspringLaw_apply (p : PMF ℕ) (N : ℕ) (x : Fin N → ℕ) :
    offspringLaw p N x = ∏ i, p (x i) := by
  rw [offspringLaw, Measure.toPMF_apply, ← Set.univ_pi_singleton, Measure.pi_pi]
  exact prod_congr rfl fun i _ => p.toMeasure_apply_singleton _ (measurableSet_singleton _)

-- Relabeling the individuals does not change the law of the potential offspring numbers.
theorem offspringLaw_apply_comp_perm (p : PMF ℕ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℕ) :
    offspringLaw p N (x ∘ σ) = offspringLaw p N x := by
  rw [offspringLaw_apply, offspringLaw_apply]
  exact Equiv.prod_comp σ fun i => p (x i)

/-- The number of children `c` of a sample of `m + 1` with `g c = i`, for the first child `j`
and the others `h`. -/
private lemma card_filter_cons {m : ℕ} (j : Fin N) (h : Fin m → Fin N) (i : Fin N) :
    #{c : Fin (m + 1) | (Fin.cons j h : Fin (m + 1) → Fin N) c = i} =
      #{c : Fin m | h c = i} + if j = i then 1 else 0 := by
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact add_comm _ _

/-- **The falling-factorial multinomial theorem.** For numbers `x : Fin N → ℕ` and `m : ℕ`,
`∑_{g : Fin m → Fin N} ∏_i (x_i)_{#g⁻¹(i)} = (∑_i x_i)_m`, with `(x)_k` the falling factorial
`Nat.descFactorial`. Both sides count the ordered samples of `m` distinct elements of a disjoint
union of sets of sizes `x_i`; on the left, by the set `g c` that the `c`-th element comes from. -/
private theorem sum_prod_descFactorial (x : Fin N → ℕ) (m : ℕ) :
    ∑ g : Fin m → Fin N, ∏ i, (x i).descFactorial #{c | g c = i} =
      (∑ i, x i).descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- Split a map on `Fin (m + 1)` into its first value `j` and the others `h`.
    have hsplit : ∀ F : (Fin (m + 1) → Fin N) → ℕ,
        ∑ g, F g = ∑ j, ∑ h : Fin m → Fin N, F (Fin.cons j h) := fun F => by
      rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin N).sum_comp, Fintype.sum_prod_type]
      rfl
    rw [hsplit]
    simp only [card_filter_cons]
    -- Adding the first child, from the set `j`, multiplies by `x j - #h⁻¹(j)`.
    have hstep : ∀ (j : Fin N) (h : Fin m → Fin N),
        ∏ i, (x i).descFactorial (#{c | h c = i} + if j = i then 1 else 0) =
          (x j - #{c | h c = j}) * ∏ i, (x i).descFactorial #{c | h c = i} := by
      intro j h
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j),
        ite_eq_left rfl, Nat.descFactorial_succ, mul_assoc]
      congr 2
      refine prod_congr rfl fun i hi => ?_
      rw [ite_eq_right (Ne.symm (ne_of_mem_erase hi)), add_zero]
    simp only [hstep]
    rw [sum_comm, Nat.descFactorial_succ, ← ih, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [← sum_mul]
    -- Either some set is exhausted and the product is `0`, or the remaining sizes add up to
    -- `∑ i, x i - m`.
    by_cases hprod : ∏ i, (x i).descFactorial #{c | h c = i} = 0
    · rw [hprod, mul_zero, mul_zero]
    · have hle : ∀ i ∈ (univ : Finset (Fin N)), #{c | h c = i} ≤ x i := fun i _ => by
        by_contra hlt
        exact hprod (prod_eq_zero (mem_univ i) (Nat.descFactorial_eq_zero_iff_lt.2 (by omega)))
      have hm : ∑ i, #{c | h c = i} = m := by
        rw [← card_eq_sum_card_fiberwise fun c _ => mem_univ (h c), card_univ, Fintype.card_fin]
      rw [sum_tsub_distrib _ hle, hm]

open scoped Classical in
/-- **One generation given the potential offspring.** The probability that the parent map is
`f` given the potential offspring numbers `x`, with `S = ∑ i, x i`. If `S ≥ N`, the children are
`N` potential offspring sampled uniformly without replacement and listed in uniformly random
order, and the probability is `∏_i (x_i)_{ν_i} / (S)_N`, where `ν_i = #{c | f c = i}` is the
number of children of `i` (`CanningsModel.offspring f i`) and `(x)_k` is the falling factorial
(`Nat.descFactorial`): the `(S)_N` ordered samples are equally likely, and `∏_i (x_i)_{ν_i}` of
them give the parent map `f`. If `S < N`, the population is unchanged, each individual being its
own parent; with the children in uniformly random order, the parent map is then a uniformly
random bijection, of probability `1 / N!` each (an injective map `Fin N → Fin N` is a
bijection). The weights sum to `1` (`sum_sampleWeight`). -/
noncomputable def sampleWeight (x : Fin N → ℕ) (f : Fin N → Fin N) : ℝ≥0∞ :=
  if N ≤ ∑ i, x i then
    (∏ i, ((x i).descFactorial (offspring f i) : ℝ≥0∞)) / ((∑ i, x i).descFactorial N : ℝ≥0∞)
  else if Function.Injective f then (N.factorial : ℝ≥0∞)⁻¹ else 0

/-- The number of injective maps `Fin N → Fin N` is `N!`. -/
private lemma card_filter_injective :
    #{f : Fin N → Fin N | Function.Injective f} = N.factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self]

-- The conditional weights sum to `1`: by the falling-factorial multinomial theorem when
-- `∑ i, x i ≥ N`, and by counting the `N!` bijections otherwise.
theorem sum_sampleWeight (x : Fin N → ℕ) : ∑ f, sampleWeight x f = 1 := by
  classical
  by_cases hS : N ≤ ∑ i, x i
  · simp only [sampleWeight, ite_eq_left hS]
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul]
    have h := sum_prod_descFactorial x N
    have hcast : ∑ f : Fin N → Fin N, ∏ i, ((x i).descFactorial (offspring f i) : ℝ≥0∞) =
        ((∑ i, x i).descFactorial N : ℝ≥0∞) := by
      rw [← h]
      push_cast
      rfl
    rw [hcast, ENNReal.mul_inv_cancel _ (ENNReal.natCast_ne_top _)]
    exact_mod_cast (Nat.descFactorial_pos.2 hS).ne'
  · simp only [sampleWeight, ite_eq_right hS]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, card_filter_injective,
      ENNReal.mul_inv_cancel _ (ENNReal.natCast_ne_top _)]
    exact_mod_cast (Nat.factorial_pos N).ne'

-- Exchangeability in the children: the weights depend on the parent map only through the
-- offspring numbers.
theorem sampleWeight_comp_perm (x : Fin N → ℕ) (f : Fin N → Fin N) (τ : Equiv.Perm (Fin N)) :
    sampleWeight x (f ∘ τ) = sampleWeight x f := by
  simp only [sampleWeight, offspring_comp_perm, Equiv.injective_comp]

-- Exchangeability in the parents: relabeling the parents of `f` by `σ` has the same weight as
-- relabeling the potential offspring numbers by `σ`.
theorem sampleWeight_perm_comp (x : Fin N → ℕ) (f : Fin N → Fin N) (σ : Equiv.Perm (Fin N)) :
    sampleWeight x (σ ∘ f) = sampleWeight (x ∘ σ) f := by
  have hsum : ∑ i, (x ∘ σ) i = ∑ i, x i := Equiv.sum_comp σ x
  have hprod : ∏ i, ((x i).descFactorial (offspring (σ ∘ f) i) : ℝ≥0∞) =
      ∏ i, (((x ∘ σ) i).descFactorial (offspring f i) : ℝ≥0∞) := by
    simp only [offspring_perm_comp, Function.comp_apply]
    exact (Equiv.prod_comp σ fun i =>
      ((x i).descFactorial (offspring f (σ.symm i)) : ℝ≥0∞)).symm.trans
        (by simp only [Equiv.symm_apply_apply])
  simp only [sampleWeight, hsum, hprod, Equiv.comp_injective]

/-- **The supercritical sampling model** as a Cannings model: the `N` individuals have i.i.d.
numbers of potential offspring with law `p` (`offspringLaw p N`); if they total at least `N`,
then `N` of them sampled uniformly at random without replacement form the next generation
(Schweinsberg 2003, Section 1.3), and otherwise the population is unchanged (Eldon 2026,
Definition 2.8). Schweinsberg leaves the family sizes arbitrary in that case (p. 113, after
Eq. (10)), which by his Lemma 5 does not affect his limit theorems when `E X_1 > 1`. One
generation is the law of the parent map, with the children in uniformly random
order: given the potential offspring numbers `x` the parent map is `f` with probability
`sampleWeight x f`, so the parent map `f` has probability
`∑' x, (∏ i, p (x i)) * sampleWeight x f` (`supercriticalSampling_law_apply`). The law is
exchangeable in the children because `sampleWeight x f` depends on `f` only through the offspring
numbers, and in the parents because the potential offspring numbers are i.i.d. -/
noncomputable def supercriticalSampling (p : PMF ℕ) (N : ℕ) : CanningsModel N where
  law := (offspringLaw p N).bind fun x => PMF.ofFintype (sampleWeight x) (sum_sampleWeight x)
  law_comp_perm τ f := by
    simp only [PMF.bind_apply, PMF.ofFintype_apply, sampleWeight_comp_perm]
  law_perm_comp σ f := by
    simp only [PMF.bind_apply, PMF.ofFintype_apply, sampleWeight_perm_comp]
    -- Reindex the potential offspring numbers by `x ↦ x ∘ σ`, which preserves their law.
    let e : (Fin N → ℕ) ≃ (Fin N → ℕ) :=
      { toFun := fun x => x ∘ σ
        invFun := fun x => x ∘ σ.symm
        left_inv := fun x => by funext i; simp
        right_inv := fun x => by funext i; simp }
    conv_rhs => rw [← e.tsum_eq]
    refine tsum_congr fun x => ?_
    change offspringLaw p N x * _ = offspringLaw p N (x ∘ σ) * _
    rw [offspringLaw_apply_comp_perm]
    rfl

-- The law of the parent map: the average over the potential offspring numbers `x` of the
-- conditional weight of `f`.
theorem supercriticalSampling_law_apply (p : PMF ℕ) (N : ℕ) (f : Fin N → Fin N) :
    (supercriticalSampling p N).law f = ∑' x : Fin N → ℕ, (∏ i, p (x i)) * sampleWeight x f := by
  simp only [supercriticalSampling, PMF.bind_apply, PMF.ofFintype_apply, offspringLaw_apply]

end Domains.Biology.PopulationGenetics.Coalescent.SupercriticalSampling
