/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.BalancedCodeBias
public import CSLibExt.Crypto.Framework.Advantage
public import Cslib.Probability.PMF
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Small-bias distributions and generators

This file defines when a distribution on $\ell$-bit words is $\varepsilon$-biased: for every
nonempty set $S$ of positions, the probabilities that the XOR of the bits in $S$ is $0$ and that it
is $1$ differ by at most $\varepsilon$. A map from seeds to words is an $\varepsilon$-bias generator
when its output on a uniform seed is $\varepsilon$-biased. Such a generator is, with its bits read
in `ZMod 2`, a small-bias generator in the sense of `Cslib.CodingTheory.IsSmallBiasGenerator` at
$\varepsilon / 2$, and conversely (`isEpsBiasGenerator_iff_isSmallBiasGenerator`). The uniform
distribution is $0$-biased (`isEpsBiased_uniformOfFintype`), and for an $\varepsilon$-biased
distribution every parity test on a nonempty set of positions has distinguishing advantage at most
$\varepsilon / 2$ against the uniform distribution (`advantage_parity_le_of_isEpsBiased`).

## Conventions

* A distribution on $\ell$-bit words is a `PMF (Fin ℓ → Bool)`, and the probability of a set of
  words is its `PMF.toOuterMeasure` measure.
* The XOR of the bits of a word `y` in `S` is `0` exactly when the number of `i ∈ S` with
  `y i = true` is even.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

open Cslib.Probability.PMF (uniformOfFintype)
open Cslib.Crypto.Framework (advantage winProb winProb_map_uniform)

/-- **Small-bias distribution.** A distribution $D$ on $\{0,1\}^\ell$ is *$\varepsilon$-biased* if
for every nonempty set $S \subseteq \{1, \dots, \ell\}$,

$$\mathrm{bias}_S(D) = \Bigl|\Pr_{y \leftarrow D}\Bigl[\bigoplus_{i \in S} y_i = 0\Bigr] -
  \Pr_{y \leftarrow D}\Bigl[\bigoplus_{i \in S} y_i = 1\Bigr]\Bigr| \le \varepsilon.$$

A generator is an *$\varepsilon$-bias generator* if its output on a uniform seed is
$\varepsilon$-biased.

Here the positions $1, \dots, \ell$ are `Fin ℓ`, numbered from $0$.

Source: as defined on the repository page
[Small-bias distribution and generator](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/TheoryOfComputation/pseudorandomness-and-one-way-functions/small-bias-hashing-and-pseudorandom-generators/space-bounded-and-small-bias-generators/small-bias-distributions.md),
which credits J. Naor and M. Naor (*Small-Bias Probability Spaces: Efficient Constructions and
Applications*, SIAM J. Comput. 22(4), 1993) and O. Goldreich (*Computational Complexity: A
Conceptual Perspective*, 2008) (not read; unverified). -/
noncomputable def IsEpsBiased {ℓ : ℕ} (D : PMF (Fin ℓ → Bool)) (ε : ℝ) : Prop :=
  ∀ S : Finset (Fin ℓ), S.Nonempty →
    |(D.toOuterMeasure {y | Even (S.filter (y ·)).card}).toReal -
      (D.toOuterMeasure {y | Odd (S.filter (y ·)).card}).toReal| ≤ ε

-- An `ε`-bias generator from `d`-bit seeds to `ℓ`-bit words: the image of the uniform seed is
-- `ε`-biased.
@[nolint docBlame]
noncomputable def IsEpsBiasGenerator {d ℓ : ℕ} (G : (Fin d → Bool) → (Fin ℓ → Bool)) (ε : ℝ) :
    Prop :=
  IsEpsBiased ((uniformOfFintype (Fin d → Bool)).map G) ε

private theorem bias_iff {ℓ : ℕ} (D : PMF (Fin ℓ → Bool)) (S : Finset (Fin ℓ)) (ε : ℝ) :
    |(D.toOuterMeasure {y | Even (S.filter (y ·)).card}).toReal -
      (D.toOuterMeasure {y | Odd (S.filter (y ·)).card}).toReal| ≤ ε ↔
    |(D.toOuterMeasure {y | Odd (S.filter (y ·)).card}).toReal - 1 / 2| ≤ ε / 2 := by
  set s : Set (Fin ℓ → Bool) := {y | Odd (S.filter (y ·)).card}
  have hc : {y : Fin ℓ → Bool | Even (S.filter (y ·)).card} = sᶜ := by
    ext y; simp [s, Nat.not_odd_iff_even]
  have hs := s.toFinite.measurableSet
  rw [hc, ← D.toMeasure_apply_eq_toOuterMeasure_apply hs.compl,
    ← D.toMeasure_apply_eq_toOuterMeasure_apply hs, MeasureTheory.prob_compl_eq_one_sub hs,
    ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  set q := (D.toMeasure s).toReal
  have : 1 - q - q = -(2 * (q - 1 / 2)) := by ring
  rw [this, abs_neg, abs_mul, abs_two]
  constructor <;> intro h <;> linarith

private theorem prob_eq {d ℓ : ℕ} (G : (Fin d → Bool) → (Fin ℓ → Bool)) (S : Finset (Fin ℓ))
    (f : Module.Dual (ZMod 2) (Fin ℓ → ZMod 2)) (hf : ∀ x, f x = ∑ i ∈ S, x i) :
    (((PMF.uniformFintype (Fin d → Bool)).map
        (fun j ↦ f (fun i => if G j i then (1 : ZMod 2) else 0))) 1).toReal =
      (((uniformOfFintype (Fin d → Bool)).map G).toOuterMeasure
        {y | Odd (S.filter (y ·)).card}).toReal := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply,
    show uniformOfFintype (Fin d → Bool) = PMF.uniformFintype (Fin d → Bool) by
      ext a; simp [uniformOfFintype]]
  congr 2
  ext j
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hf, Finset.sum_boole]
  exact ZMod.natCast_eq_one_iff_odd

-- An `ε`-bias generator is a small-bias generator in the sense of
-- `Cslib.CodingTheory.IsSmallBiasGenerator` at `ε / 2`, with its bits read in `ZMod 2`: that
-- notion bounds the distance of each probability from `1 / 2`, half the bias.
theorem isEpsBiasGenerator_iff_isSmallBiasGenerator {d ℓ : ℕ}
    (G : (Fin d → Bool) → (Fin ℓ → Bool)) (ε : ℝ) :
    IsEpsBiasGenerator G ε ↔ Cslib.CodingTheory.IsSmallBiasGenerator
      (fun j i => if G j i then (1 : ZMod 2) else 0) (ε / 2) := by
  constructor
  · intro h f hf
    set S : Finset (Fin ℓ) := Finset.univ.filter fun i => f (Pi.single i 1) ≠ 0
    have hS : ∀ x, f x = ∑ i ∈ S, x i := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ f x, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsingle : (fun j => if i = j then (1 : ZMod 2) else 0) = Pi.single i 1 := by
        ext j; simp [Pi.single_apply, eq_comm]
      rw [hsingle]
      split_ifs with h0
      · have : f (Pi.single i 1) = 1 := by
          generalize f (Pi.single i 1) = a at h0
          revert a h0
          decide
        rw [this, smul_eq_mul, mul_one]
      · rw [not_not.mp h0, smul_zero]
    have hne : S.Nonempty := by
      by_contra hS0
      rw [Finset.not_nonempty_iff_eq_empty] at hS0
      exact hf (LinearMap.ext fun x => by rw [hS x, hS0, Finset.sum_empty]; rfl)
    rw [prob_eq G S f hS, ← bias_iff]
    exact h S hne
  · intro h S hS
    let f : Module.Dual (ZMod 2) (Fin ℓ → ZMod 2) := ∑ i ∈ S, LinearMap.proj i
    have hf : ∀ x, f x = ∑ i ∈ S, x i := fun x => by
      simp [f, LinearMap.sum_apply]
    have hf0 : f ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hS
      intro h0
      have := congrArg (fun g => g (Pi.single i₀ 1)) h0
      simp only [hf, LinearMap.zero_apply] at this
      rw [Finset.sum_eq_single i₀ (fun b _ hb => by simp [hb]) (fun h => absurd hi₀ h)] at this
      simp at this
    have := h f hf0
    rw [prob_eq G S f hf, ← bias_iff] at this
    exact this

private theorem card_odd_eq_card_even {ℓ : ℕ} {S : Finset (Fin ℓ)} (hS : S.Nonempty) :
    (Finset.univ.filter fun y : Fin ℓ → Bool => Odd (S.filter (y ·)).card).card =
      (Finset.univ.filter fun y : Fin ℓ → Bool => Even (S.filter (y ·)).card).card := by
  obtain ⟨i, hi⟩ := hS
  let f : (Fin ℓ → Bool) → (Fin ℓ → Bool) := fun y => Function.update y i (!y i)
  have hf : ∀ y, f (f y) = y := by
    intro y; ext j
    by_cases h : j = i
    · subst h; simp [f]
    · simp [f, Function.update_of_ne h]
  have key : ∀ y : Fin ℓ → Bool, Odd (S.filter (f y ·)).card ↔ Even (S.filter (y ·)).card := by
    intro y
    cases hy : y i
    · have h1 : S.filter (f y ·) = insert i (S.filter (y ·)) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [f, hi, hy]
        · simp [f, hj]
      have hnot : i ∉ S.filter (y ·) := by simp [hy]
      rw [h1, Finset.card_insert_of_notMem hnot, Nat.odd_add_one, Nat.not_odd_iff_even]
    · have h1 : S.filter (f y ·) = (S.filter (y ·)).erase i := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [f, hy]
        · simp [f, hj]
      have hmem : i ∈ S.filter (y ·) := by simp [hi, hy]
      obtain ⟨c, hc⟩ : ∃ c, (S.filter (y ·)).card = c + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨i, hmem⟩)).symm⟩
      rw [h1, Finset.card_erase_of_mem hmem, hc, Nat.add_sub_cancel, Nat.even_add_one,
        Nat.not_even_iff_odd]
  refine Finset.card_nbij' f f ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    exact (key (f y)).mp (by rwa [hf])
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    exact (key y).mpr hy
  · intro y _; exact hf y
  · intro y _; exact hf y

private theorem winProb_uniform_parity {ℓ : ℕ} {S : Finset (Fin ℓ)} (hS : S.Nonempty) :
    winProb ((uniformOfFintype (Fin ℓ → Bool)).map
      fun y => decide (Odd (S.filter (y ·)).card)) = 1 / 2 := by
  rw [winProb_map_uniform]
  simp only [decide_eq_true_eq]
  have h1 := card_odd_eq_card_even hS
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin ℓ → Bool))) (fun y : Fin ℓ → Bool => Odd (S.filter (y ·)).card)
  simp only [Nat.not_odd_iff_even, Finset.card_univ] at h2
  have hN : (0 : ℝ) < Fintype.card (Fin ℓ → Bool) := by exact_mod_cast Fintype.card_pos
  rw [div_eq_iff hN.ne']
  have : ((Finset.univ.filter fun y : Fin ℓ → Bool => Odd (S.filter (y ·)).card).card : ℝ) +
      ((Finset.univ.filter fun y : Fin ℓ → Bool => Even (S.filter (y ·)).card).card : ℝ) =
        Fintype.card (Fin ℓ → Bool) := by exact_mod_cast h2
  rw [← h1] at this
  linarith

/-- **The uniform distribution is $0$-biased.** Let $\ell$ be a natural number and $U_\ell$ the
uniform distribution on $\{0,1\}^\ell$. For every nonempty set $S \subseteq \{1, \dots, \ell\}$,
a word $y$ drawn from $U_\ell$ has $\bigoplus_{i \in S} y_i = 0$ and $\bigoplus_{i \in S} y_i = 1$
with probability $1/2$ each, so the two probabilities differ by $0$ and $U_\ell$ is $0$-biased. For
$\ell = 0$ there is no nonempty $S$, and the statement holds vacuously.

Source: as stated on the repository page
[Small-bias distribution and generator](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/TheoryOfComputation/pseudorandomness-and-one-way-functions/small-bias-hashing-and-pseudorandom-generators/space-bounded-and-small-bias-generators/small-bias-distributions.md),
which credits J. Naor and M. Naor (*Small-Bias Probability Spaces: Efficient Constructions and
Applications*, SIAM J. Comput. 22(4), 1993) and O. Goldreich (*Computational Complexity: A
Conceptual Perspective*, 2008) (not read; unverified). -/
theorem isEpsBiased_uniformOfFintype (ℓ : ℕ) :
    IsEpsBiased (uniformOfFintype (Fin ℓ → Bool)) 0 := by
  intro S hS
  rw [bias_iff, zero_div, abs_nonpos_iff, sub_eq_zero]
  have h := winProb_uniform_parity hS
  rw [winProb, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply] at h
  convert h using 3
  ext y
  simp

/-- **An $\varepsilon$-biased distribution fools every parity test with advantage $\varepsilon/2$.**
Let $\ell$ be a natural number, let $\varepsilon$ be a real number, and let $D$ be an
$\varepsilon$-biased distribution on $\{0,1\}^\ell$: for every nonempty set
$S \subseteq \{1, \dots, \ell\}$, the probabilities under $D$ that $\bigoplus_{i \in S} y_i = 0$
and that $\bigoplus_{i \in S} y_i = 1$ differ by at most $\varepsilon$. Fix a nonempty
$S \subseteq \{1, \dots, \ell\}$ and the parity test $T_S(y) = \bigoplus_{i \in S} y_i$. Then the
distinguishing advantage of $T_S$ between $D$ and the uniform distribution $U_\ell$ on
$\{0,1\}^\ell$ is at most $\varepsilon/2$:

$$\Bigl|\Pr_{y \leftarrow D}[T_S(y) = 1] - \Pr_{y \leftarrow U_\ell}[T_S(y) = 1]\Bigr| \le
  \frac{\varepsilon}{2}.$$

For $\ell = 0$ there is no nonempty $S$, and for $\varepsilon < 0$ no distribution on $\{0,1\}^\ell$
with $\ell \ge 1$ is $\varepsilon$-biased; the statement then holds vacuously.

Source: as stated on the repository page
[Small-bias distribution and generator](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/TheoryOfComputation/pseudorandomness-and-one-way-functions/small-bias-hashing-and-pseudorandom-generators/space-bounded-and-small-bias-generators/small-bias-distributions.md),
which credits J. Naor and M. Naor (*Small-Bias Probability Spaces: Efficient Constructions and
Applications*, SIAM J. Comput. 22(4), 1993) and O. Goldreich (*Computational Complexity: A
Conceptual Perspective*, 2008) (not read; unverified). -/
theorem advantage_parity_le_of_isEpsBiased {ℓ : ℕ} {D : PMF (Fin ℓ → Bool)} {ε : ℝ}
    (hD : IsEpsBiased D ε) {S : Finset (Fin ℓ)} (hS : S.Nonempty) :
    advantage (D.map fun y => decide (Odd (S.filter (y ·)).card))
      ((uniformOfFintype (Fin ℓ → Bool)).map fun y => decide (Odd (S.filter (y ·)).card)) ≤
        ε / 2 := by
  rw [advantage, winProb_uniform_parity hS]
  have h := (bias_iff D S ε).mp (hD S hS)
  have e : (D.toOuterMeasure {y | Odd (S.filter (y ·)).card}).toReal =
      winProb (D.map fun y => decide (Odd (S.filter (y ·)).card)) := by
    rw [winProb, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 2
    ext y
    simp
  rwa [e] at h

end Cslib.Complexity.Classes
