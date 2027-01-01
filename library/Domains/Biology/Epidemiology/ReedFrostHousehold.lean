/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn
import Mathlib.Data.List.GetD

/-!
# Reed–Frost chain probabilities in size-biased households

The household model of C. Fraser, *Estimating individual and household reproduction numbers in
an emerging epidemic*, PLoS ONE 2 (2007), e758, <https://doi.org/10.1371/journal.pone.0000758>,
Methods, "Estimating reproduction numbers for a model of transmission within and between
households": Eqs. (24), (25), (29), (30) and (32), and `μ = ∑ᵢ μᵢ` after (32).
Individuals live in households, a fraction `k n` of which have `n` members, `1 ≤ n ≤ nmax`, and
mix randomly outside them. In a household of `n` members, an infective and a susceptible escape
transmission with probability `Q n = exp (-ρ n)`, `ρ n ≥ 0`, and within-household spread is a
discrete-generation Reed–Frost chain: with `mᵢ` members infected in generation `i` and `sᵢ`
still susceptible, each susceptible escapes generation `i + 1` independently with probability
`(Q n) ^ mᵢ`.

## Main definitions

* `generationsLaw q g m s`: the law of the next `g` Reed–Frost generation sizes, starting from `m`
  infectives and `s` susceptibles with pairwise escape probability `q`.
* `householdChain q n`: the law of the chain `(m₁, …, mₙ)` of generation sizes, as a list, in a
  household of `n ≥ 1` members with escape probability `q`, from one index case: `m₁ = 1`,
  `s₁ = n - 1`, and given `mᵢ` and `sᵢ`, `mᵢ₊₁` has Mathlib's binomial law `Bin(sᵢ, 1 - q ^ mᵢ)`,
  the number of successes in `sᵢ` independent trials, and `sᵢ₊₁ = sᵢ - mᵢ₊₁`.
* `sizeBiased nmax k`: the size-biased weights `k̃ n = n k n / ∑_{m=1}^{nmax} m k m`,
  `1 ≤ n ≤ nmax`, of real `k n` (with `x / 0 = 0`).
* `stateLaw nmax k ρ`: the weight `f (n, c) = k̃ n Pr(c | n)` of a household size `n` and a chain
  `c`, `Pr(c | n)` being the probability of `c` under `householdChain (exp (-ρ n)) n`.
* `generationMean nmax k ρ i`: `μᵢ = ∑_X mᵢ f X`, over all states `X = (n, c)`, `mᵢ` being the
  `i`-th entry of the chain `c`.

The definitions take any real `k`. For fractions `k n ≥ 0` summing to `1`, the theorem shows that
`f` is a probability law (clause 3), so that `μᵢ` is the mean of `mᵢ` under `f`, and that `k̃` and
`f` are the laws of the size and of the state of a newly infected household in every finite
population with those fractions (clause 2).

## Main result

`reed_frost_household_chains`: for `nmax : ℕ`, `k n ≥ 0` with `∑_{n=1}^{nmax} k n = 1`, and
`ρ n ≥ 0`,

1. (Proposition 1) for `n ≥ 1` and all `m s : ℕ → ℕ`, written `mᵢ = m i` and `sᵢ = s i`, with
   `m₁ = 1`, `s₁ = n - 1`, and `sᵢ₊₁ = sᵢ - mᵢ₊₁` and `mᵢ₊₁ ≤ sᵢ` for `1 ≤ i < n`, the chain
   `(m₁, …, mₙ)` has probability
   `∏_{i=1}^{n-1} C(sᵢ, mᵢ₊₁) (1 - (Q n) ^ mᵢ) ^ mᵢ₊₁ ((Q n) ^ mᵢ) ^ (sᵢ - mᵢ₊₁)`;
   `householdChain_ofFn` proves this without the bound `mᵢ₊₁ ≤ sᵢ`: when it fails for some
   `1 ≤ i < n`, both sides are `0`;
2. (Proposition 2) in every population of `N ≥ 1` individuals in `H` households in which a
   fraction `k n` of the households have `n` members, for every `n`, the household of a uniformly
   random individual has `n` members with probability `k̃ n`; and when that individual is the
   index case of an otherwise susceptible household, whose chain then has the law
   `householdChain (Q n) n`, the state `(n, c)` of the household has the law `f`;
3. `f X ≥ 0` for every `X`, and `∑_X f X = 1`;
4. `μ₁ = 1`;
5. `μᵢ = 0` for `i > nmax`, and `∑_{i=1}^{nmax} μᵢ = ∑_X |c| f X`, where `|c|` is the sum of the
   entries of the chain `c` of `X = (n, c)`, its total number of cases: the generation
   means add up to the mean number of cases in a newly infected household, `μ = ∑ᵢ μᵢ`, a sum of
   finitely many terms.

## Modelling notes

* Random mixing and low prevalence are read, in clause 2, as a finite population in which the
  index case is a uniformly random individual (an outside contact lands on a person, not on a
  household) and its household is otherwise susceptible. Clauses 3–5 hold for real fractions `k`,
  which need not come from a finite population.
* The index case makes generation `1`, so a chain of a household of `n` members has `n`
  generations; later generations are empty.
* Fraser's displayed Eq. (25) reads `pr(m_{i+1} | {m_1, …, m_i}, n) =
  Binomial(n - ∑_{j=1}^i m_j, (Q_n) ^ m_i)`, with the escape probability as the binomial's second
  argument. As the number infected, `mᵢ₊₁` has success probability `1 - (Q_n) ^ m_i`: in Fraser's
  words, in the Reed–Frost model "the probability of not being infected in each generation is
  (Q_n)^m where m individuals are infected in the previous generation". This module uses
  `1 - (Q n) ^ mᵢ`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Domains.Biology.Epidemiology.ReedFrostHousehold

-- The pairwise escape probability `Q = exp (-ρ)` of a within-household transmission parameter
-- `ρ ≥ 0`, as a point of the unit interval.
def escapeProb (ρ : ℝ≥0) : I :=
  ⟨Real.exp (-(ρ : ℝ)), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by simp)⟩

@[simp] theorem coe_escapeProb (ρ : ℝ≥0) : (escapeProb ρ : ℝ) = Real.exp (-(ρ : ℝ)) := rfl

/-- **Reed–Frost chain-binomial epidemic.** The law of the next `g` generation sizes from
`m` infectives and `s` susceptibles, with pairwise escape probability `q ∈ [0, 1]`. Writing
`I₀ = m` and `S₀ = s`, time advances in discrete generations, each representing one serial
interval, and
`I_{k+1} | the full history through k ~ Bin(S_k, 1 - q ^ I_k)`, `S_{k+1} = S_k - I_{k+1}`.
An infective is infectious for one generation. Conditional on that history, contact trials are
mutually independent across all infective–susceptible pairs, with adequate contact probability
`1 - q`; thus a susceptible escapes `I_k` infectives with probability `q ^ I_k`.
Consequently `generationsLaw q g m s` is the law of `[I₁, …, I_g]`. For `g = 0` it is the point
mass at the empty list. Once a generation is empty, every later one is empty, since `q ^ 0 = 1`
even when `q = 0`.

The source takes `p ∈ (0, 1)`; here `q` ranges over `[0, 1]`, so `p = 0` (no transmission) and
`p = 1` are included. The formulation used here was read in C. I. Siettos and L. Russo,
*Mathematical modeling of infectious disease dynamics*, Virulence 4 (2013), 295–306,
Introduction, <https://doi.org/10.4161/viru.24041>, and in C. Fraser, *Estimating individual and
household reproduction numbers in an emerging epidemic*, PLoS ONE 2 (2007), e758, Methods,
Eqs. (24)–(25), for one index case (with success probability `1 - q ^ m`; see the module notes on
Eq. (25)). The model goes back to L. J. Reed and W. H. Frost (Frost's 1928 lectures, as recounted
by Siettos and Russo); H. Abbey, *An examination of the Reed–Frost theory of epidemics*, Human
Biology 24 (1952), 201–233, examines it. Abbey was not consulted for this documentation. -/
def generationsLaw (q : I) : ℕ → ℕ → ℕ → PMF (List ℕ)
  | 0, _, _ => PMF.pure []
  | g + 1, m, s => (binomial s (σ (q ^ m))).toPMF.bind fun j =>
      (generationsLaw q g j (s - j)).map (List.cons j)

/-- **Reed–Frost household chain law.** For an escape probability `q ∈ [0, 1]` and a household of
`n ≥ 1` members, the law of the chain `(m₁, …, mₙ)` of generation sizes, as a list, from one
index case: `m₁ = 1` and `s₁ = n - 1`; given `mᵢ` infectives and `sᵢ` susceptibles in generation
`i`, `mᵢ₊₁` has the binomial law `Bin(sᵢ, 1 - q ^ mᵢ)` (the number of the `sᵢ` susceptibles that do
not escape, each escaping independently with probability `q ^ mᵢ`), and `sᵢ₊₁ = sᵢ - mᵢ₊₁`. (For
`n = 0` it is the point mass at the chain `[1]`.)

Source: C. Fraser (2007), Methods: the discrete-generation Reed–Frost model, in which a
susceptible escapes infection in a generation with probability `(Q_n) ^ m` when `m` members were
infected in the previous one, from one index case (`m₁ = 1`), and Eq. (24), the probability of a
chain as the product of the conditional probabilities of its successive generations, which the
text calls products of binomials. -/
def householdChain (q : I) (n : ℕ) : PMF (List ℕ) :=
  (generationsLaw q (n - 1) 1 (n - 1)).map (List.cons 1)

/- `PMF.map` along `g i'` for a constructor `g` injective in both arguments, such as `List.cons`
or `Prod.mk`: the mass at `g i x` is that of `x` when `i = i'`, and `0` otherwise. -/
private lemma map_apply_ctor {ι α β : Type*} [DecidableEq ι] (g : ι → α → β)
    (hg : ∀ i i' x x', g i x = g i' x' ↔ i = i' ∧ x = x') (p : PMF α) (i i' : ι) (x : α) :
    p.map (g i') (g i x) = if i = i' then p x else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · subst h
    rw [tsum_eq_single x fun y hy => ite_eq_right fun he => hy ((hg i i x y).1 he).2.symm]
    simp
  · exact tsum_eq_zero_iff.2 fun y => ite_eq_right fun he => h ((hg i i' x y).1 he).1

theorem generationsLaw_zero (q : I) (m s : ℕ) : generationsLaw q 0 m s = PMF.pure [] := rfl

theorem generationsLaw_succ_nil (q : I) (g m s : ℕ) : generationsLaw q (g + 1) m s [] = 0 := by
  simp [generationsLaw, PMF.bind_apply, PMF.map_apply]

theorem generationsLaw_succ_cons (q : I) (g m s j : ℕ) (l : List ℕ) :
    generationsLaw q (g + 1) m s (j :: l) =
      binomial s (σ (q ^ m)) {j} * generationsLaw q g j (s - j) l := by
  simp only [generationsLaw, PMF.bind_apply, Measure.toPMF_apply,
    map_apply_ctor List.cons fun _ _ _ _ => List.cons_eq_cons, mul_ite, mul_zero]
  rw [tsum_eq_single j]
  · simp
  · intro b hb
    simp [Ne.symm hb]

/-- **Probability of a finite Reed–Frost chain.** For `q ∈ [0, 1]`, the real value of the
probability mass that `generationsLaw q g (m i₀) (s i₀)` assigns to
`[m (i₀ + 1), …, m (i₀ + g)]` equals
`∏ i ∈ Ico i₀ (i₀ + g), ((s i).choose (m (i + 1)) : ℝ) *`
`(1 - (q : ℝ) ^ m i) ^ m (i + 1) * ((q : ℝ) ^ m i) ^ (s i - m (i + 1))`, where
natural-number subtraction is truncated. This holds provided
`s (i + 1) = s i - m (i + 1)` for every `i₀ ≤ i < i₀ + g`. For `g = 0`, the law is the point
mass at the empty list and the product is empty. No extra bound `m (i + 1) ≤ s i` is needed: if it
fails, the corresponding binomial mass and both sides are zero.

Source: C. Fraser, *Estimating individual and household reproduction numbers in an emerging
epidemic*, PLoS ONE 2 (2007), e758, Methods, Eqs. (24)–(25), for one index case (with success
probability `1 - q ^ m`; see the module notes on Eq. (25)). The theorem allows an arbitrary
starting index and initial number of infectives. -/
theorem generationsLaw_ofFn (q : I) (m s : ℕ → ℕ) (g i₀ : ℕ)
    (hs : ∀ i, i₀ ≤ i → i < i₀ + g → s (i + 1) = s i - m (i + 1)) :
    (generationsLaw q g (m i₀) (s i₀) (List.ofFn fun j : Fin g => m (i₀ + 1 + j))).toReal =
      ∏ i ∈ Ico i₀ (i₀ + g), ((s i).choose (m (i + 1)) : ℝ) *
        (1 - (q : ℝ) ^ m i) ^ m (i + 1) * ((q : ℝ) ^ m i) ^ (s i - m (i + 1)) := by
  induction g generalizing i₀ with
  | zero => simp [generationsLaw]
  | succ g ih =>
    rw [List.ofFn_succ, generationsLaw_succ_cons, ENNReal.toReal_mul, ← measureReal_def,
      binomial_real_singleton, Finset.prod_eq_prod_Ico_succ_bot (by omega)]
    have h := ih (i₀ + 1) fun i hi hi' => hs i (by omega) (by omega)
    simp only [Fin.val_zero, Fin.val_succ, add_zero] at h ⊢
    rw [show i₀ + 1 + g = i₀ + (g + 1) by omega] at h
    rw [← hs i₀ le_rfl (by omega), show (fun j : Fin g => m (i₀ + 1 + (j + 1))) =
      fun j : Fin g => m (i₀ + 1 + 1 + j) from funext fun j => by congr 1; omega, h,
      unitInterval.coe_symm_eq, Set.Icc.coe_pow, sub_sub_cancel]

theorem householdChain_cons (q : I) (n : ℕ) (l : List ℕ) :
    householdChain q n (1 :: l) = generationsLaw q (n - 1) 1 (n - 1) l := by
  rw [householdChain, map_apply_ctor List.cons fun _ _ _ _ => List.cons_eq_cons, ite_eq_left rfl]

/- Proposition 1 for any escape probability `q`, without the bound `m (i + 1) ≤ s i`: when it
fails for some `1 ≤ i < n`, both sides are `0`. -/
theorem householdChain_ofFn (q : I) {n : ℕ} (hn : 1 ≤ n) (m s : ℕ → ℕ) (hm : m 1 = 1)
    (hs₁ : s 1 = n - 1) (hs : ∀ i, 1 ≤ i → i < n → s (i + 1) = s i - m (i + 1)) :
    (householdChain q n (List.ofFn fun i : Fin n => m ((i : ℕ) + 1))).toReal =
      ∏ i ∈ Ico 1 n, ((s i).choose (m (i + 1)) : ℝ) *
        (1 - (q : ℝ) ^ m i) ^ m (i + 1) * ((q : ℝ) ^ m i) ^ (s i - m (i + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [List.ofFn_succ]
  simp only [Fin.val_zero, zero_add, Fin.val_succ, hm]
  rw [householdChain_cons, Nat.add_sub_cancel]
  have h := generationsLaw_ofFn q m s n 1 fun i hi hi' => hs i hi (by omega)
  rw [hm, hs₁, Nat.add_sub_cancel, show 1 + n = n + 1 by omega] at h
  rw [← h]
  congr 3
  funext j
  congr 1
  omega

/- On the support of `generationsLaw q g m s`, a list has `g` entries, summing to at most `s`. -/
theorem generationsLaw_support (q : I) (g m s : ℕ) (l : List ℕ)
    (hl : generationsLaw q g m s l ≠ 0) : l.length = g ∧ l.sum ≤ s := by
  induction g generalizing m s l with
  | zero =>
    rw [generationsLaw_zero, PMF.pure_apply] at hl
    split_ifs at hl with h
    · simp [h]
    · exact absurd rfl hl
  | succ g ih =>
    cases l with
    | nil => exact absurd (generationsLaw_succ_nil q g m s) hl
    | cons j l =>
      rw [generationsLaw_succ_cons] at hl
      have hj : j ≤ s := by
        by_contra hjs
        apply hl
        rw [binomial_singleton, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      obtain ⟨h1, h2⟩ := ih j (s - j) l (right_ne_zero_of_mul hl)
      simp only [List.length_cons, List.sum_cons]
      omega

/- On the support of the household chain law of a household of `n ≥ 1` members, a chain starts
with the index case and has `n` generations, with at most `n` cases in all. -/
theorem householdChain_support (q : I) {n : ℕ} (hn : 1 ≤ n) (c : List ℕ)
    (hc : householdChain q n c ≠ 0) : (∃ l, c = 1 :: l) ∧ c.length = n ∧ c.sum ≤ n := by
  have hc' : c ∈ (householdChain q n).support := (PMF.mem_support_iff _ _).2 hc
  rw [householdChain, PMF.mem_support_map_iff] at hc'
  obtain ⟨l, hl, rfl⟩ := hc'
  obtain ⟨h1, h2⟩ := generationsLaw_support q _ _ _ l ((PMF.mem_support_iff _ _).1 hl)
  refine ⟨⟨l, rfl⟩, ?_, ?_⟩ <;> simp only [List.length_cons, List.sum_cons] <;> omega

/-- **Size-biased weights of household sizes in the Reed–Frost household model.** For real `k n`,
`k̃ n = n k n / ∑_{m=1}^{nmax} m k m` for `1 ≤ n ≤ nmax`, with `x / 0 = 0`, so that `k̃ n = 0` for
every `n` when `∑_{m=1}^{nmax} m k m = 0`; and `k̃ n = 0` for every other `n`.

Source: C. Fraser (2007), Methods, Eq. (29), for the formula, whose sum runs over all household
sizes; the convention `x / 0 = 0` is not Fraser's. -/
def sizeBiased (nmax : ℕ) (k : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ∈ Icc 1 nmax then n * k n / ∑ m ∈ Icc 1 nmax, m * k m else 0

/-- **Weight of a Reed–Frost household state.** For real `k n` and within-household parameters
`ρ n ≥ 0`, the weight `f (n, c) = k̃ n Pr(c | n)` of a state `X = (n, c)`, a household size `n`
and a chain `c`, where `k̃ = sizeBiased nmax k` and `Pr(c | n)` is the probability of `c` under the
Reed–Frost household chain law `householdChain` of a household of `n` members with escape
probability `exp (-ρ n)`.

Source: C. Fraser (2007), Methods, Eq. (30). -/
def stateLaw (nmax : ℕ) (k : ℕ → ℝ) (ρ : ℕ → ℝ≥0) (X : ℕ × List ℕ) : ℝ :=
  sizeBiased nmax k X.1 * (householdChain (escapeProb (ρ X.1)) X.1 X.2).toReal

-- The size `mᵢ` of generation `i` of a chain `c = (m₁, …, mₙ)`: the `i`-th entry of the list `c`,
-- and `0` when `i = 0` or `c` has fewer than `i` entries.
def generation (c : List ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else c.getD (i - 1) 0

/-- **Generation weights of the Reed–Frost household model.** For real `k n` and within-household
parameters `ρ n ≥ 0`, the sum `μᵢ = ∑_X mᵢ f X` over all states `X = (n, c)`, with the convention
that the sum of a non-summable family is `0`, where `f = stateLaw nmax k ρ` is the weight of a
Reed–Frost household state and `mᵢ` is the size of generation `i` of the chain `c`: the `i`-th
entry of the list `c`, and `0` when `i = 0` or `c` has fewer than `i` entries.

Source: C. Fraser (2007), Methods, Eq. (32). -/
def generationMean (nmax : ℕ) (k : ℕ → ℝ) (ρ : ℕ → ℝ≥0) (i : ℕ) : ℝ :=
  ∑' X : ℕ × List ℕ, (generation X.2 i : ℝ) * stateLaw nmax k ρ X

-- The number of members of the household of individual `i`, in a population of `N`
-- individuals living in `H` households.
def householdSizeOf {N H : ℕ} (house : Fin N → Fin H) (i : Fin N) : ℕ :=
  #{j | house j = house i}

-- A uniformly random individual of a population of `N ≥ 1` individuals.
def uniformIndividual (N : ℕ) [NeZero N] : PMF (Fin N) :=
  (uniformOn (Set.univ : Set (Fin N))).toPMF

-- The state `(n, chain)` of the household of a uniformly random index case: its size `n` and
-- its Reed–Frost chain from that index case, with escape probability `exp (-ρ n)`.
def newHouseholdState {N H : ℕ} [NeZero N] (house : Fin N → Fin H) (ρ : ℕ → ℝ≥0) :
    PMF (ℕ × List ℕ) :=
  (uniformIndividual N).bind fun i =>
    (householdChain (escapeProb (ρ (householdSizeOf house i))) (householdSizeOf house i)).map
      (Prod.mk (householdSizeOf house i))

/-! ### The household size of a uniformly random individual -/

section Population

variable {N H : ℕ} (house : Fin N → Fin H)

theorem uniformIndividual_apply [NeZero N] (i : Fin N) :
    uniformIndividual N i = (N : ℝ≥0∞)⁻¹ := by
  rw [uniformIndividual, Measure.toPMF_apply, uniformOn_univ, Measure.count_singleton,
    Fintype.card_fin, one_div]

/- `n` times as many individuals as households have `n` members. -/
theorem card_householdSizeOf_eq (n : ℕ) :
    #{i | householdSizeOf house i = n} = n * #{h | #{i | house i = h} = n} := by
  rw [card_eq_sum_card_fiberwise (f := house) (t := {h | #{i | house i = h} = n})]
  · rw [sum_const_nat (m := n) fun h hh => ?_, mul_comm]
    rw [mem_filter] at hh
    have hfib : filter (fun a => house a = h) (filter (fun i => householdSizeOf house i = n) univ) =
        filter (fun i => house i = h) univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun hi => hi.2, fun hi => ⟨?_, hi⟩⟩
      rw [householdSizeOf, hi]
      exact hh.2
    rw [hfib, hh.2]
  · intro i hi
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
    exact hi

/- The households, sorted by size. -/
theorem sum_card_households (U : Finset ℕ) (hU : ∀ h : Fin H, #{i | house i = h} ∈ U) :
    ∑ n ∈ U, #{h | #{i | house i = h} = n} = H := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin H))) (t := U)
    (f := fun h => #{i | house i = h}) fun h _ => hU h
  rw [card_univ, Fintype.card_fin] at h
  exact h.symm

/- The individuals, sorted by the size of their household. -/
theorem sum_mul_card_households (U : Finset ℕ) (hU : ∀ i : Fin N, householdSizeOf house i ∈ U) :
    ∑ n ∈ U, n * #{h | #{i | house i = h} = n} = N := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := U)
    (f := householdSizeOf house) fun i _ => hU i
  rw [card_univ, Fintype.card_fin] at h
  exact (sum_congr rfl fun n _ => (card_householdSizeOf_eq house n).symm).trans h.symm

/- If the fractions `k n` of the households of each size sum to one over `1 ≤ n ≤ nmax`, then
every household has between `1` and `nmax` members. -/
theorem householdSizeOf_mem_Icc {nmax : ℕ} {k : ℕ → ℝ}
    (hk1 : ∑ n ∈ Icc 1 nmax, k n = 1)
    (hpop : ∀ n, k n = (#{h | #{i | house i = h} = n} : ℝ) / H) (i : Fin N) :
    householdSizeOf house i ∈ Icc 1 nmax := by
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos (house i)).ne'
  have hsum : ∑ n ∈ Icc 1 nmax, #{h | #{i | house i = h} = n} = H := by
    have h := hk1
    simp only [hpop, ← sum_div, div_eq_one_iff_eq hH] at h
    exact_mod_cast h
  have hzero (n : ℕ) (hn : n ∉ Icc 1 nmax) : #{h | #{i | house i = h} = n} = 0 := by
    have hU := sum_card_households house (insert n (Icc 1 nmax) ∪ range (N + 1)) fun h =>
      mem_union_right _ (mem_range.2 (Nat.lt_succ_of_le
        ((card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin]))))
    have hle := sum_le_sum_of_subset (f := fun n => #{h | #{i | house i = h} = n})
      (subset_union_left (s₁ := insert n (Icc 1 nmax)) (s₂ := range (N + 1)))
    rw [sum_insert hn, hsum, hU] at hle
    omega
  have hpos : 0 < householdSizeOf house i := card_pos.2 ⟨i, by simp⟩
  by_contra hi
  have h0 := hzero _ hi
  rw [card_eq_zero, filter_eq_empty_iff] at h0
  exact h0 (mem_univ (house i)) rfl

/- The household size of a uniformly random individual is `n` with probability
`#{i | householdSizeOf house i = n} / N`. -/
theorem uniformIndividual_map_apply [NeZero N] (n : ℕ) :
    ((uniformIndividual N).map (householdSizeOf house) n).toReal =
      (#{i | householdSizeOf house i = n} : ℝ) / N := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [uniformIndividual_apply]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
  congr 3
  ext i
  simp [eq_comm]

/- The state of the household of a uniformly random index case is `(n, c)` with probability
`#{i | householdSizeOf house i = n} / N` times the probability of the chain `c`. -/
theorem newHouseholdState_apply [NeZero N] (ρ : ℕ → ℝ≥0) (n : ℕ) (c : List ℕ) :
    (newHouseholdState house ρ (n, c)).toReal =
      (#{i | householdSizeOf house i = n} : ℝ) / N *
        (householdChain (escapeProb (ρ n)) n c).toReal := by
  rw [newHouseholdState, PMF.bind_apply, tsum_fintype]
  simp only [uniformIndividual_apply, map_apply_ctor Prod.mk fun _ _ _ _ => Prod.mk_inj, mul_ite,
    mul_zero]
  rw [sum_congr rfl fun i _ => ite_congr rfl (fun h => by rw [← h]) fun _ => rfl, ← sum_filter,
    sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv, mul_assoc]
  congr 3
  ext i
  simp [eq_comm]

/- In a population whose fractions `k` of households of each size sum to `1` over
`1 ≤ n ≤ nmax`, the size-biased weight `sizeBiased nmax k n` is the fraction of individuals whose
household has `n` members, the probability that a uniformly random individual's does. -/
theorem sizeBiased_eq_card_div [NeZero N] {nmax : ℕ} {k : ℕ → ℝ}
    (hk1 : ∑ n ∈ Icc 1 nmax, k n = 1)
    (hpop : ∀ n, k n = (#{h | #{i | house i = h} = n} : ℝ) / H) (n : ℕ) :
    sizeBiased nmax k n = (#{i | householdSizeOf house i = n} : ℝ) / N := by
  have hH : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos (house 0)).ne'
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hmem := householdSizeOf_mem_Icc house hk1 hpop
  have hden : ∑ m ∈ Icc 1 nmax, (m : ℝ) * k m = N / H := by
    simp only [hpop, mul_div_assoc', ← sum_div]
    congr 1
    exact_mod_cast sum_mul_card_households house (Icc 1 nmax) hmem
  rw [card_householdSizeOf_eq, sizeBiased]
  split_ifs with hn
  · rw [hden, hpop]
    push_cast
    field_simp
  · -- A household of `n ∉ [1, nmax]` members would have a member `i` with that size.
    have h0 : n * #{h | #{i | house i = h} = n} = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact zero_mul _
      · have hempty : filter (fun h => #{i | house i = h} = n) univ = ∅ := by
          rw [filter_eq_empty_iff]
          intro h _ hh
          obtain ⟨i, hi⟩ : ∃ i, house i = h := by
            by_contra hne
            push Not at hne
            rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => hne i)] at hh
            omega
          apply hn
          rw [← hh, ← hi]
          exact hmem i
        rw [hempty, card_empty, mul_zero]
    simp [h0]

end Population

/-! ### Weights of household states and generations -/

section Model

variable {nmax : ℕ} {k : ℕ → ℝ} (ρ : ℕ → ℝ≥0)

private theorem sum_mul_pos (hk : ∀ n, 0 ≤ k n) (hk1 : ∑ n ∈ Icc 1 nmax, k n = 1) :
    0 < ∑ m ∈ Icc 1 nmax, (m : ℝ) * k m := by
  have h : ∑ m ∈ Icc 1 nmax, k m ≤ ∑ m ∈ Icc 1 nmax, (m : ℝ) * k m :=
    sum_le_sum fun m hm => le_mul_of_one_le_left (hk m) (by exact_mod_cast (mem_Icc.1 hm).1)
  linarith

theorem sizeBiased_nonneg (hk : ∀ n, 0 ≤ k n) (n : ℕ) : 0 ≤ sizeBiased nmax k n := by
  unfold sizeBiased
  split_ifs
  · exact div_nonneg (mul_nonneg n.cast_nonneg (hk n))
      (sum_nonneg fun m _ => mul_nonneg m.cast_nonneg (hk m))
  · exact le_rfl

theorem sum_sizeBiased (hk : ∀ n, 0 ≤ k n) (hk1 : ∑ n ∈ Icc 1 nmax, k n = 1) :
    ∑ n ∈ Icc 1 nmax, sizeBiased nmax k n = 1 := by
  rw [sum_congr rfl fun n hn => by rw [sizeBiased, ite_eq_left hn], ← sum_div,
    div_self (sum_mul_pos hk hk1).ne']

theorem stateLaw_nonneg (hk : ∀ n, 0 ≤ k n) (X : ℕ × List ℕ) : 0 ≤ stateLaw nmax k ρ X :=
  mul_nonneg (sizeBiased_nonneg hk _) ENNReal.toReal_nonneg

/- For any real `k`, the weight `stateLaw nmax k ρ X` vanishes unless the household size is in
`[1, nmax]` and the chain has positive probability. -/
theorem stateLaw_ne_zero {X : ℕ × List ℕ} (h : stateLaw nmax k ρ X ≠ 0) :
    X.1 ∈ Icc 1 nmax ∧ householdChain (escapeProb (ρ X.1)) X.1 X.2 ≠ 0 := by
  refine ⟨?_, fun h0 => h (by simp [stateLaw, h0])⟩
  by_contra hn
  exact h (by simp [stateLaw, sizeBiased, hn])

private lemma stateLaw_eq_toReal (hk : ∀ n, 0 ≤ k n) (X : ℕ × List ℕ) :
    stateLaw nmax k ρ X = (ENNReal.ofReal (sizeBiased nmax k X.1) *
      householdChain (escapeProb (ρ X.1)) X.1 X.2).toReal := by
  rw [stateLaw, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sizeBiased_nonneg hk _)]

private lemma tsum_stateLaw_ennreal (hk : ∀ n, 0 ≤ k n) (hk1 : ∑ n ∈ Icc 1 nmax, k n = 1) :
    ∑' X : ℕ × List ℕ, ENNReal.ofReal (sizeBiased nmax k X.1) *
      householdChain (escapeProb (ρ X.1)) X.1 X.2 = 1 := by
  rw [tsum_prod']
  simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  rw [tsum_eq_sum (s := Icc 1 nmax) fun n hn => by rw [sizeBiased, ite_eq_right hn,
      ENNReal.ofReal_zero], ← ENNReal.ofReal_sum_of_nonneg fun n _ => sizeBiased_nonneg hk n,
    sum_sizeBiased hk hk1, ENNReal.ofReal_one]

/- For fractions `k n ≥ 0` summing to `1` over `1 ≤ n ≤ nmax`, the state law is a probability
law. -/
theorem hasSum_stateLaw (hk : ∀ n, 0 ≤ k n) (hk1 : ∑ n ∈ Icc 1 nmax, k n = 1) :
    HasSum (stateLaw nmax k ρ) 1 := by
  have h := ENNReal.hasSum_toReal (by rw [tsum_stateLaw_ennreal ρ hk hk1]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq fun X => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (PMF.apply_ne_top _ _), tsum_stateLaw_ennreal ρ hk hk1, ENNReal.toReal_one] at h
  convert h using 1
  funext X
  exact stateLaw_eq_toReal ρ hk X

private lemma summable_mul_stateLaw (hk : ∀ n, 0 ≤ k n) (hk1 : ∑ n ∈ Icc 1 nmax, k n = 1)
    (g : ℕ × List ℕ → ℝ) (B : ℝ) (hg : ∀ X, stateLaw nmax k ρ X ≠ 0 → |g X| ≤ B) :
    Summable fun X => g X * stateLaw nmax k ρ X := by
  refine Summable.of_norm_bounded ((hasSum_stateLaw ρ hk hk1).summable.mul_left B) fun X => ?_
  by_cases h : stateLaw nmax k ρ X = 0
  · simp [h]
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (stateLaw_nonneg ρ hk X)]
    exact mul_le_mul_of_nonneg_right (hg X h) (stateLaw_nonneg ρ hk X)

/- For fractions `k n ≥ 0` summing to `1` over `1 ≤ n ≤ nmax`, `μ₁ = 1`: every chain of positive
probability starts with the one index case. -/
theorem generationMean_one (hk : ∀ n, 0 ≤ k n) (hk1 : ∑ n ∈ Icc 1 nmax, k n = 1) :
    generationMean nmax k ρ 1 = 1 := by
  rw [generationMean, ← (hasSum_stateLaw ρ hk hk1).tsum_eq]
  refine tsum_congr fun X => ?_
  by_cases h : stateLaw nmax k ρ X = 0
  · simp [h]
  · obtain ⟨hn, hc⟩ := stateLaw_ne_zero ρ h
    obtain ⟨⟨l, hl⟩, -, -⟩ := householdChain_support _ (mem_Icc.1 hn).1 _ hc
    simp [generation, hl]

/- For any real `k`, `μᵢ = 0` for `i > nmax`: the chains of the states of nonzero weight have at
most `nmax` generations. -/
theorem generationMean_eq_zero {i : ℕ} (hi : nmax < i) : generationMean nmax k ρ i = 0 := by
  rw [generationMean]
  refine (tsum_congr fun X => ?_).trans tsum_zero
  by_cases h : stateLaw nmax k ρ X = 0
  · simp [h]
  · obtain ⟨hn, hc⟩ := stateLaw_ne_zero ρ h
    obtain ⟨-, hlen, -⟩ := householdChain_support _ (mem_Icc.1 hn).1 _ hc
    have hg : generation X.2 i = 0 := by
      rw [generation, ite_eq_right (by omega), List.getD_eq_default _ _ (by
        rw [hlen]; have := (mem_Icc.1 hn).2; omega)]
    simp [hg]

private lemma sum_range_getD (c : List ℕ) {N : ℕ} (hc : c.length ≤ N) :
    ∑ j ∈ range N, c.getD j 0 = c.sum := by
  induction c generalizing N with
  | nil => simp
  | cons a c ih =>
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by simp at hc; omega)
    rw [sum_range_succ', List.sum_cons, add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih (by simp at hc; omega)]

/- The generations `1, …, N` of a chain with at most `N` generations add up to its total. -/
theorem sum_generation (c : List ℕ) {N : ℕ} (hc : c.length ≤ N) :
    ∑ i ∈ Icc 1 N, generation c i = c.sum := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    ← sum_range_getD c hc]
  exact sum_congr rfl fun j _ => by simp [generation, add_comm]

/- For fractions `k n ≥ 0` summing to `1` over `1 ≤ n ≤ nmax`, the generation weights
`μ₁, …, μ_nmax` add up to `∑_X |c| f X`, where `|c|` is the sum of the entries of the chain `c` of
`X = (n, c)`: the mean total number of cases under the law `f`. -/
theorem sum_generationMean (hk : ∀ n, 0 ≤ k n) (hk1 : ∑ n ∈ Icc 1 nmax, k n = 1) :
    ∑ i ∈ Icc 1 nmax, generationMean nmax k ρ i =
      ∑' X : ℕ × List ℕ, (X.2.sum : ℝ) * stateLaw nmax k ρ X := by
  have hbound (i : ℕ) (X : ℕ × List ℕ) (h : stateLaw nmax k ρ X ≠ 0) :
      |(generation X.2 i : ℝ)| ≤ nmax := by
    obtain ⟨hn, hc⟩ := stateLaw_ne_zero ρ h
    obtain ⟨-, hlen, hsum⟩ := householdChain_support _ (mem_Icc.1 hn).1 _ hc
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hle : generation X.2 i ≤ X.2.sum := by
      unfold generation
      split_ifs
      · exact Nat.zero_le _
      · rw [List.getD_eq_getElem?_getD]
        rcases h' : X.2[i - 1]? with _ | x
        · simp
        · simpa using List.le_sum_of_mem (List.mem_of_getElem? h')
    exact_mod_cast hle.trans (hsum.trans (mem_Icc.1 hn).2)
  simp only [generationMean]
  rw [← Summable.tsum_finsetSum fun i _ => summable_mul_stateLaw ρ hk hk1 _ _ (hbound i)]
  refine tsum_congr fun X => ?_
  rw [← sum_mul]
  by_cases h : stateLaw nmax k ρ X = 0
  · simp [h]
  · obtain ⟨hn, hc⟩ := stateLaw_ne_zero ρ h
    obtain ⟨-, hlen, -⟩ := householdChain_support _ (mem_Icc.1 hn).1 _ hc
    congr 1
    exact_mod_cast sum_generation X.2 (hlen.trans_le (mem_Icc.1 hn).2)

end Model

/-- **Reed–Frost chain probabilities in size-biased households.** Let `nmax : ℕ`, let `k n ≥ 0` be
the fractions of households of `n` members, with `∑_{n=1}^{nmax} k n = 1`, and let `ρ n ≥ 0` and
`Q n = exp (-ρ n)`. Write `f = stateLaw nmax k ρ`, `k̃ = sizeBiased nmax k` and
`μᵢ = generationMean nmax k ρ i`.

1. (Proposition 1) For `n ≥ 1` and all `m s : ℕ → ℕ`, written `mᵢ = m i` and `sᵢ = s i`, with
   `m₁ = 1`, `s₁ = n - 1`, and `sᵢ₊₁ = sᵢ - mᵢ₊₁` and `mᵢ₊₁ ≤ sᵢ` for `1 ≤ i < n`, the Reed–Frost
   household chain law `householdChain (Q n) n` gives the chain `(m₁, …, mₙ)` the probability
   `∏_{i=1}^{n-1} C(sᵢ, mᵢ₊₁) (1 - (Q n) ^ mᵢ) ^ mᵢ₊₁ ((Q n) ^ mᵢ) ^ (sᵢ - mᵢ₊₁)`.
2. (Proposition 2) For all `N ≥ 1` and `H`, and every assignment `house : Fin N → Fin H` of `N`
   individuals to `H` households such that, for every `n`, a fraction `k n` of the households
   have `n` members: for every `n`, the household of a uniformly random individual has `n`
   members with probability `k̃ n`; and the state `(n, c)` of that household, where `n` is its
   size and `c` its chain under `householdChain (Q n) n` from that individual as index case, has
   the law `f`.
3. `f X ≥ 0` for every `X`, and `f` sums to `1`.
4. `μ₁ = 1`.
5. `μᵢ = 0` for every `i > nmax`, and `∑_{i=1}^{nmax} μᵢ = ∑_X |c| f X`, summed over all states
   `X = (n, c)`, where `|c|` is the sum of the entries of the chain `c`, its total number of
   cases.

Source: C. Fraser (2007), Methods: Eqs. (24), (29), (30) and (32); the text's Reed–Frost escape
probability `(Q_n) ^ m` per generation, by which `mᵢ₊₁` has success probability `1 - (Q_n) ^ mᵢ`
(Eq. (25) prints `(Q_n) ^ m_i` as the binomial's parameter); the size-biased law as the law of the
household size of an individual sampled at random; and `μ = ∑ᵢ μᵢ`, stated after Eq. (32). -/
theorem reed_frost_household_chains (nmax : ℕ) (k : ℕ → ℝ) (ρ : ℕ → ℝ≥0)
    (hk : ∀ n, 0 ≤ k n) (hk1 : ∑ n ∈ Icc 1 nmax, k n = 1) :
    (∀ n, 1 ≤ n → ∀ m s : ℕ → ℕ, m 1 = 1 → s 1 = n - 1 →
      (∀ i, 1 ≤ i → i < n → s (i + 1) = s i - m (i + 1)) →
      (∀ i, 1 ≤ i → i < n → m (i + 1) ≤ s i) →
      (householdChain (escapeProb (ρ n)) n (List.ofFn fun i : Fin n => m ((i : ℕ) + 1))).toReal =
        ∏ i ∈ Ico 1 n, ((s i).choose (m (i + 1)) : ℝ) *
          (1 - Real.exp (-(ρ n : ℝ)) ^ m i) ^ m (i + 1) *
          (Real.exp (-(ρ n : ℝ)) ^ m i) ^ (s i - m (i + 1))) ∧
    (∀ (N H : ℕ) [NeZero N] (house : Fin N → Fin H),
      (∀ n, k n = (#{h | #{i | house i = h} = n} : ℝ) / H) →
      (∀ n, ((uniformIndividual N).map (householdSizeOf house) n).toReal =
        sizeBiased nmax k n) ∧
      ∀ X, (newHouseholdState house ρ X).toReal = stateLaw nmax k ρ X) ∧
    (∀ X, 0 ≤ stateLaw nmax k ρ X) ∧ HasSum (stateLaw nmax k ρ) 1 ∧
    generationMean nmax k ρ 1 = 1 ∧
    (∀ i, nmax < i → generationMean nmax k ρ i = 0) ∧
    ∑ i ∈ Icc 1 nmax, generationMean nmax k ρ i =
      ∑' X : ℕ × List ℕ, (X.2.sum : ℝ) * stateLaw nmax k ρ X := by
  refine ⟨fun n hn m s hm hs₁ hs _ => householdChain_ofFn _ hn m s hm hs₁ hs,
    fun N H _ house hpop => ⟨fun n => ?_, fun X => ?_⟩, stateLaw_nonneg ρ hk,
    hasSum_stateLaw ρ hk hk1, generationMean_one ρ hk hk1,
    fun i hi => generationMean_eq_zero ρ hi, sum_generationMean ρ hk hk1⟩
  · rw [uniformIndividual_map_apply, sizeBiased_eq_card_div house hk1 hpop]
  · obtain ⟨n, c⟩ := X
    rw [newHouseholdState_apply, ← sizeBiased_eq_card_div house hk1 hpop]
    rfl

end Domains.Biology.Epidemiology.ReedFrostHousehold
