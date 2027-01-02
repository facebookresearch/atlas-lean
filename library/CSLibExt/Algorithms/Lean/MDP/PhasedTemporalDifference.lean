/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticPolicy
public import MathlibExt.Data.IteratedProd
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Phased temporal differences: bias and variance of `k`-step returns

In one phase of phased temporal differences, `n` independent paths `S₀ = s, S₁, …, S_k` of a
Markov chain are drawn from every state `s`, and an estimate `W` of the value `V` is replaced by
the mean over the paths of the `k`-step return `∑_{i<k} γ^i r(S_i) + γ^k W(S_k)`. Paths of length
`k` are the elements of `ChainPath S k`, `pathMass` is their probability, and `phaseMass` the
probability of the `n` paths from every state.

## Main results

* `phasedTD_one_phase`: on one event of probability at least `1 - δ`, for every estimate `W` at
  once, the new estimate is within `c ρ_k √(log (2 |S| / δ) / (2 n)) + γ^k ‖W - V‖` of `V`, with
  `ρ_k = √((1 - γ^(2k)) / (1 - γ²))`.
* `phasedTD_phases`: on the same event, after `T` phases with these samples, or with any samples
  of the event, the error is at most `γ^(kT) ‖W₀ - V‖ + E (1 - γ^(kT)) / (1 - γ^k)`; and `T` fresh
  samples all lie in the event with probability at least `1 - T δ`.

## Implementation notes

The return of a path minus `V(s)` is a sum of martingale differences, the `i`-th in an interval of
length `γ^i c`; Hoeffding's lemma
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` for the law of one step,
applied by induction on `k`, bounds its moment generating function, and Chernoff's bound over the
`n` paths and a union bound over the states give the event.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

universe u

/-- **Paths of a chain.** For a type $S$ of states and a length $k$, the paths of $k$ steps from a
start that is not part of the path: the only path of $0$ steps is empty, and a path of $k + 1$ steps
is a next state with a path of $k$ steps from it.

Source: introduced here as notation. -/
abbrev ChainPath (S : Type u) : ℕ → Type u := IteratedProd S

variable {S : Type u} [Fintype S]

/-- **Equality of paths is decidable.** For a type $S$ of states with decidable equality and every
length $k$, the equality of two paths of $k$ steps is decidable.

Source: introduced here as notation. -/
instance ChainPath.instDecidableEq [DecidableEq S] : ∀ k, DecidableEq (ChainPath S k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | k + 1 =>
    letI := ChainPath.instDecidableEq k
    inferInstanceAs (DecidableEq (S × ChainPath S k))

/-- **Probability of a path.** For real numbers $P(s, s')$, a start $s_0$ and a path
$(s_1, \dots, s_k)$ of $k$ steps, the product $\prod_{i < k} P(s_i, s_{i+1})$, which is $1$ for
$k = 0$. For a transition matrix $P$ it is the probability that the first $k$ states after $s_0$ are
$s_1, \dots, s_k$.

Source: introduced here as notation. -/
noncomputable def pathMass (P : S → S → ℝ) : (k : ℕ) → S → ChainPath S k → ℝ
  | 0, _, _ => 1
  | k + 1, s, p => P s p.1 * pathMass P k p.1 p.2

/-- **Return of a path with an estimate at its last state.** For rewards $r(s)$, a number $\gamma$,
an estimate $W(s)$, a start $s_0$ and a path $(s_1, \dots, s_k)$ of $k$ steps, the number
$\sum_{i < k} \gamma^i r(s_i) + \gamma^k W(s_k)$, which is $W(s_0)$ for $k = 0$.

Source: the $k$-step return of M. Kearns and S. Singh, *Bias-Variance Error Bounds for Temporal
Difference Updates*, Proceedings of the Thirteenth Annual Conference on Computational Learning
Theory (COLT 2000); written here
for one path. -/
noncomputable def pathReturn (r : S → ℝ) (γ : ℝ) (W : S → ℝ) : (k : ℕ) → S → ChainPath S k → ℝ
  | 0, s, _ => W s
  | k + 1, s, p => r s + γ * pathReturn r γ W k p.1 p.2

/-- **Last state of a path.** For a start $s_0$ and a path $(s_1, \dots, s_k)$ of $k$ steps, the
state $s_k$, which is $s_0$ for $k = 0$.

Source: introduced here as notation. -/
def pathEnd : (k : ℕ) → S → ChainPath S k → S
  | 0, s, _ => s
  | k + 1, _, p => pathEnd k p.1 p.2

/-- **Probability of the paths of one phase.** For real numbers $P(s, s')$ and a family that gives
every state $s$ of a finite type $n$ paths of $k$ steps from $s$, the product over all states and
all $n$ paths of the probabilities of the paths. For a transition matrix $P$ it is the probability
of the family when all these paths are drawn independently.

Source: introduced here as notation. -/
noncomputable def phaseMass (P : S → S → ℝ) {n k : ℕ} (ω : S → Fin n → ChainPath S k) : ℝ :=
  ∏ s, ∏ j, pathMass P k s (ω s j)

/-- **Phased update.** For rewards $r(s)$, a number $\gamma$, an estimate $W(s)$ and a family of $n$
paths of $k$ steps from every state, the new estimate at a state $s$: the mean of the returns
$\sum_{i < k} \gamma^i r(s_i) + \gamma^k W(s_k)$ of the $n$ paths from $s$, which is $0$ for $n = 0$
by the convention $1/0 = 0$.

Source: the phased update of M. Kearns and S. Singh, *Bias-Variance Error Bounds for Temporal
Difference Updates*, Proceedings of the Thirteenth Annual Conference on Computational Learning
Theory (COLT 2000). -/
noncomputable def phaseUpdate (r : S → ℝ) (γ : ℝ) (W : S → ℝ) {n k : ℕ}
    (ω : S → Fin n → ChainPath S k) (s : S) : ℝ :=
  (1 / n : ℝ) * ∑ j, pathReturn r γ W k s (ω s j)

/-! ### Probabilities of paths -/

section Mass

variable {P : S → S → ℝ}

-- With weights summing to `1` in every coordinate, the marginal of one coordinate.
private theorem sum_prod_mul_eq {κ X : Type*} [Fintype κ] [DecidableEq κ] [Fintype X]
    (f : κ → X → ℝ) (hf : ∀ k, ∑ x, f k x = 1) (k₀ : κ) (g : X → ℝ) :
    ∑ ω : κ → X, (∏ k, f k (ω k)) * g (ω k₀) = ∑ x, f k₀ x * g x := by
  let F : κ → X → ℝ := fun k x => f k x * if k = k₀ then g x else 1
  have h1 : ∀ ω : κ → X, ∏ k, F k (ω k) = (∏ k, f k (ω k)) * g (ω k₀) := fun ω => by
    simp only [F, prod_mul_distrib, Fintype.prod_ite_eq']
  have h2 : ∏ k, ∑ x, F k x = ∑ x, f k₀ x * g x := by
    rw [Fintype.prod_eq_single k₀ fun k hk => by simp [F, hk, hf k]]
    simp [F]
  rw [← h2, Fintype.prod_sum]
  exact (sum_congr rfl fun ω _ => h1 ω).symm

-- Probabilities of paths are nonnegative.
private theorem pathMass_nonneg (hP : IsRowStochastic P) :
    ∀ k s (p : ChainPath S k), 0 ≤ pathMass P k s p
  | 0, _, _ => zero_le_one
  | k + 1, _, _ => mul_nonneg (hP.1 _ _) (pathMass_nonneg hP k _ _)

-- The probabilities of the paths from a state sum to `1`.
private theorem sum_pathMass (hP : IsRowStochastic P) :
    ∀ k s, ∑ p : ChainPath S k, pathMass P k s p = 1
  | 0, _ => by simp [pathMass]
  | k + 1, s => by
    change ∑ p : S × ChainPath S k, P s p.1 * pathMass P k p.1 p.2 = 1
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, sum_pathMass hP k, mul_one]
    exact hP.2 s

-- The products of the probabilities of `n` paths from one state sum to `1`.
private theorem sum_prod_pathMass (hP : IsRowStochastic P) (n k : ℕ) (s : S) :
    ∑ w : Fin n → ChainPath S k, ∏ j, pathMass P k s (w j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (p : ChainPath S k) => pathMass P k s p)]
  simp [sum_pathMass hP k s]

variable [DecidableEq S]

omit [DecidableEq S] in
-- Probabilities of samples are nonnegative.
private theorem phaseMass_nonneg (hP : IsRowStochastic P) {n k : ℕ}
    (ω : S → Fin n → ChainPath S k) : 0 ≤ phaseMass P ω :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => pathMass_nonneg hP _ _ _

-- The law of the `n` paths from one state.
private theorem sum_phaseMass_mul (hP : IsRowStochastic P) (n k : ℕ) (s : S)
    (g : (Fin n → ChainPath S k) → ℝ) :
    ∑ ω : S → Fin n → ChainPath S k, phaseMass P ω * g (ω s) =
      ∑ w : Fin n → ChainPath S k, (∏ j, pathMass P k s (w j)) * g w :=
  sum_prod_mul_eq (fun s (w : Fin n → ChainPath S k) => ∏ j, pathMass P k s (w j))
    (fun s => sum_prod_pathMass hP n k s) s g

-- The probabilities of the samples sum to `1`.
private theorem sum_phaseMass (hP : IsRowStochastic P) (n k : ℕ) :
    ∑ ω : S → Fin n → ChainPath S k, phaseMass P ω = 1 := by
  unfold phaseMass
  rw [← Fintype.prod_sum (fun s (w : Fin n → ChainPath S k) => ∏ j, pathMass P k s (w j))]
  exact prod_eq_one fun s _ => sum_prod_pathMass hP n k s

end Mass

/-! ### Concentration for finite laws -/

section Concentration

omit [Fintype S] in
-- Hoeffding's lemma for a finite law: a centered variable with values in an interval of length
-- `c` on the support of the law.
private theorem sum_mul_exp_le {X : Type*} [Fintype X] {q : X → ℝ} (hq0 : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) {D : X → ℝ} (hD0 : ∑ x, q x * D x = 0) {c : ℝ}
    (hc : ∀ x x', q x ≠ 0 → q x' ≠ 0 → D x - D x' ≤ c) (t : ℝ) :
    ∑ x, q x * Real.exp (t * D x) ≤ Real.exp (t ^ 2 * c ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace X := ⊤
  have : MeasurableSingletonClass X := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  -- the smallest value on the support
  have hsupp : (univ.filter fun x => q x ≠ 0).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    simp only [mem_univ, ne_eq, not_not, true_implies] at h
    simp [h] at hq1
  obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image _ D hsupp
  have hx₀' : q x₀ ≠ 0 := (mem_filter.1 hx₀).2
  have hc0 : 0 ≤ c := by simpa using hc x₀ x₀ hx₀' hx₀'
  set a := D x₀
  -- the variable, set to `a` off the support
  let D' : X → ℝ := fun x => if q x = 0 then a else D x
  have hD' : ∀ x, D' x ∈ Set.Icc a (a + c) := fun x => by
    by_cases hx : q x = 0
    · simp [D', hx, hc0]
    · simp only [D', hx, ite_false, Set.mem_Icc]
      exact ⟨hmin x (mem_filter.2 ⟨mem_univ x, hx⟩), by linarith [hc x x₀ hx hx₀']⟩
  have hq : ∀ x (g : ℝ → ℝ), q x * g (D' x) = q x * g (D x) := fun x g => by
    by_cases hx : q x = 0 <;> simp [D', hx]
  have hq' : ∀ x, q x * D' x = q x * D x := fun x => by
    by_cases hx : q x = 0 <;> simp [D', hx]
  set ν : MeasureTheory.Measure X := (PMF.ofFintype (fun x => ENNReal.ofReal (q x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hq0 x, hq1, ENNReal.ofReal_one])).toMeasure
  have hν : ∀ x, ν.real {x} = q x := fun x => by
    rw [MeasureTheory.measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (hq0 x)]
  have hint : ∀ g : X → ℝ, ∫ x, g x ∂ν = ∑ x, q x * g x := fun g => by
    rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
    simp only [hν, smul_eq_mul]
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := ν)
    (measurable_of_finite D').aemeasurable (Filter.Eventually.of_forall hD')
    (by rw [hint, sum_congr rfl fun x _ => hq' x]; exact hD0)
  have hle := hsg.mgf_le t
  rw [ProbabilityTheory.mgf, hint] at hle
  have e1 : ∑ x, q x * Real.exp (t * D x) = ∑ x, q x * Real.exp (t * D' x) :=
    sum_congr rfl fun x _ => (hq x fun y => Real.exp (t * y)).symm
  rw [e1]
  refine hle.trans (le_of_eq (congrArg Real.exp ?_))
  simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg hc0, NNReal.coe_ofNat]
  ring

omit [Fintype S] in
-- Chernoff's bound for one tail of the mean of `n` independent draws.
private theorem sum_prod_le_of_mgf_one {X : Type*} [Fintype X] {q : X → ℝ} (hq0 : ∀ x, 0 ≤ q x)
    {Z : X → ℝ} {σ2 : ℝ} (hσ : 0 < σ2)
    (hmgf : ∀ t, ∑ x, q x * Real.exp (t * Z x) ≤ Real.exp (t ^ 2 * σ2 / 8)) (n : ℕ) {u : ℝ}
    (hu : 0 ≤ u) :
    ∑ w : Fin n → X, (∏ j, q (w j)) * (if n * u ≤ ∑ j, Z (w j) then 1 else 0) ≤
      Real.exp (-2 * n * u ^ 2 / σ2) := by
  set t := 4 * u / σ2
  have ht : 0 ≤ t := by positivity
  calc ∑ w : Fin n → X, (∏ j, q (w j)) * (if n * u ≤ ∑ j, Z (w j) then 1 else 0)
      ≤ ∑ w : Fin n → X, (∏ j, q (w j)) * Real.exp (t * (∑ j, Z (w j) - n * u)) := by
        refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_
          (prod_nonneg fun j _ => hq0 _)
        split_ifs with h
        · exact Real.one_le_exp (mul_nonneg ht (by linarith))
        · exact (Real.exp_pos _).le
    _ = Real.exp (-(t * n * u)) * ∏ j : Fin n, ∑ x, q x * Real.exp (t * Z x) := by
        rw [Fintype.prod_sum (fun (_ : Fin n) x => q x * Real.exp (t * Z x)), mul_sum]
        refine sum_congr rfl fun w _ => ?_
        rw [mul_sub, Real.exp_sub, mul_sum, Real.exp_sum, prod_mul_distrib]
        rw [show t * (n * u) = t * n * u by ring, Real.exp_neg]
        field_simp
    _ ≤ Real.exp (-(t * n * u)) * ∏ _j : Fin n, Real.exp (t ^ 2 * σ2 / 8) := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ => sum_nonneg fun x _ =>
          mul_nonneg (hq0 x) (Real.exp_pos _).le) fun j _ => hmgf t) (Real.exp_pos _).le
    _ = Real.exp (-2 * n * u ^ 2 / σ2) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        simp only [t]
        field_simp
        ring

omit [Fintype S] in
-- Chernoff's bound for the mean of `n` independent draws, both tails.
private theorem sum_prod_le_of_mgf {X : Type*} [Fintype X] {q : X → ℝ} (hq0 : ∀ x, 0 ≤ q x)
    {Z : X → ℝ} {σ2 : ℝ} (hσ : 0 < σ2)
    (hmgf : ∀ t, ∑ x, q x * Real.exp (t * Z x) ≤ Real.exp (t ^ 2 * σ2 / 8)) {n : ℕ}
    (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    ∑ w : Fin n → X, (∏ j, q (w j)) * (if u ≤ |(1 / n : ℝ) * ∑ j, Z (w j)| then 1 else 0) ≤
      2 * Real.exp (-2 * n * u ^ 2 / σ2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := sum_prod_le_of_mgf_one hq0 hσ hmgf n hu
  have h2 := sum_prod_le_of_mgf_one hq0 (Z := fun x => -Z x) hσ
    (fun t => by simpa [mul_neg, neg_mul] using hmgf (-t)) n hu
  calc _ ≤ ∑ w : Fin n → X, ((∏ j, q (w j)) * (if n * u ≤ ∑ j, Z (w j) then 1 else 0) +
        (∏ j, q (w j)) * (if n * u ≤ ∑ j, -Z (w j) then 1 else 0)) := by
        refine sum_le_sum fun w _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => hq0 _)
        have hsum : (n : ℝ) * ((1 / n) * ∑ j, Z (w j)) = ∑ j, Z (w j) := by field_simp
        by_cases h : u ≤ |(1 / n : ℝ) * ∑ j, Z (w j)|
        · simp only [h, ↓reduceIte]
          rcases le_abs'.1 h with h | h
          · have : (n : ℝ) * u ≤ ∑ j, -Z (w j) := by
              have := mul_le_mul_of_nonneg_left h hn'.le
              rw [hsum] at this
              rw [sum_neg_distrib]
              linarith
            simp only [this, ↓reduceIte]
            split_ifs <;> norm_num
          · have : (n : ℝ) * u ≤ ∑ j, Z (w j) := by
              have := mul_le_mul_of_nonneg_left h hn'.le
              rw [hsum] at this
              linarith
            simp only [this, ↓reduceIte]
            split_ifs <;> norm_num
        · simp only [h, ↓reduceIte]
          split_ifs <;> norm_num
    _ ≤ 2 * Real.exp (-2 * n * u ^ 2 / σ2) := by
        rw [sum_add_distrib]
        linarith

end Concentration

/-! ### Returns of paths -/

section Paths

variable {P : S → S → ℝ} {r : S → ℝ} {γ : ℝ}

omit [Fintype S] in
-- Two returns of a path differ by `γ^k` times the difference of the estimates at its end.
private theorem pathReturn_sub (W V : S → ℝ) :
    ∀ k s (p : ChainPath S k), pathReturn r γ W k s p - pathReturn r γ V k s p =
      γ ^ k * (W (pathEnd k s p) - V (pathEnd k s p))
  | 0, s, _ => by simp [pathReturn, pathEnd]
  | k + 1, s, p => by
    simp only [pathReturn, pathEnd]
    rw [pow_succ', mul_assoc, ← pathReturn_sub W V k p.1 p.2]
    ring

-- The moment generating function of the return of a path minus `V(s)`: the return is a sum of
-- martingale differences, the `i`-th in an interval of length `γ^i c`.
private theorem sum_pathMass_mul_exp_le (hP : IsRowStochastic P) (hγ0 : 0 ≤ γ) {V : S → ℝ}
    (hV : ∀ s, V s = r s + γ * ∑ y, P s y * V y) {c : ℝ}
    (hc : ∀ s y y', P s y ≠ 0 → P s y' ≠ 0 → γ * (V y - V y') ≤ c) :
    ∀ k s t, ∑ p : ChainPath S k, pathMass P k s p * Real.exp (t * (pathReturn r γ V k s p - V s)) ≤
      Real.exp (t ^ 2 * (c ^ 2 * ∑ i ∈ range k, γ ^ (2 * i)) / 8)
  | 0, s, t => by simp [pathMass, pathReturn]
  | k + 1, s, t => by
    have ih := sum_pathMass_mul_exp_le hP hγ0 hV hc k
    -- one step of the chain
    have hrange : ∀ y y', P s y ≠ 0 → P s y' ≠ 0 →
        (r s + γ * V y - V s) - (r s + γ * V y' - V s) ≤ c := fun y y' hy hy' => by
      linarith [hc s y y' hy hy']
    have hstep := sum_mul_exp_le (hP.1 s) (hP.2 s) (D := fun y => r s + γ * V y - V s)
      (by
        have e : ∀ y, P s y * (r s + γ * V y - V s) = (r s - V s) * P s y + γ * (P s y * V y) :=
          fun y => by ring
        simp only [e, sum_add_distrib, ← mul_sum, hP.2 s, mul_one]
        linarith [hV s])
      hrange t
    change ∑ p : S × ChainPath S k, P s p.1 * pathMass P k p.1 p.2 *
      Real.exp (t * (r s + γ * pathReturn r γ V k p.1 p.2 - V s)) ≤ _
    rw [Fintype.sum_prod_type]
    calc ∑ y, ∑ p, P s y * pathMass P k y p *
          Real.exp (t * (r s + γ * pathReturn r γ V k y p - V s))
        = ∑ y, P s y * Real.exp (t * (r s + γ * V y - V s)) *
            ∑ p, pathMass P k y p * Real.exp ((t * γ) * (pathReturn r γ V k y p - V y)) := by
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [show t * (r s + γ * pathReturn r γ V k y p - V s) =
            t * (r s + γ * V y - V s) + t * γ * (pathReturn r γ V k y p - V y) by ring,
            Real.exp_add]
          ring
      _ ≤ ∑ y, P s y * Real.exp (t * (r s + γ * V y - V s)) *
            Real.exp ((t * γ) ^ 2 * (c ^ 2 * ∑ i ∈ range k, γ ^ (2 * i)) / 8) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y (t * γ))
            (mul_nonneg (hP.1 s y) (Real.exp_pos _).le)
      _ ≤ Real.exp (t ^ 2 * c ^ 2 / 8) *
            Real.exp ((t * γ) ^ 2 * (c ^ 2 * ∑ i ∈ range k, γ ^ (2 * i)) / 8) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * (c ^ 2 * ∑ i ∈ range (k + 1), γ ^ (2 * i)) / 8) := by
          have key : ∑ i ∈ range (k + 1), γ ^ (2 * i) = 1 + γ ^ 2 * ∑ i ∈ range k, γ ^ (2 * i) := by
            rw [sum_range_succ', mul_sum, add_comm, mul_zero, pow_zero]
            congr 1
            exact sum_congr rfl fun i _ => by ring
          rw [← Real.exp_add, key]
          congr 1
          ring

-- With `c = 0`, every path of positive probability has return `V(s)`.
private theorem pathReturn_eq_of_range_zero (hP : IsRowStochastic P) {V : S → ℝ}
    (hV : ∀ s, V s = r s + γ * ∑ y, P s y * V y)
    (hc : ∀ s y y', P s y ≠ 0 → P s y' ≠ 0 → γ * (V y - V y') ≤ 0) :
    ∀ k s (p : ChainPath S k), pathMass P k s p ≠ 0 → pathReturn r γ V k s p = V s
  | 0, s, _, _ => rfl
  | k + 1, s, p, hp => by
    simp only [pathMass] at hp
    have hy : P s p.1 ≠ 0 := left_ne_zero_of_mul hp
    have ih := pathReturn_eq_of_range_zero hP hV hc k p.1 p.2 (right_ne_zero_of_mul hp)
    simp only [pathReturn, ih]
    -- `γ V` is constant on the support of `P s`, so it equals its mean
    have hconst : ∀ y, P s y * (γ * V y) = P s y * (γ * V p.1) := fun y => by
      by_cases hy' : P s y = 0
      · simp [hy']
      · have h1 := hc s y p.1 hy' hy
        have h2 := hc s p.1 y hy hy'
        rw [show γ * V y = γ * V p.1 by linarith]
    have hmean : ∑ y, P s y * (γ * V y) = γ * V p.1 := by
      rw [sum_congr rfl fun y _ => hconst y, ← sum_mul, hP.2 s, one_mul]
    have h2 : γ * ∑ y, P s y * V y = ∑ y, P s y * (γ * V y) := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    linarith [hV s]

end Paths

/-! ### The event and one phase -/

section Event

variable [DecidableEq S] {P : S → S → ℝ} {r : S → ℝ} {γ : ℝ}

omit [DecidableEq S] in
-- On the event, one phase moves any estimate to within the deviation plus `γ^k` times its error.
private theorem abs_phaseUpdate_sub_le {V : S → ℝ} {n k : ℕ} (hn : 0 < n) (hγ0 : 0 ≤ γ) {E : ℝ}
    (ω : S → Fin n → ChainPath S k)
    (hω : ∀ s, |(1 / n : ℝ) * ∑ j, pathReturn r γ V k s (ω s j) - V s| ≤ E) (W : S → ℝ)
    (s : S) : |phaseUpdate r γ W ω s - V s| ≤ E + γ ^ k * dist W V := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : phaseUpdate r γ W ω s - V s =
      ((1 / n : ℝ) * ∑ j, pathReturn r γ V k s (ω s j) - V s) +
        (1 / n : ℝ) * ∑ j, γ ^ k * (W (pathEnd k s (ω s j)) - V (pathEnd k s (ω s j))) := by
    have hsub : ∀ j, pathReturn r γ W k s (ω s j) = pathReturn r γ V k s (ω s j) +
        γ ^ k * (W (pathEnd k s (ω s j)) - V (pathEnd k s (ω s j))) := fun j => by
      linarith [pathReturn_sub (r := r) (γ := γ) W V k s (ω s j)]
    simp only [phaseUpdate, hsub, sum_add_distrib]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add (hω s) ?_)
  rw [abs_mul, abs_of_pos (by positivity)]
  calc (1 / n : ℝ) * |∑ j, γ ^ k * (W (pathEnd k s (ω s j)) - V (pathEnd k s (ω s j)))|
      ≤ (1 / n : ℝ) * ∑ _j : Fin n, γ ^ k * dist W V := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun j _ => ?_)) (by positivity)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 k)]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 k)
        rw [← Real.dist_eq]
        exact dist_le_pi_dist W V _
    _ = γ ^ k * dist W V := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

omit [DecidableEq S] in
-- The event of the theorems: from every state, the mean return of the value is within the
-- deviation bound of the value.
private theorem exists_event (hP : IsRowStochastic P) (r : S → ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {c : ℝ} (hc : ∀ s y y', P s y ≠ 0 → P s y' ≠ 0 →
      γ * (chainValue P hP γ hγ0 hγ1 r y - chainValue P hP γ hγ0 hγ1 r y') ≤ c)
    (k : ℕ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Finset (S → Fin n → ChainPath S k), 1 - δ ≤ ∑ ω ∈ G, phaseMass P ω ∧
      ∀ ω ∈ G, ∀ s, |(1 / n : ℝ) * ∑ j, pathReturn r γ (chainValue P hP γ hγ0 hγ1 r) k s (ω s j) -
        chainValue P hP γ hγ0 hγ1 r s| ≤
          c * Real.sqrt ((1 - γ ^ (2 * k)) / (1 - γ ^ 2)) *
            Real.sqrt (Real.log (2 * Fintype.card S / δ) / (2 * n)) := by
  classical
  set V := chainValue P hP γ hγ0 hγ1 r
  have hV : ∀ s, V s = r s + γ * ∑ y, P s y * V y := chainValue_eq hP hγ0 hγ1 r
  set L := Real.log (2 * Fintype.card S / δ)
  set E := c * Real.sqrt ((1 - γ ^ (2 * k)) / (1 - γ ^ 2)) * Real.sqrt (L / (2 * n))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let m : S → (Fin n → ChainPath S k) → ℝ := fun s w =>
    (1 / n : ℝ) * ∑ j, pathReturn r γ V k s (w j) - V s
  refine ⟨univ.filter fun ω => ∀ s, |m s (ω s)| ≤ E, ?_, fun ω hω => (mem_filter.1 hω).2⟩
  have hsplit := sum_filter_add_sum_filter_not univ (fun ω : S → Fin n → ChainPath S k =>
    ∀ s, |m s (ω s)| ≤ E) (phaseMass P)
  rw [sum_phaseMass hP n k] at hsplit
  suffices hbad : ∑ ω ∈ univ.filter (fun ω : S → Fin n → ChainPath S k =>
      ¬ ∀ s, |m s (ω s)| ≤ E), phaseMass P ω ≤ δ by linarith
  rcases isEmpty_or_nonempty S with hS | hS
  · rw [filter_false_of_mem fun ω _ => by simp]
    simpa using hδ.le
  -- the constant `c` is nonnegative
  have hc0 : 0 ≤ c := by
    obtain ⟨s₀⟩ := hS
    obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := P s₀)
      (by rw [hP.2 s₀]; exact one_ne_zero)
    simpa using hc s₀ y y hy hy
  have hE0 : 0 ≤ E := by positivity
  by_cases hdeg : c = 0 ∨ k = 0
  · -- every sample of positive probability lies in the event
    refine le_of_eq_of_le (sum_eq_zero fun ω hω => ?_) hδ.le
    by_contra hne
    refine (mem_filter.1 hω).2 fun s => ?_
    have hj : ∀ j, pathMass P k s (ω s j) ≠ 0 := fun j =>
      (prod_ne_zero_iff.1 ((prod_ne_zero_iff.1 hne) s (mem_univ s))) j (mem_univ j)
    have hR : ∀ j, pathReturn r γ V k s (ω s j) = V s := fun j => by
      rcases hdeg with h | h
      · exact pathReturn_eq_of_range_zero hP hV (fun s y y' hy hy' => h ▸ hc s y y' hy hy') k s
          (ω s j) (hj j)
      · subst h
        rfl
    simp only [m, hR, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (1 / n : ℝ) * (n * V s) - V s = 0 by field_simp; ring, abs_zero]
    exact hE0
  push Not at hdeg
  obtain ⟨hc', hk⟩ := hdeg
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc')
  -- the variance proxy
  set σ2 := c ^ 2 * ∑ i ∈ range k, γ ^ (2 * i)
  have hsum1 : 1 ≤ ∑ i ∈ range k, γ ^ (2 * i) := by
    calc (1 : ℝ) = γ ^ (2 * 0) := by simp
      _ ≤ ∑ i ∈ range k, γ ^ (2 * i) := single_le_sum (f := fun i => γ ^ (2 * i))
          (fun i _ => by positivity) (mem_range.2 (Nat.pos_of_ne_zero hk))
  have hσ : 0 < σ2 := by positivity
  -- the bound for one state
  have hstate : ∀ s, ∑ ω, phaseMass P ω * (if E < |m s (ω s)| then 1 else 0) ≤
      2 * Real.exp (-2 * n * E ^ 2 / σ2) := by
    intro s
    rw [sum_phaseMass_mul hP n k s (fun w => if E < |m s w| then 1 else 0)]
    refine le_trans (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_
      (prod_nonneg fun j _ => pathMass_nonneg hP _ _ _)) (sum_prod_le_of_mgf
        (fun p => pathMass_nonneg hP k s p) (Z := fun p => pathReturn r γ V k s p - V s) hσ
        (fun t => sum_pathMass_mul_exp_le hP hγ0 hV hc k s t) hn hE0)
    have hmw : m s w = (1 / n : ℝ) * ∑ j, (pathReturn r γ V k s (w j) - V s) := by
      simp only [m, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hmw]
    split_ifs with h1 h2 <;> norm_num
    exact h2 h1.le
  -- the union bound over the states
  have hunion : ∑ ω ∈ univ.filter (fun ω : S → Fin n → ChainPath S k =>
      ¬ ∀ s, |m s (ω s)| ≤ E), phaseMass P ω ≤
        ∑ s, ∑ ω, phaseMass P ω * (if E < |m s (ω s)| then 1 else 0) := by
    rw [sum_filter, sum_comm]
    refine sum_le_sum fun ω _ => ?_
    have hnn : ∀ s, 0 ≤ phaseMass P ω * (if E < |m s (ω s)| then (1 : ℝ) else 0) := fun s =>
      mul_nonneg (phaseMass_nonneg hP ω) (by split_ifs <;> norm_num)
    by_cases h : ∀ s, |m s (ω s)| ≤ E
    · simp only [h, not_true_eq_false, implies_true, ↓reduceIte]
      exact sum_nonneg fun s _ => hnn s
    · simp only [h, not_false_eq_true, ↓reduceIte]
      push Not at h
      obtain ⟨s, hs⟩ := h
      refine le_trans ?_ (single_le_sum (f := fun s => phaseMass P ω *
        (if E < |m s (ω s)| then (1 : ℝ) else 0)) (fun s _ => hnn s) (mem_univ s))
      simp [hs]
  refine hunion.trans ((sum_le_sum fun s _ => hstate s).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hcard : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hgeom : (1 - γ ^ (2 * k)) / (1 - γ ^ 2) = ∑ i ∈ range k, γ ^ (2 * i) := by
    have h2 : γ ^ 2 < 1 := by nlinarith
    rw [sum_congr rfl fun i _ => pow_mul γ 2 i, geom_sum_eq h2.ne, pow_mul,
      div_eq_div_iff (by linarith) (by linarith)]
    ring
  by_cases hL : 0 ≤ L
  · -- the deviation bound is chosen so that each state contributes `δ / |S|`
    have hE2 : 2 * n * E ^ 2 / σ2 = L := by
      simp only [E, σ2, mul_pow, hgeom]
      rw [Real.sq_sqrt (sum_nonneg fun i _ => by positivity),
        Real.sq_sqrt (by positivity)]
      field_simp
    rw [show -2 * (n : ℝ) * E ^ 2 / σ2 = -(2 * n * E ^ 2 / σ2) by ring, hE2, Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
    exact le_rfl
  · -- otherwise `2 |S| < δ`
    push Not at hL
    have hsq : Real.sqrt (L / (2 * n)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hL.le (by positivity))
    have hE : E = 0 := by simp only [E, hsq, mul_zero]
    have hlt : 2 * (Fintype.card S : ℝ) / δ < 1 := (Real.log_neg_iff (by positivity)).1 hL
    rw [div_lt_one hδ] at hlt
    rw [hE]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.exp_zero, mul_one]
    linarith

end Event

/-! ### Main results -/

section Main

variable [DecidableEq S] {P : S → S → ℝ} {γ : ℝ}

omit [DecidableEq S] in
/-- **Phased temporal differences: one phase.** Let $S$ be a finite set of $|S|$ states, $P$ a
transition matrix on $S$ (nonnegative entries, rows summing to $1$), $r(s)$ a reward, $0 \le \gamma
< 1$, and $V$ the value, the solution of $V(s) = r(s) + \gamma \sum_y P(s, y) V(y)$. Let $c$ be a
number with $\gamma (V(y) - V(y')) \le c$ whenever $P(s, y) \ne 0$ and $P(s, y') \ne 0$ for some
state $s$. Let $k$ be a natural number and $n \ge 1$.

A phase draws, from every state $s$, $n$ independent paths $S_0 = s, S_1, \dots, S_k$ of the chain,
each with probability $\prod_{i<k} P(S_i, S_{i+1})$, and replaces an estimate $W$ by
$$W'(s) = \frac{1}{n} \sum_{j=1}^n \Bigl(\sum_{i<k} \gamma^i r(S^j_i) + \gamma^k W(S^j_k)\Bigr),$$
where $S^j$ is the $j$-th path from $s$. For $0 < \delta$ let
$$E = c \sqrt{\frac{1 - \gamma^{2k}}{1 - \gamma^2}} \sqrt{\frac{\log (2|S| / \delta)}{2n}},$$
with $\sqrt{x} = 0$ for $x < 0$. Then there is a set $G$ of draws of probability at least
$1 - \delta$ such that, for every draw in $G$, every estimate $W$ and every state $s$,
$$|W'(s) - V(s)| \le E + \gamma^k \max_y |W(y) - V(y)|.$$

Source: derived here. Background: [M. Kearns and S. Singh, *Bias-Variance Error Bounds for Temporal
Difference Updates*, Proceedings of the Thirteenth Annual Conference on Computational Learning
Theory (COLT 2000), 142–147][kearns2000biasvariance], read: §2 and Theorem 1 with its proof
sketch. Their Theorem 1, for rewards in $[-1, 1]$, gives the bound
$\frac{1 - \gamma^k}{1 - \gamma} \sqrt{3 \log(k / \delta) / n} +
\gamma^k \max_y |W(y) - V(y)|$; it leaves out the deviation of the value at the last state of
the paths and does not hold in general (an example is in the tests). Here that deviation is
included. -/
theorem phasedTD_one_phase (hP : IsRowStochastic P) (r : S → ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {c : ℝ} (hc : ∀ s y y', P s y ≠ 0 → P s y' ≠ 0 →
      γ * (chainValue P hP γ hγ0 hγ1 r y - chainValue P hP γ hγ0 hγ1 r y') ≤ c)
    (k : ℕ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Finset (S → Fin n → ChainPath S k), 1 - δ ≤ ∑ ω ∈ G, phaseMass P ω ∧
      ∀ ω ∈ G, ∀ (W : S → ℝ) (s : S),
        |phaseUpdate r γ W ω s - chainValue P hP γ hγ0 hγ1 r s| ≤
          c * Real.sqrt ((1 - γ ^ (2 * k)) / (1 - γ ^ 2)) *
            Real.sqrt (Real.log (2 * Fintype.card S / δ) / (2 * n)) +
          γ ^ k * dist W (chainValue P hP γ hγ0 hγ1 r) := by
  obtain ⟨G, hG, hGω⟩ := exists_event hP r hγ0 hγ1 hc k hn hδ
  exact ⟨G, hG, fun ω hω W s => abs_phaseUpdate_sub_le hn hγ0 ω (hGω ω hω) W s⟩

/-- **Phased temporal differences: many phases.** Let $S$ be a finite set of $|S|$ states, $P$ a
transition matrix on $S$ (nonnegative entries, rows summing to $1$), $r(s)$ a reward,
$0 \le \gamma < 1$, and $V$ the value, the solution of $V(s) = r(s) + \gamma \sum_y P(s, y) V(y)$.
Let $c$ be a number with $\gamma (V(y) - V(y')) \le c$ whenever $P(s, y) \ne 0$ and
$P(s, y') \ne 0$ for some state $s$. Let $k$ be a natural number and $n \ge 1$.

A phase draws, from every state $s$, $n$ independent paths $S_0 = s, S_1, \dots, S_k$ of the chain,
each with probability $\prod_{i<k} P(S_i, S_{i+1})$, and replaces an estimate $W$ by
$$W'(s) = \frac{1}{n} \sum_{j=1}^n \Bigl(\sum_{i<k} \gamma^i r(S^j_i) + \gamma^k W(S^j_k)\Bigr),$$
where $S^j$ is the $j$-th path from $s$. For $0 < \delta$ let
$$E = c \sqrt{\frac{1 - \gamma^{2k}}{1 - \gamma^2}} \sqrt{\frac{\log (2|S| / \delta)}{2n}},$$
with $\sqrt{x} = 0$ for $x < 0$. Then there is a set $G$ of draws of probability at least
$1 - \delta$ such that:

1. for every $T$, $T$ independent draws all lie in $G$ with probability at least
   $1 - T\delta$;
2. for all draws $\omega_0, \omega_1, \dots$ in $G$ (fresh or repeated), every initial estimate
   $W_0$, the estimates $W_{t+1}$ obtained from $W_t$ by the phase with the draw $\omega_t$,
   every $T$ and every state $s$,
   $|W_T(s) - V(s)| \le \gamma^{kT} \max_y |W_0(y) - V(y)| + E (1 - \gamma^{kT}) / (1 - \gamma^k)$,
   with $x / 0 = 0$.

Source: derived here. Background: [M. Kearns and S. Singh, *Bias-Variance Error Bounds for Temporal
Difference Updates*, Proceedings of the Thirteenth Annual Conference on Computational Learning
Theory (COLT 2000), 142–147][kearns2000biasvariance], read: §2 and Theorem 1 with its proof
sketch. -/
theorem phasedTD_phases (hP : IsRowStochastic P) (r : S → ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {c : ℝ} (hc : ∀ s y y', P s y ≠ 0 → P s y' ≠ 0 →
      γ * (chainValue P hP γ hγ0 hγ1 r y - chainValue P hP γ hγ0 hγ1 r y') ≤ c)
    (k : ℕ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Finset (S → Fin n → ChainPath S k), 1 - δ ≤ ∑ ω ∈ G, phaseMass P ω ∧
      (∀ T : ℕ, 1 - T * δ ≤ ∑ ω ∈ univ.filter (fun ω : Fin T → S → Fin n → ChainPath S k =>
        ∀ t, ω t ∈ G), ∏ t, phaseMass P (ω t)) ∧
      ∀ ω : ℕ → S → Fin n → ChainPath S k, (∀ t, ω t ∈ G) → ∀ W : ℕ → S → ℝ,
        (∀ t, W (t + 1) = phaseUpdate r γ (W t) (ω t)) → ∀ (T : ℕ) (s : S),
          |W T s - chainValue P hP γ hγ0 hγ1 r s| ≤
            γ ^ (k * T) * dist (W 0) (chainValue P hP γ hγ0 hγ1 r) +
              c * Real.sqrt ((1 - γ ^ (2 * k)) / (1 - γ ^ 2)) *
                Real.sqrt (Real.log (2 * Fintype.card S / δ) / (2 * n)) *
                (1 - γ ^ (k * T)) / (1 - γ ^ k) := by
  classical
  obtain ⟨G, hG, hGω⟩ := exists_event hP r hγ0 hγ1 hc k hn hδ
  set V := chainValue P hP γ hγ0 hγ1 r
  set E := c * Real.sqrt ((1 - γ ^ (2 * k)) / (1 - γ ^ 2)) *
    Real.sqrt (Real.log (2 * Fintype.card S / δ) / (2 * n))
  refine ⟨G, hG, fun T => ?_, fun ω hω W hW T s => ?_⟩
  · -- fresh draws: a union bound over the phases
    have htot := sum_phaseMass hP n k
    have hout : ∑ ω ∈ univ.filter (fun ω : S → Fin n → ChainPath S k => ω ∉ G),
        phaseMass P ω ≤ δ := by
      have := sum_filter_add_sum_filter_not univ (fun ω : S → Fin n → ChainPath S k => ω ∈ G)
        (phaseMass P)
      rw [filter_mem_eq_inter, univ_inter] at this
      linarith
    have hsplit := sum_filter_add_sum_filter_not univ
      (fun ω : Fin T → S → Fin n → ChainPath S k => ∀ t, ω t ∈ G) (fun ω => ∏ t, phaseMass P (ω t))
    have hall : ∑ ω : Fin T → S → Fin n → ChainPath S k, ∏ t, phaseMass P (ω t) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin T) ω => phaseMass P ω)]
      simp [htot]
    rw [hall] at hsplit
    have hbad : ∑ ω ∈ univ.filter (fun ω : Fin T → S → Fin n → ChainPath S k => ¬ ∀ t, ω t ∈ G),
        ∏ t, phaseMass P (ω t) ≤ T * δ := by
      rw [sum_filter]
      calc _ ≤ ∑ ω : Fin T → S → Fin n → ChainPath S k, ∑ t, (∏ t, phaseMass P (ω t)) *
            (if ω t ∈ G then 0 else 1) := by
            refine sum_le_sum fun ω _ => ?_
            have hnn : ∀ t, 0 ≤ (∏ t, phaseMass P (ω t)) * (if ω t ∈ G then (0 : ℝ) else 1) :=
              fun t => mul_nonneg (prod_nonneg fun t _ => phaseMass_nonneg hP _)
                (by split_ifs <;> norm_num)
            by_cases h : ∀ t, ω t ∈ G
            · simp [h]
            · simp only [h, not_false_eq_true, ↓reduceIte]
              push Not at h
              obtain ⟨t, ht⟩ := h
              refine le_trans ?_ (single_le_sum (f := fun t => (∏ t, phaseMass P (ω t)) *
                (if ω t ∈ G then (0 : ℝ) else 1)) (fun t _ => hnn t) (mem_univ t))
              simp [ht]
        _ = ∑ t : Fin T, ∑ ω : S → Fin n → ChainPath S k,
              phaseMass P ω * (if ω ∈ G then 0 else 1) := by
            rw [sum_comm]
            exact sum_congr rfl fun t _ => sum_prod_mul_eq (fun _ ω => phaseMass P ω)
              (fun _ => htot) t (fun ω => if ω ∈ G then 0 else 1)
        _ ≤ ∑ _t : Fin T, δ := by
            refine sum_le_sum fun t _ => le_trans (le_of_eq ?_) hout
            rw [sum_filter]
            exact sum_congr rfl fun ω _ => by split_ifs <;> simp
        _ = T * δ := by simp
    linarith
  · -- the same event at every phase
    have hstep : ∀ t, dist (W (t + 1)) V ≤ E + γ ^ k * dist (W t) V := fun t => by
      have hE0 : 0 ≤ E + γ ^ k * dist (W t) V := by
        have := abs_phaseUpdate_sub_le hn hγ0 (ω t) (hGω (ω t) (hω t)) (W t) s
        exact (abs_nonneg _).trans this
      refine (dist_pi_le_iff hE0).2 fun y => ?_
      rw [Real.dist_eq, hW t]
      exact abs_phaseUpdate_sub_le hn hγ0 (ω t) (hGω (ω t) (hω t)) (W t) y
    have hiter : ∀ T, dist (W T) V ≤ γ ^ (k * T) * dist (W 0) V +
        E * ∑ i ∈ range T, (γ ^ k) ^ i := by
      intro T
      induction T with
      | zero => simp
      | succ T ih =>
        have hsum : ∑ i ∈ range (T + 1), (γ ^ k) ^ i =
            1 + γ ^ k * ∑ i ∈ range T, (γ ^ k) ^ i := by
          rw [sum_range_succ', mul_sum, add_comm, pow_zero]
          congr 1
          exact sum_congr rfl fun i _ => by ring
        rw [hsum, mul_add k T 1, mul_one, pow_add]
        calc dist (W (T + 1)) V ≤ E + γ ^ k * dist (W T) V := hstep T
          _ ≤ E + γ ^ k * (γ ^ (k * T) * dist (W 0) V + E * ∑ i ∈ range T, (γ ^ k) ^ i) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (pow_nonneg hγ0 k))
          _ = _ := by ring
    have h1 : |W T s - V s| ≤ dist (W T) V := by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist (W T) V s
    refine h1.trans ((hiter T).trans (le_of_eq ?_))
    rcases eq_or_ne k 0 with rfl | hk
    · simp [E]
    · have hγk : γ ^ k < 1 := pow_lt_one₀ hγ0 hγ1 hk
      rw [geom_sum_eq hγk.ne]
      have : γ ^ k - 1 ≠ 0 := by linarith
      have : 1 - γ ^ k ≠ 0 := by linarith
      field_simp
      ring

end Main

end Cslib.Algorithms.Lean.MarkovDecision
