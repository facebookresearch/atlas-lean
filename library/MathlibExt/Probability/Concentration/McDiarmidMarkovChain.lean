/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Analysis.Complex.Exponential
import MathlibExt.Probability.MarkovChain.TotalVariationMixingTime
import MathlibExt.Probability.Concentration.BoundedDifferences

/-!
# McDiarmid's inequality along one run of a Markov chain

An agent that learns from one long run sees states that are not independent. How far can an
average along the run, or the return of one episode, be from its mean, and how many independent
values is a run worth? Here the states lie in a finite set $S$, the first state has the law $\mu$
and the state at time $t + 1$ is drawn from the row $P_t(x, \cdot)$ of the state $x$ at time $t$;
the run $X_0, \dots, X_n$ has $n + 1$ states and is drawn once. The rows of $P_t$ are at most
$\theta_t$ apart in total variation, $\mathrm{TV}(p, q) = \frac12 \sum_y |p(y) - q(y)|$.

* `pathLaw`: the law $\mu(x_0) \prod_{t<n} P_t(x_t, x_{t+1})$ of the run.
* `pathCoeff`: the coefficients $C_n = c_n$, $C_i = c_i + \theta_i C_{i+1}$.
* `path_concentration`: for a function $f$ of the run that changes by at most $c_i$ when only
  the state $i$ changes, $E\,e^{\lambda(f - E f)} \le \exp(\lambda^2 \sum_{i \le n} C_i^2 / 8)$
  for every real $\lambda$, and each tail of $f - E f$ at $\varepsilon \ge 0$ is at most
  $\exp(-2\varepsilon^2 / \sum_{i \le n} C_i^2)$.
* `average_concentration`: for one transition matrix with rows at most $\theta \le 1$ apart and
  $g$ with values in an interval of length $D$, each tail of the average
  $\frac{1}{n+1} \sum_{t \le n} g(X_t)$ around its mean at $\varepsilon \ge 0$ is at most
  $\exp(-2(n+1)\varepsilon^2(1-\theta)^2/D^2)$.
* `wrong_start`: for one transition matrix with rows at most $\theta$ apart, a stationary vector
  $\pi$, a first vector $\mu$ of the same total and $g$ with values in an interval of length
  $D$, the mean of the average of a run of $n + 1$ states started from $\mu$ is within
  $D\,\mathrm{TV}(\mu, \pi) \sum_{t \le n} \theta^t / (n + 1)$ of $\pi(g)$, its mean for the
  start from $\pi$.
* `discounted_return`: for one transition matrix with rows at most $\theta \le 1$ apart, $g$ with
  values in an interval of length $D$ and $0 \le \gamma \le 1$, each tail of
  $\sum_{t \le n} \gamma^t g(X_t)$ around its mean at $\varepsilon \ge 0$ is at most
  $\exp(-2\varepsilon^2(1-\gamma\theta)^2(1-\gamma^2)/D^2)$, for every $n$.

**Reading.** For a Markov chain on a finite set with one transition matrix whose rows are at most
$\theta < 1$ apart in total variation, and for $g$ with values in an interval of length $D > 0$, a
run of $n + 1$ states gives for the average of $g$ the tail bound $\exp(-2N\varepsilon^2/D^2)$ with
$N = (n + 1)(1 - \theta)^2$, the bound that Hoeffding's inequality gives for $N$ independent values
when $N$ is an integer; this is an upper bound of the tails, and it is not claimed that $N$ is the
right number for every chain. For such a chain with a stationary probability vector $\pi$, a run of
$n + 1$ states started from a probability vector $\mu$ has an average whose mean is within
$D\,\mathrm{TV}(\mu, \pi)(1 - \theta^{n+1})/((n + 1)(1 - \theta))$ of its mean $\pi(g)$ for the
start from $\pi$, so the start moves the mean by at most
$D\,\mathrm{TV}(\mu, \pi)/((n + 1)(1 - \theta))$. For $0 \le \gamma < 1$, $\theta \le 1$ and
$D > 0$, the tail bound of one discounted return of a run of $n + 1$ states does not depend on $n$.

**Not claimed:** chains that contract only after several steps, sharp constants, unbounded
functions, infinite sets of states, and choices of the next state that depend on the past beyond
the current state.

## References

* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989, London
  Mathematical Society Lecture Note Series 141, Cambridge University Press, 1989, 148–188.
* W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of the
  American Statistical Association 58 (1963), 13–30, Theorem 2.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., AMS, 2017, Proposition 4.5
  (not read; unverified).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning* (Cambridge University
  Press, 2025), Theorem 33.4 (not read; unverified); R. L. Dobrushin (1956) (not read; unverified).
* D. Paulin, *Concentration inequalities for Markov chains by Marton couplings and spectral
  methods*, Electronic Journal of Probability 20 (2015), no. 79, arXiv:1212.2015v5, Theorem 2.9,
  Remarks 2.7 and 2.10, Proposition 2.6.
* L. Kontorovich and K. Ramanan, *Concentration inequalities for dependent random variables via the
  martingale method*, Annals of Probability 36 (2008), 2126–2158, (7.3).
-/

@[expose] public section

open Finset
open MathlibExt.Probability.MarkovMixing (tvDist)

namespace MathlibExt.Probability.McDiarmidMarkovChain

variable {S : Type*}

/-- **The law of a run of a Markov chain.** For a set $S$, a real function $\mu$ on $S$, real
numbers $P_t(x, y)$ for times $t$ and states $x, y$, and a run $x = (x_0, \dots, x_n)$ of $n + 1$
states,

$$p(x) = \mu(x_0) \prod_{t < n} P_t(x_t, x_{t+1}).$$

When $\mu$ is a probability vector and every row $P_t(x, \cdot)$, $t < n$, is one, $p$ is the law of
the run $X_0, \dots, X_n$ of the Markov chain with first law $\mu$ that draws the state at time
$t + 1$ from the row $P_t(X_t, \cdot)$.

Source: introduced here. -/
noncomputable def pathLaw (n : ℕ) (μ : S → ℝ) (P : ℕ → S → S → ℝ) (x : Fin (n + 1) → S) : ℝ :=
  μ (x 0) * ∏ t : Fin n, P t (x t.castSucc) (x t.succ)

/-- **The coefficients of a run.** For real numbers $c_j$ and $\theta_t$, a number $n$ and
$i \le n$,

$$C_i = \sum_{j=i}^{n} c_j \prod_{t=i}^{j-1} \theta_t,$$

so that $C_n = c_n$ and $C_i = c_i + \theta_i C_{i+1}$ for $i < n$.

Source: introduced here. -/
noncomputable def pathCoeff (n : ℕ) (c θ : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Ico i (n + 1), c j * ∏ t ∈ Ico i j, θ t

-- Splitting off the first state.
private lemma pathLaw_succ (n : ℕ) (μ : S → ℝ) (P : ℕ → S → S → ℝ) (x : Fin (n + 2) → S) :
    pathLaw (n + 1) μ P x =
      μ (x 0) * pathLaw n (P 0 (x 0)) (fun t => P (t + 1)) (Fin.tail x) := by
  simp only [pathLaw, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.tail,
    Fin.val_zero, Fin.val_succ, Fin.succ_castSucc]

private lemma pathLaw_nonneg {n : ℕ} {μ : S → ℝ} {P : ℕ → S → S → ℝ} (hμ : ∀ y, 0 ≤ μ y)
    (hP : ∀ t < n, ∀ x y, 0 ≤ P t x y) (x : Fin (n + 1) → S) : 0 ≤ pathLaw n μ P x :=
  mul_nonneg (hμ _) (prod_nonneg fun t _ => hP t t.isLt _ _)

variable [Fintype S]

-- A sum over paths of length `n + 2` is a sum over the first state and the rest.
private lemma sum_cons (n : ℕ) (F : (Fin (n + 2) → S) → ℝ) :
    ∑ x, F x = ∑ y, ∑ z : Fin (n + 1) → S, F (Fin.cons y z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => S)).sum_comp, Fintype.sum_prod_type]
  rfl

-- A sum over paths of length `1` is a sum over the states.
private lemma sum_one (F : (Fin 1 → S) → ℝ) : ∑ x, F x = ∑ y, F (fun _ => y) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun x => ?_
  congr 1
  funext i
  rw [Subsingleton.elim i default]
  rfl

private lemma sum_pathLaw {n : ℕ} {μ : S → ℝ} {P : ℕ → S → S → ℝ}
    (hP1 : ∀ t < n, ∀ x, ∑ y, P t x y = 1) : ∑ x, pathLaw n μ P x = ∑ y, μ y := by
  induction n generalizing μ P with
  | zero => rw [sum_one]; simp [pathLaw]
  | succ n ih =>
    rw [sum_cons]
    refine sum_congr rfl fun y _ => ?_
    simp only [pathLaw_succ, Fin.cons_zero, Fin.tail_cons, ← mul_sum]
    rw [ih fun t ht x => hP1 (t + 1) (by omega) x, hP1 0 (by omega) y, mul_one]

-- The mean under the path law, split by the first state.
private lemma mean_cons (n : ℕ) (μ : S → ℝ) (P : ℕ → S → S → ℝ) (F : (Fin (n + 2) → S) → ℝ) :
    ∑ x, pathLaw (n + 1) μ P x * F x =
      ∑ y, μ y * ∑ z, pathLaw n (P 0 y) (fun t => P (t + 1)) z * F (Fin.cons y z) := by
  rw [sum_cons]
  refine sum_congr rfl fun y _ => ?_
  simp only [pathLaw_succ, Fin.cons_zero, Fin.tail_cons, mul_sum, mul_assoc]

-- The path law is linear in its initial law.
private lemma sum_mul_pathLaw (n : ℕ) (ν : S → ℝ) (Q : S → S → ℝ) (P : ℕ → S → S → ℝ)
    (z : Fin (n + 1) → S) :
    ∑ y, ν y * pathLaw n (Q y) P z = pathLaw n (fun w => ∑ y, ν y * Q y w) P z := by
  simp only [pathLaw, sum_mul, mul_assoc]


-- Two laws of equal mass: means of a function with oscillation at most `M` differ by at most
-- `M` times their total variation distance.
private lemma sum_mul_sub_le {p q g : S → ℝ} {M : ℝ} (h : ∑ y, p y = ∑ y, q y)
    (hg : ∀ y y', g y - g y' ≤ M) : ∑ y, p y * g y - ∑ y, q y * g y ≤ M * tvDist p q := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [tvDist]
  set a := univ.inf' univ_nonempty g with ha
  have hga : ∀ y, 0 ≤ g y - a := fun y => by
    have := Finset.inf'_le g (mem_univ y); linarith
  have hgM : ∀ y, g y - a ≤ M := fun y => by
    obtain ⟨y', -, hy'⟩ := Finset.exists_mem_eq_inf' univ_nonempty g
    rw [← ha] at hy'; rw [hy']; exact hg y y'
  have h1 : ∑ y, p y * g y - ∑ y, q y * g y = ∑ y, (p y - q y) * (g y - a) := by
    have : ∑ y, (p y - q y) * a = 0 := by rw [← sum_mul, sum_sub_distrib, h]; ring
    have h2 : ∑ y, (p y - q y) * (g y - a) =
        ∑ y, (p y * g y - q y * g y) - ∑ y, (p y - q y) * a := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
    rw [h2, this, ← sum_sub_distrib]; ring
  rw [h1, TotalVariationMixing.tvDist_eq_sum_filter_le_sub h, mul_sum,
    ← sum_filter_add_sum_filter_not univ (fun y => q y ≤ p y)]
  have h2 : ∑ y ∈ univ.filter (fun y => ¬ q y ≤ p y), (p y - q y) * (g y - a) ≤ 0 :=
    sum_nonpos fun y hy => mul_nonpos_of_nonpos_of_nonneg
      (by have := (mem_filter.1 hy).2; linarith) (hga y)
  have h3 : ∑ y ∈ univ.filter (fun y => q y ≤ p y), (p y - q y) * (g y - a) ≤
      ∑ y ∈ univ.filter (fun y => q y ≤ p y), M * (p y - q y) :=
    sum_le_sum fun y hy => by
      have := (mem_filter.1 hy).2
      nlinarith [hgM y, hga y]
  linarith

-- The two forms of the recursion of the coefficients.
private lemma pathCoeff_self (n : ℕ) (c θ : ℕ → ℝ) : pathCoeff n c θ n = c n := by
  simp [pathCoeff]

private lemma pathCoeff_succ {n i : ℕ} (c θ : ℕ → ℝ) (hi : i < n) :
    pathCoeff n c θ i = c i + θ i * pathCoeff n c θ (i + 1) := by
  rw [pathCoeff, sum_eq_sum_Ico_succ_bot (by omega), Ico_self, prod_empty, mul_one, pathCoeff,
    mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [prod_eq_prod_Ico_succ_bot (by simp at hj; omega)]
  ring

-- Shifting the time by one.
private lemma pathCoeff_shift (n i : ℕ) (c θ : ℕ → ℝ) :
    pathCoeff (n + 1) c θ (i + 1) = pathCoeff n (fun j => c (j + 1)) (fun t => θ (t + 1)) i := by
  simp only [pathCoeff]
  rw [← sum_Ico_add' (f := fun j => c j * ∏ t ∈ Ico (i + 1) j, θ t)]
  refine sum_congr rfl fun j _ => ?_
  rw [← prod_Ico_add' (f := θ)]

private lemma pathCoeff_nonneg {n : ℕ} {c θ : ℕ → ℝ} (hc : ∀ j ≤ n, 0 ≤ c j)
    (hθ : ∀ t < n, 0 ≤ θ t) (i : ℕ) : 0 ≤ pathCoeff n c θ i :=
  sum_nonneg fun j hj => mul_nonneg (hc j (by simp at hj; omega))
    (prod_nonneg fun t ht => hθ t (by simp at ht hj; omega))

private lemma sum_sq_pathCoeff_succ (n : ℕ) (c θ : ℕ → ℝ) :
    ∑ i ∈ range (n + 2), pathCoeff (n + 1) c θ i ^ 2 = pathCoeff (n + 1) c θ 0 ^ 2 +
      ∑ i ∈ range (n + 1), pathCoeff n (fun j => c (j + 1)) (fun t => θ (t + 1)) i ^ 2 := by
  rw [sum_range_succ', add_comm]
  simp only [pathCoeff_shift]


-- The mean of a function of the path given the first state.
private noncomputable def firstMean :
    (n : ℕ) → (ℕ → S → S → ℝ) → ((Fin (n + 1) → S) → ℝ) → S → ℝ
  | 0, _, F, y => F (fun _ => y)
  | n + 1, P, F, y => ∑ z, pathLaw n (P 0 y) (fun t => P (t + 1)) z * F (Fin.cons y z)

private lemma mean_eq_firstMean (n : ℕ) (ν : S → ℝ) (P : ℕ → S → S → ℝ)
    (F : (Fin (n + 1) → S) → ℝ) :
    ∑ x, pathLaw n ν P x * F x = ∑ y, ν y * firstMean n P F y := by
  cases n with
  | zero =>
    rw [sum_one]
    simp [pathLaw, firstMean]
  | succ n => rw [mean_cons]; rfl

-- Bounded differences pass to the function of the rest of the path for a fixed first state.
omit [Fintype S] in
private lemma update_cons {n : ℕ} {F : (Fin (n + 2) → S) → ℝ} {c : ℕ → ℝ}
    (hf : ∀ x (i : Fin (n + 2)) s, |F (Function.update x i s) - F x| ≤ c i) (y : S) :
    ∀ z (i : Fin (n + 1)) s, |F (Fin.cons y (Function.update z i s)) - F (Fin.cons y z)| ≤
      (fun j => c (j + 1)) i := by
  intro z i s
  rw [Fin.cons_update]
  simpa using hf (Fin.cons y z) i.succ s

-- The facts that hold as soon as there is a state: `c ≥ 0` and `θ ≥ 0`.
private lemma coeff_facts {n : ℕ} {P : ℕ → S → S → ℝ} {c θ : ℕ → ℝ} (y : S)
    (hθ : ∀ t < n, ∀ x x', tvDist (P t x) (P t x') ≤ θ t)
    {F : (Fin (n + 1) → S) → ℝ}
    (hf : ∀ x (i : Fin (n + 1)) s, |F (Function.update x i s) - F x| ≤ c i) :
    (∀ j ≤ n, 0 ≤ c j) ∧ (∀ t < n, 0 ≤ θ t) := by
  refine ⟨fun j hj => ?_, fun t ht => ?_⟩
  · have := hf (fun _ => y) ⟨j, by omega⟩ y
    simp only [Function.update_eq_self] at this
    simpa using this
  · refine le_trans ?_ (hθ t ht y y)
    simp [tvDist]

-- The key induction: the mean given the first state varies by at most `C_0`.
private lemma firstMean_osc : ∀ (n : ℕ) (P : ℕ → S → S → ℝ) (c θ : ℕ → ℝ)
    (_hP : ∀ t < n, ∀ x y, 0 ≤ P t x y) (_hP1 : ∀ t < n, ∀ x, ∑ y, P t x y = 1)
    (_hθ : ∀ t < n, ∀ x x', tvDist (P t x) (P t x') ≤ θ t) (F : (Fin (n + 1) → S) → ℝ)
    (_hf : ∀ x (i : Fin (n + 1)) s, |F (Function.update x i s) - F x| ≤ c i) (y y' : S),
    firstMean n P F y - firstMean n P F y' ≤ pathCoeff n c θ 0 := by
  intro n
  induction n with
  | zero =>
    intro P c θ _ _ _ F hf y y'
    rw [pathCoeff_self]
    have h := hf (fun _ => y') 0 y
    have he : Function.update (fun _ : Fin 1 => y') 0 y = fun _ => y := by
      funext i; rw [Subsingleton.elim i 0]; simp
    rw [he] at h
    exact (le_abs_self _).trans h
  | succ n ih =>
    intro P c θ hP hP1 hθ F hf y y'
    obtain ⟨hc0, hθ0⟩ := coeff_facts y hθ hf
    set P' : ℕ → S → S → ℝ := fun t => P (t + 1)
    have hP' : ∀ t < n, ∀ x z, 0 ≤ P' t x z := fun t ht => hP (t + 1) (by omega)
    have hP1' : ∀ t < n, ∀ x, ∑ z, P' t x z = 1 := fun t ht => hP1 (t + 1) (by omega)
    have hθ' : ∀ t < n, ∀ x x', tvDist (P' t x) (P' t x') ≤ θ (t + 1) :=
      fun t ht => hθ (t + 1) (by omega)
    -- the difference of the means of `G` under two first laws
    have hdiff : ∀ (G : (Fin (n + 1) → S) → ℝ),
        (∀ z (i : Fin (n + 1)) s, |G (Function.update z i s) - G z| ≤ c (i + 1)) →
        ∀ ν ν' : S → ℝ, ∑ w, ν w = ∑ w, ν' w →
        ∑ z, pathLaw n ν P' z * G z - ∑ z, pathLaw n ν' P' z * G z ≤
          pathCoeff n (fun j => c (j + 1)) (fun t => θ (t + 1)) 0 * tvDist ν ν' := by
      intro G hG ν ν' hνν'
      rw [mean_eq_firstMean, mean_eq_firstMean]
      exact sum_mul_sub_le hνν' (ih P' _ _ hP' hP1' hθ' G hG)
    have hw0 : ∀ z, 0 ≤ pathLaw n (P 0 y) P' z :=
      pathLaw_nonneg (hP 0 (by omega) y) hP'
    have hw1 : ∑ z, pathLaw n (P 0 y) P' z = 1 := by
      rw [sum_pathLaw hP1', hP1 0 (by omega) y]
    have h1 : ∑ z, pathLaw n (P 0 y) P' z * F (Fin.cons y z) -
        ∑ z, pathLaw n (P 0 y) P' z * F (Fin.cons y' z) ≤ c 0 := by
      rw [← sum_sub_distrib]
      calc ∑ z, (pathLaw n (P 0 y) P' z * F (Fin.cons y z) -
            pathLaw n (P 0 y) P' z * F (Fin.cons y' z))
          ≤ ∑ z, pathLaw n (P 0 y) P' z * c 0 := by
            refine sum_le_sum fun z _ => ?_
            have h := hf (Fin.cons y' z) 0 y
            rw [Fin.update_cons_zero] at h
            have := (le_abs_self _).trans h
            simp only [Fin.val_zero] at this
            nlinarith [hw0 z]
        _ = c 0 := by rw [← sum_mul, hw1, one_mul]
    have h2 := hdiff (fun z => F (Fin.cons y' z)) (update_cons hf y') (P 0 y) (P 0 y')
      (by rw [hP1 0 (by omega) y, hP1 0 (by omega) y'])
    have hC : 0 ≤ pathCoeff n (fun j => c (j + 1)) (fun t => θ (t + 1)) 0 :=
      pathCoeff_nonneg (fun j hj => hc0 (j + 1) (by omega)) (fun t ht => hθ0 (t + 1) (by omega)) 0
    have h3 := mul_le_mul_of_nonneg_left (hθ 0 (by omega) y y') hC
    have hrec := pathCoeff_succ c θ (show 0 < n + 1 by omega)
    rw [pathCoeff_shift] at hrec
    simp only [firstMean]
    rw [hrec]
    nlinarith

-- Means under two first laws of equal mass differ by at most `C_0` times their distance.
private lemma mean_sub_le {n : ℕ} {P : ℕ → S → S → ℝ} {c θ : ℕ → ℝ}
    (hP : ∀ t < n, ∀ x y, 0 ≤ P t x y) (hP1 : ∀ t < n, ∀ x, ∑ y, P t x y = 1)
    (hθ : ∀ t < n, ∀ x x', tvDist (P t x) (P t x') ≤ θ t) {F : (Fin (n + 1) → S) → ℝ}
    (hf : ∀ x (i : Fin (n + 1)) s, |F (Function.update x i s) - F x| ≤ c i)
    {ν ν' : S → ℝ} (h : ∑ y, ν y = ∑ y, ν' y) :
    ∑ x, pathLaw n ν P x * F x - ∑ x, pathLaw n ν' P x * F x ≤
      pathCoeff n c θ 0 * tvDist ν ν' := by
  rw [mean_eq_firstMean, mean_eq_firstMean]
  exact sum_mul_sub_le h (firstMean_osc n P c θ hP hP1 hθ F hf)


-- The exponential moment, by induction on the length of the path.
private lemma mgf_le : ∀ (n : ℕ) (μ : S → ℝ) (P : ℕ → S → S → ℝ) (c θ : ℕ → ℝ)
    (_hμ : ∀ y, 0 ≤ μ y) (_hμ1 : ∑ y, μ y = 1)
    (_hP : ∀ t < n, ∀ x y, 0 ≤ P t x y) (_hP1 : ∀ t < n, ∀ x, ∑ y, P t x y = 1)
    (_hθ : ∀ t < n, ∀ x x', tvDist (P t x) (P t x') ≤ θ t) (F : (Fin (n + 1) → S) → ℝ)
    (_hf : ∀ x (i : Fin (n + 1)) s, |F (Function.update x i s) - F x| ≤ c i) (l : ℝ),
    ∑ x, pathLaw n μ P x * Real.exp (l * (F x - ∑ x', pathLaw n μ P x' * F x')) ≤
      Real.exp (l ^ 2 * (∑ i ∈ range (n + 1), pathCoeff n c θ i ^ 2) / 8) := by
  intro n
  rcases isEmpty_or_nonempty S with hS | hS
  · intro μ P c θ _ _ _ _ _ F _ l
    simp only [univ_eq_empty, sum_empty]
    exact (Real.exp_pos _).le
  induction n with
  | zero =>
    intro μ P c θ hμ hμ1 _ _ _ F hf l
    have hosc := firstMean_osc 0 P c θ (by simp) (by simp) (by simp) F hf
    rw [pathCoeff_self] at hosc
    have h := finite_hoeffding μ hμ hμ1 (firstMean 0 P F) (c 0)
      (fun a a' => abs_le.2 ⟨by linarith [hosc a' a], hosc a a'⟩) l
    rw [mean_eq_firstMean, mean_eq_firstMean] at *
    rw [sum_range_one, pathCoeff_self]
    simp only [firstMean] at h ⊢
    exact h
  | succ n ih =>
    intro μ P c θ hμ hμ1 hP hP1 hθ F hf l
    set P' : ℕ → S → S → ℝ := fun t => P (t + 1)
    have hP' : ∀ t < n, ∀ x z, 0 ≤ P' t x z := fun t ht => hP (t + 1) (by omega)
    have hP1' : ∀ t < n, ∀ x, ∑ z, P' t x z = 1 := fun t ht => hP1 (t + 1) (by omega)
    have hθ' : ∀ t < n, ∀ x x', tvDist (P' t x) (P' t x') ≤ θ (t + 1) :=
      fun t ht => hθ (t + 1) (by omega)
    set K := firstMean (n + 1) P F with hK
    have hm : ∑ x', pathLaw (n + 1) μ P x' * F x' = ∑ y, μ y * K y := mean_eq_firstMean _ _ _ _
    -- the inner bound, for each first state
    have hin : ∀ y, ∑ z, pathLaw n (P 0 y) P' z * Real.exp (l * (F (Fin.cons y z) - K y)) ≤
        Real.exp (l ^ 2 * (∑ i ∈ range (n + 1),
          pathCoeff n (fun j => c (j + 1)) (fun t => θ (t + 1)) i ^ 2) / 8) := fun y =>
      ih (P 0 y) P' _ _ (hP 0 (by omega) y) (hP1 0 (by omega) y) hP' hP1' hθ'
        (fun z => F (Fin.cons y z)) (update_cons hf y) l
    have hosc := firstMean_osc (n + 1) P c θ hP hP1 hθ F hf
    have hout := finite_hoeffding μ hμ hμ1 K (pathCoeff (n + 1) c θ 0)
      (fun a a' => abs_le.2 ⟨by linarith [hosc a' a], hosc a a'⟩) l
    rw [hm, mean_cons, sum_sq_pathCoeff_succ]
    calc ∑ y, μ y * ∑ z, pathLaw n (P 0 y) P' z *
          Real.exp (l * (F (Fin.cons y z) - ∑ y', μ y' * K y'))
        = ∑ y, μ y * Real.exp (l * (K y - ∑ y', μ y' * K y')) *
            ∑ z, pathLaw n (P 0 y) P' z * Real.exp (l * (F (Fin.cons y z) - K y)) := by
          refine sum_congr rfl fun y _ => ?_
          simp only [mul_sum]
          refine sum_congr rfl fun z _ => ?_
          rw [show l * (F (Fin.cons y z) - ∑ y', μ y' * K y') =
              l * (K y - ∑ y', μ y' * K y') + l * (F (Fin.cons y z) - K y) by ring, Real.exp_add]
          ring
      _ ≤ ∑ y, μ y * Real.exp (l * (K y - ∑ y', μ y' * K y')) *
            Real.exp (l ^ 2 * (∑ i ∈ range (n + 1),
              pathCoeff n (fun j => c (j + 1)) (fun t => θ (t + 1)) i ^ 2) / 8) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hin y)
            (mul_nonneg (hμ y) (Real.exp_pos _).le)
      _ ≤ Real.exp (l ^ 2 * pathCoeff (n + 1) c θ 0 ^ 2 / 8) *
            Real.exp (l ^ 2 * (∑ i ∈ range (n + 1),
              pathCoeff n (fun j => c (j + 1)) (fun t => θ (t + 1)) i ^ 2) / 8) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right hout (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

-- The tail from the exponential moment.
private lemma tail_le {ι : Type*} [Fintype ι] {w F : ι → ℝ} {m V ε : ℝ} (hw : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) (hV : 0 ≤ V) (hε : 0 ≤ ε)
    (hmgf : ∀ l : ℝ, ∑ x, w x * Real.exp (l * (F x - m)) ≤ Real.exp (l ^ 2 * V / 8)) :
    ∑ x ∈ univ.filter (fun x => ε ≤ F x - m), w x ≤ Real.exp (-2 * ε ^ 2 / V) := by
  have hle1 : ∑ x ∈ univ.filter (fun x => ε ≤ F x - m), w x ≤ 1 :=
    hw1 ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hw x
  rcases hV.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, Real.exp_zero]; exact hle1
  set l := 4 * ε / V
  have hl : 0 ≤ l := div_nonneg (by linarith) hV
  calc ∑ x ∈ univ.filter (fun x => ε ≤ F x - m), w x
      ≤ ∑ x ∈ univ.filter (fun x => ε ≤ F x - m), w x * Real.exp (l * (F x - m - ε)) := by
        refine sum_le_sum fun x hx => ?_
        have : 0 ≤ l * (F x - m - ε) := mul_nonneg hl (by linarith [(mem_filter.1 hx).2])
        nlinarith [Real.add_one_le_exp (l * (F x - m - ε)), hw x]
    _ ≤ ∑ x, w x * Real.exp (l * (F x - m - ε)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
          mul_nonneg (hw x) (Real.exp_pos _).le
    _ = Real.exp (-(l * ε)) * ∑ x, w x * Real.exp (l * (F x - m)) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (-(l * ε)) * Real.exp (l ^ 2 * V / 8) :=
        mul_le_mul_of_nonneg_left (hmgf l) (Real.exp_pos _).le
    _ = Real.exp (-2 * ε ^ 2 / V) := by
        rw [← Real.exp_add]
        congr 1
        simp only [l]
        field_simp
        ring


-- The total mass of the path law of a probability vector.
private lemma sum_pathLaw_eq_one {n : ℕ} {μ : S → ℝ} {P : ℕ → S → S → ℝ} (hμ1 : ∑ y, μ y = 1)
    (hP1 : ∀ t < n, ∀ x, ∑ y, P t x y = 1) : ∑ x, pathLaw n μ P x = 1 := by
  rw [sum_pathLaw hP1, hμ1]

-- A tail is at most the total mass `1`.
private lemma filter_sum_le_one {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) (p : ι → Prop) [DecidablePred p] : ∑ x ∈ univ.filter p, w x ≤ 1 :=
  hw1 ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hw x

/-- **For a Markov chain on a finite set whose rows at time $t$ are at most $\theta_t$ apart in
total variation, and a function $f$ of the run $X_0, \dots, X_n$ that changes by at most $c_i$
when only the state $i$ changes, with $C_n = c_n$ and $C_i = c_i + \theta_i C_{i+1}$:
$E\,e^{\lambda(f - E f)} \le \exp(\lambda^2 \sum_{i \le n} C_i^2/8)$ for every real $\lambda$,
and each tail of $f - E f$ at $\varepsilon \ge 0$ is at most
$\exp(-2\varepsilon^2/\sum_{i \le n} C_i^2)$.** Let $S$ be a finite set, $\mu$ a probability
vector on $S$, and for $t < n$ let $P_t(x, y) \ge 0$ with $\sum_y P_t(x, y) = 1$ and
$\mathrm{TV}(P_t(x, \cdot), P_t(x', \cdot)) \le \theta_t$ for all states $x, x'$, where
$\mathrm{TV}(p, q) = \frac12 \sum_y |p(y) - q(y)|$. Let $f$ be a real function on $S^{n+1}$ with
$|f(x') - f(x)| \le c_i$ whenever $x'$ differs from $x$ in the coordinate $i$ only. Let
$p(x) = \mu(x_0) \prod_{t<n} P_t(x_t, x_{t+1})$, $E[h] = \sum_x p(x) h(x)$, $m = E[f]$,
$\mathrm{P}(A) = \sum_{x \in A} p(x)$, $C_i = \sum_{j=i}^{n} c_j \prod_{t=i}^{j-1} \theta_t$ and
$V = \sum_{i=0}^{n} C_i^2$. Then:

1. $C_i = c_i + \theta_i C_{i+1}$ for $i < n$, and $C_n = c_n$;
2. $E[e^{\lambda (f - m)}] \le \exp(\lambda^2 V / 8)$ for every real $\lambda$;
3. $\mathrm{P}(f - m \ge \varepsilon) \le \exp(-2\varepsilon^2 / V)$ for every
   $\varepsilon \ge 0$;
4. $\mathrm{P}(m - f \ge \varepsilon) \le \exp(-2\varepsilon^2 / V)$ for every
   $\varepsilon \ge 0$.

When $V = 0$ the bounds of items 3 and 4 read $1$.

Source: for a constant $\theta_t = \theta$, items 2 to 4 are known: Theorem 2.9 of D. Paulin,
*Concentration inequalities for Markov chains by Marton couplings and spectral methods*, Electronic
Journal of Probability 20 (2015), no. 79, arXiv:1212.2015v5, with blocks of one variable and with
Remark 2.10 for each tail separately, bounds the exponential moment by $\exp(\lambda^2 |\Gamma
c|^2/8)$ for any Marton coupling with mixing matrix $\Gamma$, and by Remark 2.7 the coupling that is
maximal at each step has $\Gamma_{ij} \le \theta^{j-i}$, so that $(\Gamma c)_i \le C_i$. For
$\theta_t$ that depends on the time they follow from the same Theorem 2.9 with Proposition 2.6 of
that work, and from (7.3) of L. Kontorovich and K. Ramanan, *Concentration inequalities for
dependent random variables via the martingale method*, Annals of Probability 36 (2008), 2126–2158.
For $\theta_t = 0$, where the states are independent, items 2 to 4 are McDiarmid's inequality: C.
McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989, London
Mathematical Society Lecture Note Series 141, Cambridge University Press, 1989, 148–188. Derived
here: item 1, with its proof. -/
theorem path_concentration {n : ℕ} {μ : S → ℝ} {P : ℕ → S → S → ℝ} {c θ : ℕ → ℝ}
    (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) (hP : ∀ t < n, ∀ x y, 0 ≤ P t x y)
    (hP1 : ∀ t < n, ∀ x, ∑ y, P t x y = 1) (hθ : ∀ t < n, ∀ x x', tvDist (P t x) (P t x') ≤ θ t)
    {f : (Fin (n + 1) → S) → ℝ}
    (hf : ∀ x (i : Fin (n + 1)) s, |f (Function.update x i s) - f x| ≤ c i) :
    (∀ i < n, pathCoeff n c θ i = c i + θ i * pathCoeff n c θ (i + 1)) ∧
    pathCoeff n c θ n = c n ∧
    (∀ l : ℝ, ∑ x, pathLaw n μ P x *
        Real.exp (l * (f x - ∑ x', pathLaw n μ P x' * f x')) ≤
      Real.exp (l ^ 2 * (∑ i ∈ range (n + 1), pathCoeff n c θ i ^ 2) / 8)) ∧
    (∀ ε, 0 ≤ ε → ∑ x ∈ univ.filter (fun x => ε ≤ f x - ∑ x', pathLaw n μ P x' * f x'),
        pathLaw n μ P x ≤ Real.exp (-2 * ε ^ 2 / ∑ i ∈ range (n + 1), pathCoeff n c θ i ^ 2)) ∧
    (∀ ε, 0 ≤ ε → ∑ x ∈ univ.filter (fun x => ε ≤ ∑ x', pathLaw n μ P x' * f x' - f x),
        pathLaw n μ P x ≤ Real.exp (-2 * ε ^ 2 / ∑ i ∈ range (n + 1), pathCoeff n c θ i ^ 2)) := by
  have hw : ∀ x, 0 ≤ pathLaw n μ P x := pathLaw_nonneg hμ hP
  have hw1 : ∑ x, pathLaw n μ P x = 1 := sum_pathLaw_eq_one hμ1 hP1
  have hV : 0 ≤ ∑ i ∈ range (n + 1), pathCoeff n c θ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hmgf := mgf_le n μ P c θ hμ hμ1 hP hP1 hθ f hf
  refine ⟨fun i hi => pathCoeff_succ c θ hi, pathCoeff_self n c θ, hmgf,
    fun ε hε => tail_le hw hw1 hV hε hmgf, fun ε hε => ?_⟩
  have hneg : ∀ x (i : Fin (n + 1)) s,
      |(fun x => -f x) (Function.update x i s) - (fun x => -f x) x| ≤ c i := fun x i s => by
    have := hf x i s
    rw [abs_sub_comm] at this
    simpa only [neg_sub_neg] using this
  have hmgf' := mgf_le n μ P c θ hμ hμ1 hP hP1 hθ (fun x => -f x) hneg
  have ht := tail_le (F := fun x => -f x) (m := -∑ x', pathLaw n μ P x' * f x') hw hw1 hV hε
    (fun l => by simpa only [mul_neg, sum_neg_distrib] using hmgf' l)
  have hfil : univ.filter (fun x => ε ≤ ∑ x', pathLaw n μ P x' * f x' - f x) =
      univ.filter (fun x => ε ≤ -f x - -∑ x', pathLaw n μ P x' * f x') :=
    filter_congr fun x _ => by constructor <;> intro h <;> linarith
  rw [hfil]
  exact ht


-- An upper bound `B` with `c_n ≤ B_n` and `c_i + θ_i B_{i+1} ≤ B_i` bounds the coefficients.
private lemma pathCoeff_le {n : ℕ} {c θ B : ℕ → ℝ} (hθ : ∀ t < n, 0 ≤ θ t) (hn : c n ≤ B n)
    (hB : ∀ i < n, c i + θ i * B (i + 1) ≤ B i) : ∀ i ≤ n, pathCoeff n c θ i ≤ B i := by
  have key : ∀ k ≤ n, pathCoeff n c θ (n - k) ≤ B (n - k) := by
    intro k
    induction k with
    | zero => intro _; simpa [pathCoeff_self] using hn
    | succ k ih =>
      intro hk
      have h1 : n - (k + 1) < n := by omega
      have h2 : n - (k + 1) + 1 = n - k := by omega
      rw [pathCoeff_succ c θ h1, h2]
      have := mul_le_mul_of_nonneg_left (ih (by omega)) (hθ _ h1)
      have hb := hB _ h1
      rw [h2] at hb
      linarith
  intro i hi
  have := key (n - i) (by omega)
  rwa [show n - (n - i) = i by omega] at this

-- The first coefficient is at least the first sensitivity.
private lemma le_pathCoeff_zero {n : ℕ} {c θ : ℕ → ℝ} (hc : ∀ j ≤ n, 0 ≤ c j)
    (hθ : ∀ t < n, 0 ≤ θ t) : c 0 ≤ pathCoeff n c θ 0 := by
  have h := single_le_sum (f := fun j => c j * ∏ t ∈ Ico 0 j, θ t)
    (fun j hj => mul_nonneg (hc j (by simp at hj; omega))
      (prod_nonneg fun t ht => hθ t (by simp at ht hj; omega)))
    (show 0 ∈ Ico 0 (n + 1) by simp)
  simpa [pathCoeff] using h

-- The coefficients for a constant sensitivity and a constant coefficient of contraction.
private lemma pathCoeff_const (n : ℕ) (a θ : ℝ) :
    pathCoeff n (fun _ => a) (fun _ => θ) 0 = a * ∑ j ∈ range (n + 1), θ ^ j := by
  rw [pathCoeff, range_eq_Ico, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [prod_const, Nat.card_Ico, tsub_zero]

-- Changing one state changes a weighted sum of values by the weighted change of that value.
omit [Fintype S] in
private lemma sum_update_sub {n : ℕ} (w : Fin (n + 1) → ℝ) (g : S → ℝ) (x : Fin (n + 1) → S)
    (i : Fin (n + 1)) (s : S) :
    ∑ t, w t * g (Function.update x i s t) - ∑ t, w t * g (x t) = w i * (g s - g (x i)) := by
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp only [Function.update_self]; ring
  · intro t _ ht; simp [Function.update_of_ne ht]
  · simp

-- A bound `exp (-2 ε² / V)` gives `exp (-2 ε² / W)` for `0 < V ≤ W`.
private lemma exp_div_mono {V W ε : ℝ} (hV : 0 < V) (hVW : V ≤ W) :
    Real.exp (-2 * ε ^ 2 / V) ≤ Real.exp (-2 * ε ^ 2 / W) := by
  rw [Real.exp_le_exp, neg_mul, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) hV hVW

-- The geometric sum `∑_{i<m} q^i` is at most `1 / (1 - q)` for `0 ≤ q < 1`.
private lemma geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ i ∈ range m, q ^ i ≤ 1 / (1 - q) := by
  rw [le_div_iff₀ (by linarith)]
  have h := geom_sum_mul q m
  have : 0 ≤ q ^ m := pow_nonneg hq0 m
  nlinarith

-- Stationarity: under a stationary first law every state of the path has that law.
private lemma mean_stationary {P : S → S → ℝ} {π : S → ℝ} (hP1 : ∀ x, ∑ y, P x y = 1)
    (hπP : ∀ y, ∑ x, π x * P x y = π y) (g : S → ℝ) :
    ∀ (n : ℕ) (t : Fin (n + 1)),
      ∑ x, pathLaw n π (fun _ => P) x * g (x t) = ∑ y, π y * g y := by
  intro n
  induction n generalizing π with
  | zero =>
    intro t
    have ht : t = 0 := Fin.ext (by have := t.isLt; omega)
    subst ht
    rw [sum_one]
    simp [pathLaw]
  | succ n ih =>
    intro t
    rw [mean_cons]
    refine Fin.cases ?_ (fun t' => ?_) t
    · simp only [Fin.cons_zero]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul, sum_pathLaw (fun t _ x => hP1 x), hP1 y, one_mul]
    · simp only [Fin.cons_succ, mul_sum]
      rw [sum_comm]
      have hπ' : (fun w => ∑ y, π y * P y w) = π := funext hπP
      calc ∑ z, ∑ y, π y * (pathLaw n (P y) (fun _ => P) z * g (z t'))
          = ∑ z, pathLaw n (fun w => ∑ y, π y * P y w) (fun _ => P) z * g (z t') := by
            refine sum_congr rfl fun z _ => ?_
            rw [← sum_mul_pathLaw, sum_mul]
            exact sum_congr rfl fun y _ => by ring
        _ = ∑ y, π y * g y := by rw [hπ']; exact ih hπP t'

/-- **For a Markov chain on a finite set with one transition matrix whose rows are at most
$\theta \le 1$ apart in total variation, and $g$ with values in an interval of length $D$, each
tail of the average $A = \frac{1}{n+1}\sum_{t \le n} g(X_t)$ of a run of $n + 1$ states around its
mean at $\varepsilon \ge 0$ is at most $\exp(-2(n+1)\varepsilon^2(1-\theta)^2/D^2)$.** Let $S$ be
a finite set, $\mu$ a probability vector on $S$, $P(x, y) \ge 0$ with $\sum_y P(x, y) = 1$ and
$\mathrm{TV}(P(x, \cdot), P(x', \cdot)) \le \theta$ for all states $x, x'$, where
$\mathrm{TV}(p, q) = \frac12 \sum_y |p(y) - q(y)|$, let $\theta \le 1$, and let $g$ be a real
function on $S$ with $|g(y) - g(y')| \le D$ for all $y, y'$. Let
$p(x) = \mu(x_0) \prod_{t<n} P(x_t, x_{t+1})$ for $x \in S^{n+1}$,
$A(x) = \frac{1}{n+1} \sum_{t=0}^{n} g(x_t)$, $m = \sum_x p(x) A(x)$ and
$\mathrm{P}(B) = \sum_{x \in B} p(x)$. Then for every $\varepsilon \ge 0$:

1. $\mathrm{P}(A - m \ge \varepsilon) \le \exp(-2(n+1)\varepsilon^2(1-\theta)^2/D^2)$;
2. $\mathrm{P}(m - A \ge \varepsilon) \le \exp(-2(n+1)\varepsilon^2(1-\theta)^2/D^2)$.

For $D = 0$ or $\theta = 1$ the bound reads $1$.

Source: it follows from Theorem 2.9 of D. Paulin, *Concentration inequalities for Markov chains by
Marton couplings and spectral methods*, Electronic Journal of Probability 20 (2015), no. 79,
arXiv:1212.2015v5, with blocks of one variable and Remarks 2.7 and 2.10, with the changes $c_t =
D/(n + 1)$, since $(\Gamma c)_t \le D/((n + 1)(1 - \theta))$ for $\theta < 1$. For $\theta = 0$,
where the states are independent, it is Hoeffding's inequality for averages, and for $n = 0$ it
follows from its case of one variable: W. Hoeffding, *Probability Inequalities for Sums of Bounded
Random Variables*, Journal of the American Statistical Association 58 (1963), 13–30, Theorem 2. -/
theorem average_concentration {n : ℕ} {μ : S → ℝ} {P : S → S → ℝ} {θ D : ℝ} {g : S → ℝ}
    (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) (hP : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (hθ : ∀ x x', tvDist (P x) (P x') ≤ θ) (hθ1 : θ ≤ 1)
    (hg : ∀ y y', |g y - g y'| ≤ D) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ x ∈ univ.filter (fun x => ε ≤ (∑ t, g (x t)) / (n + 1) -
        ∑ x', pathLaw n μ (fun _ => P) x' * ((∑ t, g (x' t)) / (n + 1))),
        pathLaw n μ (fun _ => P) x ≤ Real.exp (-2 * (n + 1) * ε ^ 2 * (1 - θ) ^ 2 / D ^ 2) ∧
    ∑ x ∈ univ.filter (fun x => ε ≤ ∑ x', pathLaw n μ (fun _ => P) x' *
        ((∑ t, g (x' t)) / (n + 1)) - (∑ t, g (x t)) / (n + 1)),
        pathLaw n μ (fun _ => P) x ≤ Real.exp (-2 * (n + 1) * ε ^ 2 * (1 - θ) ^ 2 / D ^ 2) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · have : IsEmpty (Fin (n + 1) → S) := ⟨fun x => hS.false (x 0)⟩
    constructor <;>
      (rw [univ_eq_empty (α := Fin (n + 1) → S), filter_empty, sum_empty]
       exact (Real.exp_pos _).le)
  obtain ⟨y0⟩ := hS
  have hD : 0 ≤ D := by simpa using hg y0 y0
  have hθ0 : 0 ≤ θ := le_trans (by simp [tvDist]) (hθ y0 y0)
  set a : ℝ := D / (n + 1)
  have ha : 0 ≤ a := div_nonneg hD (by positivity)
  have hf : ∀ x (i : Fin (n + 1)) s, |(fun x : Fin (n + 1) → S => (∑ t, g (x t)) / (n + 1))
      (Function.update x i s) - (fun x => (∑ t, g (x t)) / (n + 1)) x| ≤ (fun _ => a) i := by
    intro x i s
    have h := sum_update_sub (fun _ => (1 : ℝ)) g x i s
    simp only [one_mul] at h
    simp only [a]
    rw [div_sub_div_same, h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact div_le_div_of_nonneg_right (hg s (x i)) (by positivity)
  obtain ⟨-, -, -, hup, hlo⟩ := path_concentration (n := n) (P := fun _ => P) (c := fun _ => a)
    (θ := fun _ => θ) (f := fun x => (∑ t, g (x t)) / (n + 1)) hμ hμ1
    (fun _ _ => hP) (fun _ _ => hP1) (fun _ _ => hθ) hf
  have hw := pathLaw_nonneg (n := n) hμ (P := fun _ => P) (fun _ _ => hP)
  have hw1 := sum_pathLaw_eq_one (n := n) hμ1 (P := fun _ => P) (fun _ _ => hP1)
  set V := ∑ i ∈ range (n + 1), pathCoeff n (fun _ => a) (fun _ => θ) i ^ 2 with hVdef
  -- the target bound, read as `exp (-2 ε² / W)` or as `1`
  have key : ∀ b : ℝ, b ≤ 1 → b ≤ Real.exp (-2 * ε ^ 2 / V) →
      b ≤ Real.exp (-2 * (n + 1) * ε ^ 2 * (1 - θ) ^ 2 / D ^ 2) := by
    intro b hb1 hbV
    rcases hD.eq_or_lt with hD0 | hDpos
    · rw [← hD0]; simpa using hb1
    rcases (lt_or_eq_of_le hθ1) with hθlt | hθeq
    · have hVpos : 0 < V := by
        have h := single_le_sum (f := fun i => pathCoeff n (fun _ => a) (fun _ => θ) i ^ 2)
          (fun _ _ => sq_nonneg _) (self_mem_range_succ n)
        simp only [pathCoeff_self] at h
        have : 0 < a := div_pos hDpos (by positivity)
        nlinarith
      have hC : ∀ i ≤ n, pathCoeff n (fun _ => a) (fun _ => θ) i ≤ a / (1 - θ) :=
        pathCoeff_le (fun _ _ => hθ0) (le_div_self ha (by linarith) (by linarith))
          (fun i _ => le_of_eq (by field_simp; ring))
      have hVW : V ≤ D ^ 2 / ((n + 1) * (1 - θ) ^ 2) := by
        calc V ≤ ∑ i ∈ range (n + 1), (a / (1 - θ)) ^ 2 := by
              refine sum_le_sum fun i hi => ?_
              have h0 := pathCoeff_nonneg (n := n) (c := fun _ => a) (θ := fun _ => θ)
                (fun _ _ => ha) (fun _ _ => hθ0) i
              exact pow_le_pow_left₀ h0 (hC i (by simp at hi; omega)) 2
          _ = D ^ 2 / ((n + 1) * (1 - θ) ^ 2) := by
              rw [sum_const, card_range, nsmul_eq_mul]
              simp only [a]
              have : (1 - θ) ≠ 0 := by linarith
              field_simp
              push_cast
              ring
      have h := hbV.trans (exp_div_mono hVpos hVW)
      convert h using 2
      have : (1 - θ) ≠ 0 := by linarith
      field_simp
    · rw [hθeq]; simpa using hb1
  exact ⟨key _ (filter_sum_le_one hw hw1 _) (hup ε hε),
    key _ (filter_sum_le_one hw hw1 _) (hlo ε hε)⟩

/-- **For a Markov chain on a finite set with one transition matrix whose rows are at most
$\theta$ apart in total variation, a stationary vector $\pi$, a first vector $\mu$ with the same
total as $\pi$ and $g$ with values in an interval of length $D$, the average
$A = \frac{1}{n+1}\sum_{t \le n} g(X_t)$ of a run of $n + 1$ states has
$|E_\mu[A] - \pi(g)| \le D\,\mathrm{TV}(\mu, \pi) \sum_{t \le n} \theta^t/(n+1)$, which is
$D\,\mathrm{TV}(\mu, \pi)(1 - \theta^{n+1})/((n+1)(1-\theta))$ for $\theta < 1$.** Let $S$ be a
finite set, $P(x, y) \ge 0$ with $\sum_y P(x, y) = 1$ and
$\mathrm{TV}(P(x, \cdot), P(x', \cdot)) \le \theta$ for all states $x, x'$, where
$\mathrm{TV}(p, q) = \frac12 \sum_y |p(y) - q(y)|$; let $\mu$ and $\pi$ be real functions on $S$
with $\sum_y \mu(y) = \sum_y \pi(y)$ and $\sum_x \pi(x) P(x, y) = \pi(y)$ for every $y$, and let
$g$ be a real function on $S$ with $|g(y) - g(y')| \le D$ for all $y, y'$. Let
$E_\mu[A] = \sum_x \mu(x_0) \prod_{t<n} P(x_t, x_{t+1}) \cdot \frac{1}{n+1}\sum_{t=0}^{n} g(x_t)$,
the sum over $x \in S^{n+1}$, and $\pi(g) = \sum_y \pi(y) g(y)$. Then:

1. $|E_\mu[A] - \pi(g)| \le D\,\mathrm{TV}(\mu, \pi) \sum_{t=0}^{n} \theta^t / (n+1)$;
2. if $\theta < 1$, then
   $|E_\mu[A] - \pi(g)| \le D\,\mathrm{TV}(\mu, \pi)(1 - \theta^{n+1})/((n+1)(1-\theta))$;
3. $E_\pi[A] = \pi(g)$.

When $\mu$ and $\pi$ are probability vectors, $E_\mu[A]$ and $E_\pi[A]$ are the means of $A$ for
the chain started from $\mu$ and from $\pi$. Item 1 needs neither $\theta \le 1$ nor
nonnegative $\mu$ and $\pi$.

Source: derived here, except that for probability vectors $\mu$ and $\pi$ items 1 and 2 also follow,
one time after the other, from the contraction
$\mathrm{TV}(\mu P^t, \pi P^t) \le \theta^t\,\mathrm{TV}(\mu, \pi)$: Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning* (Cambridge University Press, 2025), Theorem 33.4 (not
read; unverified); R. L. Dobrushin (1956) (not read; unverified); and from the bound on the
expectations of bounded test functions by twice the total variation: D. A. Levin and Y. Peres,
*Markov Chains and Mixing Times*, 2nd ed., AMS, 2017, Proposition 4.5, for probability distributions
on a finite set (not read; unverified). -/
theorem wrong_start {n : ℕ} {μ π : S → ℝ} {P : S → S → ℝ} {θ D : ℝ} {g : S → ℝ}
    (hμπ : ∑ y, μ y = ∑ y, π y) (hπP : ∀ y, ∑ x, π x * P x y = π y) (hP : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (hθ : ∀ x x', tvDist (P x) (P x') ≤ θ)
    (hg : ∀ y y', |g y - g y'| ≤ D) :
    |∑ x, pathLaw n μ (fun _ => P) x * ((∑ t, g (x t)) / (n + 1)) - ∑ y, π y * g y| ≤
      D * tvDist μ π * (∑ t ∈ range (n + 1), θ ^ t) / (n + 1) ∧
    (θ < 1 → |∑ x, pathLaw n μ (fun _ => P) x * ((∑ t, g (x t)) / (n + 1)) - ∑ y, π y * g y| ≤
      D * tvDist μ π * (1 - θ ^ (n + 1)) / ((n + 1) * (1 - θ))) ∧
    ∑ x, pathLaw n π (fun _ => P) x * ((∑ t, g (x t)) / (n + 1)) = ∑ y, π y * g y := by
  set a : ℝ := D / (n + 1)
  set A : (Fin (n + 1) → S) → ℝ := fun x => (∑ t, g (x t)) / (n + 1) with hA
  have hf : ∀ x (i : Fin (n + 1)) s, |A (Function.update x i s) - A x| ≤ (fun _ => a) i := by
    intro x i s
    have h := sum_update_sub (fun _ => (1 : ℝ)) g x i s
    simp only [one_mul] at h
    simp only [A, a]
    rw [div_sub_div_same, h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact div_le_div_of_nonneg_right (hg s (x i)) (by positivity)
  have hπA : ∑ x, pathLaw n π (fun _ => P) x * A x = ∑ y, π y * g y := by
    simp only [A, mul_div_assoc', mul_sum, ← sum_div]
    rw [sum_comm]
    simp only [mean_stationary hP1 hπP g n, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  have h1 := mean_sub_le (n := n) (P := fun _ => P) (c := fun _ => a) (θ := fun _ => θ) (F := A)
    (fun _ _ => hP)
    (fun _ _ => hP1) (fun _ _ => hθ) hf (ν := μ) (ν' := π) hμπ
  have h2 := mean_sub_le (n := n) (P := fun _ => P) (c := fun _ => a) (θ := fun _ => θ) (F := A)
    (fun _ _ => hP)
    (fun _ _ => hP1) (fun _ _ => hθ) hf (ν := π) (ν' := μ) hμπ.symm
  rw [pathCoeff_const, MarkovMixing.tvDist_comm] at h2
  rw [pathCoeff_const] at h1
  rw [hπA] at h1 h2
  have hbound : |∑ x, pathLaw n μ (fun _ => P) x * A x - ∑ y, π y * g y| ≤
      D * tvDist μ π * (∑ t ∈ range (n + 1), θ ^ t) / (n + 1) := by
    rw [abs_le]
    constructor
    · have : a * (∑ j ∈ range (n + 1), θ ^ j) * tvDist μ π =
          D * tvDist μ π * (∑ t ∈ range (n + 1), θ ^ t) / (n + 1) := by simp only [a]; ring
      linarith
    · have : a * (∑ j ∈ range (n + 1), θ ^ j) * tvDist μ π =
          D * tvDist μ π * (∑ t ∈ range (n + 1), θ ^ t) / (n + 1) := by simp only [a]; ring
      linarith
  refine ⟨hbound, fun hθ1 => hbound.trans_eq ?_, hπA⟩
  have hne : θ - 1 ≠ 0 := by linarith
  have hne' : 1 - θ ≠ 0 := by linarith
  rw [geom_sum_eq (by linarith : θ ≠ 1)]
  field_simp
  ring

/-- **For a Markov chain on a finite set with one transition matrix whose rows are at most
$\theta \le 1$ apart in total variation, $g$ with values in an interval of length $D$ and
$0 \le \gamma \le 1$, each tail of the discounted sum $G = \sum_{t \le n} \gamma^t g(X_t)$ of a run
of $n + 1$ states around its mean at $\varepsilon \ge 0$ is at most
$\exp(-2\varepsilon^2(1-\gamma\theta)^2(1-\gamma^2)/D^2)$, for every $n$.** Let $S$ be a finite
set, $\mu$ a probability vector on $S$, $P(x, y) \ge 0$ with $\sum_y P(x, y) = 1$ and
$\mathrm{TV}(P(x, \cdot), P(x', \cdot)) \le \theta$ for all states $x, x'$, where
$\mathrm{TV}(p, q) = \frac12 \sum_y |p(y) - q(y)|$, let $\theta \le 1$ and $0 \le \gamma \le 1$,
and let $g$ be a real function on $S$ with $|g(y) - g(y')| \le D$ for all $y, y'$. Let
$p(x) = \mu(x_0) \prod_{t<n} P(x_t, x_{t+1})$ for $x \in S^{n+1}$,
$G(x) = \sum_{t=0}^{n} \gamma^t g(x_t)$, $m = \sum_x p(x) G(x)$ and
$\mathrm{P}(B) = \sum_{x \in B} p(x)$. Then for every $\varepsilon \ge 0$:

1. $\mathrm{P}(G - m \ge \varepsilon) \le
   \exp(-2\varepsilon^2(1-\gamma\theta)^2(1-\gamma^2)/D^2)$;
2. $\mathrm{P}(m - G \ge \varepsilon) \le
   \exp(-2\varepsilon^2(1-\gamma\theta)^2(1-\gamma^2)/D^2)$.

For $D = 0$ or $\gamma = 1$ the bound reads $1$.

Source: it follows from Theorem 2.9 of D. Paulin, *Concentration inequalities for Markov chains by
Marton couplings and spectral methods*, Electronic Journal of Probability 20 (2015), no. 79,
arXiv:1212.2015v5, with blocks of one variable and Remarks 2.7 and 2.10, with the changes $c_t =
\gamma^t D$, since $(\Gamma c)_t \le \gamma^t D/(1 - \gamma\theta)$ and $\sum_t \gamma^{2t} \le
1/(1 - \gamma^2)$ for $\gamma < 1$. For $\theta = 0$ it follows from McDiarmid's inequality with the
changes $\gamma^t D$: C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics
1989, London Mathematical Society Lecture Note Series 141, Cambridge University Press, 1989,
148–188; for $\gamma = 0$ or $n = 0$, where $G = g(X_0)$, from the case of one variable of
Hoeffding's inequality: W. Hoeffding, *Probability Inequalities for Sums of Bounded Random
Variables*, Journal of the American Statistical Association 58 (1963), 13–30, Theorem 2. -/
theorem discounted_return {n : ℕ} {μ : S → ℝ} {P : S → S → ℝ} {θ D γ : ℝ} {g : S → ℝ}
    (hμ : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) (hP : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (hθ : ∀ x x', tvDist (P x) (P x') ≤ θ) (hθ1 : θ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hg : ∀ y y', |g y - g y'| ≤ D) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ x ∈ univ.filter (fun x => ε ≤ ∑ t : Fin (n + 1), γ ^ (t : ℕ) * g (x t) -
        ∑ x', pathLaw n μ (fun _ => P) x' * ∑ t : Fin (n + 1), γ ^ (t : ℕ) * g (x' t)),
        pathLaw n μ (fun _ => P) x ≤
      Real.exp (-2 * ε ^ 2 * (1 - γ * θ) ^ 2 * (1 - γ ^ 2) / D ^ 2) ∧
    ∑ x ∈ univ.filter (fun x => ε ≤ ∑ x', pathLaw n μ (fun _ => P) x' *
        ∑ t : Fin (n + 1), γ ^ (t : ℕ) * g (x' t) - ∑ t : Fin (n + 1), γ ^ (t : ℕ) * g (x t)),
        pathLaw n μ (fun _ => P) x ≤
      Real.exp (-2 * ε ^ 2 * (1 - γ * θ) ^ 2 * (1 - γ ^ 2) / D ^ 2) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · have : IsEmpty (Fin (n + 1) → S) := ⟨fun x => hS.false (x 0)⟩
    constructor <;>
      (rw [univ_eq_empty (α := Fin (n + 1) → S), filter_empty, sum_empty]
       exact (Real.exp_pos _).le)
  obtain ⟨y0⟩ := hS
  have hD : 0 ≤ D := by simpa using hg y0 y0
  have hθ0 : 0 ≤ θ := le_trans (by simp [tvDist]) (hθ y0 y0)
  set c : ℕ → ℝ := fun j => γ ^ j * D with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => mul_nonneg (pow_nonneg hγ0 j) hD
  have hf : ∀ x (i : Fin (n + 1)) s, |(fun x : Fin (n + 1) → S => ∑ t : Fin (n + 1),
      γ ^ (t : ℕ) * g (x t)) (Function.update x i s) -
      (fun x => ∑ t : Fin (n + 1), γ ^ (t : ℕ) * g (x t)) x| ≤ c i := by
    intro x i s
    have h := sum_update_sub (fun t : Fin (n + 1) => γ ^ (t : ℕ)) g x i s
    beta_reduce
    rw [h, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
    exact mul_le_mul_of_nonneg_left (hg s (x i)) (pow_nonneg hγ0 _)
  obtain ⟨-, -, -, hup, hlo⟩ := path_concentration (n := n) (P := fun _ => P) (c := c)
    (θ := fun _ => θ) (f := fun x => ∑ t : Fin (n + 1), γ ^ (t : ℕ) * g (x t)) hμ hμ1
    (fun _ _ => hP) (fun _ _ => hP1) (fun _ _ => hθ) hf
  have hw := pathLaw_nonneg (n := n) hμ (P := fun _ => P) (fun _ _ => hP)
  have hw1 := sum_pathLaw_eq_one (n := n) hμ1 (P := fun _ => P) (fun _ _ => hP1)
  set V := ∑ i ∈ range (n + 1), pathCoeff n c (fun _ => θ) i ^ 2 with hVdef
  have key : ∀ b : ℝ, b ≤ 1 → b ≤ Real.exp (-2 * ε ^ 2 / V) →
      b ≤ Real.exp (-2 * ε ^ 2 * (1 - γ * θ) ^ 2 * (1 - γ ^ 2) / D ^ 2) := by
    intro b hb1 hbV
    rcases hD.eq_or_lt with hD0 | hDpos
    · rw [← hD0]; simpa using hb1
    rcases (lt_or_eq_of_le hγ1) with hγlt | hγeq
    · have hγθ : γ * θ < 1 := by nlinarith
      have hVpos : 0 < V := by
        have h := single_le_sum (f := fun i => pathCoeff n c (fun _ => θ) i ^ 2)
          (fun _ _ => sq_nonneg _) (show 0 ∈ range (n + 1) by simp)
        have h0 := le_pathCoeff_zero (n := n) (c := c) (θ := fun _ => θ) (fun j _ => hc0 j)
          (fun _ _ => hθ0)
        have : c 0 = D := by simp [c]
        have h' : pathCoeff n c (fun _ => θ) 0 ^ 2 ≤ V := h
        nlinarith
      have hC : ∀ i ≤ n, pathCoeff n c (fun _ => θ) i ≤ γ ^ i * D / (1 - γ * θ) :=
        pathCoeff_le (fun _ _ => hθ0) (le_div_self (hc0 n) (by linarith) (by nlinarith))
          (fun i _ => le_of_eq (by
            have : 1 - γ * θ ≠ 0 := by linarith
            simp only [hc]
            rw [eq_div_iff this, add_mul, mul_assoc θ, div_mul_cancel₀ _ this]
            ring))
      have hVW : V ≤ D ^ 2 / ((1 - γ * θ) ^ 2 * (1 - γ ^ 2)) := by
        calc V ≤ ∑ i ∈ range (n + 1), (γ ^ i * D / (1 - γ * θ)) ^ 2 := by
              refine sum_le_sum fun i hi => ?_
              have h0 := pathCoeff_nonneg (n := n) (c := c) (θ := fun _ => θ)
                (fun j _ => hc0 j) (fun _ _ => hθ0) i
              exact pow_le_pow_left₀ h0 (hC i (by simp at hi; omega)) 2
          _ = D ^ 2 / (1 - γ * θ) ^ 2 * ∑ i ∈ range (n + 1), (γ ^ 2) ^ i := by
              rw [mul_sum]
              refine sum_congr rfl fun i _ => ?_
              rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
              ring
          _ ≤ D ^ 2 / (1 - γ * θ) ^ 2 * (1 / (1 - γ ^ 2)) :=
              mul_le_mul_of_nonneg_left (geom_sum_le (sq_nonneg γ) (by nlinarith) _)
                (by positivity)
          _ = D ^ 2 / ((1 - γ * θ) ^ 2 * (1 - γ ^ 2)) := by
              rw [div_mul_div_comm, mul_one]
      have h := hbV.trans (exp_div_mono hVpos hVW)
      convert h using 2
      have : (1 - γ * θ) ≠ 0 := by linarith
      have : (1 - γ ^ 2) ≠ 0 := by nlinarith
      field_simp
    · rw [hγeq]; simpa using hb1
  exact ⟨key _ (filter_sum_le_one hw hw1 _) (hup ε hε),
    key _ (filter_sum_le_one hw hw1 _) (hlo ε hε)⟩

end MathlibExt.Probability.McDiarmidMarkovChain
