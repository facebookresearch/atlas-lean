/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices

/-! # Constrained expected utilities of the return

A finite Markov decision process is run for `N` steps from an initial state `s₀` under a
history-dependent randomized policy (`HistoryPolicy`), which generates a law
(`HistoryPolicy.law`) on the histories of length `N`. Given real functions `F` and `G i`
(`i : Fin m`) of these histories and bounds `b i`, a policy is feasible when the expectation of
each `G i` is at least `b i`, and the problem is to maximize the expectation of `F` over feasible
policies. The case that motivates this file is `F h = f (c + R h)` and `G i h = g i (c + R h)`,
where `R h` is the discounted return of the history `h` (`History.discountedReturn`) and `c` a
real number: the expected utility `f` of the return is maximized under constraints on the
expected utilities `g i` of the return.

* `constrained_utility_duality`: if some policy is feasible, the largest feasible expectation of
  `F` equals the smallest, over multipliers `λ i ≥ 0`, of the largest expectation of
  `F + ∑ i, λ i * G i` over all policies minus `∑ i, λ i * b i`. Every extremum is attained and no
  strictly feasible policy is assumed. Each inner problem is unconstrained and has a deterministic
  solution.
* `exists_optimal_mixture`: some optimal feasible policy draws, once at the start, one of at most
  `m + 1` deterministic policies, each optimal for the unconstrained problem with the
  multipliers.

So the constrained problem reduces to unconstrained ones; the theorems do not say how to compute
the multipliers.

The proof works with the deterministic policies of horizon `N`, which form a finite set. Randomizing
once is equivalent to randomizing at each step, for the history policies of a decision process with
available actions: this is the form, for one player, of Kuhn's equivalence of mixed and behavior
strategies, which is proved for finite extensive-form games with perfect recall in
`MathlibExt.GameTheory.ExtensiveFormGame.kuhn_realizationEquivalence` and is proved here for these
policies. So the laws of the histories under all policies are the finite mixtures of their laws
under deterministic policies. The problem is thus a finite linear program over mixture weights, and
strong linear programming duality
(`MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype`) gives the
multipliers without a strictly feasible point. Carathéodory's theorem
(`eq_pos_convex_span_of_mem_convexHull`), applied in `ℝ^m` to the expectations of the `G i` under
the deterministic policies that solve the unconstrained problem, bounds the number of policies in
the mixture by `m + 1`.

## References

* B. Ávila Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A. Barreto, D. Abel, R. Munos and
  W. Dabney, *Optimizing Return Distributions with Distributional Dynamic Programming*, Journal of
  Machine Learning Research 26(185), 1–90, 2025.
* H. W. Kuhn, *Extensive games and the problem of information*, Contributions to the Theory of
  Games II, Annals of Mathematics Studies 28, Princeton University Press, 193–216, 1953 (not read;
  unverified).
* E. Altman, *Constrained Markov Decision Processes*, Chapman & Hall/CRC, 1999 (not read;
  unverified).
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.ConstrainedUtility

open HistoryPolicy

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S] {available : S → Set A}

-- An expectation under a mixture of laws is the mixture of the expectations.
private theorem sum_mul_eq_sum_mul_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (p : κ → ℝ)
    (α : ι → ℝ) (q : ι → κ → ℝ) (hp : ∀ h, p h = ∑ j, α j * q j h) (φ : κ → ℝ) :
    ∑ h, p h * φ h = ∑ j, α j * ∑ h, q j h * φ h := by
  simp_rw [hp, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun h _ => by ring

-- The action probabilities after a history sum to one.
omit [Fintype S] [DecidableEq S] in
private theorem sum_actionLaw_toReal (π : HistoryPolicy available) (t : ℕ)
    (h : History S A t) : ∑ a, (π.actionLaw t h a).toReal = 1 :=
  (isRowStochastic_ofPMF fun _ : Unit => π.actionLaw t h).2 ()

-- A mixture of expectations of `F + ∑ i, μ i * G i` splits into its parts.
private theorem sum_mul_add_sum {κ : Type*} [Fintype κ] {m : ℕ} (p : κ → ℝ) (F : κ → ℝ)
    (G : Fin m → κ → ℝ) (μ : Fin m → ℝ) :
    ∑ h, p h * (F h + ∑ i, μ i * G i h) = ∑ h, p h * F h + ∑ i, μ i * ∑ h, p h * G i h := by
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun h _ => by ring

-- The linear program of maximizing `∑ d, x d * EF d` over weights `x ≥ 0` with `∑ d, x d = 1`
-- and `b i ≤ ∑ d, x d * EG i d`, with its dual: `lam i` is the multiplier of the `i`-th
-- constraint and `v` that of `∑ d, x d = 1`. Strong duality gives solutions of equal value.
open Matrix in
private theorem exists_lp_solution {D : Type*} [Fintype D] {m : ℕ} (EF : D → ℝ)
    (EG : Fin m → D → ℝ) (b : Fin m → ℝ)
    (hfeas : ∃ x : D → ℝ, (∀ d, 0 ≤ x d) ∧ ∑ d, x d = 1 ∧ ∀ i, b i ≤ ∑ d, x d * EG i d) :
    ∃ (x : D → ℝ) (lam : Fin m → ℝ) (v : ℝ), (∀ d, 0 ≤ x d) ∧ ∑ d, x d = 1 ∧
      (∀ i, b i ≤ ∑ d, x d * EG i d) ∧ (∀ i, 0 ≤ lam i) ∧
      (∀ d, EF d + ∑ i, lam i * (EG i d - b i) ≤ v) ∧ ∑ d, x d * EF d = v := by
  obtain ⟨x₀, hx₀, hx₀1, hx₀G⟩ := hfeas
  let Amat : Matrix (Fin m ⊕ Bool) D ℝ :=
    Matrix.of fun r d => Sum.elim (fun i => b i - EG i d) (fun t => if t then 1 else -1) r
  let bb : Fin m ⊕ Bool → ℝ := Sum.elim (fun _ => 0) (fun t => if t then 1 else -1)
  have hAi : ∀ (x : D → ℝ) (i : Fin m),
      (Amat *ᵥ x) (Sum.inl i) = b i * ∑ d, x d - ∑ d, x d * EG i d := by
    intro x i
    simp only [Amat, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, sub_mul,
      sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun d _ => by ring
  have hAt : ∀ x : D → ℝ, (Amat *ᵥ x) (Sum.inr true) = ∑ d, x d := by
    intro x
    simp [Amat, Matrix.mulVec, dotProduct]
  have hAf : ∀ x : D → ℝ, (Amat *ᵥ x) (Sum.inr false) = -∑ d, x d := by
    intro x
    simp [Amat, Matrix.mulVec, dotProduct]
  have hAT : ∀ (y : Fin m ⊕ Bool → ℝ) (d : D), (Amatᵀ *ᵥ y) d =
      ∑ i, (b i - EG i d) * y (Sum.inl i) + y (Sum.inr true) - y (Sum.inr false) := by
    intro y d
    simp [Amat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    ring
  have hbb : ∀ y : Fin m ⊕ Bool → ℝ, bb ⬝ᵥ y = y (Sum.inr true) - y (Sum.inr false) := by
    intro y
    simp [bb, dotProduct, Fintype.sum_sum_type]
    ring
  have hfeasA : ∀ x : D → ℝ, ∑ d, x d = 1 → (∀ i, b i ≤ ∑ d, x d * EG i d) →
      ∀ r, (Amat *ᵥ x) r ≤ bb r := by
    rintro x h1 hG (i | _ | _)
    · rw [hAi, h1, mul_one]
      simpa [bb] using hG i
    · rw [hAf, h1]
      simp [bb]
    · rw [hAt, h1]
      simp [bb]
  obtain ⟨x, y, hx0, hAx, hy0, hAty, hobj⟩ :=
    MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype Amat bb EF
      ⟨x₀, hx₀, hfeasA x₀ hx₀1 hx₀G⟩
      ⟨∑ d, |EF d|, fun x hx hAx => by
        have hsum : ∑ d, x d ≤ 1 := by simpa [hAt, bb] using hAx (Sum.inr true)
        refine sum_le_sum fun d _ => ?_
        have hxd : x d ≤ 1 := (single_le_sum (fun d _ => hx d) (mem_univ d)).trans hsum
        calc EF d * x d ≤ |EF d| * x d := mul_le_mul_of_nonneg_right (le_abs_self _) (hx d)
          _ ≤ |EF d| * 1 := mul_le_mul_of_nonneg_left hxd (abs_nonneg _)
          _ = |EF d| := mul_one _⟩
  have hsum1 : ∑ d, x d = 1 := by
    have h1 := hAx (Sum.inr true)
    have h2 := hAx (Sum.inr false)
    rw [hAt] at h1
    rw [hAf] at h2
    simp only [bb, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true] at h1 h2
    linarith
  refine ⟨x, fun i => y (Sum.inl i), y (Sum.inr true) - y (Sum.inr false), hx0, hsum1,
    fun i => ?_, fun i => hy0 _, fun d => ?_, ?_⟩
  · have h1 := hAx (Sum.inl i)
    rw [hAi, hsum1] at h1
    simp only [bb, Sum.elim_inl] at h1
    linarith
  · have h1 := hAty d
    rw [hAT] at h1
    have hrw : ∑ i, y (Sum.inl i) * (EG i d - b i) = -∑ i, (b i - EG i d) * y (Sum.inl i) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    dsimp only
    rw [hrw]
    linarith
  · rw [← hbb, ← hobj]
    exact sum_congr rfl fun d _ => mul_comm _ _

section Mixture

variable (M : MDP S A ℝ) (hM : M.Stochastic) (s₀ : S)

-- At time zero every policy gives mass one to the history `s₀` and mass zero to other states.
private theorem law_zero_toReal (π : HistoryPolicy available) (h : History S A 0) :
    (law M hM π s₀ 0 h).toReal = if h = s₀ then 1 else 0 := by
  rw [law_toReal_apply]
  by_cases hs : h = s₀ <;> simp [weight, factors, History.origin, hs]

-- The mass of a history `h` of length `t` in the mixture of the policies `ρ j` with weights
-- `α j`.
private noncomputable def mixMass {ι : Type*} [Fintype ι] (ρ : ι → HistoryPolicy available)
    (α : ι → ℝ) (t : ℕ) (h : History S A t) : ℝ :=
  ∑ j, α j * (law M hM (ρ j) s₀ t h).toReal

-- The mass of the history `h` followed by the action `a` in the same mixture.
private noncomputable def mixNum {ι : Type*} [Fintype ι] (ρ : ι → HistoryPolicy available)
    (α : ι → ℝ) (t : ℕ) (h : History S A t) (a : A) : ℝ :=
  ∑ j, α j * (law M hM (ρ j) s₀ t h).toReal * ((ρ j).actionLaw t h a).toReal

-- Mixture masses are nonnegative.
private theorem mixMass_nonneg {ι : Type*} [Fintype ι] (ρ : ι → HistoryPolicy available)
    (α : ι → ℝ) (hα0 : ∀ j, 0 ≤ α j) (t : ℕ) (h : History S A t) :
    0 ≤ mixMass M hM s₀ ρ α t h :=
  sum_nonneg fun j _ => mul_nonneg (hα0 j) ENNReal.toReal_nonneg

-- So are the masses of a history followed by an action.
private theorem mixNum_nonneg {ι : Type*} [Fintype ι] (ρ : ι → HistoryPolicy available)
    (α : ι → ℝ) (hα0 : ∀ j, 0 ≤ α j) (t : ℕ) (h : History S A t) (a : A) :
    0 ≤ mixNum M hM s₀ ρ α t h a :=
  sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hα0 j) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

-- Summing over the action gives back the mass of the history.
private theorem sum_mixNum {ι : Type*} [Fintype ι] (ρ : ι → HistoryPolicy available)
    (α : ι → ℝ) (t : ℕ) (h : History S A t) :
    ∑ a, mixNum M hM s₀ ρ α t h a = mixMass M hM s₀ ρ α t h := by
  unfold mixNum mixMass
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, sum_actionLaw_toReal, mul_one]

-- The policy that, after a history `h` of positive mass in the mixture, plays `a` with
-- probability `mixNum h a / mixMass h`, and otherwise plays as `ρ j₀`.
private noncomputable def mixPolicy {ι : Type*} [Fintype ι] (ρ : ι → HistoryPolicy available)
    (α : ι → ℝ) (hα0 : ∀ j, 0 ≤ α j) (j₀ : ι) : HistoryPolicy available where
  actionLaw t h := if hz : 0 < mixMass M hM s₀ ρ α t h then
      PMF.ofFintype
        (fun a => ENNReal.ofReal (mixNum M hM s₀ ρ α t h a / mixMass M hM s₀ ρ α t h)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun a _ =>
              div_nonneg (mixNum_nonneg M hM s₀ ρ α hα0 t h a) hz.le,
            ← sum_div, sum_mixNum, div_self hz.ne', ENNReal.ofReal_one])
    else (ρ j₀).actionLaw t h
  available_mass t h a ha := by
    split_ifs with hz
    · have h0 : mixNum M hM s₀ ρ α t h a = 0 := sum_eq_zero fun j _ => by
        rw [(ρ j).available_mass t h a ha, ENNReal.toReal_zero, mul_zero]
      rw [PMF.ofFintype_apply, h0, zero_div, ENNReal.ofReal_zero]
    · exact (ρ j₀).available_mass t h a ha

-- After a history of positive mass, `mixPolicy` plays `a` with probability `mixNum / mixMass`.
private theorem mixPolicy_actionLaw_toReal {ι : Type*} [Fintype ι]
    (ρ : ι → HistoryPolicy available) (α : ι → ℝ) (hα0 : ∀ j, 0 ≤ α j) (j₀ : ι) (t : ℕ)
    (h : History S A t) (a : A) (hz : 0 < mixMass M hM s₀ ρ α t h) :
    ((mixPolicy M hM s₀ ρ α hα0 j₀).actionLaw t h a).toReal =
      mixNum M hM s₀ ρ α t h a / mixMass M hM s₀ ρ α t h := by
  simp only [mixPolicy, hz, ↓reduceDIte, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (mixNum_nonneg M hM s₀ ρ α hα0 t h a) hz.le)

-- Kuhn's equivalence, reverse direction: a finite mixture of policies, drawn once at the start,
-- has the law of a single policy. After a history `h` of positive mass in the mixture, that
-- policy plays `a` with probability `mixNum h a / mixMass h`.
private theorem _root_.Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicy.exists_law_eq_mixture
    {ι : Type*} [Fintype ι] (ρ : ι → HistoryPolicy available)
    (α : ι → ℝ) (hα0 : ∀ j, 0 ≤ α j) (hα1 : ∑ j, α j = 1) :
    ∃ π : HistoryPolicy available, ∀ (t : ℕ) (h : History S A t),
      (law M hM π s₀ t h).toReal = ∑ j, α j * (law M hM (ρ j) s₀ t h).toReal := by
  obtain ⟨j₀⟩ : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hα1
  have hmass0 := mixMass_nonneg M hM s₀ ρ α hα0
  let π := mixPolicy M hM s₀ ρ α hα0 j₀
  have hact : ∀ t h a, 0 < mixMass M hM s₀ ρ α t h →
      (π.actionLaw t h a).toReal = mixNum M hM s₀ ρ α t h a / mixMass M hM s₀ ρ α t h :=
    fun t h a hz => mixPolicy_actionLaw_toReal M hM s₀ ρ α hα0 j₀ t h a hz
  refine ⟨π, fun t => ?_⟩
  induction t with
  | zero =>
    intro h
    rw [law_zero_toReal]
    calc _ = ∑ j, α j * (if h = s₀ then (1 : ℝ) else 0) := by rw [← sum_mul, hα1, one_mul]
      _ = _ := sum_congr rfl fun j _ => by rw [law_zero_toReal]
  | succ t ih =>
    intro h
    let p : History S A t × (A × S) := h
    change (law M hM π s₀ (t + 1) (p.1, p.2.1, p.2.2)).toReal =
      ∑ j, α j * (law M hM (ρ j) s₀ (t + 1) (p.1, p.2.1, p.2.2)).toReal
    have hR : ∑ j, α j * (law M hM (ρ j) s₀ (t + 1) (p.1, p.2.1, p.2.2)).toReal =
        mixNum M hM s₀ ρ α t p.1 p.2.1 * M.prob (History.last t p.1) p.2.1 p.2.2 := by
      rw [mixNum, sum_mul]
      exact sum_congr rfl fun j _ => by rw [law_toReal_apply_succ]; ring
    rw [hR, law_toReal_apply_succ, ih p.1]
    change mixMass M hM s₀ ρ α t p.1 * _ * _ = _
    rcases (hmass0 t p.1).lt_or_eq with hz | hz
    · rw [hact t p.1 p.2.1 hz, mul_div_cancel₀ _ hz.ne']
    · have hj := (sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hα0 j) ENNReal.toReal_nonneg).1 hz.symm
      have h0 : mixNum M hM s₀ ρ α t p.1 p.2.1 = 0 := sum_eq_zero fun j hjm => by
        rw [hj j hjm, zero_mul]
      rw [← hz, h0, zero_mul, zero_mul]

end Mixture

section Deterministic

variable (M : MDP S A ℝ) (hM : M.Stochastic) (s₀ : S) (N : ℕ)

-- The histories of length `t < N`, after which a deterministic policy of horizon `N` chooses.
private abbrev Node (S A : Type u) (N : ℕ) : Type u := Σ t : Fin N, History S A t

-- The action `a` if it is available at `s`, and otherwise the available action `dflt s`.
open Classical in
private noncomputable def sel (available : S → Set A) (dflt : S → A) (s : S) (a : A) : A :=
  if a ∈ available s then a else dflt s

-- The action of the deterministic policy `d` after a history `h` of length `t`: its choice at
-- `(t, h)` if `t < N`, made available.
private noncomputable def detAction (available : S → Set A) (dflt : S → A)
    (d : Node S A N → A) (t : ℕ) (h : History S A t) : A :=
  if ht : t < N then sel available dflt (History.last t h) (d ⟨⟨t, ht⟩, h⟩)
  else dflt (History.last t h)

-- The deterministic policy plays only available actions.
omit [Fintype S] [Fintype A] [DecidableEq S] in
private theorem detAction_mem {dflt : S → A} (hdflt : ∀ s, dflt s ∈ available s)
    (d : Node S A N → A) (t : ℕ) (h : History S A t) :
    detAction N available dflt d t h ∈ available (History.last t h) := by
  unfold detAction sel
  split_ifs with h1 h2
  · exact h2
  · exact hdflt _
  · exact hdflt _

-- The deterministic policy of horizon `N` given by `d`.
private noncomputable def detPolicy {dflt : S → A} (hdflt : ∀ s, dflt s ∈ available s)
    (d : Node S A N → A) : HistoryPolicy available where
  actionLaw t h := PMF.pure (detAction N available dflt d t h)
  available_mass t h a ha := by
    apply PMF.pure_apply_of_ne
    rintro rfl
    exact ha (detAction_mem N hdflt d t h)

-- The probability that independent draws from `π` after every node give the choices `d`.
private noncomputable def kuhnWeight (π : HistoryPolicy available) (d : Node S A N → A) : ℝ :=
  ∏ x, (π.actionLaw x.1 x.2 (d x)).toReal

-- The weights `kuhnWeight π d` are nonnegative.
omit [DecidableEq S] in
private theorem kuhnWeight_nonneg (π : HistoryPolicy available) (d : Node S A N → A) :
    0 ≤ kuhnWeight N π d :=
  prod_nonneg fun _ _ => ENNReal.toReal_nonneg

-- The weights `kuhnWeight π d` sum to one: their sum is a product of sums of action
-- probabilities.
open Classical in
omit [DecidableEq S] in
private theorem sum_kuhnWeight (π : HistoryPolicy available) : ∑ d, kuhnWeight N π d = 1 := by
  classical
  unfold kuhnWeight
  rw [← Fintype.prod_sum fun (x : Node S A N) (a : A) => (π.actionLaw x.1 x.2 a).toReal]
  exact prod_eq_one fun x _ => sum_actionLaw_toReal π x.1 x.2

-- The mass of a history of length `t` under `detPolicy d` depends only on the choices of `d`
-- at nodes of length less than `t`.
private theorem law_detPolicy_congr {dflt : S → A} (hdflt : ∀ s, dflt s ∈ available s)
    (t : ℕ) : ∀ (h : History S A t) {d d' : Node S A N → A},
      (∀ x : Node S A N, (x.1 : ℕ) < t → d x = d' x) →
      (law M hM (detPolicy N hdflt d) s₀ t h).toReal =
        (law M hM (detPolicy N hdflt d') s₀ t h).toReal := by
  induction t with
  | zero => intro h d d' _; rw [law_zero_toReal, law_zero_toReal]
  | succ t ih =>
    intro h d d' hdd
    let p : History S A t × (A × S) := h
    change (law M hM (detPolicy N hdflt d) s₀ (t + 1) (p.1, p.2.1, p.2.2)).toReal =
      (law M hM (detPolicy N hdflt d') s₀ (t + 1) (p.1, p.2.1, p.2.2)).toReal
    rw [law_toReal_apply_succ, law_toReal_apply_succ,
      ih p.1 fun x hx => hdd x (Nat.lt_succ_of_lt hx)]
    have hact : detAction N available dflt d t p.1 = detAction N available dflt d' t p.1 := by
      unfold detAction
      split_ifs with ht
      · rw [hdd ⟨⟨t, ht⟩, p.1⟩ (Nat.lt_succ_self t)]
      · rfl
    simp only [detPolicy, hact]

-- After a history, the probability under `π` of the actions whose made-available version is
-- `a` is the probability of `a`, since `π` plays only available actions.
open Classical in
omit [Fintype S] [DecidableEq S] in
private theorem sum_actionLaw_mul_sel {dflt : S → A} (π : HistoryPolicy available) (t : ℕ)
    (h : History S A t) (a : A) :
    ∑ a', (π.actionLaw t h a').toReal *
        (if a = sel available dflt (History.last t h) a' then (1 : ℝ) else 0) =
      (π.actionLaw t h a).toReal := by
  classical
  calc _ = ∑ a', (π.actionLaw t h a').toReal * (if a = a' then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun a' _ => ?_
        by_cases hav : a' ∈ available (History.last t h)
        · simp [sel, hav]
        · rw [π.available_mass t h a' hav]
          simp
    _ = _ := by simp

-- Splitting off the choice at one node `x₀` in a sum over deterministic choices weighted by
-- `kuhnWeight`, for a quantity `L d` that does not depend on the choice at `x₀`.
open Classical in
omit [DecidableEq S] in
private theorem sum_kuhnWeight_mul_split (π : HistoryPolicy available) (x₀ : Node S A N)
    (L : (Node S A N → A) → ℝ) (hL : ∀ d d', (∀ x, x ≠ x₀ → d x = d' x) → L d = L d')
    (c : A → ℝ) :
    ∑ d, kuhnWeight N π d * L d * c (d x₀) =
      (∑ a, (π.actionLaw x₀.1 x₀.2 a).toReal * c a) * ∑ d, kuhnWeight N π d * L d := by
  classical
  set e := Equiv.piSplitAt x₀ (fun _ : Node S A N => A)
  obtain ⟨a₀, -⟩ := (π.actionLaw x₀.1 x₀.2).support_nonempty
  have hx₀ : ∀ q, e.symm q x₀ = q.1 := fun q => by simp [e]
  have hne : ∀ q (x : {x // x ≠ x₀}), e.symm q x.1 = q.2 x := fun q x => by simp [e, x.2]
  have hkw : ∀ q, kuhnWeight N π (e.symm q) = (π.actionLaw x₀.1 x₀.2 q.1).toReal *
      ∏ x : {x // x ≠ x₀}, (π.actionLaw x.1.1 x.1.2 (q.2 x)).toReal := fun q => by
    rw [kuhnWeight, Fintype.prod_eq_mul_prod_subtype_ne _ x₀, hx₀]
    simp only [hne]
  have hLq : ∀ q, L (e.symm q) = L (e.symm (a₀, q.2)) := fun q =>
    hL _ _ fun x hx => by rw [hne q ⟨x, hx⟩, hne (a₀, q.2) ⟨x, hx⟩]
  have key : ∀ c : A → ℝ, ∑ d, kuhnWeight N π d * L d * c (d x₀) =
      (∑ a, (π.actionLaw x₀.1 x₀.2 a).toReal * c a) *
        ∑ r : {x // x ≠ x₀} → A, (∏ x : {x // x ≠ x₀}, (π.actionLaw x.1.1 x.1.2 (r x)).toReal) *
          L (e.symm (a₀, r)) := by
    intro c
    rw [← Equiv.sum_comp e.symm (fun d => kuhnWeight N π d * L d * c (d x₀)),
      Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [hkw, hLq, hx₀]
    ring
  have h1 := key fun _ => 1
  simp only [mul_one, sum_actionLaw_toReal, one_mul] at h1
  rw [key c, h1]

-- Kuhn's equivalence, forward direction, with explicit weights: up to horizon `N`, the law of the
-- histories under `π` is the mixture of their laws under the deterministic policies `d`, with
-- weights `kuhnWeight π d`.
open Classical in
private theorem law_eq_sum_kuhnWeight {dflt : S → A} (hdflt : ∀ s, dflt s ∈ available s)
    (π : HistoryPolicy available) (t : ℕ) : t ≤ N → ∀ h : History S A t,
      (law M hM π s₀ t h).toReal =
        ∑ d, kuhnWeight N π d * (law M hM (detPolicy N hdflt d) s₀ t h).toReal := by
  induction t with
  | zero =>
    intro _ h
    rw [law_zero_toReal]
    calc _ = ∑ d, kuhnWeight N π d * (if h = s₀ then (1 : ℝ) else 0) := by
          rw [← sum_mul, sum_kuhnWeight, one_mul]
      _ = _ := sum_congr rfl fun d _ => by rw [law_zero_toReal]
  | succ t ih =>
    intro ht h
    have htN : t < N := ht
    let p : History S A t × (A × S) := h
    change (law M hM π s₀ (t + 1) (p.1, p.2.1, p.2.2)).toReal = ∑ d, kuhnWeight N π d *
      (law M hM (detPolicy N hdflt d) s₀ (t + 1) (p.1, p.2.1, p.2.2)).toReal
    rw [law_toReal_apply_succ, sum_congr rfl fun d _ => by rw [law_toReal_apply_succ],
      ih htN.le p.1]
    let x₀ : Node S A N := ⟨⟨t, htN⟩, p.1⟩
    have hL : ∀ d d' : Node S A N → A, (∀ x, x ≠ x₀ → d x = d' x) →
        (law M hM (detPolicy N hdflt d) s₀ t p.1).toReal =
          (law M hM (detPolicy N hdflt d') s₀ t p.1).toReal := fun d d' hdd =>
      law_detPolicy_congr M hM s₀ N hdflt t p.1 fun x hx => hdd x (by
        rintro rfl
        exact lt_irrefl t hx)
    have hact : ∀ d : Node S A N → A, ((detPolicy N hdflt d).actionLaw t p.1 p.2.1).toReal =
        if p.2.1 = sel available dflt (History.last t p.1) (d x₀) then (1 : ℝ) else 0 := by
      intro d
      simp only [detPolicy, detAction, htN, ↓reduceDIte, PMF.pure_apply]
      split_ifs <;> simp
    have hsplit := sum_kuhnWeight_mul_split N π x₀
      (fun d => (law M hM (detPolicy N hdflt d) s₀ t p.1).toReal) hL
      (fun a' => if p.2.1 = sel available dflt (History.last t p.1) a' then (1 : ℝ) else 0)
    rw [sum_actionLaw_mul_sel π t p.1 p.2.1] at hsplit
    calc _ = (∑ d, kuhnWeight N π d * (law M hM (detPolicy N hdflt d) s₀ t p.1).toReal *
            (if p.2.1 = sel available dflt (History.last t p.1) (d x₀) then (1 : ℝ) else 0)) *
            M.prob (History.last t p.1) p.2.1 p.2.2 := by
          rw [hsplit]
          ring
      _ = _ := by
          rw [sum_mul]
          refine sum_congr rfl fun d _ => ?_
          rw [hact d]
          ring

-- Expectations of functions of the histories of length `N` under `π` are mixtures, with weights
-- `kuhnWeight π d`, of their expectations under the deterministic policies `d`.
open Classical in
private theorem expect_eq_sum_kuhnWeight {dflt : S → A} (hdflt : ∀ s, dflt s ∈ available s)
    (π : HistoryPolicy available) (φ : History S A N → ℝ) :
    ∑ h, (law M hM π s₀ N h).toReal * φ h =
      ∑ d, kuhnWeight N π d * ∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * φ h :=
  sum_mul_eq_sum_mul_sum _ _ _ (law_eq_sum_kuhnWeight M hM s₀ N hdflt π N le_rfl) φ

-- Kuhn's equivalence, forward direction: up to horizon `N`, every policy has the law of a finite
-- mixture of deterministic policies, drawn once at the start.
private theorem
    _root_.Cslib.Algorithms.Lean.MarkovDecision.HistoryPolicy.exists_law_eq_sum_deterministic
    (π : HistoryPolicy available) :
    ∃ (n : ℕ) (d : Fin n → HistoryPolicy available) (α : Fin n → ℝ),
      (∀ j t h, ∃ a, (d j).actionLaw t h = PMF.pure a) ∧ (∀ j, 0 ≤ α j) ∧ ∑ j, α j = 1 ∧
      ∀ t ≤ N, ∀ h : History S A t,
        (law M hM π s₀ t h).toReal = ∑ j, α j * (law M hM (d j) s₀ t h).toReal := by
  classical
  choose dflt hdflt using fun s => π.available_nonempty s
  let e := Fintype.equivFin (Node S A N → A)
  refine ⟨Fintype.card (Node S A N → A), fun j => detPolicy N hdflt (e.symm j),
    fun j => kuhnWeight N π (e.symm j), fun j t h => ⟨_, rfl⟩,
    fun j => kuhnWeight_nonneg N π _, ?_, fun t ht h => ?_⟩
  · rw [Equiv.sum_comp e.symm (kuhnWeight N π), sum_kuhnWeight]
  · rw [law_eq_sum_kuhnWeight M hM s₀ N hdflt π t ht h]
    exact (Equiv.sum_comp e.symm
      fun d => kuhnWeight N π d * (law M hM (detPolicy N hdflt d) s₀ t h).toReal).symm

-- If every deterministic policy has Lagrangian value at most `v`, then so does every policy.
open Classical in
private theorem lagrangian_le {m : ℕ} {dflt : S → A} (hdflt : ∀ s, dflt s ∈ available s)
    (F : History S A N → ℝ) (G : Fin m → History S A N → ℝ) (b lam : Fin m → ℝ) (v : ℝ)
    (hdual : ∀ d, ∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * F h +
      ∑ i, lam i * (∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * G i h - b i) ≤ v)
    (π : HistoryPolicy available) :
    ∑ h, (law M hM π s₀ N h).toReal * F h +
      ∑ i, lam i * (∑ h, (law M hM π s₀ N h).toReal * G i h - b i) ≤ v := by
  have hKF := expect_eq_sum_kuhnWeight M hM s₀ N hdflt π
  have hw := sum_kuhnWeight N π
  have hG : ∀ i, ∑ h, (law M hM π s₀ N h).toReal * G i h - b i = ∑ d, kuhnWeight N π d *
      (∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * G i h - b i) := by
    intro i
    rw [hKF (G i)]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw, one_mul]
  have hsplit : ∑ i, lam i * (∑ h, (law M hM π s₀ N h).toReal * G i h - b i) =
      ∑ d, kuhnWeight N π d * ∑ i, lam i *
        (∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * G i h - b i) := by
    simp only [hG, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun i _ => by ring
  rw [hKF F, hsplit, ← sum_add_distrib]
  calc _ = ∑ d, kuhnWeight N π d * (∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * F h +
          ∑ i, lam i * (∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * G i h - b i)) :=
        sum_congr rfl fun d _ => (mul_add _ _ _).symm
    _ ≤ ∑ d, kuhnWeight N π d * v :=
        sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hdual d) (kuhnWeight_nonneg N π d)
    _ = v := by rw [← sum_mul, hw, one_mul]

/-- **Multipliers reduce a constrained expected-utility problem to unconstrained ones.** Let a
Markov decision process have finite sets of states $S$ and actions $A$, sets $A(s)$ of available
actions and transition probabilities $P(s, a, y) \ge 0$ with $\sum_y P(s, a, y) = 1$, and let
$s_0$ be an initial state and $N$ a horizon. A policy $\pi$ chooses the action after a history
$h = (s_0, a_0, s_1, \dots, a_{t-1}, s_t)$ with probabilities $\pi(\cdot \mid h)$ on $A(s_t)$; it
is deterministic when these are point masses. For a real function $\varphi$ of the histories of
length $N$, $\mathbb{E}_\pi \varphi$ is its expectation under the law of these histories that $\pi$
generates from $s_0$. Let $F, G_1, \dots, G_m$ be real functions of the histories of length $N$
and $b_1, \dots, b_m$ real numbers, and call $\pi$ feasible when $\mathbb{E}_\pi G_i \ge b_i$ for
every $i$. For instance, with rewards $r(s, a)$, a real number $\gamma$, the return
$R(h) = \sum_{t < N} \gamma^t r(s_t, a_t)$, a real number $c$ and real functions
$f, g_1, \dots, g_m$, the choice $F(h) = f(c + R(h))$ and $G_i(h) = g_i(c + R(h))$ asks for the
largest expected utility $f$ of the return under lower bounds on expected utilities $g_i$ of the
return.

If some policy is feasible, then there are a feasible policy $\pi^*$ and numbers
$\lambda^*_1, \dots, \lambda^*_m \ge 0$ such that:

1. $\mathbb{E}_\pi F \le \mathbb{E}_{\pi^*} F$ for every feasible policy $\pi$;
2. $\mathbb{E}_\pi (F + \sum_i \lambda^*_i G_i) - \sum_i \lambda^*_i b_i \le \mathbb{E}_{\pi^*} F$
   for every policy $\pi$;
3. $\sum_i \lambda^*_i (\mathbb{E}_{\pi^*} G_i - b_i) = 0$;
4. for all real numbers $\mu_1, \dots, \mu_m$, some deterministic policy maximizes
   $\mathbb{E}_\pi (F + \sum_i \mu_i G_i)$ over all policies $\pi$.

Since $\mathbb{E}_\pi F \le \mathbb{E}_\pi (F + \sum_i \lambda_i G_i) - \sum_i \lambda_i b_i$ for
every feasible $\pi$ and all $\lambda_i \ge 0$, this says that
$$\max_{\pi \text{ feasible}} \mathbb{E}_\pi F = \min_{\lambda \ge 0} \Bigl( \max_\pi
\mathbb{E}_\pi \bigl(F + \textstyle\sum_i \lambda_i G_i\bigr) - \sum_i \lambda_i b_i \Bigr),$$
with every maximum and minimum attained, and without assuming a strictly feasible policy. For each
$\lambda$ the inner problem has no constraint; in the return case its utility is
$f + \sum_i \lambda_i g_i$. The theorem does not say how to compute $\lambda^*$.

Source: the Lagrangian duality of constrained Markov decision processes, which is classical: E.
Altman, *Constrained Markov Decision Processes*, Chapman & Hall/CRC, 1999 (not read; unverified).
The statement for arbitrary functions of the histories of a finite horizon is derived here, with its
proof. Distributional dynamic programming methods for constrained problems are asked for in B. Ávila
Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A. Barreto, D. Abel, R. Munos and W. Dabney,
*Optimizing Return Distributions with Distributional Dynamic Programming*, Journal of Machine
Learning Research 26(185), 1–90, 2025; this result bears on that question but does not answer it: it
is about expected utilities and a finite horizon. -/
theorem constrained_utility_duality {m : ℕ} (F : History S A N → ℝ)
    (G : Fin m → History S A N → ℝ) (b : Fin m → ℝ)
    (hfeas : ∃ π : HistoryPolicy available, ∀ i, b i ≤ ∑ h, (law M hM π s₀ N h).toReal * G i h) :
    ∃ (π : HistoryPolicy available) (lam : Fin m → ℝ),
      (∀ i, b i ≤ ∑ h, (law M hM π s₀ N h).toReal * G i h) ∧ (∀ i, 0 ≤ lam i) ∧
      (∀ π' : HistoryPolicy available,
        (∀ i, b i ≤ ∑ h, (law M hM π' s₀ N h).toReal * G i h) →
          ∑ h, (law M hM π' s₀ N h).toReal * F h ≤ ∑ h, (law M hM π s₀ N h).toReal * F h) ∧
      (∀ π' : HistoryPolicy available,
        ∑ h, (law M hM π' s₀ N h).toReal * (F h + ∑ i, lam i * G i h) - ∑ i, lam i * b i ≤
          ∑ h, (law M hM π s₀ N h).toReal * F h) ∧
      ∑ i, lam i * (∑ h, (law M hM π s₀ N h).toReal * G i h - b i) = 0 ∧
      ∀ μ : Fin m → ℝ, ∃ π' : HistoryPolicy available,
        (∀ t h, ∃ a, π'.actionLaw t h = PMF.pure a) ∧
        ∀ π'' : HistoryPolicy available,
          ∑ h, (law M hM π'' s₀ N h).toReal * (F h + ∑ i, μ i * G i h) ≤
            ∑ h, (law M hM π' s₀ N h).toReal * (F h + ∑ i, μ i * G i h) := by
  classical
  obtain ⟨π₀, hπ₀⟩ := hfeas
  choose dflt hdflt using fun s => π₀.available_nonempty s
  have hKF := expect_eq_sum_kuhnWeight M hM s₀ N hdflt
  obtain ⟨x, lam, v, hx0, hx1, hxG, hlam, hdual, hval⟩ := exists_lp_solution
    (fun d => ∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * F h)
    (fun i d => ∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * G i h) b
    ⟨kuhnWeight N π₀, kuhnWeight_nonneg N π₀, sum_kuhnWeight N π₀,
      fun i => (hπ₀ i).trans_eq (hKF π₀ (G i))⟩
  obtain ⟨π, hπ⟩ := HistoryPolicy.exists_law_eq_mixture M hM s₀ (detPolicy N hdflt) x hx0 hx1
  have hEπ : ∀ φ : History S A N → ℝ, ∑ h, (law M hM π s₀ N h).toReal * φ h =
      ∑ d, x d * ∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * φ h :=
    sum_mul_eq_sum_mul_sum _ _ _ (hπ N)
  have hlag := lagrangian_le M hM s₀ N hdflt F G b lam v hdual
  have hπF : ∑ h, (law M hM π s₀ N h).toReal * F h = v := (hEπ F).trans hval
  have hπG : ∀ i, b i ≤ ∑ h, (law M hM π s₀ N h).toReal * G i h :=
    fun i => (hxG i).trans_eq (hEπ (G i)).symm
  have hslack : ∀ π' : HistoryPolicy available,
      (∀ i, b i ≤ ∑ h, (law M hM π' s₀ N h).toReal * G i h) →
        0 ≤ ∑ i, lam i * (∑ h, (law M hM π' s₀ N h).toReal * G i h - b i) :=
    fun π' hπ' => sum_nonneg fun i _ => mul_nonneg (hlam i) (sub_nonneg.2 (hπ' i))
  refine ⟨π, lam, hπG, hlam, fun π' hπ' => ?_, fun π' => ?_, ?_, fun μ => ?_⟩
  · linarith [hlag π', hslack π' hπ']
  · rw [sum_mul_add_sum]
    have h1 := hlag π'
    simp only [mul_sub, sum_sub_distrib] at h1
    linarith
  · exact le_antisymm (by linarith [hlag π]) (hslack π hπG)
  · obtain ⟨d, -, hd⟩ := exists_max_image univ
      (fun d => ∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * (F h + ∑ i, μ i * G i h))
      ⟨fun _ => dflt s₀, mem_univ _⟩
    refine ⟨detPolicy N hdflt d, fun t h => ⟨_, rfl⟩, fun π'' => ?_⟩
    rw [hKF π'']
    calc _ ≤ ∑ d', kuhnWeight N π'' d' * ∑ h,
          (law M hM (detPolicy N hdflt d) s₀ N h).toReal * (F h + ∑ i, μ i * G i h) :=
        sum_le_sum fun d' _ => mul_le_mul_of_nonneg_left (hd d' (mem_univ d'))
          (kuhnWeight_nonneg N π'' d')
      _ = _ := by rw [← sum_mul, sum_kuhnWeight, one_mul]

/-- **Some optimal constrained policy mixes at most $m + 1$ deterministic policies.** Let a Markov
decision process have finite sets of states $S$ and actions $A$, sets $A(s)$ of available actions
and transition probabilities $P(s, a, y) \ge 0$ with $\sum_y P(s, a, y) = 1$, and let $s_0$ be an
initial state and $N$ a horizon. A policy $\pi$ chooses the action after a history
$h = (s_0, a_0, s_1, \dots, a_{t-1}, s_t)$ with probabilities $\pi(\cdot \mid h)$ on $A(s_t)$; it is
deterministic when these are point masses. For a real function $\varphi$ of the histories of length
$N$, $\mathbb{E}_\pi \varphi$ is its expectation under the law of these histories that $\pi$
generates from $s_0$. Let $F, G_1, \dots, G_m$ be real functions of the histories of length $N$ and
$b_1, \dots, b_m$ real numbers, and call $\pi$ feasible when $\mathbb{E}_\pi G_i \ge b_i$ for every
$i$.

If some policy is feasible, then there are numbers $\lambda^*_1, \dots, \lambda^*_m \ge 0$,
deterministic policies $d_1, \dots, d_k$ with $k \le m + 1$ and weights
$\alpha_1, \dots, \alpha_k > 0$ with $\sum_j \alpha_j = 1$ such that:

1. each $d_j$ maximizes $\mathbb{E}_\pi (F + \sum_i \lambda^*_i G_i)$ over all policies $\pi$;
2. some policy $\pi^*$ gives every history $h$, of every length, the probability
   $\sum_j \alpha_j p_j(h)$, where $p_j(h)$ is the probability of $h$ under $d_j$: it behaves as
   the policy that draws $j$ with probability $\alpha_j$ at the start and then follows $d_j$;
3. $\pi^*$ is feasible, and $\mathbb{E}_\pi F \le \mathbb{E}_{\pi^*} F$ for every feasible policy
   $\pi$.

So an optimal constrained policy can be built from at most $m + 1$ solutions of the unconstrained
problem with utility $F + \sum_i \lambda^*_i G_i$, and needs randomization only once, at the start.
If $F(h) = f(c + R(h))$ and $G_i(h) = g_i(c + R(h))$, with rewards $r(s, a)$, real numbers $\gamma$
and $c$, the return $R(h) = \sum_{t < N} \gamma^t r(s_t, a_t)$ and real functions
$f, g_1, \dots, g_m$, then each $d_j$ maximizes the expected utility $f + \sum_i \lambda^*_i g_i$ of
$c + R$.

Source: optimal mixtures of at most $m + 1$ deterministic policies, which are classical for
constrained Markov decision processes: E. Altman, *Constrained Markov Decision Processes*, Chapman &
Hall/CRC, 1999 (not read; unverified). The statement for arbitrary functions of the histories of a
finite horizon is derived here, with its proof. The proof uses the equivalence of randomizing once
at the start and randomizing at each step, which for finite games with perfect recall is the
equivalence of mixed and behavior strategies of H. W. Kuhn, *Extensive games and the problem of
information*, Contributions to the Theory of Games II, Annals of Mathematics Studies 28, Princeton
University Press, 193–216, 1953 (not read; unverified); its form for the history policies of a
decision process with available actions is derived here. -/
theorem exists_optimal_mixture {m : ℕ} (F : History S A N → ℝ)
    (G : Fin m → History S A N → ℝ) (b : Fin m → ℝ)
    (hfeas : ∃ π : HistoryPolicy available, ∀ i, b i ≤ ∑ h, (law M hM π s₀ N h).toReal * G i h) :
    ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ ∃ k ≤ m + 1,
      ∃ (d : Fin k → HistoryPolicy available) (α : Fin k → ℝ),
        (∀ j t h, ∃ a, (d j).actionLaw t h = PMF.pure a) ∧ (∀ j, 0 < α j) ∧ ∑ j, α j = 1 ∧
        (∀ j (π' : HistoryPolicy available),
          ∑ h, (law M hM π' s₀ N h).toReal * (F h + ∑ i, lam i * G i h) ≤
            ∑ h, (law M hM (d j) s₀ N h).toReal * (F h + ∑ i, lam i * G i h)) ∧
        ∃ π : HistoryPolicy available,
          (∀ (t : ℕ) (h : History S A t),
            (law M hM π s₀ t h).toReal = ∑ j, α j * (law M hM (d j) s₀ t h).toReal) ∧
          (∀ i, b i ≤ ∑ h, (law M hM π s₀ N h).toReal * G i h) ∧
          ∀ π' : HistoryPolicy available,
            (∀ i, b i ≤ ∑ h, (law M hM π' s₀ N h).toReal * G i h) →
              ∑ h, (law M hM π' s₀ N h).toReal * F h ≤ ∑ h, (law M hM π s₀ N h).toReal * F h := by
  classical
  obtain ⟨π₀, hπ₀⟩ := hfeas
  choose dflt hdflt using fun s => π₀.available_nonempty s
  have hKF := expect_eq_sum_kuhnWeight M hM s₀ N hdflt
  obtain ⟨EF, hEF⟩ : ∃ EF : (Node S A N → A) → ℝ,
      ∀ d, EF d = ∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * F h :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨EG, hEG⟩ : ∃ EG : Fin m → (Node S A N → A) → ℝ,
      ∀ i d, EG i d = ∑ h, (law M hM (detPolicy N hdflt d) s₀ N h).toReal * G i h :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨x, lam, v, hx0, hx1, hxG, hlam, hdual, hval⟩ := exists_lp_solution EF EG b
    ⟨kuhnWeight N π₀, kuhnWeight_nonneg N π₀, sum_kuhnWeight N π₀, fun i => by
      simp only [hEG]
      exact (hπ₀ i).trans_eq (hKF π₀ (G i))⟩
  have hlag := lagrangian_le M hM s₀ N hdflt F G b lam v fun d => by
    have h1 := hdual d
    simp only [hEF, hEG] at h1
    exact h1
  -- The weights `x` charge only the deterministic policies of Lagrangian value `v`, and
  -- complementary slackness holds.
  have hS : 0 ≤ ∑ i, lam i * (∑ d, x d * EG i d - b i) :=
    sum_nonneg fun i _ => mul_nonneg (hlam i) (sub_nonneg.2 (hxG i))
  have hΦ : ∑ d, x d * (EF d + ∑ i, lam i * (EG i d - b i)) =
      v + ∑ i, lam i * (∑ d, x d * EG i d - b i) := by
    rw [← hval]
    simp only [mul_add, sum_add_distrib]
    congr 1
    calc _ = ∑ i, ∑ d, x d * (lam i * (EG i d - b i)) := by
          simp only [mul_sum]
          rw [sum_comm]
      _ = _ := sum_congr rfl fun i _ => by
          have h1 : ∑ d, x d * (lam i * (EG i d - b i)) =
              lam i * ∑ d, x d * EG i d - lam i * b i * ∑ d, x d := by
            rw [mul_sum, mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun d _ => by ring
          rw [h1, hx1]
          ring
  have hterm : ∀ d, 0 ≤ x d * (v - (EF d + ∑ i, lam i * (EG i d - b i))) :=
    fun d => mul_nonneg (hx0 d) (sub_nonneg.2 (hdual d))
  have hsumterm : ∑ d, x d * (v - (EF d + ∑ i, lam i * (EG i d - b i))) =
      -∑ i, lam i * (∑ d, x d * EG i d - b i) := by
    have h1 : ∑ d, x d * (v - (EF d + ∑ i, lam i * (EG i d - b i))) =
        ∑ d, x d * v - ∑ d, x d * (EF d + ∑ i, lam i * (EG i d - b i)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun d _ => mul_sub _ _ _
    rw [h1, ← sum_mul, hx1, one_mul, hΦ]
    ring
  have hS0 : ∑ i, lam i * (∑ d, x d * EG i d - b i) = 0 :=
    le_antisymm (by linarith [sum_nonneg fun d (_ : d ∈ univ) => hterm d]) hS
  have hzero := (sum_eq_zero_iff_of_nonneg fun d _ => hterm d).1 (by rw [hsumterm, hS0, neg_zero])
  have hface : ∀ d, 0 < x d → EF d + ∑ i, lam i * (EG i d - b i) = v := fun d hd => by
    rcases mul_eq_zero.1 (hzero d (mem_univ d)) with h | h
    · exact absurd h hd.ne'
    · linarith
  -- Carathéodory's theorem on the vectors `(EG i d)ᵢ` of the deterministic policies `d` of
  -- Lagrangian value `v`.
  let gv : (Node S A N → A) → (Fin m → ℝ) := fun d i => EG i d
  let face : Set (Node S A N → A) := {d | EF d + ∑ i, lam i * (EG i d - b i) = v}
  let g : Fin m → ℝ := fun i => ∑ d, x d * EG i d
  have hmem : g ∈ convexHull ℝ (gv '' face) := by
    have hpos : ∀ d, x d ≠ 0 → 0 < x d := fun d hd => lt_of_le_of_ne (hx0 d) (Ne.symm hd)
    have h1 : ∑ d ∈ univ.filter (fun d => 0 < x d), x d = 1 := by
      rw [sum_filter_of_ne fun d _ hd => hpos d hd]
      exact hx1
    have h2 : ∑ d ∈ univ.filter (fun d => 0 < x d), x d • gv d = g := by
      rw [sum_filter_of_ne fun d _ hd => hpos d fun h => hd (by rw [h, zero_smul])]
      funext i
      simp [g, gv, Finset.sum_apply]
    rw [← h2]
    exact (convex_convexHull ℝ _).sum_mem (fun d _ => hx0 d) h1 fun d hd =>
      subset_convexHull ℝ _ ⟨d, hface d (mem_filter.1 hd).2, rfl⟩
  obtain ⟨ι, _, z, w, hzs, hzind, hw0, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hcard : Fintype.card ι ≤ m + 1 := by
    have h1 := hzind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_fin_fun] at h2
    omega
  choose dd hdd using fun j => hzs ⟨j, rfl⟩
  have hGw : ∀ i, ∑ j, w j * EG i (dd j) = g i := by
    intro i
    have h1 := congrFun hwz i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    exact sum_congr rfl fun j _ => by rw [← (hdd j).2]
  have hFw : ∑ j, w j * EF (dd j) = v := by
    have h1 : ∀ j, EF (dd j) = v - ∑ i, lam i * (EG i (dd j) - b i) := fun j => by
      have h2 : EF (dd j) + ∑ i, lam i * (EG i (dd j) - b i) = v := (hdd j).1
      linarith
    have h2 : ∀ i, ∑ j, w j * (lam i * (EG i (dd j) - b i)) = lam i * (g i - b i) := fun i => by
      have h3 : ∑ j, w j * (lam i * (EG i (dd j) - b i)) =
          lam i * ∑ j, w j * EG i (dd j) - lam i * b i * ∑ j, w j := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [h3, hw1, hGw i]
      ring
    calc ∑ j, w j * EF (dd j) =
          ∑ j, w j * v - ∑ j, w j * ∑ i, lam i * (EG i (dd j) - b i) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by rw [h1 j, mul_sub]
      _ = v - ∑ i, lam i * (g i - b i) := by
          rw [← sum_mul, hw1, one_mul]
          congr 1
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun i _ => h2 i
      _ = v := by
          change v - ∑ i, lam i * (∑ d, x d * EG i d - b i) = v
          rw [hS0, sub_zero]
  -- The mixture of the deterministic policies `dd j` with weights `w j`.
  let e := Fintype.equivFin ι
  have hα1 : ∑ j, w (e.symm j) = 1 := by rw [Equiv.sum_comp e.symm w, hw1]
  obtain ⟨π, hπ⟩ := HistoryPolicy.exists_law_eq_mixture M hM s₀
    (fun j => detPolicy N hdflt (dd (e.symm j)))
    (fun j => w (e.symm j)) (fun j => (hw0 _).le) hα1
  have hEπ : ∀ φ : History S A N → ℝ, ∑ h, (law M hM π s₀ N h).toReal * φ h =
      ∑ j, w j * ∑ h, (law M hM (detPolicy N hdflt (dd j)) s₀ N h).toReal * φ h := fun φ => by
    rw [sum_mul_eq_sum_mul_sum _ _ _ (hπ N) φ]
    exact Equiv.sum_comp e.symm
      (fun j => w j * ∑ h, (law M hM (detPolicy N hdflt (dd j)) s₀ N h).toReal * φ h)
  have hπG : ∀ i, b i ≤ ∑ h, (law M hM π s₀ N h).toReal * G i h := fun i => by
    rw [hEπ]
    simp only [← hEG]
    rw [hGw i]
    exact hxG i
  have hπF : ∑ h, (law M hM π s₀ N h).toReal * F h = v := by
    rw [hEπ]
    simp only [← hEF]
    exact hFw
  refine ⟨lam, hlam, Fintype.card ι, hcard, fun j => detPolicy N hdflt (dd (e.symm j)),
    fun j => w (e.symm j), fun j t h => ⟨_, rfl⟩, fun j => hw0 _, hα1, fun j π' => ?_, π, hπ,
    hπG, fun π' hπ' => ?_⟩
  · have hfj : EF (dd (e.symm j)) + ∑ i, lam i * (EG i (dd (e.symm j)) - b i) = v :=
      (hdd (e.symm j)).1
    simp only [hEF, hEG] at hfj
    rw [sum_mul_add_sum, sum_mul_add_sum]
    have h1 := hlag π'
    simp only [mul_sub, sum_sub_distrib] at h1 hfj
    linarith
  · have h1 := hlag π'
    have h2 : 0 ≤ ∑ i, lam i * (∑ h, (law M hM π' s₀ N h).toReal * G i h - b i) :=
      sum_nonneg fun i _ => mul_nonneg (hlam i) (sub_nonneg.2 (hπ' i))
    linarith

end Deterministic

end Cslib.Algorithms.Lean.MarkovDecision.ConstrainedUtility
