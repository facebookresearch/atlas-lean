/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess

/-!
# Taylor expansion of values in the discount factor

For a row-stochastic matrix `P`, a reward `c` and discounts `0 ≤ γ, γ' < 1`, let `V_γ` be the value
`mrpValue P hP hγ0 hγ1 c` and let `D f = mrpValue P hP hγ0 hγ1 (P *ᵥ f)`, the value at discount `γ`
of the reward `P f`, that is `(I - γ P)⁻¹ P f`. Since `V_γ'` is the value at discount `γ` of the
reward `c + (γ' - γ) P V_γ'`, it satisfies `V_γ' = V_γ + (γ' - γ) D V_γ'`, and iterating gives

  `V_γ' = ∑_{k ≤ K} (γ' - γ)^k D^k V_γ + (γ' - γ)^(K+1) D^(K+1) V_γ'`.

Since `|D f| ≤ max |f| / (1 - γ)`, the remainder is at most `(|γ' - γ| / (1 - γ))^(K+1)` times a
bound of `|V_γ'|`, and the series converges to `V_γ'` when `|γ' - γ| < 1 - γ`. For the constant
reward `1` the terms are `(γ' - γ)^k / (1 - γ)^(k+1)`, so for that reward, on any nonempty `S`, the
series converges only then: no larger radius works for every reward.

## Main statements

* `mrpValue_discount_taylor`: the expansion with its remainder, the bound on the remainder and the
  convergence of the series.
* `summable_discount_taylor_iff`: for the constant reward `1`, the terms of the series, and its
  convergence only when `|γ' - γ| < 1 - γ`.

## References

* Y. Tang, M. Rowland, R. Munos and M. Valko, *Taylor Expansion of Discount Factors*, International
  Conference on Machine Learning, 2021 (not read; unverified).
* A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, working draft of June 27, 2026, Corollary 1.5 (not read; unverified).
-/

@[expose] public section

open Finset Matrix Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/- A bound of `f` bounds the next-state expectation `P f` of a row-stochastic `P`. -/
private theorem abs_mulVec_le (hP : P ∈ rowStochastic ℝ S) {f : S → ℝ} {B : ℝ}
    (hf : ∀ s, |f s| ≤ B) (s : S) : |(P *ᵥ f) s| ≤ B := by
  calc |(P *ᵥ f) s| = |∑ s', P s s' * f s'| := rfl
    _ ≤ ∑ s', |P s s' * f s'| := abs_sum_le_sum_abs _ _
    _ = ∑ s', P s s' * |f s'| := by
        simp only [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]
    _ ≤ ∑ s', P s s' * B :=
        sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hf s') (nonneg_of_mem_rowStochastic hP)
    _ = B := by rw [← sum_mul, sum_row_of_mem_rowStochastic hP s, one_mul]

section

variable (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

/- The map `f ↦ (I - γ P)⁻¹ P f` as a linear map. -/
private noncomputable def nextValueLinear : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f := mrpValue P hP hγ0 hγ1 (P *ᵥ f)
  map_add' f g := by rw [mulVec_add, mrpValue_add]
  map_smul' a f := by rw [mulVec_smul, mrpValue_smul, RingHom.id_apply]

/- The iterates of the map `f ↦ (I - γ P)⁻¹ P f` are the powers of that linear map. -/
private theorem iterate_nextValue (k : ℕ) :
    (fun f : S → ℝ ↦ mrpValue P hP hγ0 hγ1 (P *ᵥ f))^[k] = ⇑(nextValueLinear hP hγ0 hγ1 ^ k) := by
  rw [FunLike.coe_pow_eq_iterate]
  rfl

/- The bound `|D^k f| ≤ B / (1 - γ)^k` for a bound `B` of `f`. -/
private theorem abs_iterate_nextValue_le {f : S → ℝ} {B : ℝ} (hf : ∀ s, |f s| ≤ B) (k : ℕ)
    (s : S) : |(fun g : S → ℝ ↦ mrpValue P hP hγ0 hγ1 (P *ᵥ g))^[k] f s| ≤ B / (1 - γ) ^ k := by
  induction k generalizing f B with
  | zero => simpa using hf s
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h := ih (f := mrpValue P hP hγ0 hγ1 (P *ᵥ f)) (B := B / (1 - γ))
      (abs_mrpValue_le hP hγ0 hγ1 (abs_mulVec_le hP hf))
    rwa [div_div, ← pow_succ'] at h

end

/-- **Taylor expansion of values in the discount factor.** Let $P$ be a row-stochastic matrix on a
finite set $S$, let $c : S \to \mathbb{R}$ be a reward, and let $0 \le \gamma < 1$ and
$0 \le \gamma' < 1$. For $0 \le \beta < 1$ let $V_\beta$ be the value of the Markov reward process
with transition matrix $P$, reward $c$ and discount $\beta$, the unique solution of
$V_\beta = c + \beta P V_\beta$. For $f : S \to \mathbb{R}$ let $D f$ be the value at discount
$\gamma$ of the reward $P f$, the unique solution of $D f = P f + \gamma P (D f)$, and let $D^k$ be
the $k$-th iterate of $D$. Then:

1. for every $K \ge 0$, $V_{\gamma'} = \sum_{k=0}^{K} (\gamma' - \gamma)^k D^k V_\gamma +
   (\gamma' - \gamma)^{K+1} D^{K+1} V_{\gamma'}$;
2. if $|V_{\gamma'}(s)| \le B$ for every $s$, then for every $K \ge 0$ and every $s$ the remainder
   satisfies $|(\gamma' - \gamma)^{K+1} D^{K+1} V_{\gamma'}(s)| \le
   (|\gamma' - \gamma| / (1 - \gamma))^{K+1} B$;
3. if $|\gamma' - \gamma| < 1 - \gamma$, the series
   $\sum_{k \ge 0} (\gamma' - \gamma)^k D^k V_\gamma$ converges to $V_{\gamma'}$.

Source: the expansion of the value in the discount factor, with its remainder and, for $\gamma <
\gamma'$, the convergence of the series, is that of Y. Tang, M. Rowland, R. Munos and M. Valko,
*Taylor Expansion of Discount Factors*, International Conference on Machine Learning, 2021 (not
read; unverified). For $\gamma = 0$, item 3 is the expansion $V_{\gamma'} = \sum_{k \ge 0}
(\gamma')^k P^k c = (I - \gamma' P)^{-1} c$ of the value as a discounted sum of expected rewards: A.
Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
Algorithms*, working draft of June 27, 2026, Corollary 1.5 (not read; unverified). Derived here: the
bound of item 2, and the convergence for $\gamma' < \gamma$ with $\gamma - \gamma' < 1 - \gamma$. -/
theorem mrpValue_discount_taylor (hP : P ∈ rowStochastic ℝ S) {γ γ' : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hγ0' : 0 ≤ γ') (hγ1' : γ' < 1) (c : S → ℝ) :
    let D : (S → ℝ) → S → ℝ := fun f ↦ mrpValue P hP hγ0 hγ1 (P *ᵥ f)
    let V := mrpValue P hP hγ0 hγ1 c
    let V' := mrpValue P hP hγ0' hγ1' c
    (∀ K : ℕ, V' = ∑ k ∈ range (K + 1), (γ' - γ) ^ k • D^[k] V +
      (γ' - γ) ^ (K + 1) • D^[K + 1] V') ∧
    (∀ B : ℝ, (∀ s, |V' s| ≤ B) → ∀ (K : ℕ) (s : S),
      |((γ' - γ) ^ (K + 1) • D^[K + 1] V') s| ≤ (|γ' - γ| / (1 - γ)) ^ (K + 1) * B) ∧
    (|γ' - γ| < 1 - γ → HasSum (fun k : ℕ ↦ (γ' - γ) ^ k • D^[k] V) V') := by
  intro D V V'
  have h1γ : 0 < 1 - γ := by linarith
  -- The first step: `V' = V + (γ' - γ) D V'`.
  have hstep : V' = V + (γ' - γ) • D V' := by
    have h : V' = mrpValue P hP hγ0 hγ1 (c + (γ' - γ) • (P *ᵥ V')) := by
      refine eq_mrpValue hP hγ0 hγ1 fun s ↦ ?_
      have h1 := mrpValue_eq hP hγ0' hγ1' c s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
      linear_combination h1
    calc V' = mrpValue P hP hγ0 hγ1 (c + (γ' - γ) • (P *ᵥ V')) := h
      _ = V + (γ' - γ) • D V' := by rw [mrpValue_add, mrpValue_smul]
  have hiter : ∀ k : ℕ, D^[k] = ⇑(nextValueLinear hP hγ0 hγ1 ^ k) :=
    iterate_nextValue hP hγ0 hγ1
  have item1 : ∀ K : ℕ, V' = ∑ k ∈ range (K + 1), (γ' - γ) ^ k • D^[k] V +
      (γ' - γ) ^ (K + 1) • D^[K + 1] V' := by
    intro K
    induction K with
    | zero => simpa using hstep
    | succ K ih =>
      have hD : D^[K + 1] V' = D^[K + 1] V + (γ' - γ) • D^[K + 1 + 1] V' := by
        rw [Function.iterate_succ_apply D (K + 1) V']
        conv_lhs => rw [hstep]
        rw [hiter (K + 1), map_add, map_smul]
      calc V' = ∑ k ∈ range (K + 1), (γ' - γ) ^ k • D^[k] V +
            (γ' - γ) ^ (K + 1) • D^[K + 1] V' := ih
        _ = ∑ k ∈ range (K + 1), (γ' - γ) ^ k • D^[k] V +
            ((γ' - γ) ^ (K + 1) • D^[K + 1] V + (γ' - γ) ^ (K + 1 + 1) • D^[K + 1 + 1] V') := by
          rw [hD, smul_add, smul_smul, ← pow_succ]
        _ = _ := by
          rw [sum_range_succ _ (K + 1)]
          exact (add_assoc _ _ _).symm
  have hrem : ∀ B : ℝ, (∀ s, |V' s| ≤ B) → ∀ (K : ℕ) (s : S),
      |((γ' - γ) ^ (K + 1) • D^[K + 1] V') s| ≤ (|γ' - γ| / (1 - γ)) ^ (K + 1) * B := by
    intro B hB K s
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow, div_pow, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (abs_iterate_nextValue_le hP hγ0 hγ1 hB (K + 1) s)
      (pow_nonneg (abs_nonneg _) _)
  refine ⟨item1, hrem, fun hδ ↦ ?_⟩
  have hρ0 : 0 ≤ |γ' - γ| / (1 - γ) := div_nonneg (abs_nonneg _) h1γ.le
  have hρ1 : |γ' - γ| / (1 - γ) < 1 := (div_lt_one h1γ).2 hδ
  have hne : 1 - γ ≠ 0 := h1γ.ne'
  set C := ∑ s, |c s|
  have hC : ∀ s, |c s| ≤ C := fun s ↦
    single_le_sum (f := fun s ↦ |c s|) (fun _ _ ↦ abs_nonneg _) (mem_univ s)
  rw [Pi.hasSum]
  intro s
  have hterm : ∀ k : ℕ, ‖((γ' - γ) ^ k • D^[k] V) s‖ ≤
      C / (1 - γ) * (|γ' - γ| / (1 - γ)) ^ k := by
    intro k
    have h := abs_iterate_nextValue_le hP hγ0 hγ1 (abs_mrpValue_le hP hγ0 hγ1 hC) k s
    rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul, abs_pow]
    calc |γ' - γ| ^ k * |D^[k] V s| ≤ |γ' - γ| ^ k * (C / (1 - γ) / (1 - γ) ^ k) :=
          mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg _) _)
      _ = C / (1 - γ) * (|γ' - γ| / (1 - γ)) ^ k := by
        rw [div_pow]
        field_simp
  have hsum : Summable fun k : ℕ ↦ ((γ' - γ) ^ k • D^[k] V) s :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _) hterm
  refine (hsum.hasSum_iff_tendsto_nat).2 ?_
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have hpart : ∀ K : ℕ, ∑ k ∈ range (K + 1), ((γ' - γ) ^ k • D^[k] V) s =
      V' s - ((γ' - γ) ^ (K + 1) • D^[K + 1] V') s := by
    intro K
    have h := congrFun (item1 K) s
    rw [Pi.add_apply, Finset.sum_apply] at h
    linarith
  simp only [hpart]
  have hzero : Tendsto (fun K : ℕ ↦ ((γ' - γ) ^ (K + 1) • D^[K + 1] V') s) atTop (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun K : ℕ ↦ (|γ' - γ| / (1 - γ)) ^ (K + 1) * (C / (1 - γ'))) (fun K ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      exact hrem _ (abs_mrpValue_le hP hγ0' hγ1' hC) K s
    · have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
        (tendsto_add_atTop_nat 1)).mul_const (C / (1 - γ'))
      simpa [Function.comp_def] using h
  simpa using tendsto_const_nhds.sub hzero

/-- **The radius of the discount expansion is sharp.** Let $P$ be a row-stochastic matrix on a
nonempty finite set $S$, let $0 \le \gamma < 1$ and let $\gamma'$ be a real number. Let $V_\gamma$
be the value of the Markov reward process with transition matrix $P$, constant reward $1$ and
discount $\gamma$, the unique solution of $V_\gamma = 1 + \gamma P V_\gamma$. For
$f : S \to \mathbb{R}$ let $D f$ be the value at discount $\gamma$ of the reward $P f$, the unique
solution of $D f = P f + \gamma P (D f)$, and let $D^k$ be the $k$-th iterate of $D$. Then:

1. for every $k \ge 0$, $D^k V_\gamma$ is the constant function $1 / (1 - \gamma)^{k+1}$;
2. the series $\sum_{k \ge 0} (\gamma' - \gamma)^k D^k V_\gamma$ converges if and only if
   $|\gamma' - \gamma| < 1 - \gamma$.

Source: derived here, for the expansion of Y. Tang, M. Rowland, R. Munos and M. Valko, *Taylor
Expansion of Discount Factors*, International Conference on Machine Learning, 2021 (not read;
unverified). -/
theorem summable_discount_taylor_iff (hP : P ∈ rowStochastic ℝ S) [Nonempty S] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (γ' : ℝ) :
    let D : (S → ℝ) → S → ℝ := fun f ↦ mrpValue P hP hγ0 hγ1 (P *ᵥ f)
    let V := mrpValue P hP hγ0 hγ1 fun _ ↦ 1
    (∀ k : ℕ, D^[k] V = fun _ ↦ ((1 - γ) ^ (k + 1))⁻¹) ∧
    (Summable (fun k : ℕ ↦ (γ' - γ) ^ k • D^[k] V) ↔ |γ' - γ| < 1 - γ) := by
  intro D V
  have h1γ : 0 < 1 - γ := by linarith
  have hconst : ∀ a : ℝ, D (fun _ ↦ a) = fun _ ↦ a / (1 - γ) := by
    intro a
    have hPa : (P *ᵥ fun _ ↦ a) = fun _ ↦ a := by
      funext s
      simp only [mulVec, dotProduct]
      rw [← sum_mul, sum_row_of_mem_rowStochastic hP s, one_mul]
    change mrpValue P hP hγ0 hγ1 (P *ᵥ fun _ ↦ a) = _
    rw [hPa, mrpValue_const]
  have hterms : ∀ k : ℕ, D^[k] V = fun _ ↦ ((1 - γ) ^ (k + 1))⁻¹ := by
    intro k
    induction k with
    | zero => simp [V, mrpValue_const]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hconst]
      funext _
      rw [pow_succ _ (k + 1), mul_inv, div_eq_mul_inv]
  refine ⟨hterms, ?_⟩
  simp only [hterms]
  rw [Pi.summable]
  have hg : ∀ k : ℕ, (γ' - γ) ^ k * ((1 - γ) ^ (k + 1))⁻¹ =
      (1 - γ)⁻¹ * ((γ' - γ) / (1 - γ)) ^ k := by
    intro k
    rw [div_pow, pow_succ, mul_inv]
    field_simp
  simp only [Pi.smul_apply, smul_eq_mul, hg, forall_const]
  rw [summable_mul_left_iff (inv_ne_zero h1γ.ne'), summable_geometric_iff_norm_lt_one,
    Real.norm_eq_abs, abs_div, abs_of_pos h1γ, div_lt_one h1γ]

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
