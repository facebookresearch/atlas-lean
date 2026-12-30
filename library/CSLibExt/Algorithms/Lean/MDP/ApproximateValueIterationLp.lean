/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIterationLp
public import CSLibExt.Algorithms.Lean.MDP.SecondOrderConcentration
public import CSLibExt.Algorithms.Lean.MDP.TransitionConcentration
import Mathlib.Analysis.MeanInequalities
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius

/-!
# $L_p$ performance bounds for approximate value iteration

Approximate value iteration computes $V_{n+1} \approx T V_n$ with an error
$\varepsilon_n = V_{n+1} - T V_n$, and plays a policy $\pi_n$ greedy with respect to $V_n$. If the
errors are small in a weighted norm $\lVert \cdot \rVert_{p, \mu}$ rather than in the supremum norm,
how far from optimal are the greedy policies?

* `lp_optimalValue_sub_policyValue_approxVI_le`: for a finite stochastic process,
  $0 \le \gamma < 1$, $p \ge 1$, probability vectors $\mu$ and $\nu$ and errors with
  $\lVert \varepsilon_n \rVert_{p, \mu} \le \varepsilon$ for every $n$, the limit superior of
  $\lVert V^* - V^{\pi_n} \rVert_\infty$ is at most
  $\frac{2\gamma}{(1-\gamma)^2} C(\mu)^{1/p} \varepsilon$ when the transition concentration
  coefficient $C(\mu)$ is finite, and the limit superior of $\lVert V^* - V^{\pi_n} \rVert_{p, \nu}$
  is at most $\frac{2\gamma}{(1-\gamma)^2} C_2(\nu, \mu)^{1/p} \varepsilon$ when the second-order
  concentration coefficient $C_2(\nu, \mu)$ is finite.

**Reading.** The weighted errors are carried to the supremum norm, or to another weighted norm, by
the concentration of the transitions on $\mu$: the bound degrades by the $p$-th root of a
concentration coefficient, and keeps the factor $2\gamma/(1-\gamma)^2$ of the supremum-norm bound.

## Implementation notes

The proof starts from the componentwise bound for approximate value iteration. For the supremum
norm, each row of a product of transition matrices is a probability vector bounded by $C(\mu)\mu$,
so Jensen's inequality bounds its action on $\lvert \varepsilon_k \rvert$ by
$C(\mu)^{1/p} \varepsilon$. For the weighted norm, $\nu$ moved by the resolvent and the products is
bounded by the coefficients $c(m)$ of the future distribution, and the bound for weighted sums of
nonnegative matrices applied to small functions gives the result; the double series
$\sum_{j} \sum_{i} \gamma^{i + j} c(i + j)$ is controlled by $\sum_m m \gamma^m c(m)$.

## Conventions

The sequence $V_0, V_1, \dots$ is arbitrary: the iterates $V_{n+1} = \mathcal{A} T V_n$ of an
approximation operator $\mathcal{A}$ are a special case. The coefficients take values in
$[0, \infty]$, and the bounds use their real values when they are finite.

## References

* R. Munos, *Performance bounds in $L_p$-norm for approximate value iteration*, SIAM Journal on
  Control and Optimization 46 (2007).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Matrix Simplex Filter Topology Finset Convexity
open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted (mulVec_mono)
open scoped ENNReal

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}

omit [Fintype S] [DecidableEq S] [Fintype A] in
-- `ofReal a / ofReal b ≤ c` with `c` finite and `b ≥ 0` gives `a ≤ c b`.
private theorem le_toReal_mul_of_ofReal_div_le {a b : ℝ} (hb : 0 ≤ b) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ENNReal.ofReal a / ENNReal.ofReal b ≤ c) : a ≤ c.toReal * b := by
  rcases hb.eq_or_lt with rfl | hb
  · rw [mul_zero]
    by_contra ha
    have ha' : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 (lt_of_not_ge ha)).ne'
    rw [ENNReal.ofReal_zero, ENNReal.div_zero ha'] at h
    exact hc (top_le_iff.1 h)
  · have h' := (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hb).ne' ENNReal.ofReal_ne_top).1 h
    rcases le_or_gt a 0 with ha | ha
    · exact ha.trans (mul_nonneg ENNReal.toReal_nonneg hb.le)
    · have := ENNReal.toReal_mono (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top) h'
      rwa [ENNReal.toReal_ofReal ha.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le] at this

omit [Fintype A] in
-- A nonempty product of row-stochastic matrices with entries at most `C w y` has entries at most
-- `C w y`.
private theorem list_prod_le {C : ℝ} {w : S → ℝ} (L : List (Matrix S S ℝ)) (hL : L ≠ [])
    (h : ∀ X ∈ L, X ∈ rowStochastic ℝ S ∧ ∀ s y, X s y ≤ C * w y) (s y : S) :
    L.prod s y ≤ C * w y := by
  induction L generalizing s with
  | nil => exact absurd rfl hL
  | cons X L ih =>
    rw [List.prod_cons]
    obtain ⟨hX, hXb⟩ := h X (by simp)
    by_cases hL' : L = []
    · subst hL'
      simpa using hXb s y
    · have ih' : ∀ z, L.prod z y ≤ C * w y := fun z ↦
        ih hL' (fun Y hY ↦ h Y (List.mem_cons_of_mem X hY)) z
      calc (X * L.prod) s y = ∑ z, X s z * L.prod z y := rfl
        _ ≤ ∑ z, X s z * (C * w y) := sum_le_sum fun z _ ↦
            mul_le_mul_of_nonneg_left (ih' z) (nonneg_of_mem_rowStochastic hX)
        _ = C * w y := by rw [← sum_mul, sum_row_of_mem_rowStochastic hX, one_mul]

omit [Fintype A] in
-- Jensen's inequality in one row: if the row of `Q` is a probability vector bounded by `C μ`,
-- `g ≥ 0` and `∑ μ g ^ p ≤ ε ^ p`, then `(Q g) s ≤ C ^ (1/p) ε`.
private theorem mulVec_le_of_row_le {p : ℝ} (hp : 1 ≤ p) {Q : Matrix S S ℝ}
    (hQ : Q ∈ rowStochastic ℝ S) {C : ℝ} (hC : 0 ≤ C) {μ : S → ℝ} (hQμ : ∀ s y, Q s y ≤ C * μ y)
    {g : S → ℝ} (hg : ∀ y, 0 ≤ g y) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∑ y, μ y * g y ^ p ≤ ε ^ p)
    (s : S) : (Q *ᵥ g) s ≤ C ^ (1 / p) * ε := by
  have hp0 : 0 < p := by linarith
  have hH := Real.inner_le_weight_mul_Lp_of_nonneg univ hp (Q s) g
    (fun y ↦ nonneg_of_mem_rowStochastic hQ) hg
  rw [sum_row_of_mem_rowStochastic hQ, Real.one_rpow, one_mul] at hH
  have hsum : ∑ y, Q s y * g y ^ p ≤ C * ε ^ p := by
    calc ∑ y, Q s y * g y ^ p ≤ ∑ y, C * μ y * g y ^ p :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hQμ s y) (Real.rpow_nonneg (hg y) p)
      _ = C * ∑ y, μ y * g y ^ p := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ C * ε ^ p := mul_le_mul_of_nonneg_left hε hC
  have hX : 0 ≤ ∑ y, Q s y * g y ^ p := sum_nonneg fun y _ ↦
    mul_nonneg (nonneg_of_mem_rowStochastic hQ) (Real.rpow_nonneg (hg y) p)
  calc (Q *ᵥ g) s = ∑ y, Q s y * g y := rfl
    _ ≤ (∑ y, Q s y * g y ^ p) ^ p⁻¹ := hH
    _ ≤ (C * ε ^ p) ^ p⁻¹ := Real.rpow_le_rpow hX hsum (inv_nonneg.2 hp0.le)
    _ = C ^ (1 / p) * ε := by
        rw [Real.mul_rpow hC (Real.rpow_nonneg hε0 p), ← Real.rpow_mul hε0,
          mul_inv_cancel₀ hp0.ne', Real.rpow_one, one_div]

omit [Fintype A] in
-- A row-stochastic matrix maps a function bounded by `D` to a function bounded by `D`.
private theorem mulVec_le_of_le {Q : Matrix S S ℝ} (hQ : Q ∈ rowStochastic ℝ S) {f : S → ℝ}
    {D : ℝ} (hf : ∀ y, f y ≤ D) (s : S) : (Q *ᵥ f) s ≤ D :=
  calc (Q *ᵥ f) s = ∑ y, Q s y * f y := rfl
    _ ≤ ∑ y, Q s y * D := sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (hf y) (nonneg_of_mem_rowStochastic hQ)
    _ = D := by rw [← sum_mul, sum_row_of_mem_rowStochastic hQ, one_mul]

omit [Fintype S] [DecidableEq S] [Fintype A] in
-- `∑_{k < n} γ ^ (n - k) ≤ γ / (1 - γ)`.
private theorem sum_range_pow_sub_le (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (n : ℕ) :
    ∑ k ∈ range n, γ ^ (n - k) ≤ γ / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hre : ∑ k ∈ range n, γ ^ (n - k) = γ * ∑ j ∈ range n, γ ^ j := by
    rw [mul_sum, ← sum_range_reflect (fun j ↦ γ * γ ^ j) n]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.1 hk
    rw [← pow_succ']
    congr 1
    omega
  rw [hre, geom_sum_eq (by linarith : γ ≠ 1), le_div_iff₀ h1γ]
  have hpow : 0 ≤ γ ^ n := pow_nonneg hγ0 n
  have h2 : (γ ^ n - 1) / (γ - 1) * (1 - γ) = 1 - γ ^ n := by
    field_simp [show γ - 1 ≠ 0 by linarith]
    ring
  rw [mul_assoc, h2]
  nlinarith

omit [Fintype A] in
-- The weights of `ν` moved by the transition matrices of a list of rules are future state weights.
private theorem exists_vecMul_list_prod (ν : StdSimplex ℝ S) :
    ∀ (m : ℕ) (rs : List (S → A)), rs.length = m → ∃ σ : Fin m → S → A,
      (fun y ↦ ν.weights y) ᵥ* (rs.map (transitionMatrix M)).prod =
        futureStateWeights M ν m σ := by
  intro m
  induction m with
  | zero =>
    intro rs hrs
    rw [List.length_eq_zero_iff] at hrs
    subst hrs
    refine ⟨Fin.elim0, ?_⟩
    funext y
    simp [futureStateWeights]
  | succ m ih =>
    intro rs hrs
    have hne : rs ≠ [] := by
      rintro rfl
      simp at hrs
    obtain ⟨σ, hσ⟩ := ih rs.dropLast (by simp [hrs])
    refine ⟨Fin.snoc (α := fun _ ↦ S → A) σ (rs.getLast hne), ?_⟩
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ← vecMul_vecMul, hσ]
    simp only [futureStateWeights, Fin.snoc_castSucc, Fin.snoc_last]

/-! ### The concentration coefficients -/

omit [DecidableEq S] [Fintype A] in
-- If the second-order coefficient is finite and `γ > 0`, every coefficient at a positive time is
-- finite.
private theorem coefficient_ne_top_of_secondOrder (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (ν μ : StdSimplex ℝ S)
    (hC2 : secondOrderConcentration M γ ν μ ≠ ⊤) {m : ℕ} (hm : 1 ≤ m) :
    futureDistributionCoefficient M ν μ m ≠ ⊤ := by
  set t : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal (m * γ ^ (m - 1)) * futureDistributionCoefficient M ν μ m
  have hS : ∑' m, t m ≠ ⊤ := by
    intro hS
    apply hC2
    unfold secondOrderConcentration
    change ENNReal.ofReal ((1 - γ) ^ 2) * ∑' m, t m = ⊤
    rw [hS]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (by nlinarith)).ne'
  intro htop
  apply hS
  refine top_le_iff.1 ((top_le_iff.2 ?_).trans (le_tsum t m))
  change ENNReal.ofReal (m * γ ^ (m - 1)) * futureDistributionCoefficient M ν μ m = ⊤
  rw [htop]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'

omit [DecidableEq S] [Fintype A] in
-- The partial sums of `∑ (m + 1) γ^m c(m + 1)` are at most `C₂(ν, μ) / (1 - γ)²`.
private theorem sum_coefficient_le (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ν μ : StdSimplex ℝ S)
    (hC2 : secondOrderConcentration M γ ν μ ≠ ⊤) (N : ℕ) :
    ∑ m ∈ range N, ((m : ℝ) + 1) * γ ^ m * (futureDistributionCoefficient M ν μ (m + 1)).toReal ≤
      (secondOrderConcentration M γ ν μ).toReal / (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := by linarith
  set t : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal (m * γ ^ (m - 1)) * futureDistributionCoefficient M ν μ m
    with ht
  have hC2eq : secondOrderConcentration M γ ν μ = ENNReal.ofReal ((1 - γ) ^ 2) * ∑' m, t m := rfl
  have hS : ∑' m, t m ≠ ⊤ := by
    intro hS
    apply hC2
    rw [hC2eq, hS]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hle : ∑ m ∈ range N, t (m + 1) ≤ ∑' m, t m :=
    (sum_le_tsum (range N)).trans (tsum_comp_le_tsum_of_injective Nat.succ_injective t)
  have hterm : ∀ m, t (m + 1) ≠ ⊤ := fun m ↦
    ne_top_of_le_ne_top hS (le_tsum t (m + 1))
  have hreal : ∀ m, (t (m + 1)).toReal =
      ((m : ℝ) + 1) * γ ^ m * (futureDistributionCoefficient M ν μ (m + 1)).toReal := by
    intro m
    rw [ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp
  have h := ENNReal.toReal_mono hS hle
  rw [ENNReal.toReal_sum fun m _ ↦ hterm m] at h
  simp only [hreal] at h
  refine h.trans_eq ?_
  rw [hC2eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  field_simp

omit [Fintype A] in
-- The weights of `ν` moved by a nonempty list of rules are bounded by the coefficient of its
-- length times `μ`.
private theorem vecMul_list_prod_le (ν μ : StdSimplex ℝ S) (rs : List (S → A)) (hrs : rs ≠ [])
    (hc : futureDistributionCoefficient M ν μ rs.length ≠ ⊤) (y : S) :
    ((fun y ↦ ν.weights y) ᵥ* (rs.map (transitionMatrix M)).prod) y ≤
      (futureDistributionCoefficient M ν μ rs.length).toReal * μ.weights y := by
  obtain ⟨m, hm⟩ : ∃ m, rs.length = m + 1 := by
    cases rs with
    | nil => exact absurd rfl hrs
    | cons a l => exact ⟨l.length, by simp⟩
  obtain ⟨σ, hσ⟩ := exists_vecMul_list_prod (M := M) ν (m + 1) rs hm
  rw [hσ]
  rw [hm] at hc ⊢
  exact le_toReal_mul_of_ofReal_div_le (μ.weights_nonneg y) hc
    (futureWeightRatio_le_coefficient M ν μ m σ y)

omit [Fintype A] in
-- The resolvent maps a function bounded by `c` to a function bounded by `c / (1 - γ)`.
private theorem resolvent_mulVec_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A)
    {v : S → ℝ} {c : ℝ} (hv : ∀ s, v s ≤ c) (s : S) :
    ((1 - γ • transitionMatrix M σ)⁻¹ *ᵥ v) s ≤ c / (1 - γ) := by
  have h := mulVec_mono _ (resolvent_nonneg hM hγ0 hγ1 σ) v (fun _ ↦ c) hv s
  have h1 : (1 - γ • transitionMatrix M σ)⁻¹ *ᵥ (fun _ ↦ c) = fun _ ↦ c / (1 - γ) := by
    have hc : (fun _ : S ↦ c) = c • (fun _ ↦ (1 : ℝ)) := by
      funext
      simp
    rw [hc, mulVec_smul, resolvent_mulVec_one hM hγ0 hγ1 σ]
    funext
    simp only [Pi.smul_apply, smul_eq_mul, mul_one_div]
  rw [h1] at h
  exact h

omit [Fintype A] in
-- The resolvent applied to the vector of the componentwise bound, when its terms are bounded.
private theorem resolvent_sum_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A)
    (n : ℕ) (X : ℕ → Matrix S S ℝ) (X' : Matrix S S ℝ) (g : ℕ → S → ℝ) (f : S → ℝ) {K D : ℝ}
    (hX : ∀ k ∈ range n, ∀ s, (X k *ᵥ g k) s ≤ 2 * K) (hX' : ∀ s, (X' *ᵥ f) s ≤ 2 * D)
    (s : S) :
    ((1 - γ • transitionMatrix M σ)⁻¹ *ᵥ
        (∑ k ∈ range n, γ ^ (n - k) • (X k *ᵥ g k) + γ ^ (n + 1) • (X' *ᵥ f))) s ≤
      ((∑ k ∈ range n, γ ^ (n - k)) * (2 * K) + γ ^ (n + 1) * (2 * D)) / (1 - γ) := by
  refine resolvent_mulVec_le hM hγ0 hγ1 σ (fun s ↦ ?_) s
  rw [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  refine add_le_add (sum_le_sum fun k hk ↦ ?_)
    (mul_le_mul_of_nonneg_left (hX' s) (pow_nonneg hγ0 _))
  rw [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hX k hk s) (pow_nonneg hγ0 _)

/-! ### The supremum norm -/

omit [DecidableEq S] in
-- One step of the sup-norm bound: `‖V* - V^{π_n}‖_∞ ≤ 2γ C(μ)^{1/p} ε / (1 - γ)² + γ^n D'`.
private theorem dist_optimalValue_policyValue_le_of_concentration [Nonempty S] [Nonempty A]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {p : ℝ} (hp : 1 ≤ p) (μ : StdSimplex ℝ S)
    (hC : transitionConcentrationCoefficient M hM μ ≠ ⊤) (V : ℕ → S → ℝ) (π : ℕ → S → A)
    (hπ : ∀ n, policyBellman M γ (π n) (V n) = bellman M γ (V n)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ k, ∑ y, μ.weights y * |bellman M γ (V k) y - V (k + 1) y| ^ p ≤ ε ^ p) (n : ℕ) :
    dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π n)) ≤
      2 * γ / (1 - γ) ^ 2 * (transitionConcentrationCoefficient M hM μ).toReal ^ (1 / p) * ε +
        γ ^ n * (2 * γ * dist (optimalValue M γ hM hγ0 hγ1) (V 0) / (1 - γ)) := by
  classical
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set C := (transitionConcentrationCoefficient M hM μ).toReal with hC_def
  set K := C ^ (1 / p) * ε with hK
  set D := dist Vs (V 0) with hD_def
  have h1γ : 0 < 1 - γ := by linarith
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hK0 : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hC0 _) hε0
  have hD0 : 0 ≤ D := dist_nonneg
  have hcw := (optimalValue_sub_policyValue_le_abs_approxError hM hγ0 hγ1 V π hπ
    (greedy M γ Vs) (policyBellman_greedy (M := M) (γ := γ) Vs)).1 n
  have hrow : ∀ σ s y, transitionMatrix M σ s y ≤ C * μ.weights y := fun σ s y ↦
    le_toReal_mul_of_ofReal_div_le (μ.weights_nonneg y) hC
      ((transitionConcentrationCoefficient_le_iff M hM μ _).1 le_rfl s (σ s) y)
  have hprod : ∀ rs : List (S → A), rs ≠ [] → ∀ s y,
      (rs.map (transitionMatrix M)).prod s y ≤ C * μ.weights y := by
    intro rs hrs s y
    refine list_prod_le _ (by simpa using hrs) (fun X hX ↦ ?_) s y
    obtain ⟨σ, _, rfl⟩ := List.mem_map.1 hX
    exact ⟨transitionMatrix_mem_rowStochastic hM σ, hrow σ⟩
  have hstoch : ∀ rs : List (S → A), (rs.map (transitionMatrix M)).prod ∈ rowStochastic ℝ S :=
    fun rs ↦ list_prod_mem fun X hX ↦ by
      obtain ⟨σ, _, rfl⟩ := List.mem_map.1 hX
      exact transitionMatrix_mem_rowStochastic hM σ
  have hpow : ∀ m, transitionMatrix M (greedy M γ Vs) ^ m =
      ((List.replicate m (greedy M γ Vs)).map (transitionMatrix M)).prod := fun m ↦ by
    rw [List.map_replicate, List.prod_replicate]
  have hlist : ∀ l : List ℕ, (l.map fun j ↦ transitionMatrix M (π j)).prod =
      ((l.map π).map (transitionMatrix M)).prod := fun l ↦ by
    rw [List.map_map]
    rfl
  have hD' : ∀ y, |Vs - V 0| y ≤ D := fun y ↦ by
    have := dist_le_pi_dist Vs (V 0) y
    rwa [Real.dist_eq] at this
  have hd : ∀ s, (Vs - policyValue M γ hM hγ0 hγ1 (π n)) s ≤
      ((∑ k ∈ range n, γ ^ (n - k)) * (2 * K) + γ ^ (n + 1) * (2 * D)) / (1 - γ) := by
    intro s
    refine (hcw s).trans (resolvent_sum_le hM hγ0 hγ1 (π n) n _ _ _ _ ?_ ?_ s)
    · intro k hk s
      have hk' := mem_range.1 hk
      have hg : ∀ y, 0 ≤ |bellman M γ (V k) - V (k + 1)| y := fun y ↦ abs_nonneg _
      have hgp : ∑ y, μ.weights y * |bellman M γ (V k) - V (k + 1)| y ^ p ≤ ε ^ p := by
        simpa [Pi.abs_apply] using hε k
      rw [add_mulVec, Pi.add_apply, two_mul]
      refine add_le_add ?_ ?_
      · rw [hpow]
        exact mulVec_le_of_row_le hp (hstoch _) hC0 (hprod _ (by simp; omega)) hg hε0 hgp s
      · rw [hlist]
        exact mulVec_le_of_row_le hp (hstoch _) hC0 (hprod _ (by simp; omega)) hg hε0 hgp s
    · intro s
      rw [add_mulVec, Pi.add_apply, two_mul]
      refine add_le_add ?_ ?_
      · rw [hpow]
        exact mulVec_le_of_le (hstoch _) hD' s
      · rw [hlist]
        exact mulVec_le_of_le (hstoch _) hD' s
  have hgeo := sum_range_pow_sub_le hγ0 hγ1 n
  have hbound : ((∑ k ∈ range n, γ ^ (n - k)) * (2 * K) + γ ^ (n + 1) * (2 * D)) / (1 - γ) ≤
      2 * γ / (1 - γ) ^ 2 * C ^ (1 / p) * ε + γ ^ n * (2 * γ * D / (1 - γ)) := by
    have h1 : (∑ k ∈ range n, γ ^ (n - k)) * (2 * K) ≤ γ / (1 - γ) * (2 * K) :=
      mul_le_mul_of_nonneg_right hgeo (by positivity)
    rw [div_le_iff₀ h1γ]
    have e1 : (2 * γ / (1 - γ) ^ 2 * C ^ (1 / p) * ε + γ ^ n * (2 * γ * D / (1 - γ))) *
        (1 - γ) = γ / (1 - γ) * (2 * K) + γ ^ (n + 1) * (2 * D) := by
      rw [hK]
      field_simp
      ring
    rw [e1]
    linarith
  refine (dist_pi_le_iff (by positivity)).2 fun s ↦ ?_
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 _ s))]
  exact (hd s).trans hbound

/-! ### The weighted norm -/

omit [DecidableEq S] in
-- One step of the weighted bound:
-- `‖V* - V^{π_n}‖_{p,ν} ≤ 2γ C₂(ν, μ)^{1/p} ε / (1 - γ)² + γ^n D'`.
private theorem lp_optimalValue_sub_policyValue_le_of_secondOrder [Nonempty A]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {p : ℝ} (hp : 1 ≤ p) (μ ν : StdSimplex ℝ S)
    (hC2 : secondOrderConcentration M γ ν μ ≠ ⊤) (V : ℕ → S → ℝ) (π : ℕ → S → A)
    (hπ : ∀ n, policyBellman M γ (π n) (V n) = bellman M γ (V n)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ k, ∑ y, μ.weights y * |bellman M γ (V k) y - V (k + 1) y| ^ p ≤ ε ^ p) (n : ℕ) :
    (∑ s, ν.weights s *
        |optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 (π n) s| ^ p) ^ (1 / p) ≤
      2 * γ / (1 - γ) ^ 2 * (secondOrderConcentration M γ ν μ).toReal ^ (1 / p) * ε +
        γ ^ n * (2 * γ * dist (optimalValue M γ hM hγ0 hγ1) (V 0) / (1 - γ)) := by
  classical
  have hcw := (optimalValue_sub_policyValue_le_abs_approxError hM hγ0 hγ1 V π hπ
    (greedy M γ (optimalValue M γ hM hγ0 hγ1))
    (policyBellman_greedy (M := M) (γ := γ) (optimalValue M γ hM hγ0 hγ1))).1 n
  set Vs := optimalValue M γ hM hγ0 hγ1 with hVs
  set πs := greedy M γ Vs with hπs
  set C₂ := (secondOrderConcentration M γ ν μ).toReal with hC₂
  set D := dist Vs (V 0) with hD_def
  set cr : ℕ → ℝ := fun m ↦ (futureDistributionCoefficient M ν μ m).toReal with hcr
  set g : ℕ → ℝ := fun m ↦ γ ^ (m + 1) * cr (m + 1) with hg_def
  set R := (1 - γ • transitionMatrix M (π n))⁻¹ with hR
  set X : ℕ → Matrix S S ℝ := fun k ↦ transitionMatrix M πs ^ (n - k) +
      ((List.range' (k + 1) (n - k)).reverse.map fun j ↦ transitionMatrix M (π j)).prod with hX
  set X0 : Matrix S S ℝ := transitionMatrix M πs ^ (n + 1) +
      ((List.range (n + 1)).reverse.map fun j ↦ transitionMatrix M (π j)).prod with hX0
  set e : ℕ → S → ℝ := fun k ↦ |bellman M γ (V k) - V (k + 1)| with he
  set Q : ℕ → Matrix S S ℝ := fun k ↦ γ ^ (n - k) • (R * X k) with hQ
  set κ : ℕ → ℝ := fun k ↦ 2 * ∑' i, g (n - k - 1 + i) with hκ
  set W := 2 * γ / (1 - γ) ^ 2 with hW
  set δ := γ ^ (n + 1) * (2 * D) / (1 - γ) with hδ
  have h1γ : 0 < 1 - γ := by linarith
  have hD0 : 0 ≤ D := dist_nonneg
  have hC₂0 : 0 ≤ C₂ := ENNReal.toReal_nonneg
  have hcr0 : ∀ m, 0 ≤ cr m := fun m ↦ ENNReal.toReal_nonneg
  have hg0 : ∀ m, 0 ≤ g m := fun m ↦ mul_nonneg (pow_nonneg hγ0 _) (hcr0 _)
  have hgD : ∀ N, ∑ m ∈ range N, ((m : ℝ) + 1) * g m ≤ γ * (C₂ / (1 - γ) ^ 2) := by
    intro N
    have h := sum_coefficient_le hγ0 hγ1 ν μ hC2 N
    calc ∑ m ∈ range N, ((m : ℝ) + 1) * g m =
          γ * ∑ m ∈ range N, ((m : ℝ) + 1) * γ ^ m * cr (m + 1) := by
          rw [mul_sum]
          exact sum_congr rfl fun m _ ↦ by simp only [hg_def]; ring
      _ ≤ γ * (C₂ / (1 - γ) ^ 2) := mul_le_mul_of_nonneg_left h hγ0
  have hgs : Summable g := by
    have hs1 : Summable fun m : ℕ ↦ ((m : ℝ) + 1) * g m :=
      summable_of_sum_range_le (fun m ↦ mul_nonneg (by positivity) (hg0 m)) hgD
    exact hs1.of_nonneg_of_le hg0 fun m ↦
      le_mul_of_one_le_left (hg0 m) (by linarith [m.cast_nonneg (α := ℝ)])
  have hgs' : ∀ j, Summable fun i ↦ g (j + i) := fun j ↦ by
    simpa [add_comm] using (summable_nat_add_iff j).2 hgs
  have hκ0 : ∀ k, 0 ≤ κ k := fun k ↦ mul_nonneg zero_le_two (tsum_nonneg fun i ↦ hg0 _)
  have hstoch : ∀ rs : List (S → A), (rs.map (transitionMatrix M)).prod ∈ rowStochastic ℝ S :=
    fun rs ↦ list_prod_mem fun Y hY ↦ by
      obtain ⟨σ, _, rfl⟩ := List.mem_map.1 hY
      exact transitionMatrix_mem_rowStochastic hM σ
  have hpow : ∀ (σ : S → A) m, transitionMatrix M σ ^ m =
      ((List.replicate m σ).map (transitionMatrix M)).prod := fun σ m ↦ by
    rw [List.map_replicate, List.prod_replicate]
  have hlist : ∀ l : List ℕ, (l.map fun j ↦ transitionMatrix M (π j)).prod =
      ((l.map π).map (transitionMatrix M)).prod := fun l ↦ by
    rw [List.map_map]
    rfl
  have hXst : ∀ k, transitionMatrix M πs ^ (n - k) ∈ rowStochastic ℝ S ∧
      ((List.range' (k + 1) (n - k)).reverse.map fun j ↦ transitionMatrix M (π j)).prod ∈
        rowStochastic ℝ S := fun k ↦
    ⟨pow_mem (transitionMatrix_mem_rowStochastic hM πs) _, by rw [hlist]; exact hstoch _⟩
  have hXs : ∀ k i j, 0 ≤ X k i j := fun k i j ↦
    add_nonneg (nonneg_of_mem_rowStochastic (hXst k).1) (nonneg_of_mem_rowStochastic (hXst k).2)
  have hQ0 : ∀ k i j, 0 ≤ Q k i j := fun k i j ↦ by
    simp only [hQ]
    exact mul_nonneg (pow_nonneg hγ0 _) (resolvent_mul_nonneg hM hγ0 hγ1 (π n) (hXs k) i j)
  -- the row masses
  have hW' : ∀ s, ∑ k ∈ range n, ∑ y, Q k s y ≤ W := by
    intro s
    have hrow : ∀ k, ∑ y, Q k s y ≤ γ ^ (n - k) * (2 / (1 - γ)) := by
      intro k
      have h1 : ∑ y, Q k s y = γ ^ (n - k) * (R *ᵥ (X k *ᵥ (1 : S → ℝ))) s := by
        rw [mulVec_mulVec]
        simp [hQ, mulVec, dotProduct, mul_sum]
      have h2 : ∀ s, (X k *ᵥ (1 : S → ℝ)) s ≤ 2 := fun s ↦ by
        rw [add_mulVec, one_vecMul_of_mem_rowStochastic (hXst k).1,
          one_vecMul_of_mem_rowStochastic (hXst k).2]
        norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_left (resolvent_mulVec_le hM hγ0 hγ1 (π n) h2 s)
        (pow_nonneg hγ0 _)
    calc ∑ k ∈ range n, ∑ y, Q k s y ≤ ∑ k ∈ range n, γ ^ (n - k) * (2 / (1 - γ)) :=
          sum_le_sum fun k _ ↦ hrow k
      _ = (∑ k ∈ range n, γ ^ (n - k)) * (2 / (1 - γ)) := by rw [sum_mul]
      _ ≤ γ / (1 - γ) * (2 / (1 - γ)) :=
          mul_le_mul_of_nonneg_right (sum_range_pow_sub_le hγ0 hγ1 n) (by positivity)
      _ = W := by rw [hW]; field_simp
  -- the columns
  have hκ' : ∀ k ∈ range n, ∀ y, ∑ s, ν.weights s * Q k s y ≤ κ k * μ.weights y := by
    intro k hk y
    have hk' := mem_range.1 hk
    have hm : 1 ≤ n - k := by omega
    have hcol : ∑ s, ν.weights s * Q k s y =
        γ ^ (n - k) * ((fun s ↦ ν.weights s) ⬝ᵥ (R *ᵥ (X k *ᵥ Pi.single y 1))) := by
      have hcolumn : ∀ s, ((R * X k) *ᵥ Pi.single y 1) s = (R * X k) s y := fun s ↦ by
        simp [mulVec, dotProduct, Pi.single_apply]
      rw [mulVec_mulVec, dotProduct, mul_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [hcolumn]
      change ν.weights s * (γ ^ (n - k) * (R * X k) s y) = _
      ring
    rw [hcol]
    refine dot_resolvent_le hM hγ0 hγ1 (π n) _ _ _ fun N ↦ ?_
    rcases hγ0.eq_or_lt with hγ | hγpos
    · rw [← hγ, zero_pow (by omega), zero_mul]
      exact mul_nonneg (hκ0 k) (μ.weights_nonneg y)
    -- each term is at most `2 c(i + n - k) μ(y)`
    have hterm : ∀ i, (fun s ↦ ν.weights s) ⬝ᵥ
        (transitionMatrix M (π n) ^ i *ᵥ (X k *ᵥ Pi.single y 1)) ≤
          2 * cr (i + (n - k)) * μ.weights y := by
      intro i
      have hone : ∀ rs : List (S → A), rs.length = n - k →
          (fun s ↦ ν.weights s) ⬝ᵥ (((List.replicate i (π n) ++ rs).map
            (transitionMatrix M)).prod *ᵥ Pi.single y 1) ≤ cr (i + (n - k)) * μ.weights y := by
        intro rs hrs
        have hlen : (List.replicate i (π n) ++ rs).length = i + (n - k) := by simp [hrs]
        have hne : List.replicate i (π n) ++ rs ≠ [] := by
          intro h
          have := congrArg List.length h
          simp [hrs] at this
          omega
        rw [dotProduct_mulVec, dotProduct_single, mul_one]
        have h := vecMul_list_prod_le ν μ _ hne (by
          rw [hlen]
          exact coefficient_ne_top_of_secondOrder hγpos hγ1 ν μ hC2 (by omega)) y
        rwa [hlen] at h
      have h1 : transitionMatrix M (π n) ^ i * transitionMatrix M πs ^ (n - k) =
          ((List.replicate i (π n) ++ List.replicate (n - k) πs).map
            (transitionMatrix M)).prod := by
        rw [hpow, hpow, ← List.prod_append, ← List.map_append]
      have h2 : transitionMatrix M (π n) ^ i *
          ((List.range' (k + 1) (n - k)).reverse.map fun j ↦ transitionMatrix M (π j)).prod =
          ((List.replicate i (π n) ++ (List.range' (k + 1) (n - k)).reverse.map π).map
            (transitionMatrix M)).prod := by
        rw [hpow, hlist, ← List.prod_append, ← List.map_append]
      rw [mulVec_mulVec]
      simp only [hX]
      rw [mul_add, add_mulVec, dotProduct_add, h1, h2]
      have e1 := hone (List.replicate (n - k) πs) (by simp)
      have e2 := hone ((List.range' (k + 1) (n - k)).reverse.map π) (by simp)
      linarith
    calc γ ^ (n - k) * ∑ i ∈ range N, γ ^ i * ((fun s ↦ ν.weights s) ⬝ᵥ
          (transitionMatrix M (π n) ^ i *ᵥ (X k *ᵥ Pi.single y 1)))
        ≤ γ ^ (n - k) * ∑ i ∈ range N, γ ^ i * (2 * cr (i + (n - k)) * μ.weights y) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hterm i) (pow_nonneg hγ0 _)) (pow_nonneg hγ0 _)
      _ = 2 * (∑ i ∈ range N, g (n - k - 1 + i)) * μ.weights y := by
          rw [mul_sum, mul_sum, sum_mul]
          refine sum_congr rfl fun i _ ↦ ?_
          have e : n - k - 1 + i + 1 = i + (n - k) := by omega
          have e2 : γ ^ (n - k - 1 + i + 1) = γ ^ (n - k) * γ ^ i := by
            rw [e, pow_add, mul_comm]
          simp only [hg_def]
          rw [e2, e]
          ring
      _ ≤ 2 * (∑' i, g (n - k - 1 + i)) * μ.weights y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((hgs' _).sum_le_tsum (range N) (fun i _ ↦ hg0 _)) zero_le_two) (μ.weights_nonneg y)
      _ = κ k * μ.weights y := rfl
  -- the sum of the coefficients
  have hL : ∑ k ∈ range n, κ k ≤ 2 * (γ * (C₂ / (1 - γ) ^ 2)) := by
    have h : ∑ k ∈ range n, κ k = 2 * ∑ j ∈ range n, ∑' i, g (j + i) := by
      rw [← sum_range_reflect (fun j ↦ ∑' i, g (j + i)) n, mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      have := mem_range.1 hk
      simp only [hκ]
      rw [show n - 1 - k = n - k - 1 by omega]
    rw [h]
    exact mul_le_mul_of_nonneg_left (sum_tsum_tail_le hg0 hgD n) zero_le_two
  -- the componentwise bound in the required form
  have hd : ∀ s, (Vs - policyValue M γ hM hγ0 hγ1 (π n)) s ≤
      ∑ k ∈ range n, (Q k *ᵥ e k) s + δ := by
    intro s
    have h1 : R *ᵥ (∑ k ∈ range n, γ ^ (n - k) • (X k *ᵥ e k)) =
        ∑ k ∈ range n, Q k *ᵥ e k := by
      rw [mulVec_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [mulVec_smul, mulVec_mulVec]
      simp only [hQ]
      rw [smul_mulVec]
    have h : (Vs - policyValue M γ hM hγ0 hγ1 (π n)) s ≤
        (∑ k ∈ range n, Q k *ᵥ e k) s + (R *ᵥ (γ ^ (n + 1) • (X0 *ᵥ |Vs - V 0|))) s := by
      rw [← h1, ← Pi.add_apply, ← mulVec_add]
      exact hcw s
    have hf : ∀ y, |Vs - V 0| y ≤ D := fun y ↦ by
      have := dist_le_pi_dist Vs (V 0) y
      rwa [Real.dist_eq] at this
    have h2 : (R *ᵥ (γ ^ (n + 1) • (X0 *ᵥ |Vs - V 0|))) s ≤ δ := by
      refine resolvent_mulVec_le hM hγ0 hγ1 (π n) (fun s ↦ ?_) s
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 _)
      simp only [hX0]
      rw [add_mulVec, Pi.add_apply, two_mul]
      refine add_le_add (mulVec_le_of_le (pow_mem (transitionMatrix_mem_rowStochastic hM πs) _)
        hf s) ?_
      rw [hlist]
      exact mulVec_le_of_le (hstoch _) hf s
    rw [Finset.sum_apply] at h
    linarith
  have hd0 : 0 ≤ Vs - policyValue M γ hM hγ0 hγ1 (π n) := fun s ↦
    sub_nonneg.2 (policyValue_le_optimalValue hM hγ0 hγ1 _ s)
  have he0 : ∀ k y, 0 ≤ e k y := fun k y ↦ abs_nonneg _
  have hε' : ∀ k ∈ range n, ∑ y, μ.weights y * e k y ^ p ≤ ε ^ p := fun k _ ↦ by
    simpa [he, Pi.abs_apply] using hε k
  have hδ0 : 0 ≤ δ := by positivity
  have hW0 : 0 ≤ W := by positivity
  have hmain := lp_le_of_le_sum (range n) hp ν (μ := μ.weights) Q hQ0 e he0 hW' κ hκ0 hκ' hL
    hε0 hε' hd0 hδ0 hd
  have hLW : 2 * (γ * (C₂ / (1 - γ) ^ 2)) = W * C₂ := by
    rw [hW]
    ring
  rw [hLW, rpow_mul_rpow_eq hW0 hC₂0] at hmain
  change (∑ s, ν.weights s * |(Vs - policyValue M γ hM hγ0 hγ1 (π n)) s| ^ p) ^ (1 / p) ≤ _
  refine hmain.trans_eq ?_
  rw [hδ, hW, pow_succ]
  ring

/-! ### The bounds -/

omit [DecidableEq S] in
/-- **$L_p$ performance bounds for approximate value iteration. For a finite stochastic Markov
decision process, $0 \le \gamma < 1$, $p \ge 1$, probability vectors $\mu$ and $\nu$, functions
$V_0, V_1, \dots$ whose errors $\varepsilon_n = V_{n+1} - T V_n$ satisfy
$\lVert \varepsilon_n \rVert_{p, \mu} \le \varepsilon$ and policies $\pi_n$ greedy with respect to
$V_n$, the limit superior of $\lVert V^* - V^{\pi_n} \rVert_\infty$ is at most
$\frac{2\gamma}{(1-\gamma)^2}\, C(\mu)^{1/p}\, \varepsilon$ if the concentration coefficient
$C(\mu)$ is finite, and that of $\lVert V^* - V^{\pi_n} \rVert_{p, \nu}$ is at most
$\frac{2\gamma}{(1-\gamma)^2}\, C_2(\nu, \mu)^{1/p}\, \varepsilon$ if the second-order
concentration coefficient $C_2(\nu, \mu)$ is finite.** Let $M$ be a Markov decision
process with a finite nonempty set of states $X$, a finite nonempty set of actions $A$, real rewards
$r(x, a)$ and transition probabilities $p(x, a, y)$ that are nonnegative and sum to $1$ over $y$,
and let $0 \le \gamma < 1$. Write $T$ for its Bellman optimality operator,
$TW(x) = \max_a \bigl(r(x, a) + \gamma \sum_y p(x, a, y)\, W(y)\bigr)$, and, for a deterministic
policy $\pi$, $T^\pi$ for its Bellman operator, $P^\pi$ for its transition matrix
$P^\pi(x, y) = p(x, \pi(x), y)$ and $V^\pi$ for its value; $V^*$ is the optimal value. Let
$V_0, V_1, \dots$ be real functions on the states, $\varepsilon_n = V_{n+1} - T V_n$, and $\pi_n$ a
policy greedy with respect to $V_n$, that is, with $T^{\pi_n} V_n = T V_n$. Let $\mu$ and $\nu$ be
probability vectors on the states, let $p \ge 1$, and write
$\lVert u \rVert_{p, \mu} = \bigl(\sum_x \mu(x)\, |u(x)|^p\bigr)^{1/p}$ and
$\lVert u \rVert_\infty = \max_x |u(x)|$. Suppose that
$\lVert \varepsilon_n \rVert_{p, \mu} \le \varepsilon$ for every $n \ge 0$. Then, if the transition
concentration coefficient $C(\mu)$, the largest ratio $p(x, a, y)/\mu(y)$, is finite,

$$
\limsup_{n \to \infty} \lVert V^* - V^{\pi_n} \rVert_\infty \le
\frac{2\gamma}{(1-\gamma)^2}\, C(\mu)^{1/p}\, \varepsilon,
$$

and, if the second-order discounted future-state concentration coefficient $C_2(\nu, \mu)$ is
finite,

$$
\limsup_{n \to \infty} \lVert V^* - V^{\pi_n} \rVert_{p, \nu} \le
\frac{2\gamma}{(1-\gamma)^2}\, C_2(\nu, \mu)^{1/p}\, \varepsilon.
$$

The iterates $V_{n+1} = \mathcal{A} T V_n$ of an approximation operator $\mathcal{A}$ are a special
case.

Source: R. Munos, *Performance bounds in $L_p$-norm for approximate value iteration*, SIAM Journal
on Control and Optimization 46 (2007), in substance. -/
theorem lp_optimalValue_sub_policyValue_approxVI_le [Nonempty S] [Nonempty A]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {p : ℝ} (hp : 1 ≤ p) (μ ν : StdSimplex ℝ S)
    (V : ℕ → S → ℝ) (π : ℕ → S → A)
    (hπ : ∀ n, policyBellman M γ (π n) (V n) = bellman M γ (V n)) {ε : ℝ}
    (hε : ∀ n, (∑ s, μ.weights s * |V (n + 1) s - bellman M γ (V n) s| ^ p) ^ (1 / p) ≤ ε) :
    (transitionConcentrationCoefficient M hM μ ≠ ⊤ →
      limsup (fun n ↦ dist (optimalValue M γ hM hγ0 hγ1) (policyValue M γ hM hγ0 hγ1 (π n)))
          atTop ≤
        2 * γ / (1 - γ) ^ 2 * (transitionConcentrationCoefficient M hM μ).toReal ^ (1 / p) *
          ε) ∧
    (secondOrderConcentration M γ ν μ ≠ ⊤ →
      limsup (fun n ↦ (∑ s, ν.weights s * |optimalValue M γ hM hγ0 hγ1 s -
          policyValue M γ hM hγ0 hγ1 (π n) s| ^ p) ^ (1 / p)) atTop ≤
        2 * γ / (1 - γ) ^ 2 * (secondOrderConcentration M γ ν μ).toReal ^ (1 / p) * ε) := by
  have hε0 : 0 ≤ ε := (Real.rpow_nonneg (sum_nonneg fun s _ ↦ mul_nonneg (μ.weights_nonneg s)
    (Real.rpow_nonneg (abs_nonneg _) p)) _).trans (hε 0)
  have hε' : ∀ k, ∑ y, μ.weights y * |bellman M γ (V k) y - V (k + 1) y| ^ p ≤ ε ^ p := by
    intro k
    have h := (Real.rpow_inv_le_iff_of_pos (sum_nonneg fun s _ ↦ mul_nonneg (μ.weights_nonneg s)
      (Real.rpow_nonneg (abs_nonneg _) p)) hε0 (by linarith)).1 (one_div p ▸ hε k)
    have e : ∀ y, |V (k + 1) y - bellman M γ (V k) y| = |bellman M γ (V k) y - V (k + 1) y| :=
      fun y ↦ abs_sub_comm _ _
    simpa only [e] using h
  refine ⟨fun hC ↦ ?_, fun hC2 ↦ ?_⟩
  · refine limsup_le_of_shift hγ0 hγ1 (fun k ↦ dist_nonneg)
      (D := 2 * γ * dist (optimalValue M γ hM hγ0 hγ1) (V 0) / (1 - γ)) 0 fun K ↦ ?_
    rw [zero_add]
    exact dist_optimalValue_policyValue_le_of_concentration hM hγ0 hγ1 hp μ hC V π hπ hε0 hε' K
  · refine limsup_le_of_shift hγ0 hγ1 (fun k ↦ Real.rpow_nonneg (sum_nonneg fun s _ ↦
      mul_nonneg (ν.weights_nonneg s) (Real.rpow_nonneg (abs_nonneg _) p)) _)
      (D := 2 * γ * dist (optimalValue M γ hM hγ0 hγ1) (V 0) / (1 - γ)) 0 fun K ↦ ?_
    rw [zero_add]
    exact lp_optimalValue_sub_policyValue_le_of_secondOrder hM hγ0 hγ1 hp μ ν hC2 V π hπ hε0
      hε' K

end Cslib.Algorithms.Lean.MarkovDecision
