/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.Probability.MarkovChain.AbelResolvent

/-!
# Derivatives of the value of a policy from its expansion around the behaviour policy

For a finite discounted Markov decision process and a family of stochastic policies $\pi_\theta$
indexed by a parameter $\theta$ in a real normed space, let $\mu = \pi_{\theta_0}$ be the policy at
a parameter $\theta_0$, the behaviour policy. The value $V^{\pi_\theta}$ has around $V^\mu$ the
formal expansion $V^\mu + h_1(\theta) + h_2(\theta) + \dots$, with $$h_1(\theta) =
G_\mu\bigl((\pi_\theta - \mu) Q^\mu\bigr), \qquad h_{k+1}(\theta) = G_\mu\bigl((\pi_\theta - \mu)\,
\gamma P h_k(\theta)\bigr),$$ where $G_\mu$ maps a reward of the states to its value under $\mu$,
$(\pi - \mu) q (x) = \sum_a (\pi(a \mid x) - \mu(a \mid x)) q(x, a)$ and
$(P f)(x, a) = \sum_y P(x, a, y) f(y)$. The theorem takes as hypotheses these two equations, which
determine $h_1, h_2, \dots$.

## Results

* `contDiffAt_stochValue`: if the action probabilities are of class $C^n$ at $\theta_0$, so are the
  value and the action values.
* `iteratedFDeriv_value_expansion`: the expansion with $K$ terms is of class $C^n$ at $\theta_0$,
  its derivatives of the orders $m \le \min(K, n)$ at $\theta_0$ are those of the value, and, for
  $K + 1 \le n$, the derivative of order $K + 1$ of the difference is that of $h_{K+1}$.

## Implementation notes

The value is $(1 - \gamma P^{\pi_\theta})^{-1} r^{\pi_\theta}$, and the inverse is given by Cramer's
rule, so its entries are quotients of polynomials in the action probabilities with a nonzero
denominator. Write $U_K = V^\mu + \sum_{k=1}^{K} h_k$ and
$\Phi(U) = V^\mu + G_\mu((\pi_\theta - \mu)(r + \gamma P U))$. Then $U_{K+1} = \Phi(U_K)$, by
the two equations and the linearity of $G_\mu$, and $V^{\pi_\theta} = \Phi(V^{\pi_\theta})$, by the
performance difference lemma (`stochValue_sub_eq_mrpValue`), so the remainders
$R_K = V^{\pi_\theta} - U_K$ satisfy
$R_0 = G_\mu((\pi_\theta - \mu) Q^{\pi_\theta})$ and
$R_{K+1} = G_\mu((\pi_\theta - \mu)\, \gamma P R_K)$. As $G_\mu$ is $(1 - \gamma)^{-1}$ times a
fixed average along the occupancy of $\mu$, $R_K$ is a sum of products of $K + 1$ factors
$\pi_\theta(a \mid x) - \mu(a \mid x)$, which vanish at $\theta_0$, with smooth functions. A product
of a function whose derivatives of the orders below $i$ vanish at $\theta_0$ with one whose
derivatives of the orders below $j$ vanish has vanishing derivatives of the orders below $i + j$, by
the bound of the derivatives of a product (`norm_iteratedFDerivWithin_mul_le`).

## References

* Y. Tang, T. Kozuno, M. Rowland, R. Munos and M. Valko, *Unifying Gradient Estimators for
  Meta-Reinforcement Learning via Off-Policy Evaluation*, NeurIPS 2021
* Y. Tang, M. Valko and R. Munos, *Taylor Expansion Policy Optimization*, ICML 2020
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Filter Topology Matrix StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

/-! ### Functions whose first derivatives vanish -/

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {θ₀ : E}

-- A function of class `C^n` at `θ₀` whose derivatives of the orders `m < j`, `m ≤ n`, vanish at
-- `θ₀`.
private def Flat (n : ℕ) (θ₀ : E) (j : ℕ) (u : E → ℝ) : Prop :=
  ContDiffAt ℝ n u θ₀ ∧ ∀ m, m < j → m ≤ n → iteratedFDeriv ℝ m u θ₀ = 0

-- Every function of class `C^n` is flat to order `0`.
private theorem flat_zero {u : E → ℝ} (hu : ContDiffAt ℝ n u θ₀) : Flat n θ₀ 0 u :=
  ⟨hu, fun m hm _ => absurd hm (Nat.not_lt_zero m)⟩

-- A function of class `C^n` that vanishes at `θ₀` is flat to order `1`.
private theorem flat_one {u : E → ℝ} (hu : ContDiffAt ℝ n u θ₀) (h0 : u θ₀ = 0) :
    Flat n θ₀ 1 u := by
  refine ⟨hu, fun m hm _ => ?_⟩
  obtain rfl : m = 0 := by omega
  rw [← norm_eq_zero, norm_iteratedFDeriv_zero, h0, norm_zero]

-- Flatness to an order gives flatness to every lower order.
private theorem Flat.mono {j j' : ℕ} {u : E → ℝ} (h : Flat n θ₀ j u) (hj : j' ≤ j) :
    Flat n θ₀ j' u :=
  ⟨h.1, fun m hm hmn => h.2 m (by omega) hmn⟩

-- Sums of flat functions are flat.
private theorem Flat.sum {ι : Type*} {s : Finset ι} {j : ℕ} {u : ι → E → ℝ}
    (h : ∀ i ∈ s, Flat n θ₀ j (u i)) : Flat n θ₀ j (fun θ => ∑ i ∈ s, u i θ) := by
  refine ⟨ContDiffAt.sum fun i hi => (h i hi).1, fun m hm hmn => ?_⟩
  rw [show (fun θ => ∑ i ∈ s, u i θ) = ∑ i ∈ s, u i from (Finset.sum_fn s u).symm,
    iteratedFDeriv_sum_apply fun i hi => (h i hi).1.of_le (by exact_mod_cast hmn)]
  exact sum_eq_zero fun i hi => (h i hi).2 m hm hmn

-- The orders of flatness add up in a product.
private theorem Flat.mul {i j : ℕ} {g u : E → ℝ} (hg : Flat n θ₀ i g) (hu : Flat n θ₀ j u) :
    Flat n θ₀ (i + j) (fun θ => g θ * u θ) := by
  refine ⟨hg.1.mul hu.1, fun m hm hmn => ?_⟩
  obtain ⟨U, hU, hgU⟩ := hg.1.contDiffOn le_rfl (by simp)
  obtain ⟨V, hV, huV⟩ := hu.1.contDiffOn le_rfl (by simp)
  obtain ⟨W, hWsub, hWo, hθW⟩ := mem_nhds_iff.1 (inter_mem hU hV)
  have hgW := hgU.mono (hWsub.trans Set.inter_subset_left)
  have huW := huV.mono (hWsub.trans Set.inter_subset_right)
  have key := norm_iteratedFDerivWithin_mul_le hgW huW hWo.uniqueDiffOn hθW (n := m)
    (by exact_mod_cast hmn)
  rw [iteratedFDerivWithin_of_isOpen m hWo hθW] at key
  have hterm : ∀ k ∈ range (m + 1), (m.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k g W θ₀‖ *
      ‖iteratedFDerivWithin ℝ (m - k) u W θ₀‖ = 0 := by
    intro k hk
    have hk' := mem_range.1 hk
    rw [iteratedFDerivWithin_of_isOpen k hWo hθW, iteratedFDerivWithin_of_isOpen (m - k) hWo hθW]
    rcases lt_or_ge k i with h | h
    · rw [hg.2 k h (by omega)]
      simp
    · rw [hu.2 (m - k) (by omega) (by omega)]
      simp
  rw [sum_eq_zero hterm] at key
  exact norm_le_zero_iff.1 key

-- A constant multiple of a flat function is flat.
private theorem Flat.const_mul {j : ℕ} {u : E → ℝ} (c : ℝ) (hu : Flat n θ₀ j u) :
    Flat n θ₀ j (fun θ => c * u θ) := by
  simpa using (flat_zero (n := n) (θ₀ := θ₀) (contDiffAt_const (c := c))).mul hu

end Flat

/-! ### The value is smooth in the policy -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {θ₀ : E}

-- A determinant of entries of class `C^n` is of class `C^n`.
omit [Fintype S] [DecidableEq S] in
private theorem contDiffAt_det {ι : Type*} [Fintype ι] [DecidableEq ι] {B : E → Matrix ι ι ℝ}
    (hB : ∀ i j, ContDiffAt ℝ n (fun θ => B θ i j) θ₀) :
    ContDiffAt ℝ n (fun θ => (B θ).det) θ₀ := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hB _ _)

-- The entries of `(1 - γ P) v`.
private theorem one_sub_smul_mulVec_apply (P : Matrix S S ℝ) (v : S → ℝ) (s : S) :
    ((1 - γ • P) *ᵥ v) s = v s - γ * ∑ s', P s s' * v s' := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rfl

include hγ0 hγ1 in
-- `(1 - γ P) V = c` for the value `V` of a reward `c`.
private theorem one_sub_smul_mulVec_mrpValue {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (c : S → ℝ) : (1 - γ • P) *ᵥ mrpValue P hP hγ0 hγ1 c = c := by
  funext s
  have h := mrpValue_eq hP hγ0 hγ1 c s
  rw [one_sub_smul_mulVec_apply]
  linarith

-- The entries of an inverse matrix, by Cramer's rule.
omit [Fintype S] [DecidableEq S] in
private theorem inv_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (i j : ι) : B⁻¹ i j = (B.det)⁻¹ * (B.updateRow j (Pi.single i 1)).det := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', adjugate_apply]

/-- **The value of a policy is a smooth function of its action probabilities.** Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$, real rewards
$r(x, a)$ and transition probabilities $P(x, a, y)$ that are nonnegative and sum to $1$ over $y$,
and let $0 \le \gamma < 1$. Let $E$ be a real normed space of parameters, $n \in \mathbb{N}$,
$\theta_0 \in E$ and $\theta \mapsto \pi_\theta$ a family of stochastic policies such that every
action probability $\theta \mapsto \pi_\theta(a \mid x)$ is of class $C^n$ at $\theta_0$. Then the
value $\theta \mapsto V^{\pi_\theta}(x)$ and the action value $\theta \mapsto Q^{\pi_\theta}(x, a)$,
with $Q^\pi(x, a) = r(x, a) + \gamma \sum_y P(x, a, y) V^\pi(y)$, are of class $C^n$ at $\theta_0$
for every state $x$ and action $a$.

Source: derived here. -/
theorem contDiffAt_stochValue {π : E → StochasticPolicy S A}
    (hπ : ∀ x a, ContDiffAt ℝ n (fun θ => (π θ).prob x a) θ₀) :
    (∀ x, ContDiffAt ℝ n (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x) θ₀) ∧
    ∀ x a, ContDiffAt ℝ n (fun θ => stochQValue hM hγ0 hγ1 (π θ) x a) θ₀ := by
  set B : E → Matrix S S ℝ := fun θ => 1 - γ • policyKernel M (π θ) with hB
  have hBe : ∀ i j, ContDiffAt ℝ n (fun θ => B θ i j) θ₀ := fun i j => by
    simp only [hB, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, policyKernel]
    exact contDiffAt_const.sub (contDiffAt_const.mul
      (ContDiffAt.sum fun a _ => (hπ i a).mul contDiffAt_const))
  have hdet : ∀ θ, IsUnit (B θ).det := fun θ => (isUnit_iff_isUnit_det _).1
    (isUnit_one_sub_smul_of_mem_rowStochastic (policyKernel_mem hM (π θ))
      (by rwa [abs_of_nonneg hγ0]))
  have hV : ∀ x, ContDiffAt ℝ n (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x) θ₀ := by
    intro x
    have e : (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x) = fun θ =>
        ∑ j, (B θ).det⁻¹ * ((B θ).updateRow j (Pi.single x 1)).det *
          policyReward M (π θ) j := by
      funext θ
      let := (B θ).invertibleOfIsUnitDet (hdet θ)
      have h := inv_mulVec_eq_vec (A := B θ) (one_sub_smul_mulVec_mrpValue hγ0 hγ1
        (policyKernel_mem hM (π θ)) (policyReward M (π θ))).symm
      simp only [stochValue, ← h, mulVec, dotProduct, inv_apply_eq]
    rw [e]
    refine ContDiffAt.sum fun j _ => ((contDiffAt_det hBe).inv (hdet θ₀).ne_zero).mul ?_ |>.mul ?_
    · refine contDiffAt_det fun i' j' => ?_
      simp only [updateRow_apply]
      split_ifs
      · exact contDiffAt_const
      · exact hBe i' j'
    · exact ContDiffAt.sum fun a _ => (hπ j a).mul contDiffAt_const
  refine ⟨hV, fun x a => ?_⟩
  simp only [stochQValue, qValue]
  exact contDiffAt_const.add (contDiffAt_const.mul
    (ContDiffAt.sum fun y _ => contDiffAt_const.mul (hV y)))

end Smooth

/-! ### The remainder of the expansion -/

section Remainder

variable (π μ : StochasticPolicy S A)

include hM hγ0 hγ1

-- The map `Φ : U ↦ V^μ + G_μ(∑ a, (π - μ) (r + γ P U))`.
private noncomputable def improve (U : S → ℝ) : S → ℝ :=
  stochValue M γ hM hγ0 hγ1 μ + mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
    fun x => ∑ a, (π.prob x a - μ.prob x a) * qValue M γ U x a

-- The expansion `U_K = V^μ + ∑ k < K, g (k + 1)` with `K` terms.
private noncomputable def partialSum (g : ℕ → S → ℝ) (K : ℕ) : S → ℝ :=
  stochValue M γ hM hγ0 hγ1 μ + ∑ k ∈ range K, g (k + 1)

-- `V^π = Φ(V^π)`, by the performance difference lemma.
private theorem improve_stochValue :
    improve hM hγ0 hγ1 π μ (stochValue M γ hM hγ0 hγ1 π) = stochValue M γ hM hγ0 hγ1 π := by
  have h := stochValue_sub_eq_mrpValue hM hγ0 hγ1 π μ
  have e : (fun s => ∑ a, μ.prob s a * advantage hM hγ0 hγ1 π s a) =
      -fun x => ∑ a, (π.prob x a - μ.prob x a) * qValue M γ (stochValue M γ hM hγ0 hγ1 π) x a := by
    funext x
    have hx := stochValue_eq hM hγ0 hγ1 π x
    simp only [advantage, stochQValue, Pi.neg_apply, mul_sub, sub_mul, sum_sub_distrib,
      ← sum_mul, μ.sum_prob, one_mul]
    linarith
  rw [e, mrpValue_neg] at h
  funext x
  have hx := congrFun h x
  simp only [Pi.sub_apply, Pi.neg_apply] at hx
  simp only [improve, Pi.add_apply]
  linarith

-- `Φ(U) - Φ(U') = G_μ(∑ a, (π - μ) γ P (U - U'))`.
private theorem improve_sub (U U' : S → ℝ) :
    improve hM hγ0 hγ1 π μ U - improve hM hγ0 hγ1 π μ U' =
      mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
        fun x => ∑ a, (π.prob x a - μ.prob x a) * (γ * ∑ y, M.prob x a y * (U y - U' y)) := by
  rw [improve, improve, add_sub_add_left_eq_sub, ← mrpValue_sub]
  congr 1
  funext x
  simp only [Pi.sub_apply]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [qValue, mul_sub, sum_sub_distrib]
  ring

-- If `g` satisfies the two equations of the terms, then `U_{K+1} = Φ(U_K)`.
private theorem partialSum_succ {g : ℕ → S → ℝ}
    (h1 : g 1 = mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
      fun x => ∑ a, (π.prob x a - μ.prob x a) * stochQValue hM hγ0 hγ1 μ x a)
    (hs : ∀ k ≥ 1, g (k + 1) = mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
      fun x => ∑ a, (π.prob x a - μ.prob x a) * (γ * ∑ y, M.prob x a y * g k y)) (K : ℕ) :
    partialSum hM hγ0 hγ1 μ g (K + 1) =
      improve hM hγ0 hγ1 π μ (partialSum hM hγ0 hγ1 μ g K) := by
  induction K with
  | zero => simp [partialSum, improve, h1, stochQValue]
  | succ K ih =>
    have e : partialSum hM hγ0 hγ1 μ g (K + 1 + 1) =
        partialSum hM hγ0 hγ1 μ g (K + 1) + g (K + 1 + 1) := by
      unfold partialSum
      rw [sum_range_succ]
      abel
    have hd := improve_sub hM hγ0 hγ1 π μ (partialSum hM hγ0 hγ1 μ g (K + 1))
      (partialSum hM hγ0 hγ1 μ g K)
    have hg : ∀ y, partialSum hM hγ0 hγ1 μ g (K + 1) y - partialSum hM hγ0 hγ1 μ g K y =
        g (K + 1) y := fun y => by
      simp [partialSum, sum_range_succ, Finset.sum_apply]
    simp only [hg] at hd
    rw [← ih] at hd
    rw [e, hs (K + 1) (by omega), ← hd]
    abel

-- The remainder with no term: `V^π - V^μ = G_μ(∑ a, (π - μ) Q^π)`.
private theorem stochValue_sub_partialSum_zero (g : ℕ → S → ℝ) :
    stochValue M γ hM hγ0 hγ1 π - partialSum hM hγ0 hγ1 μ g 0 =
      mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
        fun x => ∑ a, (π.prob x a - μ.prob x a) * stochQValue hM hγ0 hγ1 π x a := by
  conv_lhs => rw [← improve_stochValue hM hγ0 hγ1 π μ]
  simp [partialSum, improve, stochQValue]

-- `V^π - U_{K+1} = G_μ(∑ a, (π - μ) γ P (V^π - U_K))`.
private theorem stochValue_sub_partialSum_succ {g : ℕ → S → ℝ}
    (h1 : g 1 = mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
      fun x => ∑ a, (π.prob x a - μ.prob x a) * stochQValue hM hγ0 hγ1 μ x a)
    (hs : ∀ k ≥ 1, g (k + 1) = mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
      fun x => ∑ a, (π.prob x a - μ.prob x a) * (γ * ∑ y, M.prob x a y * g k y)) (K : ℕ) :
    stochValue M γ hM hγ0 hγ1 π - partialSum hM hγ0 hγ1 μ g (K + 1) =
      mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
        fun x => ∑ a, (π.prob x a - μ.prob x a) * (γ * ∑ y, M.prob x a y *
          (stochValue M γ hM hγ0 hγ1 π y - partialSum hM hγ0 hγ1 μ g K y)) := by
  rw [partialSum_succ hM hγ0 hγ1 π μ h1 hs K]
  conv_lhs => rw [← improve_stochValue hM hγ0 hγ1 π μ]
  exact improve_sub hM hγ0 hγ1 π μ _ _

end Remainder

/-! ### Derivatives -/

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {θ₀ : E}

include hM hγ0 hγ1

-- The value under `μ` of a reward `c` is `(1 - γ)⁻¹` times the average of `c` along the occupancy
-- of `μ`.
private theorem mrpValue_eq_sum (μ : StochasticPolicy S A) (c : S → ℝ) (x : S) :
    mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1 c x =
      ∑ y, ((1 - γ)⁻¹ * visitation (policyKernel_mem hM μ) hγ0 hγ1 x y) * c y := by
  have h1 : (1 - γ) ≠ 0 := by linarith
  have h := sum_visitation_mul (policyKernel_mem hM μ) hγ0 hγ1 c x
  simp only [mul_assoc, ← mul_sum, h, inv_mul_cancel_left₀ h1]

-- The value under a fixed policy of a flat family of rewards is flat.
private theorem flat_mrpValue (μ : StochasticPolicy S A) {j : ℕ} {c : E → S → ℝ}
    (hc : ∀ y, Flat n θ₀ j (fun θ => c θ y)) (x : S) :
    Flat n θ₀ j (fun θ => mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1 (c θ) x) := by
  simp only [mrpValue_eq_sum hM hγ0 hγ1 μ]
  exact Flat.sum fun y _ => (hc y).const_mul _

variable {π : E → StochasticPolicy S A}

-- The remainder after `K` terms is flat to order `K + 1`.
private theorem flat_remainder (hπ : ∀ x a, ContDiffAt ℝ n (fun θ => (π θ).prob x a) θ₀)
    {h : ℕ → E → S → ℝ}
    (h1 : ∀ θ, h 1 θ = mrpValue (policyKernel M (π θ₀)) (policyKernel_mem hM (π θ₀)) hγ0 hγ1
      fun x => ∑ a, ((π θ).prob x a - (π θ₀).prob x a) * stochQValue hM hγ0 hγ1 (π θ₀) x a)
    (hs : ∀ k ≥ 1, ∀ θ, h (k + 1) θ = mrpValue (policyKernel M (π θ₀))
      (policyKernel_mem hM (π θ₀)) hγ0 hγ1 fun x => ∑ a, ((π θ).prob x a - (π θ₀).prob x a) *
        (γ * ∑ y, M.prob x a y * h k θ y))
    (K : ℕ) (x : S) :
    Flat n θ₀ (K + 1) (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x -
      partialSum hM hγ0 hγ1 (π θ₀) (fun k => h k θ) K x) := by
  have hd : ∀ y a, Flat n θ₀ 1 (fun θ => (π θ).prob y a - (π θ₀).prob y a) := fun y a =>
    flat_one ((hπ y a).sub contDiffAt_const) (sub_self _)
  induction K generalizing x with
  | zero =>
    have e := fun θ => congrFun (stochValue_sub_partialSum_zero hM hγ0 hγ1 (π θ) (π θ₀)
      (fun k => h k θ)) x
    simp only [Pi.sub_apply] at e
    simp only [e]
    refine flat_mrpValue hM hγ0 hγ1 _ (fun y => ?_) x
    refine Flat.sum fun a _ => ?_
    simpa using (hd y a).mul (flat_zero ((contDiffAt_stochValue hM hγ0 hγ1 hπ).2 y a))
  | succ K ih =>
    have e := fun θ => congrFun (stochValue_sub_partialSum_succ hM hγ0 hγ1 (π θ) (π θ₀)
      (g := fun k => h k θ) (h1 θ) (fun k hk => hs k hk θ) K) x
    simp only [Pi.sub_apply] at e
    simp only [e]
    refine flat_mrpValue hM hγ0 hγ1 _ (fun y => ?_) x
    refine Flat.sum fun a _ => ?_
    have h2 : Flat n θ₀ (K + 1) (fun θ => γ * ∑ z, M.prob y a z *
        (stochValue M γ hM hγ0 hγ1 (π θ) z - partialSum hM hγ0 hγ1 (π θ₀) (fun k => h k θ) K z)) :=
      (Flat.sum fun z _ => (ih z).const_mul _).const_mul γ
    have := (hd y a).mul h2
    rwa [show 1 + (K + 1) = K + 1 + 1 by ring] at this

-- The term `h_{k+1}` is flat to order `k + 1`.
private theorem flat_term (hπ : ∀ x a, ContDiffAt ℝ n (fun θ => (π θ).prob x a) θ₀)
    {h : ℕ → E → S → ℝ}
    (h1 : ∀ θ, h 1 θ = mrpValue (policyKernel M (π θ₀)) (policyKernel_mem hM (π θ₀)) hγ0 hγ1
      fun x => ∑ a, ((π θ).prob x a - (π θ₀).prob x a) * stochQValue hM hγ0 hγ1 (π θ₀) x a)
    (hs : ∀ k ≥ 1, ∀ θ, h (k + 1) θ = mrpValue (policyKernel M (π θ₀))
      (policyKernel_mem hM (π θ₀)) hγ0 hγ1 fun x => ∑ a, ((π θ).prob x a - (π θ₀).prob x a) *
        (γ * ∑ y, M.prob x a y * h k θ y))
    (k : ℕ) (x : S) :
    Flat n θ₀ (k + 1) (fun θ => h (k + 1) θ x) := by
  have hd : ∀ y a, Flat n θ₀ 1 (fun θ => (π θ).prob y a - (π θ₀).prob y a) := fun y a =>
    flat_one ((hπ y a).sub contDiffAt_const) (sub_self _)
  induction k generalizing x with
  | zero =>
    simp only [zero_add, h1]
    refine flat_mrpValue hM hγ0 hγ1 _ (fun y => ?_) x
    refine Flat.sum fun a _ => ?_
    simpa using (hd y a).mul (flat_zero (contDiffAt_const (c := stochQValue hM hγ0 hγ1 (π θ₀) y a)))
  | succ k ih =>
    simp only [hs (k + 1) (by omega)]
    refine flat_mrpValue hM hγ0 hγ1 _ (fun y => ?_) x
    refine Flat.sum fun a _ => ?_
    have h2 : Flat n θ₀ (k + 1) (fun θ => γ * ∑ z, M.prob y a z * h (k + 1) θ z) :=
      (Flat.sum fun z _ => (ih z).const_mul _).const_mul γ
    have := (hd y a).mul h2
    rwa [show 1 + (k + 1) = k + 1 + 1 by ring] at this

/-- **In a finite Markov decision process with discount $0 \le \gamma < 1$ and for a family of
policies $\pi_\theta$ of class $C^n$ at $\theta_0$, the expansion of the value with $K$ terms around
the behaviour policy $\pi_{\theta_0}$ has the derivatives of the value at $\theta_0$ up to order
$\min(K, n)$, and for $K + 1 \le n$ the next derivative misses exactly the next term.** Let $M$ be a
Markov decision process with a finite set of states $S$, a finite set of actions $A$, real rewards
$r(x, a)$ and transition probabilities $P(x, a, y)$ that are nonnegative and sum to $1$ over $y$,
and let $0 \le \gamma < 1$. Let $E$ be a real normed space of parameters, $n \in \mathbb{N}$,
$\theta_0 \in E$ and $\theta \mapsto \pi_\theta$ a family of stochastic policies such that every
action probability $\theta \mapsto \pi_\theta(a \mid x)$ is of class $C^n$ at $\theta_0$, and let
$\mu = \pi_{\theta_0}$, with value $V^\mu$ and action values $Q^\mu(x, a) = r(x, a) + \gamma \sum_y
P(x, a, y) V^\mu(y)$. For a function $g$ of the states write $G_\mu g$ for its value under $\mu$,
the solution $v$ of $v(x) = g(x) + \gamma \sum_a \mu(a \mid x) \sum_y P(x, a, y) v(y)$, and let
$$h_1(\theta) = G_\mu\Bigl(x \mapsto \sum_a (\pi_\theta(a \mid x) - \mu(a \mid x))\, Q^\mu(x,
a)\Bigr),$$ $$h_{k+1}(\theta) = G_\mu\Bigl(x \mapsto \sum_a (\pi_\theta(a \mid x) - \mu(a \mid x))\,
\gamma \sum_y P(x, a, y)\, h_k(\theta)(y)\Bigr),$$ and $V_K(\theta) = V^\mu + \sum_{k=1}^{K}
h_k(\theta)$, functions of the states. Write $D^m$ for the derivative of order $m$ at $\theta_0$, a
symmetric $m$-linear form on $E$. Then, for every state $x$ and every $K \ge 0$:

1. $\theta \mapsto V_K(\theta)(x)$ is of class $C^n$ at $\theta_0$;
2. for every $m \le \min(K, n)$,
   $D^m [\theta \mapsto V_K(\theta)(x)] = D^m [\theta \mapsto V^{\pi_\theta}(x)]$;
3. if $K + 1 \le n$, then $\theta \mapsto V^{\pi_\theta}(x) - V_K(\theta)(x)$ and
   $\theta \mapsto h_{K+1}(\theta)(x)$ have the same derivative $D^{K+1}$.

So, for $1 \le m \le n$, $m$ terms of the expansion give the derivative of order $m$ of the value at
the behaviour policy exactly, and with $m - 1$ terms the error is exactly the derivative of order
$m$ of $h_m$. For $K = 1$, $m = 1$ and $n \ge 1$, item 2 is the policy gradient theorem: the
derivative of the value at $\theta_0$ is that of $h_1$, the derivative of $\sum_a \pi_\theta(a \mid
x) A^\mu(x, a)$ averaged along the occupancy of $\mu$ and multiplied by $(1 - \gamma)^{-1}$, where
$A^\mu$ is the advantage of $\mu$.

Source: Y. Tang, T. Kozuno, M. Rowland, R. Munos and M. Valko, *Unifying Gradient Estimators for
Meta-Reinforcement Learning via Off-Policy Evaluation*, NeurIPS 2021, who show for processes that
end after a bounded number of steps that the derivatives of order at most $K$ at the behaviour
policy of the expansion with $K$ terms are those of the value, and use it to estimate the higher
derivatives needed in meta-learning; the expansion is that of Y. Tang, M. Valko and R. Munos,
*Taylor Expansion Policy Optimization*, ICML 2020, who bound its remainder in discounted processes
by a power $K + 1$ of the distance between the policies; item 2 also follows from such a bound once
the value is known to be smooth. Derived here: the smoothness of the value, the statement for
discounted processes and any family of class $C^n$, and item 3, with their proofs. -/
theorem iteratedFDeriv_value_expansion
    (hπ : ∀ x a, ContDiffAt ℝ n (fun θ => (π θ).prob x a) θ₀) {h : ℕ → E → S → ℝ}
    (h1 : ∀ θ, h 1 θ = mrpValue (policyKernel M (π θ₀)) (policyKernel_mem hM (π θ₀)) hγ0 hγ1
      fun x => ∑ a, ((π θ).prob x a - (π θ₀).prob x a) * stochQValue hM hγ0 hγ1 (π θ₀) x a)
    (hs : ∀ k ≥ 1, ∀ θ, h (k + 1) θ = mrpValue (policyKernel M (π θ₀))
      (policyKernel_mem hM (π θ₀)) hγ0 hγ1 fun x => ∑ a, ((π θ).prob x a - (π θ₀).prob x a) *
        (γ * ∑ y, M.prob x a y * h k θ y)) :
    (∀ K x, ContDiffAt ℝ n (fun θ => stochValue M γ hM hγ0 hγ1 (π θ₀) x +
      ∑ k ∈ range K, h (k + 1) θ x) θ₀) ∧
    (∀ K m x, m ≤ K → m ≤ n →
      iteratedFDeriv ℝ m (fun θ => stochValue M γ hM hγ0 hγ1 (π θ₀) x +
        ∑ k ∈ range K, h (k + 1) θ x) θ₀ =
      iteratedFDeriv ℝ m (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x) θ₀) ∧
    ∀ K x, K + 1 ≤ n →
      iteratedFDeriv ℝ (K + 1) (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x -
        (stochValue M γ hM hγ0 hγ1 (π θ₀) x + ∑ k ∈ range K, h (k + 1) θ x)) θ₀ =
      iteratedFDeriv ℝ (K + 1) (fun θ => h (K + 1) θ x) θ₀ := by
  have hV := (contDiffAt_stochValue hM hγ0 hγ1 hπ).1
  have hVK : ∀ K x, ContDiffAt ℝ n (fun θ => stochValue M γ hM hγ0 hγ1 (π θ₀) x +
      ∑ k ∈ range K, h (k + 1) θ x) θ₀ := fun K x =>
    contDiffAt_const.add (ContDiffAt.sum fun k _ => (flat_term hM hγ0 hγ1 hπ h1 hs k x).1)
  have hR : ∀ K x, (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x -
      (stochValue M γ hM hγ0 hγ1 (π θ₀) x + ∑ k ∈ range K, h (k + 1) θ x)) =
      fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x -
        partialSum hM hγ0 hγ1 (π θ₀) (fun k => h k θ) K x := fun K x => by
    funext θ
    simp [partialSum, Finset.sum_apply]
  refine ⟨hVK, fun K m x hmK hmn => ?_, fun K x hK => ?_⟩
  · have h0 := (flat_remainder hM hγ0 hγ1 hπ h1 hs K x).2 m (by omega) hmn
    rw [← hR, show (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x -
        (stochValue M γ hM hγ0 hγ1 (π θ₀) x + ∑ k ∈ range K, h (k + 1) θ x)) =
        (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x) - (fun θ =>
          stochValue M γ hM hγ0 hγ1 (π θ₀) x + ∑ k ∈ range K, h (k + 1) θ x) from rfl,
      iteratedFDeriv_sub_apply ((hV x).of_le (by exact_mod_cast hmn))
        ((hVK K x).of_le (by exact_mod_cast hmn))] at h0
    exact (sub_eq_zero.1 h0).symm
  · have e : (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x -
        (stochValue M γ hM hγ0 hγ1 (π θ₀) x + ∑ k ∈ range K, h (k + 1) θ x)) =
        fun θ => h (K + 1) θ x + (stochValue M γ hM hγ0 hγ1 (π θ) x -
          partialSum hM hγ0 hγ1 (π θ₀) (fun k => h k θ) (K + 1) x) := by
      funext θ
      simp only [partialSum, Pi.add_apply, Finset.sum_apply, sum_range_succ]
      ring
    rw [e, show (fun θ => h (K + 1) θ x + (stochValue M γ hM hγ0 hγ1 (π θ) x -
          partialSum hM hγ0 hγ1 (π θ₀) (fun k => h k θ) (K + 1) x)) =
        (fun θ => h (K + 1) θ x) + (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x -
          partialSum hM hγ0 hγ1 (π θ₀) (fun k => h k θ) (K + 1) x) from rfl,
      iteratedFDeriv_add_apply
      ((flat_term hM hγ0 hγ1 hπ h1 hs K x).1.of_le (by exact_mod_cast hK))
      ((flat_remainder hM hγ0 hγ1 hπ h1 hs (K + 1) x).1.of_le (by exact_mod_cast hK)),
      (flat_remainder hM hγ0 hγ1 hπ h1 hs (K + 1) x).2 (K + 1) (by omega) hK, add_zero]

end Derivatives

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
