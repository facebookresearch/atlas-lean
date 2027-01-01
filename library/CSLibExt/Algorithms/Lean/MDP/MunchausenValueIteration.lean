/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Munchausen value iteration

Munchausen value iteration adds to the reward of soft value iteration, the value iteration of a
finite discounted decision process with entropy regularization, a multiple $\alpha < 1$ of the
scaled logarithm of the current softmax policy. For $0 \le \gamma < 1$, $0 \le \alpha < 1$ and
$\tau > 0$ its iterates $q_k$ converge to a limit $q_\infty$, with $\|q_k - q_\infty\| \le (2k +
1)\max(\alpha, \gamma)^k \|q_0 - q_\infty\|$ in the maximum norm; the softmax policy of $q_\infty$
at temperature $\tau$ equals that of the regularized optimum $q_*$ for the entropy coefficient
$\lambda = (1 - \alpha)\tau$ at temperature $\lambda$, and the action gaps of $q_\infty$ are $1/(1 -
\alpha)$ times those of $q_*$. With errors, an auxiliary sequence follows soft value iteration with
residuals that are multiplied by $\alpha$ at every step, so that the errors are averaged.

## Main statements

* `munchausen_value_iteration`: the fixed point, the geometric rate, the limit of the action gaps
  and the error bound.

## References

* [N. Vieillard, O. Pietquin and M. Geist, *Munchausen Reinforcement Learning*, NeurIPS
  2020][vieillard2020munchausen]
* M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized Markov Decision Processes*, ICML
  2019 (arXiv:1901.11275v2) (not read; unverified).
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### Log-sum-exp -/

-- Log-sum-exp at temperature `τ` moves by at most `c` when every argument moves by at most `c`.
private theorem abs_mul_logSumExp_sub_le [Nonempty A] {τ c : ℝ} (hτ : 0 < τ) {f g : A → ℝ}
    (hfg : ∀ b, |f b - g b| ≤ c) :
    |τ * Real.logSumExp (fun b ↦ f b / τ) - τ * Real.logSumExp (fun b ↦ g b / τ)| ≤ c := by
  have key : ∀ f g : A → ℝ, (∀ b, |f b - g b| ≤ c) →
      τ * Real.logSumExp (fun b ↦ f b / τ) ≤ τ * Real.logSumExp (fun b ↦ g b / τ) + c := by
    intro f g hfg
    have hle : ∑ b, Real.exp (f b / τ) ≤ ∑ b, Real.exp (g b / τ + c / τ) :=
      Finset.sum_le_sum fun b _ ↦ Real.exp_le_exp.2 (by
        have := (abs_le.1 (hfg b)).2
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hτ.le)
    have h2 : Real.logSumExp (fun b ↦ f b / τ) ≤ Real.logSumExp (fun b ↦ g b / τ + c / τ) :=
      Real.log_le_log (Real.sum_exp_pos _) hle
    rw [Real.logSumExp_add_const] at h2
    have := mul_le_mul_of_nonneg_left h2 hτ.le
    rw [mul_add, mul_div_cancel₀ c hτ.ne'] at this
    exact this
  rw [abs_le]
  constructor
  · have := key g f (fun b ↦ by rw [abs_sub_comm]; exact hfg b)
    linarith
  · have := key f g hfg
    linarith

/-! ### Functions of states and actions -/

-- A value of a function is at most its maximum norm.
private theorem abs_apply_le_norm (f : S → A → ℝ) (s : S) (a : A) : |f s a| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (f s) a).trans (norm_le_pi_norm f s)

-- A bound on every value bounds the maximum norm.
private theorem norm_le_of_abs_le {f : S → A → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s a, |f s a| ≤ c) : ‖f‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).2 fun s ↦ (pi_norm_le_iff_of_nonneg hc).2 fun a ↦ by
    rw [Real.norm_eq_abs]
    exact h s a

-- An average of numbers of absolute value at most `c` has absolute value at most `c`.
private theorem abs_sum_mul_le {ι : Type*} [Fintype ι] {w x : ι → ℝ} {c : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hx : ∀ i, |x i| ≤ c) : |∑ i, w i * x i| ≤ c := by
  calc |∑ i, w i * x i| ≤ ∑ i, |w i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * c := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hw0 i)]
        exact mul_le_mul_of_nonneg_left (hx i) (hw0 i)
    _ = c := by rw [← Finset.sum_mul, hw1, one_mul]

-- A map that contracts the maximum norm by `γ < 1` has exactly one fixed point.
private theorem existsUnique_eq_of_norm_sub_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (U : (S → A → ℝ) → S → A → ℝ) (hU : ∀ f g, ‖U f - U g‖ ≤ γ * ‖f - g‖) :
    ∃! Q, U Q = Q := by
  have hK : ContractingWith ⟨γ, hγ0⟩ U :=
    ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun f g ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hU f g⟩
  exact ⟨ContractingWith.fixedPoint U hK, hK.fixedPoint_isFixedPt,
    fun Q hQ ↦ hK.fixedPoint_unique hQ⟩

-- The maximum of a function moves by at most `c` when every value moves by at most `c`.
private theorem abs_sup'_sub_le [Nonempty A] {f g : A → ℝ} {c : ℝ} (h : ∀ b, |f b - g b| ≤ c) :
    |univ.sup' univ_nonempty f - univ.sup' univ_nonempty g| ≤ c := by
  have key : ∀ f g : A → ℝ, (∀ b, |f b - g b| ≤ c) →
      univ.sup' univ_nonempty f ≤ univ.sup' univ_nonempty g + c := by
    intro f g h
    refine Finset.sup'_le _ _ fun b _ ↦ ?_
    have h1 := (abs_le.1 (h b)).2
    have h2 : g b ≤ univ.sup' univ_nonempty g := Finset.le_sup' g (mem_univ b)
    linarith
  rw [abs_le]
  constructor
  · have := key g f fun b ↦ by rw [abs_sub_comm]; exact h b
    linarith
  · have := key f g h
    linarith

/-! ### The operators -/

-- The soft value `t log Σ_b exp(q(s, b)/t)` at temperature `t`.
private noncomputable def softValue (t : ℝ) (q : S → A → ℝ) (s : S) : ℝ :=
  t * Real.logSumExp fun b ↦ q s b / t

-- The Munchausen operator.
private noncomputable def munchOp (r : S → A → ℝ) (P : S → A → S → ℝ) (γ α τ : ℝ)
    (q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  r s a + α * (q s a - softValue τ q s) + γ * ∑ y, P s a y * softValue τ q y

-- The soft Bellman operator at temperature `t`.
private noncomputable def softOp (r : S → A → ℝ) (P : S → A → S → ℝ) (γ t : ℝ)
    (q : S → A → ℝ) (s : S) (a : A) : ℝ :=
  r s a + γ * ∑ y, P s a y * softValue t q y

-- The soft value moves by at most the maximum norm of the change.
private theorem abs_softValue_sub_le [Nonempty A] {t : ℝ} (ht : 0 < t) (q q' : S → A → ℝ)
    (s : S) : |softValue t q s - softValue t q' s| ≤ ‖q - q'‖ :=
  abs_mul_logSumExp_sub_le ht fun b ↦ by
    have := abs_apply_le_norm (q - q') s b
    simpa using this

omit [Fintype S] in
-- Scaling: `softValue (β t) (β q + c) = β softValue t q + c` for `c` depending on the state.
private theorem softValue_affine [Nonempty A] {t β : ℝ} (ht : 0 < t) (hβ : 0 < β)
    (q : S → A → ℝ) (c : S → ℝ) (s : S) :
    softValue (β * t) (fun s a ↦ β * q s a + c s) s = β * softValue t q s + c s := by
  simp only [softValue]
  have e : (fun b ↦ (β * q s b + c s) / (β * t)) = fun b ↦ q s b / t + c s / (β * t) := by
    funext b
    field_simp
  rw [e, Real.logSumExp_add_const]
  field_simp

-- Scaling leaves the softmax unchanged.
private theorem softmax_affine {t β : ℝ} (ht : 0 < t) (hβ : 0 < β) (f : A → ℝ) (c : ℝ) :
    Real.softmax (fun b ↦ (β * f b + c) / (β * t)) = Real.softmax fun b ↦ f b / t := by
  have e : (fun b ↦ (β * f b + c) / (β * t)) = fun b ↦ f b / t + c / (β * t) := by
    funext b
    field_simp
  rw [e]
  funext b
  exact Real.softmax_add_const _ _ b

-- The soft Bellman operator contracts the maximum norm by `γ`.
private theorem norm_softOp_sub_le [Nonempty A] (r : S → A → ℝ) (P : S → A → S → ℝ)
    (hP0 : ∀ s a y, 0 ≤ P s a y) (hP1 : ∀ s a, ∑ y, P s a y = 1) {γ t : ℝ} (hγ0 : 0 ≤ γ)
    (ht : 0 < t) (q q' : S → A → ℝ) :
    ‖softOp r P γ t q - softOp r P γ t q'‖ ≤ γ * ‖q - q'‖ := by
  refine norm_le_of_abs_le (by positivity) fun s a ↦ ?_
  have h1 : |∑ y, P s a y * (softValue t q y - softValue t q' y)| ≤ ‖q - q'‖ :=
    abs_sum_mul_le (hP0 s a) (hP1 s a) fun y ↦ abs_softValue_sub_le ht q q' y
  have e : (softOp r P γ t q - softOp r P γ t q') s a =
      γ * ∑ y, P s a y * (softValue t q y - softValue t q' y) := by
    simp only [Pi.sub_apply, softOp, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e, abs_mul, abs_of_nonneg hγ0]
  exact mul_le_mul_of_nonneg_left h1 hγ0

/-! ### The auxiliary sequence -/

-- With errors: the auxiliary sequence `h` follows soft value iteration at temperature
-- `(1 - α) τ` with residuals that are multiplied by `α` at every step.
private theorem munchausen_errors [Nonempty A] (r : S → A → ℝ) (P : S → A → S → ℝ)
    (hP0 : ∀ s a y, 0 ≤ P s a y) (hP1 : ∀ s a, ∑ y, P s a y = 1) {γ α τ : ℝ} (hγ0 : 0 ≤ γ)
    (hα1 : α < 1) (hτ : 0 < τ) {Q : S → A → ℝ} (hQ : softOp r P γ ((1 - α) * τ) Q = Q)
    (q ε h : ℕ → S → A → ℝ) (hq : ∀ k, q (k + 1) = munchOp r P γ α τ (q k) + ε (k + 1))
    (hh0 : h 0 = Q)
    (hh : ∀ k s a, h (k + 1) s a = (1 - α) * q k s a + α * softValue ((1 - α) * τ) (h k) s) :
    (∀ k s, Real.softmax (fun b ↦ q k s b / τ) =
      Real.softmax fun b ↦ h (k + 1) s b / ((1 - α) * τ)) ∧
    ∀ k, ‖h k - Q‖ ≤ ∑ i ∈ range k, γ ^ (k - 1 - i) *
      ‖(1 - α) • (α ^ i • (q 0 - fun s a ↦ (Q s a - α * softValue ((1 - α) * τ) Q s) / (1 - α)) +
        ∑ j ∈ Icc 1 i, α ^ (i - j) • ε j)‖ := by
  have h1α : 0 < 1 - α := by linarith
  set lam := (1 - α) * τ with hlam
  have hlam0 : 0 < lam := mul_pos h1α hτ
  set T := softOp r P γ lam with hT
  set Qinf : S → A → ℝ := fun s a ↦ (Q s a - α * softValue lam Q s) / (1 - α) with hQinf
  have hhf : ∀ k, h (k + 1) = fun s a ↦ (1 - α) * q k s a + α * softValue lam (h k) s :=
    fun k ↦ funext fun s ↦ funext fun a ↦ hh k s a
  -- the soft value of `h (k + 1)`
  have hLh : ∀ k s, softValue lam (h (k + 1)) s =
      (1 - α) * softValue τ (q k) s + α * softValue lam (h k) s := by
    intro k s
    rw [hhf k, hlam, softValue_affine hτ h1α]
  -- the policies
  have hsm : ∀ k s, Real.softmax (fun b ↦ q k s b / τ) =
      Real.softmax fun b ↦ h (k + 1) s b / lam := by
    intro k s
    have : (fun b ↦ h (k + 1) s b / lam) =
        fun b ↦ ((1 - α) * q k s b + α * softValue lam (h k) s) / ((1 - α) * τ) := by
      funext b
      rw [hh]
    rw [this, softmax_affine hτ h1α]
  -- the residuals
  set d : ℕ → S → A → ℝ := fun k ↦ h (k + 1) - T (h k) with hd
  have hd0 : d 0 = (1 - α) • (q 0 - Qinf) := by
    funext s a
    simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hh, hh0, hQ, hQinf]
    field_simp
    ring
  have hdrec : ∀ k, d (k + 1) = α • d k + (1 - α) • ε (k + 1) := by
    intro k
    funext s a
    simp only [hd, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hh (k + 1), hq k, hh k]
    simp only [Pi.add_apply, munchOp, hT, softOp]
    have e1 : ∑ y, P s a y * softValue lam (h (k + 1)) y =
        (1 - α) * ∑ y, P s a y * softValue τ (q k) y +
          α * ∑ y, P s a y * softValue lam (h k) y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hLh k y]
      ring
    rw [e1, hLh k s]
    ring
  have hdk : ∀ k, d k = (1 - α) • (α ^ k • (q 0 - Qinf) + ∑ j ∈ Icc 1 k, α ^ (k - j) • ε j) := by
    intro k
    induction k with
    | zero => simp [hd0]
    | succ k ih =>
      rw [hdrec, ih, Finset.sum_Icc_succ_top (by omega)]
      have e2 : ∑ j ∈ Icc 1 k, α ^ (k + 1 - j) • ε j = α • ∑ j ∈ Icc 1 k, α ^ (k - j) • ε j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [smul_smul, ← pow_succ']
        congr 2
        have := (Finset.mem_Icc.1 hj).2
        omega
      rw [e2, Nat.sub_self, pow_zero, one_smul, pow_succ']
      module
  -- the distance to the fixed point
  have hTlip := norm_softOp_sub_le r P hP0 hP1 hγ0 hlam0
  have he : ∀ k, ‖h (k + 1) - Q‖ ≤ γ * ‖h k - Q‖ + ‖d k‖ := by
    intro k
    have e3 : h (k + 1) - Q = (T (h k) - T Q) + d k := by
      rw [hQ]
      simp only [hd]
      abel
    rw [e3]
    exact (norm_add_le _ _).trans (by linarith [hTlip (h k) Q])
  have hsum : ∀ k, ‖h k - Q‖ ≤ ∑ i ∈ range k, γ ^ (k - 1 - i) * ‖d i‖ := by
    intro k
    induction k with
    | zero => simp [hh0]
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have e4 : ∑ i ∈ range k, γ ^ (k - i) * ‖d i‖ =
          γ * ∑ i ∈ range k, γ ^ (k - 1 - i) * ‖d i‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have := Finset.mem_range.1 hi
        rw [← mul_assoc, ← pow_succ']
        congr 2
        omega
      rw [e4]
      have := mul_le_mul_of_nonneg_left ih hγ0
      linarith [he k]
  exact ⟨hsm, fun k ↦ (hsum k).trans_eq (Finset.sum_congr rfl fun i _ ↦ by rw [hdk i])⟩

-- Without errors: the distance of the iterates to the fixed point.
private theorem norm_iterate_sub_le [Nonempty A] (r : S → A → ℝ) (P : S → A → S → ℝ)
    (hP0 : ∀ s a y, 0 ≤ P s a y) (hP1 : ∀ s a, ∑ y, P s a y = 1) {γ α τ : ℝ} (hγ0 : 0 ≤ γ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hτ : 0 < τ) {Q : S → A → ℝ}
    (hQ : softOp r P γ ((1 - α) * τ) Q = Q) (q₀ : S → A → ℝ) (k : ℕ) :
    ‖(munchOp r P γ α τ)^[k] q₀ - fun s a ↦ (Q s a - α * softValue ((1 - α) * τ) Q s) / (1 - α)‖ ≤
      (∑ i ∈ range (k + 1), α ^ i * γ ^ (k - i) + α * ∑ i ∈ range k, α ^ i * γ ^ (k - 1 - i)) *
        ‖q₀ - fun s a ↦ (Q s a - α * softValue ((1 - α) * τ) Q s) / (1 - α)‖ := by
  have h1α : 0 < 1 - α := by linarith
  set lam := (1 - α) * τ with hlam
  have hlam0 : 0 < lam := mul_pos h1α hτ
  set Qinf : S → A → ℝ := fun s a ↦ (Q s a - α * softValue lam Q s) / (1 - α) with hQinf
  set M := munchOp r P γ α τ with hM
  set q : ℕ → S → A → ℝ := fun k ↦ M^[k] q₀ with hqdef
  let h : ℕ → S → A → ℝ := fun k ↦
    Nat.rec Q (fun k g s a ↦ (1 - α) * q k s a + α * softValue lam g s) k
  have hq : ∀ k, q (k + 1) = M (q k) + (fun _ : ℕ ↦ (0 : S → A → ℝ)) (k + 1) := by
    intro k
    simp only [hqdef, Function.iterate_succ_apply', add_zero]
  obtain ⟨-, hb⟩ := munchausen_errors r P hP0 hP1 hγ0 hα1 hτ hQ q (fun _ ↦ 0) h hq rfl
    fun k s a ↦ rfl
  set D := ‖q₀ - Qinf‖ with hD
  set Sk : ℕ → ℝ := fun k ↦ ∑ i ∈ range k, α ^ i * γ ^ (k - 1 - i) with hSk
  have hhk : ∀ k, ‖h k - Q‖ ≤ (1 - α) * Sk k * D := by
    intro k
    refine (hb k).trans_eq ?_
    simp only [smul_zero, Finset.sum_const_zero, add_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos h1α, abs_of_nonneg (pow_nonneg hα0 _), hSk, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change γ ^ (k - 1 - i) * ((1 - α) * (α ^ i * ‖q 0 - Qinf‖)) = _
    rw [hD]
    simp only [hqdef, Function.iterate_zero, id]
    ring
  have hpt : ∀ s a, |q k s a - Qinf s a| ≤ (Sk (k + 1) + α * Sk k) * D := by
    intro s a
    have e : q k s a - Qinf s a = ((h (k + 1) s a - Q s a) -
        α * (softValue lam (h k) s - softValue lam Q s)) / (1 - α) := by
      change q k s a - Qinf s a = (((1 - α) * q k s a + α * softValue lam (h k) s - Q s a) -
        α * (softValue lam (h k) s - softValue lam Q s)) / (1 - α)
      simp only [hQinf]
      field_simp
      ring
    have h1 : |h (k + 1) s a - Q s a| ≤ (1 - α) * Sk (k + 1) * D :=
      (abs_apply_le_norm (h (k + 1) - Q) s a).trans (hhk (k + 1))
    have h2 : |softValue lam (h k) s - softValue lam Q s| ≤ (1 - α) * Sk k * D :=
      (abs_softValue_sub_le hlam0 (h k) Q s).trans (hhk k)
    rw [e, abs_div, abs_of_pos h1α, div_le_iff₀ h1α]
    calc |h (k + 1) s a - Q s a - α * (softValue lam (h k) s - softValue lam Q s)|
        ≤ |h (k + 1) s a - Q s a| + α * |softValue lam (h k) s - softValue lam Q s| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hα0]
      _ ≤ (1 - α) * Sk (k + 1) * D + α * ((1 - α) * Sk k * D) := by
          gcongr
      _ = (Sk (k + 1) + α * Sk k) * D * (1 - α) := by ring
  have hS1 : Sk (k + 1) = ∑ i ∈ range (k + 1), α ^ i * γ ^ (k - i) := by
    simp only [hSk, Nat.add_sub_cancel]
  rw [← hS1]
  have hSD : 0 ≤ (Sk (k + 1) + α * Sk k) * D := by
    have : 0 ≤ Sk (k + 1) + α * Sk k := by
      simp only [hSk]
      positivity
    positivity
  exact norm_le_of_abs_le hSD hpt

-- The rate: `Σ_{i ≤ k} α^i γ^(k - i) + α Σ_{i < k} α^i γ^(k - 1 - i) ≤ (2k + 1) max(α, γ)^k`.
private theorem sum_add_mul_sum_le {γ α : ℝ} (hγ0 : 0 ≤ γ) (hα0 : 0 ≤ α) (k : ℕ) :
    ∑ i ∈ range (k + 1), α ^ i * γ ^ (k - i) + α * ∑ i ∈ range k, α ^ i * γ ^ (k - 1 - i) ≤
      (2 * k + 1) * max α γ ^ k := by
  set m := max α γ with hm
  have hαm : α ≤ m := le_max_left _ _
  have hγm : γ ≤ m := le_max_right _ _
  have h1 : ∑ i ∈ range (k + 1), α ^ i * γ ^ (k - i) ≤ ∑ i ∈ range (k + 1), m ^ k := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    calc α ^ i * γ ^ (k - i) ≤ m ^ i * m ^ (k - i) :=
          mul_le_mul (pow_le_pow_left₀ hα0 hαm i) (pow_le_pow_left₀ hγ0 hγm _)
            (pow_nonneg hγ0 _) (pow_nonneg (hα0.trans hαm) _)
      _ = m ^ k := by rw [← pow_add, Nat.add_sub_cancel' hik]
  have h2 : α * ∑ i ∈ range k, α ^ i * γ ^ (k - 1 - i) ≤ ∑ i ∈ range k, m ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.1 hi
    calc α * (α ^ i * γ ^ (k - 1 - i)) = α ^ (i + 1) * γ ^ (k - 1 - i) := by ring
      _ ≤ m ^ (i + 1) * m ^ (k - 1 - i) :=
          mul_le_mul (pow_le_pow_left₀ hα0 hαm _) (pow_le_pow_left₀ hγ0 hγm _)
            (pow_nonneg hγ0 _) (pow_nonneg (hα0.trans hαm) _)
      _ = m ^ k := by
          rw [← pow_add]
          congr 1
          omega
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h2
  push_cast at h1
  linarith

/-! ### The theorem -/

/-- **For a finite discounted decision process with discount $0 \le \gamma < 1$, Munchausen value
iteration with coefficient $0 \le \alpha < 1$ and temperature $\tau > 0$ converges, and its limit
has $1/(1 - \alpha)$ times the action gaps of the optimum regularized by the entropy with
coefficient $(1 - \alpha)\tau$.** Let $S$ and $A$ be finite sets, $A$ nonempty, with rewards $r(s,
a)$ and transition probabilities $P(y \mid s, a)$, and let $0 \le \gamma < 1$, $0 \le \alpha < 1$,
$\tau > 0$ and $\lambda = (1 - \alpha)\tau$. Norms of functions of states and actions are maximum
norms. For a temperature $t > 0$ and a function $q$ of states and actions, $L_t(q)(s) = t \log
\sum_b e^{q(s, b)/t}$ is the soft value of $q$ at $s$, and $\sigma_t(q)(\cdot \mid s)$, the softmax
of $q(s, \cdot)/t$, is its softmax policy. The Munchausen operator adds $\alpha$ times the scaled
log-policy $\tau \log \sigma_\tau(q)(a \mid s) = q(s, a) - L_\tau(q)(s)$ to the reward of soft value
iteration at temperature $\tau$: $$M q(s, a) = r(s, a) + \alpha\big(q(s, a) - L_\tau(q)(s)\big) {} +
\gamma \sum_y P(y \mid s, a) L_\tau(q)(y),$$ and $T q(s, a) = r(s, a) + \gamma \sum_y P(y \mid s, a)
L_\lambda(q)(y)$ is the soft Bellman operator at temperature $\lambda$.

1. $T$ has exactly one fixed point $q_*$. Let
   $q_\infty = (q_* - \alpha L_\lambda(q_*))/(1 - \alpha)$.
2. $M q_\infty = q_\infty$, every fixed point of $M$ equals $q_\infty$, and
   $\sigma_\tau(q_\infty) = \sigma_\lambda(q_*)$.
3. For every $q_0$ and $k$, $\|M^k q_0 - q_\infty\| \le c_k \|q_0 - q_\infty\|$ with
   $c_k = \sum_{i=0}^{k} \alpha^i \gamma^{k-i} + \alpha \sum_{i=0}^{k-1} \alpha^i \gamma^{k-1-i}
   \le (2k + 1)\max(\alpha, \gamma)^k$.
4. For all $s$ and $a$, $\max_b q_\infty(s, b) - q_\infty(s, a) =
   (\max_b q_*(s, b) - q_*(s, a))/(1 - \alpha)$, and the action gaps
   $\max_b M^k q_0(s, b) - M^k q_0(s, a)$ tend to this value for every $q_0$.
5. With errors, $q_{k+1} = M q_k + \varepsilon_{k+1}$, let $h_0 = q_*$ and
   $h_{k+1} = (1 - \alpha) q_k + \alpha L_\lambda(h_k)$. Then
   $\sigma_\tau(q_k) = \sigma_\lambda(h_{k+1})$ and
   $\|h_k - q_*\| \le \sum_{i=0}^{k-1} \gamma^{k-1-i} \big\|(1 - \alpha)\big(\alpha^i
   (q_0 - q_\infty) + \sum_{j=1}^{i} \alpha^{i-j} \varepsilon_j\big)\big\|$: the errors are
   averaged with the weights $(1 - \alpha)\alpha^{i-j}$ before their norm is taken.

For $\alpha = 0$, $M$ is soft value iteration at temperature $\tau$ and $q_\infty = q_*$. The case
$\alpha = 1$ is excluded.

Source: [N. Vieillard, O. Pietquin and M. Geist, *Munchausen Reinforcement Learning*, NeurIPS
2020][vieillard2020munchausen], who introduce the iteration and show that $q_k - \alpha\tau \log
\sigma_\tau(q_{k-1})$ follows the value iteration regularized by the Kullback–Leibler divergence to
the previous policy, with coefficient $\alpha\tau$, and by the entropy, with coefficient $\lambda$.
From results on that iteration they deduce bounds with averaged errors for the values of the
policies, the limit of $q_k$ without errors, and item 4 with the factor $(1 + \alpha)/(1 - \alpha)$.
Up to a function of the state their limit is $q_* + (\alpha/(1 - \alpha)) q_* = q_*/(1 - \alpha)$,
so the factor is $1/(1 - \alpha)$. Item 1 also follows from the existence and uniqueness of the
fixed point of the soft Bellman operator on state values with a reference policy, applied with the
uniform reference policy and the rewards $r + \lambda \log |A|$, through $V = L_\lambda(q)$ and $q =
r + \gamma P V$ (not formalized): M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized
Markov Decision Processes*, ICML 2019 (arXiv:1901.11275v2), Proposition 2 (iii) and Definition 3
(not read; unverified), for the Kullback–Leibler regularizer $\lambda\,\mathrm{KL}(\cdot \,\|\,
\pi_{\mathrm{ref}}(\cdot \mid s))$ with $\pi_{\mathrm{ref}}(\cdot \mid s)$ of full support. Derived
here, with their proofs: the rate, the uniqueness in item 2, and the sequence $h_k$ with its error
bound. -/
theorem munchausen_value_iteration [Nonempty A] (r : S → A → ℝ) (P : S → A → S → ℝ)
    (hP0 : ∀ s a y, 0 ≤ P s a y) (hP1 : ∀ s a, ∑ y, P s a y = 1) {γ α τ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hα0 : 0 ≤ α) (hα1 : α < 1) (hτ : 0 < τ) :
    let lam := (1 - α) * τ
    let L : ℝ → (S → A → ℝ) → S → ℝ := fun t q s ↦ t * Real.logSumExp fun b ↦ q s b / t
    let M : (S → A → ℝ) → S → A → ℝ := fun q s a ↦
      r s a + α * (q s a - L τ q s) + γ * ∑ y, P s a y * L τ q y
    let T : (S → A → ℝ) → S → A → ℝ := fun q s a ↦ r s a + γ * ∑ y, P s a y * L lam q y
    (∃! Q, T Q = Q) ∧ ∀ Q, T Q = Q →
      let Qinf : S → A → ℝ := fun s a ↦ (Q s a - α * L lam Q s) / (1 - α)
      (M Qinf = Qinf ∧ (∀ q, M q = q → q = Qinf) ∧
        ∀ s, Real.softmax (fun b ↦ Qinf s b / τ) = Real.softmax fun b ↦ Q s b / lam) ∧
      (∀ q₀ k, ‖M^[k] q₀ - Qinf‖ ≤ (∑ i ∈ range (k + 1), α ^ i * γ ^ (k - i) +
          α * ∑ i ∈ range k, α ^ i * γ ^ (k - 1 - i)) * ‖q₀ - Qinf‖ ∧
        ∑ i ∈ range (k + 1), α ^ i * γ ^ (k - i) + α * ∑ i ∈ range k, α ^ i * γ ^ (k - 1 - i) ≤
          (2 * k + 1) * max α γ ^ k) ∧
      (∀ s a, univ.sup' univ_nonempty (Qinf s) - Qinf s a =
          (univ.sup' univ_nonempty (Q s) - Q s a) / (1 - α)) ∧
      (∀ q₀ s a, Tendsto (fun k ↦ univ.sup' univ_nonempty ((M^[k] q₀) s) - (M^[k] q₀) s a)
          atTop (𝓝 ((univ.sup' univ_nonempty (Q s) - Q s a) / (1 - α)))) ∧
      ∀ q ε h : ℕ → S → A → ℝ, (∀ k, q (k + 1) = M (q k) + ε (k + 1)) → h 0 = Q →
        (∀ k s a, h (k + 1) s a = (1 - α) * q k s a + α * L lam (h k) s) →
        (∀ k s, Real.softmax (fun b ↦ q k s b / τ) =
          Real.softmax fun b ↦ h (k + 1) s b / lam) ∧
        ∀ k, ‖h k - Q‖ ≤ ∑ i ∈ range k, γ ^ (k - 1 - i) *
          ‖(1 - α) • (α ^ i • (q 0 - Qinf) + ∑ j ∈ Icc 1 i, α ^ (i - j) • ε j)‖ := by
  intro lam L M T
  have h1α : 0 < 1 - α := by linarith
  have hlam0 : 0 < lam := mul_pos h1α hτ
  refine ⟨existsUnique_eq_of_norm_sub_le hγ0 hγ1 T (norm_softOp_sub_le r P hP0 hP1 hγ0 hlam0),
    fun Q hQ ↦ ?_⟩
  intro Qinf
  have hQinf : Qinf = fun s a ↦ (Q s a - α * softValue lam Q s) / (1 - α) := rfl
  -- the soft value of the limit
  have hLinf : ∀ s, softValue τ Qinf s = softValue lam Q s := by
    intro s
    have hQe : Q = fun s a ↦ (1 - α) * Qinf s a + α * softValue lam Q s := by
      funext s a
      simp only [hQinf]
      field_simp
      ring
    have := softValue_affine hτ h1α Qinf (fun s ↦ α * softValue lam Q s) s
    rw [← hQe] at this
    have h2 : (1 - α) * softValue τ Qinf s = (1 - α) * softValue lam Q s := by linarith
    exact (mul_left_cancel₀ h1α.ne' h2)
  have hfix : M Qinf = Qinf := by
    funext s a
    have hQsa : r s a + γ * ∑ y, P s a y * softValue lam Q y = Q s a :=
      congrFun (congrFun hQ s) a
    have hQi : (1 - α) * Qinf s a = Q s a - α * softValue lam Q s := by
      simp only [hQinf]
      field_simp
    change r s a + α * (Qinf s a - softValue τ Qinf s) +
      γ * ∑ y, P s a y * softValue τ Qinf y = Qinf s a
    simp only [hLinf]
    linarith
  -- the iterates
  have hit : ∀ q₀ k, ‖M^[k] q₀ - Qinf‖ ≤ (∑ i ∈ range (k + 1), α ^ i * γ ^ (k - i) +
      α * ∑ i ∈ range k, α ^ i * γ ^ (k - 1 - i)) * ‖q₀ - Qinf‖ :=
    fun q₀ k ↦ norm_iterate_sub_le r P hP0 hP1 hγ0 hα0 hα1 hτ hQ q₀ k
  set m := max α γ with hm
  have hm0 : 0 ≤ m := hα0.trans (le_max_left _ _)
  have hm1 : m < 1 := max_lt hα1 hγ1
  have hrate : ∀ q₀ k, ‖M^[k] q₀ - Qinf‖ ≤ (2 * k + 1) * m ^ k * ‖q₀ - Qinf‖ := fun q₀ k ↦
    (hit q₀ k).trans (mul_le_mul_of_nonneg_right (sum_add_mul_sum_le hγ0 hα0 k) (norm_nonneg _))
  have htend : ∀ c : ℝ, Tendsto (fun k : ℕ ↦ (2 * k + 1) * m ^ k * c) atTop (𝓝 0) := by
    intro c
    have h1 := tendsto_self_mul_const_pow_of_lt_one hm0 hm1
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm1
    have h3 := ((h1.const_mul 2).add h2).mul_const c
    simp only [mul_zero, add_zero, zero_mul] at h3
    refine h3.congr fun k ↦ ?_
    ring
  -- uniqueness
  have huniq : ∀ q, M q = q → q = Qinf := by
    intro q hq
    have hle : ∀ k : ℕ, ‖q - Qinf‖ ≤ (2 * k + 1) * m ^ k * ‖q - Qinf‖ := fun k ↦ by
      have := hrate q k
      rwa [Function.iterate_fixed hq] at this
    have h0 : ‖q - Qinf‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds (htend _) hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  -- the policy of the limit
  have hpol : ∀ s, Real.softmax (fun b ↦ Qinf s b / τ) = Real.softmax fun b ↦ Q s b / lam := by
    intro s
    have e : (fun b ↦ Qinf s b / τ) =
        fun b ↦ Q s b / lam + (-(α * softValue lam Q s) / lam) := by
      funext b
      simp only [hQinf]
      field_simp
      ring
    rw [e]
    funext b
    exact Real.softmax_add_const _ _ b
  -- the gaps of the limit
  have hgap : ∀ s a, univ.sup' univ_nonempty (Qinf s) - Qinf s a =
      (univ.sup' univ_nonempty (Q s) - Q s a) / (1 - α) := by
    intro s a
    set c := α * softValue lam Q s
    have hsup : univ.sup' univ_nonempty (Qinf s) =
        (univ.sup' univ_nonempty (Q s) - c) / (1 - α) := by
      refine le_antisymm (Finset.sup'_le _ _ fun b _ ↦ ?_) ?_
      · change (Q s b - c) / (1 - α) ≤ _
        gcongr
        exact Finset.le_sup' (Q s) (mem_univ b)
      · obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup' univ_nonempty (Q s)
        rw [hb]
        exact Finset.le_sup' (Qinf s) (mem_univ b)
    rw [hsup]
    change _ - (Q s a - c) / (1 - α) = _
    field_simp
    ring
  -- the gaps of the iterates
  have hgapt : ∀ q₀ s a, Tendsto (fun k ↦ univ.sup' univ_nonempty ((M^[k] q₀) s) - (M^[k] q₀) s a)
      atTop (𝓝 ((univ.sup' univ_nonempty (Q s) - Q s a) / (1 - α))) := by
    intro q₀ s a
    rw [← hgap s a, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using (htend ‖q₀ - Qinf‖).const_mul 2)
    have h1 := abs_sup'_sub_le (f := (M^[k] q₀) s) (g := Qinf s)
      (c := ‖M^[k] q₀ - Qinf‖) fun b ↦ by
        have := abs_apply_le_norm (M^[k] q₀ - Qinf) s b
        simpa using this
    have h2 : |(M^[k] q₀) s a - Qinf s a| ≤ ‖M^[k] q₀ - Qinf‖ := by
      have := abs_apply_le_norm (M^[k] q₀ - Qinf) s a
      simpa using this
    have h3 := hrate q₀ k
    rw [Real.norm_eq_abs]
    calc |univ.sup' univ_nonempty ((M^[k] q₀) s) - (M^[k] q₀) s a -
          (univ.sup' univ_nonempty (Qinf s) - Qinf s a)|
        ≤ |univ.sup' univ_nonempty ((M^[k] q₀) s) - univ.sup' univ_nonempty (Qinf s)| +
          |(M^[k] q₀) s a - Qinf s a| := by
          rw [show univ.sup' univ_nonempty ((M^[k] q₀) s) - (M^[k] q₀) s a -
            (univ.sup' univ_nonempty (Qinf s) - Qinf s a) =
            (univ.sup' univ_nonempty ((M^[k] q₀) s) - univ.sup' univ_nonempty (Qinf s)) -
              ((M^[k] q₀) s a - Qinf s a) by ring]
          exact abs_sub _ _
      _ ≤ 2 * ((2 * k + 1) * m ^ k * ‖q₀ - Qinf‖) := by linarith
  refine ⟨⟨hfix, huniq, hpol⟩, fun q₀ k ↦ ⟨hit q₀ k, sum_add_mul_sum_le hγ0 hα0 k⟩, hgap, hgapt,
    fun q ε h hq hh0 hh ↦ ?_⟩
  exact munchausen_errors r P hP0 hP1 hγ0 hα1 hτ hQ q ε h hq hh0 hh

end Cslib.Algorithms.Lean.MarkovDecision
