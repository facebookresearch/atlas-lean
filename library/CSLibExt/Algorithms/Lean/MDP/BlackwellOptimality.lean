/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Blackwell optimality: finitely many discount factors change the optimal policies

For a finite MDP with a nonempty finite set of actions, the set of deterministic policies that are
optimal for the discount factor `γ` changes at finitely many values of `γ` in `[0, 1)`, and so it
is constant on an interval `(γ₀, 1)`: there are Blackwell-optimal policies.

## Main statements

* `exists_blackwell_optimal_policies`: the finite set of breakpoints and the Blackwell-optimal
  policies.

## Implementation notes

By Cramer's rule, `det (1 - γ P_σ) V^σ_γ = adj (1 - γ P_σ) r_σ`, where both sides are polynomials
in `γ` evaluated at `γ` (`charMat`, `numer`), and `det (1 - γ P_σ) > 0` on `[0, 1)`. So
`V^σ_γ(s) - V^τ_γ(s)` has the sign of a polynomial in `γ` (`gap`), and the breakpoints are the
roots in `[0, 1)` of the nonzero ones; between them the signs are constant by the intermediate
value theorem. A deterministic policy is optimal exactly when its value dominates the value of
every deterministic policy, since a greedy policy for the optimal value is optimal
(`policyValue_greedy`).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset Polynomial Matrix Simplex Simplex.StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ}

-- The matrix `1 - X P_σ` of a deterministic policy `σ`, with polynomial entries.
private noncomputable def charMat (M : MDP S A ℝ) (σ : S → A) : Matrix S S ℝ[X] :=
  1 - (X : ℝ[X]) • (policyKernel M (ofDet σ)).map C

-- The numerators of the values of `σ` given by Cramer's rule.
private noncomputable def numer (M : MDP S A ℝ) (σ : S → A) : S → ℝ[X] :=
  (charMat M σ).adjugate *ᵥ fun s ↦ C (policyReward M (ofDet σ) s)

-- A polynomial whose sign on `[0, 1)` is that of `V^σ_γ(s) - V^τ_γ(s)`.
private noncomputable def gap (M : MDP S A ℝ) (σ τ : S → A) (s : S) : ℝ[X] :=
  numer M σ s * (charMat M τ).det - numer M τ s * (charMat M σ).det

private theorem mapMatrix_charMat (σ : S → A) (γ : ℝ) :
    (evalRingHom γ).mapMatrix (charMat M σ) = 1 - γ • policyKernel M (ofDet σ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [charMat]
    ring
  · simp [charMat, h]
    ring

private theorem eval_det_charMat (σ : S → A) (γ : ℝ) :
    eval γ (charMat M σ).det = (1 - γ • policyKernel M (ofDet σ)).det := by
  rw [← coe_evalRingHom, RingHom.map_det, mapMatrix_charMat]

/-! ### Degrees -/

omit [Fintype S] in
private theorem charMat_eq (σ : S → A) :
    charMat M σ = (X : ℝ[X]) • (-policyKernel M (ofDet σ)).map C + (1 : Matrix S S ℝ).map C := by
  ext i j : 1
  by_cases h : i = j
  · subst h
    simp [charMat]
    ring
  · simp [charMat, h]

private theorem natDegree_det_charMat_le (σ : S → A) :
    (charMat M σ).det.natDegree ≤ Fintype.card S := by
  rw [charMat_eq]
  exact natDegree_det_X_add_C_le _ _

private theorem natDegree_numer_le (σ : S → A) (s : S) :
    (numer M σ s).natDegree ≤ Fintype.card S := by
  simp only [numer, Matrix.mulVec, dotProduct]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_mul_C_le _ _).trans ?_
  have h : (charMat M σ).updateRow j (Pi.single s 1) =
      (X : ℝ[X]) • ((-policyKernel M (ofDet σ)).updateRow j 0).map C +
        ((1 : Matrix S S ℝ).updateRow j (Pi.single s 1)).map C := by
    ext i k : 1
    by_cases hij : i = j
    · subst hij
      by_cases hk : k = s <;> simp [hk]
    · rw [charMat_eq]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.updateRow_apply,
        hij, ↓reduceIte]
  rw [adjugate_apply, h]
  exact natDegree_det_X_add_C_le _ _

private theorem natDegree_gap_le (σ τ : S → A) (s : S) :
    (gap M σ τ s).natDegree ≤ 2 * Fintype.card S := by
  have h1 := natDegree_numer_le (M := M) σ s
  have h2 := natDegree_numer_le (M := M) τ s
  have h3 := natDegree_det_charMat_le (M := M) σ
  have h4 := natDegree_det_charMat_le (M := M) τ
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (by omega)
  · exact natDegree_mul_le.trans (by omega)

/-! ### Values as rational functions of the discount -/

variable (hM : M.Stochastic)
include hM

-- The value of `σ` solves `(1 - γ P_σ) V = r_σ`.
private theorem mulVec_policyValue {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) :
    (1 - γ • policyKernel M (ofDet σ)) *ᵥ policyValue M γ hM hγ0 hγ1 σ =
      policyReward M (ofDet σ) := by
  rw [← stochValue_ofDet hM hγ0 hγ1 σ]
  funext s
  have h := mrpValue_eq (policyKernel_mem hM (ofDet σ)) hγ0 hγ1 (policyReward M (ofDet σ)) s
  unfold stochValue
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  linarith

private theorem det_ne_zero {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) :
    (1 - γ • policyKernel M (ofDet σ)).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  apply hv0
  have hv' : v = mrpValue (policyKernel M (ofDet σ)) (policyKernel_mem hM _) hγ0 hγ1
      (fun _ ↦ 0) := by
    refine eq_mrpValue _ hγ0 hγ1 fun s ↦ ?_
    have h1 := congrFun hv s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Pi.zero_apply] at h1
    linarith
  rw [hv', mrpValue_const]
  funext s
  simp

-- The determinant `det (1 - γ P_σ)` is positive on `[0, 1)`.
private theorem eval_det_charMat_pos {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) :
    0 < eval γ (charMat M σ).det := by
  have h0 : eval 0 (charMat M σ).det = 1 := by
    rw [eval_det_charMat]
    simp
  by_contra hneg
  rw [not_lt] at hneg
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hγ0 (charMat M σ).det.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (eval γ (charMat M σ).det) (eval 0 (charMat M σ).det) from
      ⟨hneg, by rw [h0]; exact zero_le_one⟩)
  dsimp only at hx0
  rw [eval_det_charMat] at hx0
  exact det_ne_zero hM hx.1 (hx.2.trans_lt hγ1) σ hx0

-- Cramer's rule for the value.
private theorem eval_numer {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) (s : S) :
    eval γ (numer M σ s) = eval γ (charMat M σ).det * policyValue M γ hM hγ0 hγ1 σ s := by
  have h1 : eval γ (numer M σ s) =
      ((1 - γ • policyKernel M (ofDet σ)).adjugate *ᵥ policyReward M (ofDet σ)) s := by
    rw [numer, ← coe_evalRingHom, RingHom.map_mulVec, ← RingHom.mapMatrix_apply,
      RingHom.map_adjugate, mapMatrix_charMat]
    congr 1
    funext s
    simp
  rw [h1, ← mulVec_policyValue hM hγ0 hγ1 σ, mulVec_mulVec, adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, eval_det_charMat]

private theorem le_iff_eval_gap {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ τ : S → A) (s : S) :
    policyValue M γ hM hγ0 hγ1 τ s ≤ policyValue M γ hM hγ0 hγ1 σ s ↔
      0 ≤ eval γ (gap M σ τ s) := by
  have h : eval γ (gap M σ τ s) = eval γ (charMat M σ).det * eval γ (charMat M τ).det *
      (policyValue M γ hM hγ0 hγ1 σ s - policyValue M γ hM hγ0 hγ1 τ s) := by
    simp only [gap, eval_sub, eval_mul, eval_numer hM hγ0 hγ1]
    ring
  rw [h, mul_nonneg_iff_of_pos_left (mul_pos (eval_det_charMat_pos hM hγ0 hγ1 σ)
    (eval_det_charMat_pos hM hγ0 hγ1 τ)), sub_nonneg]

variable [Nonempty A]

omit [DecidableEq S] in
-- A deterministic policy is optimal exactly when it dominates every deterministic policy.
private theorem eq_optimalValue_iff {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) :
    policyValue M γ hM hγ0 hγ1 σ = optimalValue M γ hM hγ0 hγ1 ↔
      ∀ τ s, policyValue M γ hM hγ0 hγ1 τ s ≤ policyValue M γ hM hγ0 hγ1 σ s := by
  constructor
  · intro h τ s
    rw [h]
    exact policyValue_le_optimalValue hM hγ0 hγ1 τ s
  · intro h
    refine le_antisymm (policyValue_le_optimalValue hM hγ0 hγ1 σ) fun s ↦ ?_
    exact (congrFun (policyValue_greedy hM hγ0 hγ1) s).symm.le.trans (h _ s)

omit [DecidableEq S] in
/-- **Finitely many discount factors change the optimal policies; Blackwell optimality.** Let a
Markov decision process have finitely many states, a nonempty finite set $\mathcal{A}$ of actions,
real rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$, nonnegative and with sum $1$
over $s'$. For $0 \le \gamma < 1$ and a
deterministic policy $\sigma$, which plays the action $\sigma(s)$ at the state $s$, let
$V^\sigma_\gamma$ be the value of $\sigma$ with discount $\gamma$, the unique solution of
$V^\sigma_\gamma(s) = r(s, \sigma(s)) + \gamma \sum_{s'} P(s' \mid s, \sigma(s))\,
V^\sigma_\gamma(s')$, let $V^*_\gamma$ be the optimal value, the unique solution of
$V^*_\gamma(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^*_\gamma(s')\bigr)$,
and let $\mathrm{Opt}(\gamma)$ be the set of deterministic policies $\sigma$ with
$V^\sigma_\gamma = V^*_\gamma$. Then there is a set $F \subset [0, 1)$ of at most
$2 |S|^2 |\mathcal{A}|^{2|S|}$ points, where $|S|$ is the number of states and $|\mathcal{A}|$ the
number of actions, such that:

1. for $0 \le \gamma \le \gamma' < 1$: if no point of $F$ lies in $[\gamma, \gamma')$, then
   $\mathrm{Opt}(\gamma) \subseteq \mathrm{Opt}(\gamma')$, and if no point of $F$ lies in
   $(\gamma, \gamma']$, then $\mathrm{Opt}(\gamma') \subseteq \mathrm{Opt}(\gamma)$; so
   $\mathrm{Opt}$ is constant on every interval that avoids $F$, and at a point of $F$ it contains
   the optimal policies of the neighbouring intervals;
2. there are a number $0 \le \gamma_0 < 1$ and a nonempty set $\mathcal{B}$ of deterministic
   policies such that $\mathrm{Opt}(\gamma) = \mathcal{B}$ for every $\gamma$ with
   $\gamma_0 < \gamma < 1$, and the policies of $\mathcal{B}$ are optimal at $\gamma_0$ too: they
   are optimal for all discount factors close enough to $1$, and they are the only ones.

Source: derived here. Background: D. Blackwell, *Discrete Dynamic Programming*, The Annals of
Mathematical Statistics 33(2), 719–726, 1962 (not read; unverified). -/
theorem exists_blackwell_optimal_policies :
    ∃ F : Finset ℝ, (∀ x ∈ F, 0 ≤ x ∧ x < 1) ∧
      F.card ≤ (Fintype.card A ^ Fintype.card S) ^ 2 * Fintype.card S * (2 * Fintype.card S) ∧
      (∀ (γ γ' : ℝ) (h0 : 0 ≤ γ) (hle : γ ≤ γ') (h1 : γ' < 1), (∀ x ∈ F, x ∉ Set.Ico γ γ') →
        ∀ σ : S → A,
          policyValue M γ hM h0 (hle.trans_lt h1) σ = optimalValue M γ hM h0 (hle.trans_lt h1) →
            policyValue M γ' hM (h0.trans hle) h1 σ = optimalValue M γ' hM (h0.trans hle) h1) ∧
      (∀ (γ γ' : ℝ) (h0 : 0 ≤ γ) (hle : γ ≤ γ') (h1 : γ' < 1), (∀ x ∈ F, x ∉ Set.Ioc γ γ') →
        ∀ σ : S → A,
          policyValue M γ' hM (h0.trans hle) h1 σ = optimalValue M γ' hM (h0.trans hle) h1 →
            policyValue M γ hM h0 (hle.trans_lt h1) σ = optimalValue M γ hM h0 (hle.trans_lt h1)) ∧
      ∃ γ₀, ∃ hγ₀ : 0 ≤ γ₀, ∃ hγ₀1 : γ₀ < 1, ∃ B : Finset (S → A), B.Nonempty ∧
        (∀ σ ∈ B, policyValue M γ₀ hM hγ₀ hγ₀1 σ = optimalValue M γ₀ hM hγ₀ hγ₀1) ∧
        ∀ (γ : ℝ) (hγ : γ₀ < γ) (h1 : γ < 1) (σ : S → A), σ ∈ B ↔
          policyValue M γ hM (hγ₀.trans hγ.le) h1 σ =
            optimalValue M γ hM (hγ₀.trans hγ.le) h1 := by
  classical
  set F : Finset ℝ := ((univ : Finset ((S → A) × (S → A) × S)).biUnion fun i ↦
    (gap M i.1 i.2.1 i.2.2).roots.toFinset).filter fun x ↦ 0 ≤ x ∧ x < 1 with hF
  have hFmem : ∀ x ∈ F, 0 ≤ x ∧ x < 1 := fun x hx ↦ (mem_filter.1 hx).2
  -- Each polynomial `gap` has degree at most `2 |S|`, so at most `2 |S|` roots.
  have hcard : F.card ≤
      (Fintype.card A ^ Fintype.card S) ^ 2 * Fintype.card S * (2 * Fintype.card S) := by
    refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum fun i _ ↦ (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (natDegree_gap_le (M := M) i.1 i.2.1 i.2.2))).trans ?_
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, smul_eq_mul]
    exact le_of_eq (by ring)
  -- A polynomial `gap` that is nonnegative at one end of an interval and negative at the other
  -- has a root in between, other than the second end.
  have hmemF : ∀ x σ τ s, 0 ≤ x → x < 1 → gap M σ τ s ≠ 0 → eval x (gap M σ τ s) = 0 → x ∈ F :=
    fun x σ τ s hx0 hx1 hp hx ↦ mem_filter.2 ⟨mem_biUnion.2 ⟨(σ, τ, s), mem_univ _,
      Multiset.mem_toFinset.2 ((mem_roots hp).2 hx)⟩, hx0, hx1⟩
  have hup : ∀ γ γ' : ℝ, 0 ≤ γ → γ ≤ γ' → γ' < 1 → (∀ x ∈ F, x ∉ Set.Ico γ γ') →
      ∀ σ τ s, 0 ≤ eval γ (gap M σ τ s) → 0 ≤ eval γ' (gap M σ τ s) := by
    intro γ γ' h0 hle h1 hF' σ τ s h
    by_contra h'
    rw [not_le] at h'
    have hp : gap M σ τ s ≠ 0 := fun hp ↦ by simp [hp] at h'
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hle
      (gap M σ τ s).continuous.continuousOn ⟨h'.le, h⟩
    dsimp only at hx0
    have hx' : x ≠ γ' := fun e ↦ h'.ne (e ▸ hx0)
    exact hF' x (hmemF x σ τ s (h0.trans hx.1) (hx.2.trans_lt h1) hp hx0)
      ⟨hx.1, lt_of_le_of_ne hx.2 hx'⟩
  have hdown : ∀ γ γ' : ℝ, 0 ≤ γ → γ ≤ γ' → γ' < 1 → (∀ x ∈ F, x ∉ Set.Ioc γ γ') →
      ∀ σ τ s, 0 ≤ eval γ' (gap M σ τ s) → 0 ≤ eval γ (gap M σ τ s) := by
    intro γ γ' h0 hle h1 hF' σ τ s h
    by_contra h'
    rw [not_le] at h'
    have hp : gap M σ τ s ≠ 0 := fun hp ↦ by simp [hp] at h'
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hle
      (gap M σ τ s).continuous.continuousOn ⟨h'.le, h⟩
    dsimp only at hx0
    have hx' : x ≠ γ := fun e ↦ h'.ne (e ▸ hx0)
    exact hF' x (hmemF x σ τ s (h0.trans hx.1) (hx.2.trans_lt h1) hp hx0)
      ⟨lt_of_le_of_ne hx.1 (Ne.symm hx'), hx.2⟩
  have hinc : ∀ (γ γ' : ℝ) (h0 : 0 ≤ γ) (hle : γ ≤ γ') (h1 : γ' < 1),
      (∀ x ∈ F, x ∉ Set.Ico γ γ') → ∀ σ : S → A,
        policyValue M γ hM h0 (hle.trans_lt h1) σ = optimalValue M γ hM h0 (hle.trans_lt h1) →
          policyValue M γ' hM (h0.trans hle) h1 σ = optimalValue M γ' hM (h0.trans hle) h1 := by
    intro γ γ' h0 hle h1 hF' σ hσ
    rw [eq_optimalValue_iff] at hσ ⊢
    intro τ s
    rw [le_iff_eval_gap]
    exact hup γ γ' h0 hle h1 hF' σ τ s ((le_iff_eval_gap hM _ _ σ τ s).1 (hσ τ s))
  have hdec : ∀ (γ γ' : ℝ) (h0 : 0 ≤ γ) (hle : γ ≤ γ') (h1 : γ' < 1),
      (∀ x ∈ F, x ∉ Set.Ioc γ γ') → ∀ σ : S → A,
        policyValue M γ' hM (h0.trans hle) h1 σ = optimalValue M γ' hM (h0.trans hle) h1 →
          policyValue M γ hM h0 (hle.trans_lt h1) σ = optimalValue M γ hM h0 (hle.trans_lt h1) := by
    intro γ γ' h0 hle h1 hF' σ hσ
    rw [eq_optimalValue_iff] at hσ ⊢
    intro τ s
    rw [le_iff_eval_gap]
    exact hdown γ γ' h0 hle h1 hF' σ τ s ((le_iff_eval_gap hM _ _ σ τ s).1 (hσ τ s))
  refine ⟨F, hFmem, hcard, hinc, hdec, ?_⟩
  -- Blackwell optimality: beyond the largest point of `F`.
  have hmax := max'_mem (insert 0 F) (insert_nonempty 0 F)
  set γ₀ := (insert 0 F).max' (insert_nonempty 0 F) with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := le_max' _ _ (mem_insert_self 0 F)
  have hγ₀1 : γ₀ < 1 := by
    rcases mem_insert.1 hmax with h | h
    · rw [h]
      exact zero_lt_one
    · exact (hFmem _ h).2
  have hFle : ∀ x ∈ F, x ≤ γ₀ := fun x hx ↦ le_max' _ _ (mem_insert_of_mem hx)
  have hγ₁ : γ₀ < (γ₀ + 1) / 2 := by linarith
  have hγ₁1 : (γ₀ + 1) / 2 < 1 := by linarith
  refine ⟨γ₀, hγ₀0, hγ₀1, univ.filter fun σ ↦ policyValue M ((γ₀ + 1) / 2) hM
      (hγ₀0.trans hγ₁.le) hγ₁1 σ = optimalValue M ((γ₀ + 1) / 2) hM (hγ₀0.trans hγ₁.le) hγ₁1,
    ⟨greedy M ((γ₀ + 1) / 2) (optimalValue M ((γ₀ + 1) / 2) hM (hγ₀0.trans hγ₁.le) hγ₁1),
      mem_filter.2 ⟨mem_univ _, policyValue_greedy hM _ hγ₁1⟩⟩, fun σ hσ ↦ ?_,
    fun γ hγ h1 σ ↦ ?_⟩
  · exact hdec γ₀ _ hγ₀0 hγ₁.le hγ₁1 (fun x hx hx' ↦ by linarith [hFle x hx, hx'.1]) σ
      (mem_filter.1 hσ).2
  rw [mem_filter, and_iff_right (mem_univ σ)]
  have hno : ∀ γ'', γ₀ < γ'' → ∀ γ''', ∀ x ∈ F, x ∉ Set.Ioc γ'' γ''' ∧ x ∉ Set.Ico γ'' γ''' :=
    fun γ'' hγ'' γ''' x hx ↦ ⟨fun hx' ↦ by linarith [hFle x hx, hx'.1],
      fun hx' ↦ by linarith [hFle x hx, hx'.1]⟩
  rcases le_total γ ((γ₀ + 1) / 2) with h | h
  · exact ⟨hdec γ _ (hγ₀0.trans hγ.le) h hγ₁1 (fun x hx ↦ (hno γ hγ _ x hx).1) σ,
      hinc γ _ (hγ₀0.trans hγ.le) h hγ₁1 (fun x hx ↦ (hno γ hγ _ x hx).2) σ⟩
  · exact ⟨hinc _ γ (hγ₀0.trans hγ₁.le) h h1 (fun x hx ↦ (hno _ hγ₁ _ x hx).2) σ,
      hdec _ γ (hγ₀0.trans hγ₁.le) h h1 (fun x hx ↦ (hno _ hγ₁ _ x hx).1) σ⟩

end Cslib.Algorithms.Lean.MarkovDecision

/-! ### One policy for every discount factor close to one -/

namespace Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [instS : Fintype S] {M : MDP S A ℝ}

/-- **Blackwell optimality.** Let $M$ be a Markov decision process with a finite set of states
$S$, a finite nonempty set of actions $A$ available in every state, real rewards $r(s,a)$ and
nonnegative transition probabilities $P(s,a,t)$ summing to one over $t$. There are a deterministic
stationary policy $\pi : S \to A$ and a threshold $0 \le \gamma_0 < 1$ such that for every
$\gamma_0 < \gamma < 1$ the discounted value of $\pi$ equals the optimal value in every state.
Here the policy value solves $V(s) = r(s,\pi(s)) + \gamma\sum_t P(s,\pi(s),t)V(t)$ and the optimal
value solves $V(s) = \max_a (r(s,a) + \gamma\sum_t P(s,a,t)V(t))$.

Source: derived here. -/
theorem exists_blackwell_optimal_policy [instA : Fintype A] [hA : Nonempty A]
    (hM : M.Stochastic) :
    ∃ (π : S → A) (γ₀ : ℝ) (h₀ : 0 ≤ γ₀), γ₀ < 1 ∧
      ∀ (γ : ℝ) (hγ : γ₀ < γ) (hγ1 : γ < 1),
        policyValue M γ hM (h₀.trans hγ.le) hγ1 π = optimalValue M γ hM (h₀.trans hγ.le) hγ1 := by
  obtain ⟨-, -, -, -, -, γ₀, h₀, h₁, B, ⟨π, hπ⟩, -, hB⟩ := exists_blackwell_optimal_policies hM
  exact ⟨π, γ₀, h₀, h₁, fun γ hγ hγ1 => (hB γ hγ hγ1 π).mp hπ⟩

end Cslib.Algorithms.Lean.MarkovDecision
