/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.LinearBandit.EffectiveDimension
public import CSLibExt.MachineLearning.LinearBandit.EllipticalPotential
import MathlibExt.LinearAlgebra.Matrix.PosSemidefDeterminant

/-!
# Log-determinant bound by the effective dimension

**Question.** In a linear bandit with a diagonal regularizer
$\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$, the regret bounds contain the growth
$\log(\det V_T / \det \Lambda)$ of the Gram matrix
$V_T = \Lambda + \sum_{t=1}^T x_t x_t^{\mathsf T}$ of the actions. When the $\lambda_i$ grow, only
a few directions can be explored within $T$ rounds: can the growth be bounded by the number of such
directions instead of $N$?

**Setting.** For $0 < \lambda_1 \le \dots \le \lambda_N$ and a horizon $T$, the effective dimension
$d$ is the largest $d \in \{1, \dots, N\}$ with $(d - 1)\lambda_d \le T / \log(1 + T/\lambda_1)$
(`effectiveDimension`).

* `log_det_ellipticalGram_le`: for actions with $\lVert x_t \rVert_2 \le 1$,
  $\log(\det V_T / \det \Lambda) \le 2d \log(1 + T/\lambda_1)$.

**Reading.** The bound grows with $d$ rather than with $N$: with $N$ directions of fast growing
$\lambda_i$, $d$ stays small. The bound of `log_det_ellipticalGram_ratio_le`,

$$
\log \frac{\det V_T}{\det V_0} \le N \log \frac{\operatorname{trace} V_0 + T}{N \det(V_0)^{1/N}},
$$

has the factor $N$ instead.

## References

* M. Valko, R. Munos, B. Kveton and T. Kocák, *Spectral bandits for smooth graph functions*,
  ICML 2014.
-/

@[expose] public section

open Finset Real

namespace Cslib.MachineLearning.LinearBandit

variable {N : ℕ}

/-- **For $0 < \lambda_1 \le \dots \le \lambda_N$ and actions of Euclidean norm at most $1$,
$\log(\det V_T / \det \Lambda) \le 2d \log(1 + T/\lambda_1)$, with $d$ the effective dimension.**
Let $N \ge 1$, let $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$ with
$0 < \lambda_1 \le \dots \le \lambda_N$, let $T \ge 0$, and let $d$ be the effective dimension of
$\lambda_1, \dots, \lambda_N$ for the horizon $T$. For vectors $x_1, \dots, x_T \in \mathbb{R}^N$
with $\lVert x_t \rVert_2 \le 1$ for every $t$, the matrix
$V_T = \Lambda + \sum_{t=1}^T x_t x_t^{\mathsf T}$ satisfies

$$
\log \frac{\det V_T}{\det \Lambda} \le 2d \log\Big(1 + \frac{T}{\lambda_1}\Big).
$$

The actions are numbered from $0$ in Lean.

Source: in substance, M. Valko, R. Munos, B. Kveton and T. Kocák, *Spectral bandits for smooth
graph functions*, ICML 2014; the proof is derived here. -/
theorem log_det_ellipticalGram_le [NeZero N] {lam : Fin N → ℝ} (hpos : 0 < lam 0)
    (hmono : Monotone lam) (x : ℕ → Fin N → ℝ) (T : ℕ) (hx : ∀ t < T, x t ⬝ᵥ x t ≤ 1) :
    Real.log ((ellipticalGram (Matrix.diagonal lam) x T).det / (Matrix.diagonal lam).det) ≤
      2 * effectiveDimension lam T * Real.log (1 + T / lam 0) := by
  have hlam : ∀ c, 0 < lam c := fun c ↦ hpos.trans_le (hmono (Fin.zero_le c))
  set V := ellipticalGram (Matrix.diagonal lam) x T with hV
  set s : Fin N → ℝ := fun c ↦ ∑ k ∈ range T, x k c ^ 2 with hs
  have hs0 : ∀ c, 0 ≤ s c := fun c ↦ sum_nonneg fun k _ ↦ sq_nonneg _
  have hsT : ∑ c, s c ≤ T := by
    rw [hs, sum_comm]
    calc ∑ k ∈ range T, ∑ c, x k c ^ 2 ≤ ∑ _k ∈ range T, (1 : ℝ) :=
          sum_le_sum fun k hk ↦ by
            have := hx k (mem_range.1 hk)
            simpa [dotProduct, sq] using this
      _ = T := by simp
  have hdiag : ∀ c, V c c = lam c + s c := fun c ↦ by
    simp [hV, ellipticalGram, Matrix.sum_apply, Matrix.vecMulVec_apply, hs, sq]
  have hΛ : (Matrix.diagonal lam).PosDef := Matrix.posDef_diagonal_iff.2 hlam
  have hVpos : V.PosDef := ellipticalGram_posDef hΛ x T
  have hdet : V.det ≤ ∏ c, (lam c + s c) := by
    have := hVpos.posSemidef.det_le_prod_diag
    simpa [hdiag] using this
  have hdetpos := hVpos.det_pos
  have hΛdet : (Matrix.diagonal lam).det = ∏ c, lam c := Matrix.det_diagonal
  have hprodpos : 0 < ∏ c, lam c := prod_pos fun c _ ↦ hlam c
  have hratio : V.det / (Matrix.diagonal lam).det ≤ ∏ c, (1 + s c / lam c) := by
    rw [hΛdet, div_le_iff₀ hprodpos, ← prod_mul_distrib]
    refine hdet.trans (le_of_eq (prod_congr rfl fun c _ ↦ ?_))
    field_simp [(hlam c).ne']
  have hterm : ∀ c, 0 < 1 + s c / lam c := fun c ↦ by
    have := div_nonneg (hs0 c) (hlam c).le
    linarith
  have hlog : Real.log (V.det / (Matrix.diagonal lam).det) ≤ ∑ c, Real.log (1 + s c / lam c) := by
    rw [← Real.log_prod (fun c _ ↦ (hterm c).ne')]
    exact Real.log_le_log (div_pos hdetpos (hΛdet ▸ hprodpos)) hratio
  refine hlog.trans ?_
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have h0 : ∀ c, s c = 0 := fun c ↦ by simp [hs]
    simp [h0]
  set d := effectiveDimension lam T with hd
  set L := Real.log (1 + T / lam 0) with hLdef
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hL : 0 < L := Real.log_pos (by have := div_pos hTpos hpos; linarith)
  have hdN : d ≤ N := effectiveDimension_le lam T
  rw [← sum_filter_add_sum_filter_not univ (fun c : Fin N ↦ c.val < d)]
  -- the first `d` terms are each at most `L`
  have h1 : ∑ c ∈ univ.filter (fun c : Fin N ↦ c.val < d), Real.log (1 + s c / lam c) ≤
      d * L := by
    have hcard : (univ.filter (fun c : Fin N ↦ c.val < d)).card ≤ d := by
      calc (univ.filter (fun c : Fin N ↦ c.val < d)).card ≤ (range d).card :=
            card_le_card_of_injOn (fun c ↦ c.val) (fun c hi ↦ by
              simpa using (mem_filter.1 hi).2) (fun a _ b _ h ↦ Fin.ext h)
        _ = d := card_range d
    calc ∑ c ∈ univ.filter (fun c : Fin N ↦ c.val < d), Real.log (1 + s c / lam c)
        ≤ ∑ _i ∈ univ.filter (fun c : Fin N ↦ c.val < d), L :=
          sum_le_sum fun c _ ↦ Real.log_le_log (hterm c) (by
            have hsi : s c ≤ T := (single_le_sum (fun j _ ↦ hs0 j) (mem_univ c)).trans hsT
            have : s c / lam c ≤ T / lam 0 :=
              div_le_div₀ hTpos.le hsi hpos (hmono (Fin.zero_le c))
            linarith)
      _ = (univ.filter (fun c : Fin N ↦ c.val < d)).card * L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ d * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hL.le
  -- the later terms add up to at most `T / λ_{d+1} < d L`
  have h2 : ∑ c ∈ univ.filter (fun c : Fin N ↦ ¬ c.val < d), Real.log (1 + s c / lam c) ≤
      d * L := by
    rcases lt_or_eq_of_le hdN with hlt | heq
    · set j : Fin N := ⟨d, hlt⟩ with hj
      have hfail := lt_of_effectiveDimension_le (lam := lam) (T := T) (j := j) le_rfl
      have hlj : 0 < lam j := hlam j
      have hbound : ∀ c ∈ univ.filter (fun c : Fin N ↦ ¬ c.val < d),
          Real.log (1 + s c / lam c) ≤ s c / lam j := fun c hi ↦ by
        have hji : j ≤ c := by
          rw [Fin.le_def]
          exact not_lt.1 (mem_filter.1 hi).2
        calc Real.log (1 + s c / lam c) ≤ 1 + s c / lam c - 1 :=
              Real.log_le_sub_one_of_pos (hterm c)
          _ = s c / lam c := by ring
          _ ≤ s c / lam j := div_le_div_of_nonneg_left (hs0 c) hlj (hmono hji)
      have hsum : ∑ c ∈ univ.filter (fun c : Fin N ↦ ¬ c.val < d), s c / lam j ≤ T / lam j := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ ↦ hs0 c).trans hsT) hlj.le
      have hlast : (T : ℝ) / lam j < d * L := by
        have e : ((j : ℕ) : ℝ) = d := rfl
        rw [e, div_lt_iff₀ hL] at hfail
        rw [div_lt_iff₀ hlj]
        linarith
      exact (sum_le_sum hbound).trans (hsum.trans hlast.le)
    · have hempty : univ.filter (fun c : Fin N ↦ ¬ c.val < d) = ∅ :=
        filter_eq_empty_iff.2 fun c _ ↦ by rw [not_not, heq]; exact c.isLt
      rw [hempty, sum_empty]
      positivity
  linarith

end Cslib.MachineLearning.LinearBandit
