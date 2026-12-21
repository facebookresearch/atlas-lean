/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Order.Filter.Extr
import MathlibExt.Analysis.Convex.StrongConvexMinimizer

/-!
# Optimistic follow the regularized leader

Optimistic follow-the-regularized-leader with the previous loss as its prediction plays, in round
`t + 1`, a minimizer over a set `K` of `η ⟨L_t + ℓ_t, y⟩ + R(y)`, where `L_t` is the sum of the
linear losses of rounds `1, …, t`, `ℓ_t` the loss of round `t` (`ℓ_0` is the first prediction)
and `R` a regularizer (`IsOptimisticFTRLRun`). Suppose that `η > 0`, that `R` is `1`-strongly
convex on `K` for a norm, and that every continuous linear perturbation `c + R` attains its
minimum on `K`, which is what makes the algorithm defined against every loss sequence. Then its
regret against every comparator `u ∈ K` over rounds `1, …, T` is at most
`(R(u) - R(x₀)) / η + η ∑ ‖ℓ_t - ℓ_{t-1}‖²_* - (1 / (4η)) ∑ ‖x_t - x_{t-1}‖²`
(`regret_le`), the dual norm `‖·‖_*` being the operator norm of a linear loss. Item 1 of
`Cslib.GameTheory.OptimisticHedgeRVU.rvu_optimisticFTRL_optimisticHedge` is the documented
statement of this bound.

## Implementation notes

* `regret_le` follows Syrgkanis, Agarwal, Luo and Schapire, Appendix C. The comparison iterates
  `g_t`, minimizers of `η ⟨L_t, y⟩ + R(y)`, see the loss of their own round. An induction on `T`,
  using the quadratic growth of the strongly convex objectives at their minimizers
  (`add_sq_le_of_isMinOn`) three times per round, bounds the regret by the regularizer gap, the sum
  of `⟨ℓ_t - ℓ_{t-1}, x_t - g_t⟩` and minus `(1 / (2η)) ∑ (‖x_t - g_t‖² + ‖x_t - g_{t-1}‖²)`.
  Comparing the objectives of `x_t` and `g_t` bounds each inner product by `η ‖ℓ_t - ℓ_{t-1}‖²_*`,
  and `‖x_t - x_{t-1}‖² ≤ 2 ‖x_t - g_{t-1}‖² + 2 ‖x_{t-1} - g_{t-1}‖²` turns the negative terms into
  movement terms. The comparison iterates exist because every continuous linear perturbation of
  `R` attains its minimum on `K`.

## References

* V. Syrgkanis, A. Agarwal, H. Luo and R. E. Schapire, *Fast Convergence of Regularized Learning
  in Games*, NeurIPS 2015, arXiv:1507.00407v5, Proposition 7, Theorem 19 and Lemma 20.
-/

@[expose] public section

namespace Cslib.MachineLearning.OptimisticFollowTheRegularizedLeader

open Finset MathlibExt.Analysis.Convex.StrongConvexMinimizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Optimistic follow-the-regularized-leader run.** For a set $K$ in a real normed space $E$, a
regularizer $R : E \to \mathbb{R}$, a step size $\eta$ and continuous linear losses
$\ell_t : E \to \mathbb{R}$, the sequence $x$ is a run of optimistic follow the regularized leader
with the previous loss as its prediction when $x_0 \in K$ minimizes $R$ over $K$ and, for every
$t$, the play $x_{t+1}$ of round $t + 1$ lies in $K$ and minimizes
$y \mapsto \eta \bigl(\sum_{s=1}^{t} \ell_s(y) + \ell_t(y)\bigr) + R(y)$ over $K$: the losses
$\ell_1, \dots, \ell_t$ of the rounds played so far, plus the loss $\ell_t$ of the last round as
the prediction of the next ($\ell_0$ is the prediction for round $1$).

Source: introduced here, for the optimistic follow the regularized leader with recency bias of
V. Syrgkanis, A. Agarwal, H. Luo and R. E. Schapire, *Fast Convergence of Regularized Learning in
Games*, NeurIPS 2015, arXiv:1507.00407v5, §3.1.2, which is stated there on the simplex for
utilities, from $w^0 = \operatorname{argmin} R$. -/
def IsOptimisticFTRLRun (K : Set E) (R : E → ℝ) (η : ℝ) (ℓ : ℕ → E →L[ℝ] ℝ) (x : ℕ → E) :
    Prop :=
  (x 0 ∈ K ∧ IsMinOn R K (x 0)) ∧
    ∀ t, x (t + 1) ∈ K ∧
      IsMinOn (fun y => η * (∑ s ∈ range t, ℓ (s + 1) y + ℓ t y) + R y) K (x (t + 1))

variable {K : Set E} {R : E → ℝ}

private theorem strongConvexOn_add_linear (hR : StrongConvexOn K 1 R) (c : E →L[ℝ] ℝ) :
    StrongConvexOn K 1 (fun y => c y + R y) := by
  have hc : ConvexOn ℝ K (fun y => c y) :=
    ⟨hR.1, fun y _ z _ a b _ _ _ => by simp [smul_eq_mul]⟩
  have h := strongConvexOn_add_convexOn hR hc
  have he : R + (fun y => c y) = fun y => c y + R y := by
    funext y
    simp only [Pi.add_apply]
    ring
  rwa [he] at h

-- The cumulative loss of rounds `1, …, t`.
private noncomputable def cum (ℓ : ℕ → E →L[ℝ] ℝ) (t : ℕ) : E →L[ℝ] ℝ :=
  ∑ s ∈ range t, ℓ (s + 1)

private theorem cum_apply (ℓ : ℕ → E →L[ℝ] ℝ) (t : ℕ) (y : E) :
    cum ℓ t y = ∑ s ∈ range t, ℓ (s + 1) y := by
  simp [cum]

private theorem cum_succ_apply (ℓ : ℕ → E →L[ℝ] ℝ) (t : ℕ) (y : E) :
    cum ℓ (t + 1) y = cum ℓ t y + ℓ (t + 1) y := by
  simp [cum_apply, sum_range_succ]

-- Regret of optimistic follow the regularized leader.
theorem regret_le (hR : StrongConvexOn K 1 R)
    (hmin : ∀ c : E →L[ℝ] ℝ, ∃ y ∈ K, IsMinOn (fun z => c z + R z) K y) {η : ℝ}
    (hη : 0 < η) {ℓ : ℕ → E →L[ℝ] ℝ} {x : ℕ → E}
    (hx : IsOptimisticFTRLRun K R η ℓ x) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ range T, ℓ (t + 1) (x (t + 1) - u) ≤
      (R u - R (x 0)) / η + η * ∑ t ∈ range T, ‖ℓ (t + 1) - ℓ t‖ ^ 2 -
        1 / (4 * η) * ∑ t ∈ range T, ‖x (t + 1) - x t‖ ^ 2 := by
  obtain ⟨⟨hx0K, hx0min⟩, hxs⟩ := hx
  -- the objectives and their strong convexity
  set G : ℕ → E → ℝ := fun t y => η * cum ℓ t y + R y with hG
  set X : ℕ → E → ℝ := fun t y => η * (cum ℓ t y + ℓ t y) + R y with hX
  have hGsc : ∀ t, StrongConvexOn K 1 (G t) := fun t => by
    have := strongConvexOn_add_linear hR (η • cum ℓ t)
    simpa [hG, smul_eq_mul] using this
  have hXsc : ∀ t, StrongConvexOn K 1 (X t) := fun t => by
    have := strongConvexOn_add_linear hR (η • (cum ℓ t + ℓ t))
    convert this using 1
  have hxmin : ∀ t, IsMinOn (X t) K (x (t + 1)) := fun t => by
    have h := (hxs t).2
    simpa [hX, cum_apply] using h
  -- the comparison iterates
  have hex : ∀ t, ∃ g ∈ K, IsMinOn (G (t + 1)) K g := fun t => by
    obtain ⟨g, hgK, hg⟩ := hmin (η • cum ℓ (t + 1))
    exact ⟨g, hgK, by simpa [hG, smul_eq_mul] using hg⟩
  choose gs hgsK hgsmin using hex
  set g : ℕ → E := fun t => if t = 0 then x 0 else gs (t - 1) with hg
  have hg0 : g 0 = x 0 := by simp [hg]
  have hgs : ∀ t, g (t + 1) = gs t := fun t => by simp [hg]
  have hgK : ∀ t, g t ∈ K := fun t => by
    cases t with
    | zero => rw [hg0]; exact hx0K
    | succ t => rw [hgs]; exact hgsK t
  have hgmin : ∀ t, IsMinOn (G t) K (g t) := fun t => by
    cases t with
    | zero =>
      rw [hg0]
      intro y hy
      simpa [hG, cum] using hx0min hy
    | succ t => rw [hgs]; exact hgsmin t
  have hxK : ∀ t, x (t + 1) ∈ K := fun t => (hxs t).1
  -- quadratic growth at the minimizers
  have qG : ∀ t y, y ∈ K → G t (g t) + 1 / 2 * ‖y - g t‖ ^ 2 ≤ G t y := fun t y hy =>
    add_sq_le_of_isMinOn (hGsc t) (hgK t) (hgmin t) hy
  have qX : ∀ t y, y ∈ K → X t (x (t + 1)) + 1 / 2 * ‖y - x (t + 1)‖ ^ 2 ≤ X t y := fun t y hy =>
    add_sq_le_of_isMinOn (hXsc t) (hxK t) (hxmin t) hy
  -- the regret decomposition (Theorem 19), multiplied by `η`
  set J : ℕ → ℝ := fun T => 1 / 2 * ∑ s ∈ range T,
    (‖x (s + 1) - g (s + 1)‖ ^ 2 + ‖x (s + 1) - g s‖ ^ 2) with hJ
  have hind : ∀ T, ∀ q ∈ K, η * ∑ s ∈ range T, (ℓ s (x (s + 1) - g (s + 1)) +
      ℓ (s + 1) (g (s + 1))) ≤ η * cum ℓ T q + R q - R (x 0) - J T := by
    intro T
    induction T with
    | zero =>
      intro q hq
      have h0 := isMinOn_iff.1 hx0min q hq
      simp [hJ, cum]
      linarith
    | succ T ih =>
      intro q hq
      have h1 := ih (g T) (hgK T)
      have h2 := qG T (x (T + 1)) (hxK T)
      have h3 := qX T (g (T + 1)) (hgK (T + 1))
      have h4 := hgmin (T + 1) hq
      simp only [Set.mem_ofPred_eq] at h4
      simp only [hG, hX] at h2 h3 h4
      simp only [cum_succ_apply] at h4 ⊢
      rw [sum_range_succ, mul_add]
      have hJs : J (T + 1) = J T + 1 / 2 * (‖x (T + 1) - g (T + 1)‖ ^ 2 +
          ‖x (T + 1) - g T‖ ^ 2) := by
        simp only [hJ, sum_range_succ, mul_add]
      rw [hJs, map_sub]
      have hn : ‖g (T + 1) - x (T + 1)‖ = ‖x (T + 1) - g (T + 1)‖ := norm_sub_rev _ _
      rw [hn] at h3
      nlinarith [h1, h2, h3, h4]
  -- the per-round bound (Lemma 20)
  have hround : ∀ s, (ℓ (s + 1) - ℓ s) (x (s + 1) - g (s + 1)) ≤ η * ‖ℓ (s + 1) - ℓ s‖ ^ 2 := by
    intro s
    have h1 := qX s (g (s + 1)) (hgK (s + 1))
    have h2 := qG (s + 1) (x (s + 1)) (hxK s)
    simp only [hG, hX] at h1 h2
    simp only [cum_succ_apply] at h2
    set P := (ℓ (s + 1) - ℓ s) (x (s + 1) - g (s + 1))
    set D := ‖ℓ (s + 1) - ℓ s‖
    set d := ‖x (s + 1) - g (s + 1)‖
    have hn : ‖g (s + 1) - x (s + 1)‖ = d := norm_sub_rev _ _
    rw [hn] at h1
    have hP : P = ℓ (s + 1) (x (s + 1)) - ℓ (s + 1) (g (s + 1)) - ℓ s (x (s + 1)) +
        ℓ s (g (s + 1)) := by
      simp only [P, sub_apply, map_sub]
      ring
    have hd2 : d ^ 2 ≤ η * P := by rw [hP]; nlinarith [h1, h2]
    have hPD : P ≤ D * d := (le_abs_self _).trans (by
      have := (ℓ (s + 1) - ℓ s).le_opNorm (x (s + 1) - g (s + 1))
      rwa [Real.norm_eq_abs] at this)
    have hd0 : 0 ≤ d := norm_nonneg _
    have hD0 : 0 ≤ D := norm_nonneg _
    rcases le_or_gt P 0 with hP0 | hP0
    · nlinarith [sq_nonneg D]
    · have hdD : d ≤ η * D := by
        by_contra hlt
        push Not at hlt
        nlinarith [mul_le_mul_of_nonneg_left hPD hη.le]
      nlinarith [mul_le_mul_of_nonneg_left hdD hD0]
  -- the movement bound (inequality (10))
  have hmove : ∑ t ∈ range T, ‖x (t + 1) - x t‖ ^ 2 ≤ 4 * J T := by
    have hstep : ∀ t, ‖x (t + 1) - x t‖ ^ 2 ≤ 2 * ‖x (t + 1) - g t‖ ^ 2 + 2 * ‖x t - g t‖ ^ 2 :=
      fun t => by
        have h := norm_sub_le_norm_sub_add_norm_sub (x (t + 1)) (g t) (x t)
        rw [norm_sub_rev (g t) (x t)] at h
        nlinarith [norm_nonneg (x (t + 1) - g t), norm_nonneg (x t - g t),
          norm_nonneg (x (t + 1) - x t), sq_nonneg (‖x (t + 1) - g t‖ - ‖x t - g t‖)]
    have hshift : ∑ t ∈ range T, ‖x t - g t‖ ^ 2 ≤ ∑ t ∈ range T, ‖x (t + 1) - g (t + 1)‖ ^ 2 := by
      have h := sum_range_succ' (fun t => ‖x t - g t‖ ^ 2) T
      rw [hg0, sub_self, norm_zero] at h
      have hle : ∑ t ∈ range T, ‖x t - g t‖ ^ 2 ≤ ∑ t ∈ range (T + 1), ‖x t - g t‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ T))
          fun _ _ _ => sq_nonneg _
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
      linarith
    calc ∑ t ∈ range T, ‖x (t + 1) - x t‖ ^ 2
        ≤ ∑ t ∈ range T, (2 * ‖x (t + 1) - g t‖ ^ 2 + 2 * ‖x t - g t‖ ^ 2) :=
          sum_le_sum fun t _ => hstep t
      _ = 2 * ∑ t ∈ range T, ‖x (t + 1) - g t‖ ^ 2 + 2 * ∑ t ∈ range T, ‖x t - g t‖ ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 2 * ∑ t ∈ range T, ‖x (t + 1) - g t‖ ^ 2 +
            2 * ∑ t ∈ range T, ‖x (t + 1) - g (t + 1)‖ ^ 2 := by linarith
      _ = 4 * J T := by
          simp only [hJ, sum_add_distrib]
          ring
  -- assembling
  have hdec : ∑ t ∈ range T, ℓ (t + 1) (x (t + 1) - u) =
      ∑ t ∈ range T, (ℓ (t + 1) - ℓ t) (x (t + 1) - g (t + 1)) +
        ∑ t ∈ range T, (ℓ t (x (t + 1) - g (t + 1)) + ℓ (t + 1) (g (t + 1))) - cum ℓ T u := by
    rw [cum_apply, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [sub_apply, map_sub]
    ring
  have hmain := hind T u hu
  have hP : ∑ t ∈ range T, (ℓ (t + 1) - ℓ t) (x (t + 1) - g (t + 1)) ≤
      η * ∑ t ∈ range T, ‖ℓ (t + 1) - ℓ t‖ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun t _ => hround t
  have hfinal : η * ∑ t ∈ range T, ℓ (t + 1) (x (t + 1) - u) ≤
      R u - R (x 0) + η * (η * ∑ t ∈ range T, ‖ℓ (t + 1) - ℓ t‖ ^ 2) -
        1 / 4 * ∑ t ∈ range T, ‖x (t + 1) - x t‖ ^ 2 := by
    rw [hdec]
    nlinarith [mul_le_mul_of_nonneg_left hP hη.le]
  rw [← mul_le_mul_iff_of_pos_left hη]
  have e1 : η * ((R u - R (x 0)) / η + η * ∑ t ∈ range T, ‖ℓ (t + 1) - ℓ t‖ ^ 2 -
      1 / (4 * η) * ∑ t ∈ range T, ‖x (t + 1) - x t‖ ^ 2) =
      R u - R (x 0) + η * (η * ∑ t ∈ range T, ‖ℓ (t + 1) - ℓ t‖ ^ 2) -
        1 / 4 * ∑ t ∈ range T, ‖x (t + 1) - x t‖ ^ 2 := by
    field_simp
  rw [e1]
  exact hfinal

end Cslib.MachineLearning.OptimisticFollowTheRegularizedLeader
