/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.AlternatingGradientPlay
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Consensus optimization in a bilinear game

Two players of a zero-sum game with payoff $\langle x, A y \rangle$ learn by gradient steps of a
constant size $\eta$: the first player, who pays the payoff, moves against its partial gradient
$A y$, and the second, who receives it, along its own, $B x$. When they move at the same time, the
squared distance to $(0, 0)$ never decreases (`AlternatingGradientPlay`). Consensus optimization,
proposed by Mescheder, Nowozin and Geiger, adds the terms $-\eta \gamma A B x$ and
$-\eta \gamma B A y$ with a weight $\gamma$. Does it bring the play to $(0, 0)$?

**Setting.** As in `AlternatingGradientPlay`, $E$ and $F$ are real inner product spaces and
$A : F \to E$ and $B : E \to F$ are linear maps with
$\langle x, A y \rangle = \langle B x, y \rangle$ for all $x \in E$ and $y \in F$. The consensus
step is $(x, y) \mapsto (x - \eta A y - \eta \gamma A B x, y + \eta B x - \eta \gamma B A y)$, and
distance means the distance $\sqrt{|x|^2 + |y|^2}$ to $(0, 0)$.

* `consensusStep`: one consensus step.
* `sqDist_consensusStep`: the exact change of the squared distance in one step.
* `consensus_play_converges`: if $\sigma |y| \le |A y| \le L |y|$ and
  $\sigma |x| \le |B x| \le L |x|$ with $\sigma \ge 0$, $\eta \ge 0$ and
  $\eta (1 + \gamma^2 L^2) \le 2 \gamma$, every step multiplies the squared distance by at most
  $1 - \eta \sigma^2 (2 \gamma - \eta (1 + \gamma^2 L^2))$; for $\eta > 0$, $\sigma > 0$ and
  $\eta (1 + \gamma^2 L^2) < 2 \gamma$ the squared distance tends to $0$.
* `sqDist_consensusStep_line`, `tendsto_consensus_line_iff`, `tendsto_consensus_line_iff_of_pos`:
  on the line with $A = B = a$ a step multiplies the squared distance by exactly
  $(1 - \eta \gamma a^2)^2 + \eta^2 a^2$, and, for $a \ne 0$ and $\eta > 0$, the play from a start
  other than $(0, 0)$ tends to $(0, 0)$ exactly when $\eta (1 + \gamma^2 a^2) < 2 \gamma$.

**Reading.** With $\sigma > 0$, simultaneous play moves away from $(0, 0)$ from every start other
than $(0, 0)$, for every step $\eta \ne 0$. With the consensus term, any weight $\gamma > 0$ and
$\sigma > 0$, every step $0 < \eta < 2 \gamma/(1 + \gamma^2 L^2)$ brings the play to $(0, 0)$ at a
geometric rate. On the line, for $a \ne 0$ and $\eta > 0$, the strict condition cannot be weakened:
the play from a start other than $(0, 0)$ tends to $(0, 0)$ exactly when
$\eta (1 + \gamma^2 a^2) < 2 \gamma$. With $a = 1$, $\gamma = 1$ and $\eta = 1/2$, a consensus step
multiplies the squared distance by $1/2$, the factor of the convergence theorem with
$\sigma = L = 1$, while a simultaneous step multiplies it by $5/4$ (tests). Constraints, noise,
other games and decreasing steps are not treated.

## References

* L. Mescheder, S. Nowozin and A. Geiger, *The Numerics of GANs*, Advances in Neural Information
  Processing Systems 30 (NeurIPS 2017).
* J. Abernethy, K. A. Lai and A. Wibisono, *Last-iterate convergence rates for min-max
  optimization: convergence of Hamiltonian gradient descent and consensus optimization*, Algorithmic
  Learning Theory (ALT 2021), PMLR 132.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ConsensusGradientPlay

open MathlibExt.GameTheory.AlternatingGradientPlay Filter

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **One consensus step.** For real inner product spaces $E$ and $F$, linear maps $A : F \to E$ and
$B : E \to F$, real numbers $\eta$ and $\gamma$ and a pair $(x, y) \in E \times F$, the pair
$(x - \eta A y - \eta \gamma A B x, y + \eta B x - \eta \gamma B A y)$: the simultaneous step
$(x - \eta A y, y + \eta B x)$ of the game with payoff $\langle x, A y \rangle$, with the added
terms $-\eta \gamma A B x$ and $-\eta \gamma B A y$, the consensus term of Mescheder, Nowozin and
Geiger for this game when $\langle x, A y \rangle = \langle B x, y \rangle$ for all $x$ and $y$. For
$\gamma = 0$ it is the simultaneous step.

Source: the consensus term of L. Mescheder, S. Nowozin and A. Geiger, *The Numerics of GANs*,
Advances in Neural Information Processing Systems 30 (NeurIPS 2017), for this bilinear game. -/
def consensusStep (A : F →ₗ[ℝ] E) (B : E →ₗ[ℝ] F) (η γ : ℝ) (p : E × F) : E × F :=
  (p.1 - η • A p.2 - (η * γ) • A (B p.1), p.2 + η • B p.1 - (η * γ) • B (A p.2))

/-- **For linear maps $A$ and $B$ with $\langle x, A y \rangle = \langle B x, y \rangle$ and all
real $\eta$ and $\gamma$, a consensus step changes the squared distance to $(0, 0)$ by exactly
$-(2 \eta \gamma - \eta^2)(|A y|^2 + |B x|^2) + \eta^2 \gamma^2 (|A B x|^2 + |B A y|^2)$.** Let $E$
and $F$ be real inner product spaces, and let $A : F \to E$ and $B : E \to F$ be linear maps with
$\langle x, A y \rangle = \langle B x, y \rangle$ for all $x \in E$ and $y \in F$. Then for all real
$\eta$ and $\gamma$ and every pair $(x, y)$, the consensus step
$(x', y') = (x - \eta A y - \eta \gamma A B x, y + \eta B x - \eta \gamma B A y)$ satisfies
$|x'|^2 + |y'|^2 = |x|^2 + |y|^2 + R$ with
$R = \eta^2 \gamma^2 (|A B x|^2 + |B A y|^2) - (2 \eta \gamma - \eta^2)(|A y|^2 + |B x|^2)$.

Source: derived here. -/
theorem sqDist_consensusStep {A : F →ₗ[ℝ] E} {B : E →ₗ[ℝ] F}
    (hB : ∀ x y, inner ℝ x (A y) = inner ℝ (B x) y) (η γ : ℝ) (p : E × F) :
    sqDist (consensusStep A B η γ p) =
      sqDist p - (2 * η * γ - η ^ 2) * (‖A p.2‖ ^ 2 + ‖B p.1‖ ^ 2) +
        (η * γ) ^ 2 * (‖A (B p.1)‖ ^ 2 + ‖B (A p.2)‖ ^ 2) := by
  obtain ⟨x, y⟩ := p
  simp only [sqDist, consensusStep]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  have h1 : inner ℝ y (B x) = inner ℝ x (A y) := by rw [real_inner_comm, ← hB]
  have h2 : inner ℝ x (A (B x)) = inner ℝ (B x) (B x) := hB x (B x)
  have h3 : inner ℝ y (B (A y)) = inner ℝ (A y) (A y) := by rw [real_inner_comm, ← hB]
  have h4 : inner ℝ (A y) (A (B x)) = inner ℝ (B (A y)) (B x) := hB (A y) (B x)
  have c1 : inner ℝ (A y) x = inner ℝ x (A y) := real_inner_comm _ _
  have c2 : inner ℝ (A (B x)) x = inner ℝ x (A (B x)) := real_inner_comm _ _
  have c3 : inner ℝ (A (B x)) (A y) = inner ℝ (A y) (A (B x)) := real_inner_comm _ _
  have c4 : inner ℝ (B x) y = inner ℝ y (B x) := real_inner_comm _ _
  have c5 : inner ℝ (B (A y)) y = inner ℝ y (B (A y)) := real_inner_comm _ _
  have c6 : inner ℝ (B x) (B (A y)) = inner ℝ (B (A y)) (B x) := real_inner_comm _ _
  rw [c1, c2, c3, c4, c5, c6, h1, h2, h3, h4]
  ring

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
-- The squared distance to `(0, 0)` is nonnegative.
private theorem sqDist_nonneg (p : E × F) : 0 ≤ sqDist p := by
  unfold sqDist; positivity

-- One consensus step multiplies the squared distance by at most `q`.
private theorem sqDist_consensusStep_le {A : F →ₗ[ℝ] E} {B : E →ₗ[ℝ] F}
    (hB : ∀ x y, inner ℝ x (A y) = inner ℝ (B x) y) {η γ σ L : ℝ} (hη : 0 ≤ η)
    (hσ : 0 ≤ σ) (hAσ : ∀ y, σ * ‖y‖ ≤ ‖A y‖) (hBσ : ∀ x, σ * ‖x‖ ≤ ‖B x‖)
    (hAL : ∀ y, ‖A y‖ ≤ L * ‖y‖) (hBL : ∀ x, ‖B x‖ ≤ L * ‖x‖)
    (hηγ : η * (1 + γ ^ 2 * L ^ 2) ≤ 2 * γ) (p : E × F) :
    sqDist (consensusStep A B η γ p) ≤
      (1 - η * σ ^ 2 * (2 * γ - η * (1 + γ ^ 2 * L ^ 2))) * sqDist p := by
  obtain ⟨x, y⟩ := p
  rw [sqDist_consensusStep hB]
  simp only [sqDist] at *
  have hsq : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → u ^ 2 ≤ v ^ 2 := fun hu huv => pow_le_pow_left₀ hu huv 2
  have e1 : ‖A (B x)‖ ^ 2 ≤ L ^ 2 * ‖B x‖ ^ 2 := by
    rw [← mul_pow]; exact hsq (norm_nonneg _) (hAL _)
  have e2 : ‖B (A y)‖ ^ 2 ≤ L ^ 2 * ‖A y‖ ^ 2 := by
    rw [← mul_pow]; exact hsq (norm_nonneg _) (hBL _)
  have e3 : σ ^ 2 * ‖y‖ ^ 2 ≤ ‖A y‖ ^ 2 := by
    rw [← mul_pow]; exact hsq (mul_nonneg hσ (norm_nonneg _)) (hAσ _)
  have e4 : σ ^ 2 * ‖x‖ ^ 2 ≤ ‖B x‖ ^ 2 := by
    rw [← mul_pow]; exact hsq (mul_nonneg hσ (norm_nonneg _)) (hBσ _)
  set c := η * (2 * γ - η * (1 + γ ^ 2 * L ^ 2)) with hc
  have hc0 : 0 ≤ c := mul_nonneg hη (by linarith)
  have key : -(2 * η * γ - η ^ 2) * (‖A y‖ ^ 2 + ‖B x‖ ^ 2) +
      (η * γ) ^ 2 * (‖A (B x)‖ ^ 2 + ‖B (A y)‖ ^ 2) ≤ -c * (‖A y‖ ^ 2 + ‖B x‖ ^ 2) := by
    have : (η * γ) ^ 2 * (‖A (B x)‖ ^ 2 + ‖B (A y)‖ ^ 2) ≤
        (η * γ) ^ 2 * (L ^ 2 * ‖B x‖ ^ 2 + L ^ 2 * ‖A y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add e1 e2) (sq_nonneg _)
    rw [hc]; nlinarith
  have key2 : -c * (‖A y‖ ^ 2 + ‖B x‖ ^ 2) ≤ -c * (σ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
    have := add_le_add e3 e4
    nlinarith
  have : (1 - η * σ ^ 2 * (2 * γ - η * (1 + γ ^ 2 * L ^ 2))) * (‖x‖ ^ 2 + ‖y‖ ^ 2) =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 - c * (σ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by rw [hc]; ring
  rw [this]
  linarith

/-- **For linear maps $A$ and $B$ with $\langle x, A y \rangle = \langle B x, y \rangle$,
$\sigma |y| \le |A y| \le L |y|$ and $\sigma |x| \le |B x| \le L |x|$ with $\sigma \ge 0$, a step
$\eta \ge 0$ and $\eta (1 + \gamma^2 L^2) \le 2 \gamma$, consensus play multiplies the squared
distance to $(0, 0)$ by at most $1 - \eta \sigma^2 (2 \gamma - \eta (1 + \gamma^2 L^2))$ at every
step, and for $\eta > 0$, $\sigma > 0$ and $\eta (1 + \gamma^2 L^2) < 2 \gamma$ it tends to $0$ from
every start.** Let $E$ and $F$ be real inner product spaces, and let $A : F \to E$ and $B : E \to F$
be linear maps with $\langle x, A y \rangle = \langle B x, y \rangle$ for all $x \in E$ and
$y \in F$. Let $\eta, \gamma, \sigma, L$ be real numbers with $\eta \ge 0$, $\sigma \ge 0$ and
$\eta (1 + \gamma^2 L^2) \le 2 \gamma$, and assume $\sigma |y| \le |A y| \le L |y|$ for every
$y \in F$ and $\sigma |x| \le |B x| \le L |x|$ for every $x \in E$. Write $D(x, y) = |x|^2 + |y|^2$,
let $S$ be the consensus step and $q = 1 - \eta \sigma^2 (2 \gamma - \eta (1 + \gamma^2 L^2))$. Then

1.  $D(S^T(x_0, y_0)) \le q^T D(x_0, y_0)$ for every start and every $T$;
2.  if moreover $\eta > 0$, $\sigma > 0$ and $\eta (1 + \gamma^2 L^2) < 2 \gamma$, then
   $D(S^T(x_0, y_0)) \to 0$ as $T \to \infty$ for every start.

Source: derived here; in substance, linear convergence of consensus optimization in bilinear games
is due to J. Abernethy, K. A. Lai and A. Wibisono, *Last-iterate convergence rates for min-max
optimization: convergence of Hamiltonian gradient descent and consensus optimization*, Algorithmic
Learning Theory (ALT 2021), PMLR 132; the constants here are derived. -/
theorem consensus_play_converges {A : F →ₗ[ℝ] E} {B : E →ₗ[ℝ] F}
    (hB : ∀ x y, inner ℝ x (A y) = inner ℝ (B x) y) {η γ σ L : ℝ} (hη : 0 ≤ η)
    (hσ : 0 ≤ σ) (hAσ : ∀ y, σ * ‖y‖ ≤ ‖A y‖) (hBσ : ∀ x, σ * ‖x‖ ≤ ‖B x‖)
    (hAL : ∀ y, ‖A y‖ ≤ L * ‖y‖) (hBL : ∀ x, ‖B x‖ ≤ L * ‖x‖)
    (hηγ : η * (1 + γ ^ 2 * L ^ 2) ≤ 2 * γ) :
    (∀ (p₀ : E × F) (T : ℕ), sqDist ((consensusStep A B η γ)^[T] p₀) ≤
      (1 - η * σ ^ 2 * (2 * γ - η * (1 + γ ^ 2 * L ^ 2))) ^ T * sqDist p₀) ∧
    (0 < η → 0 < σ → η * (1 + γ ^ 2 * L ^ 2) < 2 * γ → ∀ p₀ : E × F,
      Tendsto (fun T : ℕ => sqDist ((consensusStep A B η γ)^[T] p₀)) atTop (nhds 0)) := by
  set q := 1 - η * σ ^ 2 * (2 * γ - η * (1 + γ ^ 2 * L ^ 2)) with hq
  have hstep := sqDist_consensusStep_le hB hη hσ hAσ hBσ hAL hBL hηγ
  -- if `q < 0`, every pair is at distance `0`
  have hzero : q < 0 → ∀ p : E × F, sqDist p = 0 := fun hq0 p => by
    have h1 := hstep p
    have h2 := sqDist_nonneg (consensusStep A B η γ p)
    have h3 := sqDist_nonneg p
    nlinarith
  have hbound : ∀ (p₀ : E × F) (T : ℕ), sqDist ((consensusStep A B η γ)^[T] p₀) ≤
      q ^ T * sqDist p₀ := by
    intro p₀ T
    rcases lt_or_ge q 0 with hq0 | hq0
    · rw [hzero hq0, hzero hq0 p₀, mul_zero]
    · induction T with
      | zero => simp
      | succ T ih =>
        rw [Function.iterate_succ_apply', pow_succ, mul_comm (q ^ T) q, mul_assoc]
        exact (hstep _).trans (mul_le_mul_of_nonneg_left ih hq0)
  refine ⟨hbound, fun hη0 hσ0 hlt p₀ => ?_⟩
  rcases lt_or_ge q 0 with hq0 | hq0
  · simp only [hzero hq0]
    exact tendsto_const_nhds
  · have hq1 : q < 1 := by
      have : 0 < η * σ ^ 2 * (2 * γ - η * (1 + γ ^ 2 * L ^ 2)) :=
        mul_pos (mul_pos hη0 (pow_pos hσ0 2)) (by linarith)
      linarith
    have hlim : Tendsto (fun T : ℕ => q ^ T * sqDist p₀) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (sqDist p₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun T => sqDist_nonneg _) (fun T => hbound p₀ T)

/-- **On the line with $A = B = a$, for all real $a$, $\eta$ and $\gamma$, a consensus step
multiplies the squared distance to $(0, 0)$ by exactly $(1 - \eta \gamma a^2)^2 + \eta^2 a^2$.** On
the line $E = F = \mathbb{R}$ with $A = B$ the multiplication by a real $a$, write
$S(x, y) = (x - \eta a y - \eta \gamma a^2 x, y + \eta a x - \eta \gamma a^2 y)$ for the consensus
step and $D(x, y) = x^2 + y^2$. Then $D(S(x, y)) = ((1 - \eta \gamma a^2)^2 + \eta^2 a^2) D(x, y)$
for every pair $(x, y)$.

Source: derived here. -/
theorem sqDist_consensusStep_line (a η γ : ℝ) (p : ℝ × ℝ) :
    sqDist (consensusStep (a • LinearMap.id) (a • LinearMap.id) η γ p) =
      ((1 - η * γ * a ^ 2) ^ 2 + η ^ 2 * a ^ 2) * sqDist p := by
  obtain ⟨x, y⟩ := p
  simp only [sqDist, consensusStep, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]
  ring

/-- **On the line with $A = B = a$, for all real $a$, $\eta$ and $\gamma$, consensus play from a
start other than $(0, 0)$ tends to $(0, 0)$ exactly when
$(1 - \eta \gamma a^2)^2 + \eta^2 a^2 < 1$.** On the line $E = F = \mathbb{R}$ with $A = B$ the
multiplication by a real $a$, write
$S(x, y) = (x - \eta a y - \eta \gamma a^2 x, y + \eta a x - \eta \gamma a^2 y)$ for the consensus
step and $D(x, y) = x^2 + y^2$. Then for every start $(x_0, y_0) \ne (0, 0)$,
$D(S^T(x_0, y_0)) \to 0$ as $T \to \infty$ if and only if
$(1 - \eta \gamma a^2)^2 + \eta^2 a^2 < 1$.

Source: derived here. -/
theorem tendsto_consensus_line_iff {a η γ : ℝ} (p₀ : ℝ × ℝ) (hp₀ : p₀ ≠ 0) :
    Tendsto (fun T : ℕ => sqDist
        ((consensusStep (a • LinearMap.id) (a • LinearMap.id) η γ)^[T] p₀)) atTop (nhds 0) ↔
      (1 - η * γ * a ^ 2) ^ 2 + η ^ 2 * a ^ 2 < 1 := by
  set q := (1 - η * γ * a ^ 2) ^ 2 + η ^ 2 * a ^ 2 with hq
  have hiter : ∀ T : ℕ, sqDist ((consensusStep (a • LinearMap.id) (a • LinearMap.id) η γ)^[T] p₀) =
      q ^ T * sqDist p₀ := by
    intro T
    induction T with
    | zero => simp
    | succ T ih => rw [Function.iterate_succ_apply', sqDist_consensusStep_line, ih, pow_succ]; ring
  have hq0 : 0 ≤ q := by positivity
  have hD : 0 < sqDist p₀ := by
    obtain ⟨x, y⟩ := p₀
    simp only [sqDist, Real.norm_eq_abs, sq_abs]
    by_contra h
    apply hp₀
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [hx, hy]
  simp only [hiter]
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have hle : ∀ T : ℕ, sqDist p₀ ≤ q ^ T * sqDist p₀ := fun T =>
      le_mul_of_one_le_left hD.le (one_le_pow₀ hge)
    have := ge_of_tendsto' h hle
    linarith
  · intro h
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 h).mul_const (sqDist p₀)

/-- **On the line with $A = B = a$, $a \ne 0$ and a step $\eta > 0$, consensus play from a start
other than $(0, 0)$ tends to $(0, 0)$ exactly when $\eta (1 + \gamma^2 a^2) < 2 \gamma$.** On the
line $E = F = \mathbb{R}$ with $A = B$ the multiplication by a real $a$, write
$S(x, y) = (x - \eta a y - \eta \gamma a^2 x, y + \eta a x - \eta \gamma a^2 y)$ for the consensus
step and $D(x, y) = x^2 + y^2$. Let $a \ne 0$, $\eta > 0$ and $\gamma$ be real. Then for every start
$(x_0, y_0) \ne (0, 0)$, $D(S^T(x_0, y_0)) \to 0$ as $T \to \infty$ if and only if
$\eta (1 + \gamma^2 a^2) < 2 \gamma$. Here $|A y| = |a| |y|$ and $|B x| = |a| |x|$, so the
convergence theorem above applies with $\sigma = L = |a|$, and on the line, for $a \ne 0$ and
$\eta > 0$, its strict condition $\eta (1 + \gamma^2 L^2) < 2 \gamma$ cannot be weakened.

Source: derived here. -/
theorem tendsto_consensus_line_iff_of_pos {a η γ : ℝ} (hη : 0 < η) (ha : a ≠ 0) (p₀ : ℝ × ℝ)
    (hp₀ : p₀ ≠ 0) :
    Tendsto (fun T : ℕ => sqDist
        ((consensusStep (a • LinearMap.id) (a • LinearMap.id) η γ)^[T] p₀)) atTop (nhds 0) ↔
      η * (1 + γ ^ 2 * a ^ 2) < 2 * γ := by
  rw [tendsto_consensus_line_iff p₀ hp₀]
  have hpos : 0 < η * a ^ 2 := mul_pos hη (pow_pos (abs_pos.2 ha) 2 |>.trans_eq (sq_abs a))
  have e : (1 - η * γ * a ^ 2) ^ 2 + η ^ 2 * a ^ 2 - 1 =
      (η * a ^ 2) * (η * (1 + γ ^ 2 * a ^ 2) - 2 * γ) := by ring
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith
  · intro h
    nlinarith

end MathlibExt.GameTheory.ConsensusGradientPlay
