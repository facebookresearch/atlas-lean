/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Simultaneous and alternating gradient play in a bilinear game

Two players of a zero-sum game with payoff $\langle x, A y \rangle$ learn by gradient steps of a
constant size $\eta$: for $\eta > 0$ the first player, who pays the payoff, moves against its
partial gradient, and the second, who receives it, moves along its own. Does it matter whether they
move at the same time or one after the other?

**Setting.** $E$ and $F$ are real inner product spaces, and $A : F \to E$ and $B : E \to F$ are
linear maps with $\langle x, A y \rangle = \langle B x, y \rangle$ for all $x \in E$ and $y \in F$;
no completeness and no continuity is assumed. For a continuous $A$ between complete spaces, the
adjoint $A^*$ is such a $B$, and $L = \|A\|$ is allowed below. The simultaneous step is
$(x, y) \mapsto (x - \eta A y, y + \eta B x)$; the alternating step is
$(x, y) \mapsto (x', y + \eta B x')$ with $x' = x - \eta A y$. The statements below hold for every
real $\eta$ under their hypotheses; for $\eta < 0$ the directions of the two moves are reversed, and
for $\eta = 0$ neither player moves. The equilibria are the pairs with $A y = 0$ and $B x = 0$, and
distance means the distance $\sqrt{|x|^2 + |y|^2}$ to $(0, 0)$, which is an equilibrium but need not
be the only one.

* `simultaneousStep`, `alternatingStep`: one step of each kind.
* `sqDist`: the squared distance $|x|^2 + |y|^2$ to $(0, 0)$.
* `turnInvariant`: the quantity $|x|^2 + |y|^2 - \eta \langle x, A y \rangle$.
* `saddle_point_iff`: a pair is a saddle point of $\langle x, A y \rangle$, minimized over $x$ and
  maximized over $y$, exactly when $A y = 0$ and $B x = 0$.
* `step_identities`: a simultaneous step adds exactly $\eta^2 (|A y|^2 + |B x|^2)$ to the squared
  distance to $(0, 0)$, and an alternating step keeps $|x|^2 + |y|^2 - \eta \langle x, A y \rangle$.
* `simultaneous_play_grows`: simultaneous play never comes closer to $(0, 0)$, moves strictly away
  exactly when $\eta \ne 0$ and the pair is not an equilibrium, and, if $|A y| \ge \sigma |y|$ and
  $|B x| \ge \sigma |x|$ with $\sigma \ge 0$, multiplies the squared distance by at least
  $1 + \eta^2 \sigma^2$ at every step; for $\sigma > 0$, $\eta \ne 0$ and a start other than
  $(0, 0)$ the squared distance tends to infinity.
* `alternating_play_bounded`: if $|A y| \le L |y|$ with $L \ge 0$, the kept quantity lies between
  $1 \mp |\eta| L / 2$ times the squared distance, and for $|\eta| L < 2$ the alternating play
  keeps its squared distance to $(0, 0)$ between $(2 - |\eta| L)/(2 + |\eta| L)$ and
  $(2 + |\eta| L)/(2 - |\eta| L)$ times the first one.
* `alternating_play_averages`: along alternating play $\eta B \sum_{t=1}^{T} x_t = y_T - y_0$ and
  $\eta A \sum_{t=0}^{T-1} y_t = x_0 - x_T$; for $|A y| \le L |y|$, $L \ge 0$, $|\eta| L < 2$,
  $\eta \ne 0$ and $T \ge 1$, the averages $\bar x$ of $x_1, \dots, x_T$ and $\bar y$ of
  $y_0, \dots, y_{T-1}$ satisfy $|B \bar x|, |A \bar y| \le C/(|\eta| T)$ with
  $C = (1 + \sqrt{(2 + |\eta| L)/(2 - |\eta| L)}) \sqrt{|x_0|^2 + |y_0|^2}$.

**Reading.** With constant steps, two learners who move at the same time never come closer to
$(0, 0)$; when $|A y| \ge \sigma |y|$ and $|B x| \ge \sigma |x|$ with $\sigma > 0$, they drift away
from it from every start other than $(0, 0)$, however small the step $\eta \ne 0$ is. Assume now
$|A y| \le L |y|$ for every $y$, with $L \ge 0$ and $|\eta| L < 2$. If the learners take turns,
their distance to $(0, 0)$ stays between two fixed positive multiples of the first one, so from a
start other than $(0, 0)$ the play stays bounded and at a positive distance from $(0, 0)$. If also
$\eta \ne 0$, then for every $T \ge 1$ the staggered averages satisfy
$|B \bar x|, |A \bar y| \le C/(|\eta| T)$: these are the errors in the equilibrium equations, not a
bound on the distance to an equilibrium. When $A$ or $B$ has a nonzero kernel, a pair at positive
distance from $(0, 0)$ can be an equilibrium, and a play of either kind that starts there stays
there. On the line with $A = B = 1$ and $\eta = 1$, the alternating play from $(1, 0)$ is $(1, 1)$,
$(0, 1)$, $(-1, 0)$, $(-1, -1)$, $(0, -1)$, $(1, 0)$, of period six, while the simultaneous play
doubles the squared distance at every step; with $\eta = 2$, where $|\eta| L = 2$ for $L = 1$, the
alternating play $(1, 2)$, $(-3, -4)$, $(5, 6)$, … from $(1, 0)$ is unbounded. Not claimed:
constraints such as probability vectors, noise, other games, convergence of the averages or of the
last pair to an equilibrium, and decreasing steps.

## References

* Y. Cai, A. Oikonomou and W. Zheng, *Finite-time last-iterate convergence for learning in
  multi-player games*, NeurIPS 2022, §2, Lemma 1 (not read; unverified).
* J. P. Bailey, G. Gidel and G. Piliouras, *Finite Regret and Cycles with Fixed Step-Size via
  Alternating Gradient Descent-Ascent*, Conference on Learning Theory (2020), PMLR 125, 391–407
  (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GameTheory.AlternatingGradientPlay

open Filter Finset

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **One simultaneous gradient step.** For real inner product spaces $E$ and $F$, linear maps
$A : F \to E$ and $B : E \to F$, a real step $\eta$ and a pair $(x, y) \in E \times F$, the pair
$(x - \eta A y, y + \eta B x)$. For the payoff $\langle x, A y \rangle$, when
$\langle x, A y \rangle = \langle B x, y \rangle$ for all $x$ and $y$ and $\eta > 0$, the first
player, who minimizes the payoff, moves against its partial gradient $A y$, and the second player,
who maximizes it, along its partial gradient $B x$, both from the current pair; for $\eta < 0$ the
directions are reversed, and for $\eta = 0$ neither player moves.

Source: introduced here. -/
def simultaneousStep (A : F →ₗ[ℝ] E) (B : E →ₗ[ℝ] F) (η : ℝ) (p : E × F) : E × F :=
  (p.1 - η • A p.2, p.2 + η • B p.1)

/-- **One alternating gradient step.** For real inner product spaces $E$ and $F$, linear maps
$A : F \to E$ and $B : E \to F$, a real step $\eta$ and a pair $(x, y) \in E \times F$, the pair
$(x', y + \eta B x')$ with $x' = x - \eta A y$: the first player moves first, and the second player
answers the new point $x'$.

Source: introduced here. -/
def alternatingStep (A : F →ₗ[ℝ] E) (B : E →ₗ[ℝ] F) (η : ℝ) (p : E × F) : E × F :=
  (p.1 - η • A p.2, p.2 + η • B (p.1 - η • A p.2))

/-- **Squared distance to $(0, 0)$.** For real normed spaces $E$ and $F$ and a pair
$(x, y) \in E \times F$, the number $|x|^2 + |y|^2$, the squared distance from $(x, y)$ to
$(0, 0)$ for the Euclidean norm of the pair.

Source: introduced here. -/
def sqDist (p : E × F) : ℝ :=
  ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2

/-- **The quantity kept by alternating play.** For real inner product spaces $E$ and $F$, a linear
map $A : F \to E$, a real step $\eta$ and a pair $(x, y) \in E \times F$, the number
$|x|^2 + |y|^2 - \eta \langle x, A y \rangle$.

Source: introduced here. -/
def turnInvariant (A : F →ₗ[ℝ] E) (η : ℝ) (p : E × F) : ℝ :=
  ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 - η * inner ℝ p.1 (A p.2)

-- The squared norm of a point moved against a direction.
private theorem norm_sq_shift_back (x z : E) (η : ℝ) :
    ‖x - η • z‖ ^ 2 = ‖x‖ ^ 2 - 2 * η * inner ℝ x z + η ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

-- The squared norm of a point moved along a direction.
private theorem norm_sq_shift_forward (y z : F) (η : ℝ) :
    ‖y + η • z‖ ^ 2 = ‖y‖ ^ 2 + 2 * η * inner ℝ y z + η ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **For linear maps $A$ and $B$ with $\langle x, A y \rangle = \langle B x, y \rangle$, a pair
$(x, y)$ is a saddle point of the payoff $\langle x, A y \rangle$, minimized over $x$ and maximized
over $y$, exactly when $A y = 0$ and $B x = 0$.** Let $E$ and $F$ be real inner product spaces, and
let $A : F \to E$ and $B : E \to F$ be linear maps with
$\langle x, A y \rangle = \langle B x, y \rangle$ for all $x \in E$ and $y \in F$. For $x \in E$ and
$y \in F$ the following are equivalent:

1. $\langle x, A y \rangle \le \langle x', A y \rangle$ for every $x' \in E$, and
   $\langle x, A y' \rangle \le \langle x, A y \rangle$ for every $y' \in F$: neither the first
   player, who pays the payoff, nor the second player, who receives it, gains by moving alone;
2. $A y = 0$ and $B x = 0$.

Such pairs are the equilibria; $(0, 0)$ is one of them.

Source: derived here. In finite-dimensional Euclidean spaces the statement also follows from the
equivalence of Nash equilibria and solutions of a variational inequality, for monotone games on
closed convex sets of actions: Y. Cai, A. Oikonomou and W. Zheng, *Finite-time last-iterate
convergence for learning in multi-player games*, NeurIPS 2022, §2, Lemma 1 (not read; unverified),
since on the whole space the variational inequality says that the operator $(A y, -B x)$ of the game
vanishes. -/
theorem saddle_point_iff {A : F →ₗ[ℝ] E} {B : E →ₗ[ℝ] F}
    (hB : ∀ x y, inner ℝ x (A y) = inner ℝ (B x) y) (x : E) (y : F) :
    ((∀ x' : E, inner ℝ x (A y) ≤ inner ℝ x' (A y)) ∧
      ∀ y' : F, inner ℝ x (A y') ≤ inner ℝ x (A y)) ↔ A y = 0 ∧ B x = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := h1 (x - A y)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at e1
    have e2 := h2 (y + B x)
    rw [map_add, inner_add_right, hB x (B x), real_inner_self_eq_norm_sq] at e2
    refine ⟨?_, ?_⟩
    · have : ‖A y‖ ^ 2 ≤ 0 := by linarith
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg (A y)])
    · have : ‖B x‖ ^ 2 ≤ 0 := by linarith
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg (B x)])
  · rintro ⟨hy, hx⟩
    refine ⟨fun x' => by simp [hy], fun y' => by rw [hB, hx, hy]; simp⟩

/-- **For linear maps $A$ and $B$ with $\langle x, A y \rangle = \langle B x, y \rangle$, a
simultaneous step with any real $\eta$ adds exactly $\eta^2 (|A y|^2 + |B x|^2)$ to $|x|^2 + |y|^2$,
and an alternating step keeps $|x|^2 + |y|^2 - \eta \langle x, A y \rangle$.** Let $E$ and $F$ be
real inner product spaces, and let $A : F \to E$ and $B : E \to F$ be linear maps with
$\langle x, A y \rangle = \langle B x, y \rangle$ for all $x \in E$ and $y \in F$. Let $\eta$ be a
real number and $(x, y) \in E \times F$. Then

1. the pair $(x^+, y^+) = (x - \eta A y, y + \eta B x)$ satisfies
   $|x^+|^2 + |y^+|^2 = |x|^2 + |y|^2 + \eta^2 (|A y|^2 + |B x|^2)$;
2. the pair $(x', y')$ with $x' = x - \eta A y$ and $y' = y + \eta B x'$ satisfies
   $|x'|^2 + |y'|^2 - \eta \langle x', A y' \rangle = |x|^2 + |y|^2 - \eta \langle x, A y \rangle$.

Source: derived here. -/
theorem step_identities {A : F →ₗ[ℝ] E} {B : E →ₗ[ℝ] F}
    (hB : ∀ x y, inner ℝ x (A y) = inner ℝ (B x) y) (η : ℝ) (p : E × F) :
    sqDist (simultaneousStep A B η p) = sqDist p + η ^ 2 * (‖A p.2‖ ^ 2 + ‖B p.1‖ ^ 2) ∧
    turnInvariant A η (alternatingStep A B η p) = turnInvariant A η p := by
  obtain ⟨x, y⟩ := p
  refine ⟨?_, ?_⟩
  · simp only [sqDist, simultaneousStep]
    rw [norm_sq_shift_back, norm_sq_shift_forward, real_inner_comm (B x) y, ← hB]
    ring
  · simp only [turnInvariant, alternatingStep]
    set x' := x - η • A y with hx'
    have h1 : inner ℝ x' (A (y + η • B x')) = inner ℝ x' (A y) + η * ‖B x'‖ ^ 2 := by
      rw [map_add, map_smul, inner_add_right, real_inner_smul_right, hB x' (B x'),
        real_inner_self_eq_norm_sq]
    have h2 : inner ℝ y (B x') = inner ℝ x' (A y) := by
      rw [real_inner_comm, ← hB]
    have h3 : inner ℝ x' (A y) = inner ℝ x (A y) - η * ‖A y‖ ^ 2 := by
      rw [hx', inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [h1, norm_sq_shift_forward, h2, hx', norm_sq_shift_back, ← hx', h3]
    ring

/-- **For linear maps $A$ and $B$ with $\langle x, A y \rangle = \langle B x, y \rangle$,
simultaneous gradient steps with any real $\eta$ never bring the pair closer to $(0, 0)$, move it
strictly away exactly when $\eta \ne 0$ and the pair is not an equilibrium ($A y \ne 0$ or
$B x \ne 0$), and, if $|A y| \ge \sigma |y|$ and $|B x| \ge \sigma |x|$ for all $x, y$ with
$\sigma \ge 0$, multiply $|x|^2 + |y|^2$ by at least $1 + \eta^2 \sigma^2$ at every step, so that
for $\sigma > 0$, $\eta \ne 0$ and a start other than $(0, 0)$ it tends to infinity.** Let $E$ and
$F$ be real inner product spaces, and let $A : F \to E$ and $B : E \to F$ be linear maps with
$\langle x, A y \rangle = \langle B x, y \rangle$ for all $x \in E$ and $y \in F$. Let $\eta$ be a
real number, write $D(x, y) = |x|^2 + |y|^2$ and $S(x, y) = (x - \eta A y, y + \eta B x)$, and let
$(x_T, y_T) = S^T(x_0, y_0)$ be the play after $T$ steps from $(x_0, y_0)$. Then

1. $D(S(x, y)) \ge D(x, y)$ for every pair $(x, y)$;
2. $D(S(x, y)) > D(x, y)$ if and only if $\eta \ne 0$ and ($A y \ne 0$ or $B x \ne 0$);
3. if $\sigma \ge 0$, $|A y| \ge \sigma |y|$ for every $y \in F$ and $|B x| \ge \sigma |x|$ for
   every $x \in E$, then $D(x_T, y_T) \ge (1 + \eta^2 \sigma^2)^T D(x_0, y_0)$ for every start and
   every $T$;
4. if moreover $\sigma > 0$, $\eta \ne 0$ and $(x_0, y_0) \ne (0, 0)$, then
   $D(x_T, y_T) \to \infty$ as $T \to \infty$.

Source: derived here. -/
theorem simultaneous_play_grows {A : F →ₗ[ℝ] E} {B : E →ₗ[ℝ] F}
    (hB : ∀ x y, inner ℝ x (A y) = inner ℝ (B x) y) (η : ℝ) :
    (∀ p : E × F, sqDist p ≤ sqDist (simultaneousStep A B η p)) ∧
    (∀ p : E × F, sqDist p < sqDist (simultaneousStep A B η p) ↔
      η ≠ 0 ∧ (A p.2 ≠ 0 ∨ B p.1 ≠ 0)) ∧
    ∀ {σ : ℝ}, 0 ≤ σ → (∀ y, σ * ‖y‖ ≤ ‖A y‖) → (∀ x, σ * ‖x‖ ≤ ‖B x‖) →
      (∀ (p₀ : E × F) (T : ℕ),
        (1 + η ^ 2 * σ ^ 2) ^ T * sqDist p₀ ≤ sqDist ((simultaneousStep A B η)^[T] p₀)) ∧
      (0 < σ → η ≠ 0 → ∀ p₀ : E × F, p₀ ≠ 0 →
        Tendsto (fun T : ℕ => sqDist ((simultaneousStep A B η)^[T] p₀)) atTop atTop) := by
  have hstep := fun p : E × F => (step_identities hB η p).1
  refine ⟨fun p => ?_, fun p => ?_, fun {σ} hσ hAσ hBσ => ?_⟩
  · rw [hstep]
    have : 0 ≤ η ^ 2 * (‖A p.2‖ ^ 2 + ‖B p.1‖ ^ 2) := by positivity
    linarith
  · rw [hstep, lt_add_iff_pos_right]
    constructor
    · intro h
      refine ⟨fun hη => by simp [hη] at h, ?_⟩
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      simp [hc.1, hc.2] at h
    · rintro ⟨hη, hne⟩
      have hη2 : 0 < η ^ 2 := by positivity
      have hs : 0 < ‖A p.2‖ ^ 2 + ‖B p.1‖ ^ 2 := by
        rcases hne with h | h
        · have := norm_pos_iff.2 h
          positivity
        · have := norm_pos_iff.2 h
          positivity
      positivity
  · have hgrow : ∀ q : E × F, (1 + η ^ 2 * σ ^ 2) * sqDist q ≤ sqDist (simultaneousStep A B η q) :=
      fun q => by
        rw [hstep]
        have ha : (σ * ‖q.2‖) ^ 2 ≤ ‖A q.2‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hAσ q.2) 2
        have hb : (σ * ‖q.1‖) ^ 2 ≤ ‖B q.1‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hBσ q.1) 2
        have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
        simp only [sqDist] at *
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) hη2]
    have hiter : ∀ (p₀ : E × F) (T : ℕ),
        (1 + η ^ 2 * σ ^ 2) ^ T * sqDist p₀ ≤ sqDist ((simultaneousStep A B η)^[T] p₀) := by
      intro p₀ T
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Function.iterate_succ_apply', pow_succ]
        have h1 : 0 ≤ 1 + η ^ 2 * σ ^ 2 := by positivity
        calc (1 + η ^ 2 * σ ^ 2) ^ T * (1 + η ^ 2 * σ ^ 2) * sqDist p₀
            = (1 + η ^ 2 * σ ^ 2) * ((1 + η ^ 2 * σ ^ 2) ^ T * sqDist p₀) := by ring
          _ ≤ (1 + η ^ 2 * σ ^ 2) * sqDist ((simultaneousStep A B η)^[T] p₀) :=
            mul_le_mul_of_nonneg_left ih h1
          _ ≤ _ := hgrow _
    refine ⟨hiter, fun hσ0 hη p₀ hp₀ => ?_⟩
    have hpos : 0 < sqDist p₀ := by
      obtain ⟨x, y⟩ := p₀
      simp only [sqDist]
      rcases (not_and_or.1 (fun h : x = 0 ∧ y = 0 => hp₀ (Prod.ext h.1 h.2))) with h | h
      · have := norm_pos_iff.2 h
        positivity
      · have := norm_pos_iff.2 h
        positivity
    have hr : 1 < 1 + η ^ 2 * σ ^ 2 := by
      have : 0 < η ^ 2 * σ ^ 2 := by positivity
      linarith
    exact tendsto_atTop_mono (hiter p₀)
      ((tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hpos)

/-- **For linear maps $A$ and $B$ with $\langle x, A y \rangle = \langle B x, y \rangle$ and
$|A y| \le L |y|$ for all $y$ with $L \ge 0$, the quantity
$|x|^2 + |y|^2 - \eta \langle x, A y \rangle$ lies between $1 - |\eta| L / 2$ and $1 + |\eta| L / 2$
times $|x|^2 + |y|^2$, and if $|\eta| L < 2$ the alternating play keeps $|x_T|^2 + |y_T|^2$ between
$(2 - |\eta| L)/(2 + |\eta| L)$ and $(2 + |\eta| L)/(2 - |\eta| L)$ times $|x_0|^2 + |y_0|^2$ for
every $T$.** Let $E$ and $F$ be real inner product spaces, and let $A : F \to E$ and $B : E \to F$
be linear maps with $\langle x, A y \rangle = \langle B x, y \rangle$ for all $x \in E$ and
$y \in F$. Let $L \ge 0$ with $|A y| \le L |y|$ for every $y \in F$, let $\eta$ be a real number,
write $D(x, y) = |x|^2 + |y|^2$ and $Q(x, y) = |x|^2 + |y|^2 - \eta \langle x, A y \rangle$, and let
$(x_T, y_T)$ be the play after $T$ alternating steps $(x, y) \mapsto (x', y + \eta B x')$,
$x' = x - \eta A y$, from $(x_0, y_0)$. Then

1. $(1 - |\eta| L / 2) D(x, y) \le Q(x, y) \le (1 + |\eta| L / 2) D(x, y)$ for every pair;
2. if $|\eta| L < 2$, then for every start and every $T$,
   $\frac{2 - |\eta| L}{2 + |\eta| L} D(x_0, y_0) \le D(x_T, y_T) \le
   \frac{2 + |\eta| L}{2 - |\eta| L} D(x_0, y_0)$.

Source: derived here. -/
theorem alternating_play_bounded {A : F →ₗ[ℝ] E} {B : E →ₗ[ℝ] F}
    (hB : ∀ x y, inner ℝ x (A y) = inner ℝ (B x) y) {L : ℝ} (hL : 0 ≤ L)
    (hA : ∀ y, ‖A y‖ ≤ L * ‖y‖) (η : ℝ) :
    (∀ p : E × F, (1 - |η| * L / 2) * sqDist p ≤ turnInvariant A η p ∧
      turnInvariant A η p ≤ (1 + |η| * L / 2) * sqDist p) ∧
    (|η| * L < 2 → ∀ (p₀ : E × F) (T : ℕ),
      (2 - |η| * L) / (2 + |η| * L) * sqDist p₀ ≤ sqDist ((alternatingStep A B η)^[T] p₀) ∧
      sqDist ((alternatingStep A B η)^[T] p₀) ≤ (2 + |η| * L) / (2 - |η| * L) * sqDist p₀) := by
  have htrap : ∀ p : E × F, (1 - |η| * L / 2) * sqDist p ≤ turnInvariant A η p ∧
      turnInvariant A η p ≤ (1 + |η| * L / 2) * sqDist p := by
    intro p
    have h1 : |inner ℝ p.1 (A p.2)| ≤ L * (‖p.1‖ * ‖p.2‖) :=
      (abs_real_inner_le_norm _ _).trans (by
        calc ‖p.1‖ * ‖A p.2‖ ≤ ‖p.1‖ * (L * ‖p.2‖) :=
              mul_le_mul_of_nonneg_left (hA p.2) (norm_nonneg _)
          _ = L * (‖p.1‖ * ‖p.2‖) := by ring)
    have h2 : 2 * (‖p.1‖ * ‖p.2‖) ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
    have h3 : |η * inner ℝ p.1 (A p.2)| ≤ |η| * L / 2 * sqDist p := by
      rw [abs_mul]
      have hη := abs_nonneg η
      simp only [sqDist]
      nlinarith [mul_le_mul_of_nonneg_left h1 hη, mul_le_mul_of_nonneg_left h2
        (mul_nonneg hη hL)]
    have h4 := abs_le.1 h3
    simp only [turnInvariant, sqDist] at *
    constructor <;> nlinarith [h4.1, h4.2]
  refine ⟨htrap, fun hηL p₀ T => ?_⟩
  have hinv : turnInvariant A η ((alternatingStep A B η)^[T] p₀) = turnInvariant A η p₀ := by
    induction T with
    | zero => rfl
    | succ T ih => rw [Function.iterate_succ_apply', (step_identities hB η _).2, ih]
  obtain ⟨a1, a2⟩ := htrap ((alternatingStep A B η)^[T] p₀)
  obtain ⟨b1, b2⟩ := htrap p₀
  rw [hinv] at a1 a2
  have hc : 0 ≤ |η| * L := mul_nonneg (abs_nonneg η) hL
  have hlo : 0 < 2 - |η| * L := by linarith
  have hhi : 0 < 2 + |η| * L := by linarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hlo]
    nlinarith

/-- **Along alternating play with any real step $\eta$, $\eta B \sum_{t=1}^{T} x_t = y_T - y_0$
and $\eta A \sum_{t=0}^{T-1} y_t = x_0 - x_T$; hence, for linear maps $A$ and $B$ with
$\langle x, A y \rangle = \langle B x, y \rangle$, $|A y| \le L |y|$ for all $y$, $L \ge 0$,
$|\eta| L < 2$, $\eta \ne 0$ and $T \ge 1$, the staggered averages $\bar x$ of $x_1, \dots, x_T$
(after the steps) and $\bar y$ of $y_0, \dots, y_{T-1}$ (before them) satisfy
$|B \bar x| \le C/(|\eta| T)$ and $|A \bar y| \le C/(|\eta| T)$ with
$C = (1 + \sqrt{(2 + |\eta| L)/(2 - |\eta| L)}) \sqrt{|x_0|^2 + |y_0|^2}$.** Let $E$ and $F$ be
real inner product spaces, let $A : F \to E$ and $B : E \to F$ be linear maps, let $\eta$ be a real
number, and let $(x_t, y_t)$ be the play after $t$ alternating steps
$(x, y) \mapsto (x', y + \eta B x')$, $x' = x - \eta A y$, from $(x_0, y_0)$. Then

1. $\eta B \sum_{t=1}^{T} x_t = y_T - y_0$ for every $T$;
2. $\eta A \sum_{t=0}^{T-1} y_t = x_0 - x_T$ for every $T$;
3. if $\langle x, A y \rangle = \langle B x, y \rangle$ for all $x \in E$ and $y \in F$, $L \ge 0$,
   $|A y| \le L |y|$ for every $y \in F$, $|\eta| L < 2$, $\eta \ne 0$ and $T \ge 1$, then with
   $\bar x = \frac1T \sum_{t=1}^{T} x_t$, $\bar y = \frac1T \sum_{t=0}^{T-1} y_t$ and $C$ as
   above, $|B \bar x| \le C/(|\eta| T)$ and $|A \bar y| \le C/(|\eta| T)$.

Source: derived here. -/
theorem alternating_play_averages {A : F →ₗ[ℝ] E} {B : E →ₗ[ℝ] F} (η : ℝ) (p₀ : E × F) :
    (∀ T : ℕ, η • B (∑ t ∈ range T, ((alternatingStep A B η)^[t + 1] p₀).1) =
      ((alternatingStep A B η)^[T] p₀).2 - p₀.2) ∧
    (∀ T : ℕ, η • A (∑ t ∈ range T, ((alternatingStep A B η)^[t] p₀).2) =
      p₀.1 - ((alternatingStep A B η)^[T] p₀).1) ∧
    ((∀ x y, inner ℝ x (A y) = inner ℝ (B x) y) → ∀ {L : ℝ}, 0 ≤ L →
      (∀ y, ‖A y‖ ≤ L * ‖y‖) → |η| * L < 2 → η ≠ 0 → ∀ {T : ℕ}, 0 < T →
      ‖B ((T : ℝ)⁻¹ • ∑ t ∈ range T, ((alternatingStep A B η)^[t + 1] p₀).1)‖ ≤
          (1 + Real.sqrt ((2 + |η| * L) / (2 - |η| * L))) * Real.sqrt (sqDist p₀) /
            (|η| * T) ∧
        ‖A ((T : ℝ)⁻¹ • ∑ t ∈ range T, ((alternatingStep A B η)^[t] p₀).2)‖ ≤
          (1 + Real.sqrt ((2 + |η| * L) / (2 - |η| * L))) * Real.sqrt (sqDist p₀) /
            (|η| * T)) := by
  have hy : ∀ T : ℕ, η • B (∑ t ∈ range T, ((alternatingStep A B η)^[t + 1] p₀).1) =
      ((alternatingStep A B η)^[T] p₀).2 - p₀.2 := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, map_add, smul_add, ih, Function.iterate_succ_apply']
      simp only [alternatingStep]
      abel
  have hx : ∀ T : ℕ, η • A (∑ t ∈ range T, ((alternatingStep A B η)^[t] p₀).2) =
      p₀.1 - ((alternatingStep A B η)^[T] p₀).1 := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, map_add, smul_add, ih, Function.iterate_succ_apply' _ T]
      simp only [alternatingStep]
      abel
  refine ⟨hy, hx, fun hB {L} hL hA hηL hη {T} hT => ?_⟩
  set K := (2 + |η| * L) / (2 - |η| * L)
  have hbound := ((alternating_play_bounded hB hL hA η).2 hηL p₀ T).2
  have hK : 0 ≤ K := by
    have : 0 ≤ |η| * L := mul_nonneg (abs_nonneg η) hL
    exact div_nonneg (by linarith) (by linarith)
  have hs : 0 ≤ sqDist p₀ := by simp only [sqDist]; positivity
  have hfst : ∀ q : E × F, ‖q.1‖ ≤ Real.sqrt (sqDist q) := fun q =>
    (Real.le_sqrt (norm_nonneg _) (by simp only [sqDist]; positivity)).2
      (by simp only [sqDist]; nlinarith [sq_nonneg ‖q.2‖])
  have hsnd : ∀ q : E × F, ‖q.2‖ ≤ Real.sqrt (sqDist q) := fun q =>
    (Real.le_sqrt (norm_nonneg _) (by simp only [sqDist]; positivity)).2
      (by simp only [sqDist]; nlinarith [sq_nonneg ‖q.1‖])
  have hroot : Real.sqrt (sqDist ((alternatingStep A B η)^[T] p₀)) ≤
      Real.sqrt K * Real.sqrt (sqDist p₀) := by
    rw [← Real.sqrt_mul hK]
    exact Real.sqrt_le_sqrt hbound
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hηpos : 0 < |η| := abs_pos.2 hη
  have e1 : ‖B ((T : ℝ)⁻¹ • ∑ t ∈ range T, ((alternatingStep A B η)^[t + 1] p₀).1)‖ =
      ‖((alternatingStep A B η)^[T] p₀).2 - p₀.2‖ / (|η| * T) := by
    rw [map_smul, ← hy T, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos hTpos]
    field_simp
  have e2 : ‖A ((T : ℝ)⁻¹ • ∑ t ∈ range T, ((alternatingStep A B η)^[t] p₀).2)‖ =
      ‖p₀.1 - ((alternatingStep A B η)^[T] p₀).1‖ / (|η| * T) := by
    rw [map_smul, ← hx T, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos hTpos]
    field_simp
  rw [e1, e2]
  constructor
  · gcongr
    calc ‖((alternatingStep A B η)^[T] p₀).2 - p₀.2‖
        ≤ ‖((alternatingStep A B η)^[T] p₀).2‖ + ‖p₀.2‖ := norm_sub_le _ _
      _ ≤ Real.sqrt K * Real.sqrt (sqDist p₀) + Real.sqrt (sqDist p₀) :=
        add_le_add ((hsnd _).trans hroot) (hsnd _)
      _ = _ := by ring
  · gcongr
    calc ‖p₀.1 - ((alternatingStep A B η)^[T] p₀).1‖
        ≤ ‖p₀.1‖ + ‖((alternatingStep A B η)^[T] p₀).1‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (sqDist p₀) + Real.sqrt K * Real.sqrt (sqDist p₀) :=
        add_le_add (hfst _) ((hfst _).trans hroot)
      _ = _ := by ring

end MathlibExt.GameTheory.AlternatingGradientPlay
