/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryEloUpdate

/-!
# The ranking of a Bradley–Terry fit depends on who plays whom

Models, or players, are ranked by a Bradley–Terry fit of the results of pairwise comparisons. Some
pairs are compared often, others rarely, others never. Does the ranking depend on who plays whom?
Here $P(i, j)$ is the probability that $i$ beats $j$, $w(i, j) = w(j, i)$ is the share of the games
between $i$ and $j$, and a fit is a vector of ratings $s$ at which the gradient of the loss
$L(s) = \sum_{i, j} w(i, j) P(i, j) (-\log P_s(i \succ j))$ vanishes, with
$P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$ and a scale $\sigma > 0$.

* `IsFit`: the gradient of the loss vanishes at the ratings.
* `isFit_iff`: a fit is a solution of the equations $\sum_j w(i, j)(P(i, j) - P_s(i \succ j)) = 0$,
  one for each player; when all $w(i, j) P(i, j) \ge 0$, a fit is a point of least loss.
* `fits_up_to_constant`: when any two players are linked by a chain of compared pairs (weights
  $w \ge 0$, positive along the chain), two fits differ by a constant; if the Bradley–Terry model
  holds, $P(i, j) = P_{s^*}(i \succ j)$ for all pairs, the fits are exactly $s^*$ plus a constant,
  whatever such weights.
* `cycle_schedule_decides`: for three players each of whom beats the next with probability $q$,
  weight $a$ on the pair $\{0, 1\}$ and $c$ on the two others: for $0 < q < 1$ and $a, c > 0$ there
  is a fit; for $q > 1/2$ and $a > c > 0$, in every fit the winner of the pair compared most is
  first and its loser last; for $a = c > 0$ all ratings are equal.
* `common_opponent_fits`: when one player $o$ is compared with everybody and nobody else is
  compared, and $0 < P(i, o) < 1$ for every $i \ne o$, there is a fit, and the fits give each other
  player $i$ the rating $s_o + \sigma \log(P(i, o)/(1 - P(i, o)))$, so they order the other players
  by their probability of beating $o$, whatever their results against each other.

**Reading.** With exact win probabilities that follow the Bradley–Terry model, every schedule in
which any two players are linked by a chain of compared pairs gives the same ratings up to a
constant. When the model does not hold, the schedule can decide the order: in the cycle with
$q > 1/2$, by symmetry each of the three players can be made first (not formalized); and with games
only against a common opponent, a player who beats every other player more often than not can be
rated below all of them except the common opponent (a test with $P(0, j) = 51/100$ for every
$j \ne 0$ and $P(j, o) = 99/100$ for the two others). So a ranking by such a fit can only be read
together with the list of the pairs compared. Not claimed: random numbers of games, confidence
intervals, other models, a best schedule.

## References

* R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete Block Designs: I. The Method of Paired
  Comparisons*, Biometrika 39 (1952), 324–345 (not read; unverified).
* E. Zermelo, *Die Berechnung der Turnier-Ergebnisse als ein Maximumproblem der
  Wahrscheinlichkeitsrechnung*, Mathematische Zeitschrift 29 (1929), 436–460 (not read; unverified).
* L. R. Ford, Jr., *Solution of a Ranking Problem from Binary Comparisons*, American Mathematical
  Monthly 64 (1957), 28–33 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.EloRating

open Real Finset Filter Topology
open scoped Gradient

variable {ι : Type*} [Fintype ι]

/-- **Fit of Bradley–Terry ratings.** Let $\iota$ be a finite set of players, $\sigma$ a real scale
and $w, P : \iota \times \iota \to \mathbb{R}$. For ratings $s \in \mathbb{R}^\iota$ let
$P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$, with $t/0 = 0$. The ratings $s$ are a fit when
the gradient of

$$L(s) = \sum_{i, j} w(i, j)\, P(i, j)\, \bigl(-\log P_s(i \succ j)\bigr)$$

vanishes at $s$.

Source: introduced here. Background: R. A. Bradley and M. E. Terry, *Rank Analysis of Incomplete
Block Designs: I. The Method of Paired Comparisons*, Biometrika 39 (1952), 324–345 (not read;
unverified). -/
noncomputable def IsFit (σ : ℝ) (w P : ι → ι → ℝ) (s : EuclideanSpace ℝ ι) : Prop :=
  ∇ (fun s ↦ ∑ i, ∑ j, w i j * P i j * pairLoss σ i j s) s = 0

-- The coordinates of the gradient of the population loss.
private theorem gradient_apply {σ : ℝ} {w P : ι → ι → ℝ} (hw : ∀ i j, w i j = w j i)
    (hP : ∀ i j, P i j + P j i = 1) (s : EuclideanSpace ℝ ι) (k : ι) :
    (∇ (fun s ↦ ∑ i, ∑ j, w i j * P i j * pairLoss σ i j s) s) k =
      -(1 / σ) * ∑ j, w k j * (P k j - winProb σ s k j) := by
  classical
  rw [((populationLoss_spec σ fun i j ↦ w i j * P i j).1 s).gradient]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    gameDir, WithLp.ofLp_sub, Pi.sub_apply, PiLp.single_apply, EuclideanSpace.single]
  have h1 : ∀ x y, w x y * P x y * (-((1 - winProb σ s x y) / σ) *
      ((if k = x then 1 else 0) - if k = y then 1 else 0)) =
      (if k = x then w x y * P x y * (-((1 - winProb σ s x y) / σ)) else 0) -
        (if k = y then w x y * P x y * (-((1 - winProb σ s x y) / σ)) else 0) := by
    intro x y; split_ifs <;> ring
  simp_rw [h1, sum_sub_distrib]
  rw [Finset.sum_comm (f := fun x y ↦ if k = y then w x y * P x y * (-((1 - winProb σ s x y) / σ))
    else 0)]
  set F : ι → ι → ℝ := fun x y ↦ w x y * P x y * -((1 - winProb σ s x y) / σ) with hF
  have e1 : (∑ x, ∑ y, if k = x then F x y else 0) = ∑ y, F k y := by
    rw [Fintype.sum_eq_single k (fun x hx ↦ by simp [Ne.symm hx])]
    simp
  have e2 : (∑ y, ∑ x, if k = y then F x y else 0) = ∑ x, F x k := by
    rw [Fintype.sum_eq_single k (fun y hy ↦ by simp [Ne.symm hy])]
    simp
  rw [e1, e2, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hPj : P j k = 1 - P k j := by linarith [hP k j]
  simp only [hF]
  rw [hw j k, hPj, winProb_swap σ s k j]
  ring

-- A convex function with zero gradient at `x` is least at `x`.
private theorem le_of_convexOn_of_hasGradientAt_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x : E}
    (h : HasGradientAt f 0 x) (y : E) : f x ≤ f y := by
  set g : ℝ → ℝ := fun t ↦ f (x + t • (y - x)) with hg
  have hconv : ConvexOn ℝ Set.univ g := by
    have := hf.comp_affineMap (AffineMap.lineMap x y)
    rw [Set.preimage_univ] at this
    convert this using 1
    funext t
    simp [hg, AffineMap.lineMap_apply, add_comm]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) ((1 : ℝ) • (y - x)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hf' : HasFDerivAt f (0 : StrongDual ℝ E) (x + (0 : ℝ) • (y - x)) := by
    rw [zero_smul, add_zero]
    have := hasGradientAt_iff_hasFDerivAt.1 h
    simpa using this
  have hderiv : HasDerivAt g 0 0 := by
    have := hf'.comp_hasDerivAt (0 : ℝ) hline
    convert this using 1
    rfl
  have := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) one_pos hderiv
  simp only [slope_def_field, sub_zero, div_one, hg, zero_smul, add_zero, one_smul,
    add_sub_cancel] at this
  linarith

/-- **For a scale $\sigma > 0$, symmetric weights and probabilities with $P(i, j) + P(j, i) = 1$,
the ratings $s$ are a fit exactly when $\sum_j w(i, j)(P(i, j) - P_s(i \succ j)) = 0$ for every
player $i$; when all $w(i, j) P(i, j) \ge 0$, a fit is a point of least loss.** Let $\iota$ be a
finite set of players, $\sigma > 0$ a scale, $P(i, j)$ reals with $P(i, j) + P(j, i) = 1$ for all
$i, j$ (so $P(i, i) = 1/2$), read as the probability that $i$ beats $j$, and $w(i, j) = w(j, i)$
real weights, read as the shares of the games between $i$ and $j$. For ratings
$s \in \mathbb{R}^\iota$ let $P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$, and call $s$ a fit
when the gradient of $L(s) = \sum_{i, j} w(i, j) P(i, j) (-\log P_s(i \succ j))$ vanishes at $s$.
Then:

1. $s$ is a fit if and only if $\sum_j w(i, j)\,(P(i, j) - P_s(i \succ j)) = 0$ for every $i$;
2. if $w(i, j) P(i, j) \ge 0$ for all $i, j$ and $s$ is a fit, then $L(s) \le L(s')$ for every
   $s' \in \mathbb{R}^\iota$.

Source: derived here. -/
theorem isFit_iff {σ : ℝ} (hσ : 0 < σ) {w P : ι → ι → ℝ} (hw : ∀ i j, w i j = w j i)
    (hP : ∀ i j, P i j + P j i = 1) (s : EuclideanSpace ℝ ι) :
    (IsFit σ w P s ↔ ∀ k, ∑ j, w k j * (P k j - winProb σ s k j) = 0) ∧
    ((∀ i j, 0 ≤ w i j * P i j) → IsFit σ w P s → ∀ s', ∑ i, ∑ j, w i j * P i j * pairLoss σ i j s ≤
      ∑ i, ∑ j, w i j * P i j * pairLoss σ i j s') := by
  refine ⟨⟨fun h k ↦ ?_, fun h ↦ ?_⟩, fun hwP hfit s' ↦ ?_⟩
  · have := congrArg (fun v : EuclideanSpace ℝ ι ↦ v k) h
    simp only [gradient_apply hw hP s k, PiLp.zero_apply] at this
    have hne : -(1 / σ) ≠ 0 := by simp [hσ.ne']
    exact (mul_eq_zero.1 this).resolve_left hne
  · refine PiLp.ext fun k ↦ ?_
    rw [gradient_apply hw hP s k, h k, mul_zero, PiLp.zero_apply]
  · classical
    obtain ⟨hgrad, hconv⟩ := populationLoss_spec σ fun i j ↦ w i j * P i j
    have h0 : HasGradientAt (fun s ↦ ∑ i, ∑ j, w i j * P i j * pairLoss σ i j s) 0 s := by
      have h1 := hgrad s
      beta_reduce at h1
      have hG := h1.gradient.symm.trans hfit
      rwa [hG] at h1
    exact le_of_convexOn_of_hasGradientAt_zero (hconv hwP) h0 s'

/-! ### Fits for different schedules -/

omit [Fintype ι] in
-- The win probability through the rating difference.
private theorem winProb_eq (σ : ℝ) (s : EuclideanSpace ℝ ι) (i j : ι) :
    winProb σ s i j = sigmoid ((s i - s j) / σ) := rfl

-- `(d' - d) (σ(d/σ) - σ(d'/σ)) ≤ 0`, with equality only when `d = d'`.
private theorem mul_sigmoid_sub_nonpos {σ : ℝ} (hσ : 0 < σ) (d d' : ℝ) :
    (d' - d) * (sigmoid (d / σ) - sigmoid (d' / σ)) ≤ 0 ∧
      ((d' - d) * (sigmoid (d / σ) - sigmoid (d' / σ)) = 0 → d = d') := by
  rcases lt_trichotomy d d' with h | h | h
  · have : sigmoid (d / σ) < sigmoid (d' / σ) :=
      sigmoid_strictMono (div_lt_div_of_pos_right h hσ)
    exact ⟨by nlinarith, fun h0 ↦ by nlinarith⟩
  · subst h; simp
  · have : sigmoid (d' / σ) < sigmoid (d / σ) :=
      sigmoid_strictMono (div_lt_div_of_pos_right h hσ)
    exact ⟨by nlinarith, fun h0 ↦ by nlinarith⟩

/-- **For a scale $\sigma > 0$, nonnegative symmetric weights such that any two players are linked
by a chain of compared pairs, and probabilities with $P(i, j) + P(j, i) = 1$, two fits differ by a
constant; if $P(i, j) = P_{s^*}(i \succ j)$ for all pairs, the fits are exactly $s^*$ plus a
constant.** Let $\iota$ be a finite set of players, $\sigma > 0$ a scale, $P(i, j)$ reals with
$P(i, j) + P(j, i) = 1$ for all $i, j$ (so $P(i, i) = 1/2$), read as the probability that $i$ beats
$j$, and $w(i, j) = w(j, i)$ real weights, read as the shares of the games between $i$ and $j$. For
ratings $s \in \mathbb{R}^\iota$ let $P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$, and call
$s$ a fit when the gradient of $L(s) = \sum_{i, j} w(i, j) P(i, j) (-\log P_s(i \succ j))$ vanishes
at $s$. Assume $w(i, j) \ge 0$ for all $i, j$, and that for any two players $i, j$ there is a chain
$i = k_0, k_1, \dots, k_m = j$ with $w(k_{l-1}, k_l) > 0$ for every $l$. Then:

1. if $s$ and $s'$ are fits, there is a real $c$ with $s'_k = s_k + c$ for every $k$;
2. if $P(i, j) = P_{s^*}(i \succ j)$ for all $i, j$, for some $s^* \in \mathbb{R}^\iota$, then $s$
   is a fit if and only if $s_k = s^*_k + c$ for every $k$ and some real $c$.

Source: derived here. Background for ratings from connected comparisons: E. Zermelo, *Die Berechnung
der Turnier-Ergebnisse als ein Maximumproblem der Wahrscheinlichkeitsrechnung*, Mathematische
Zeitschrift 29 (1929), 436–460 (not read; unverified); L. R. Ford, Jr., *Solution of a Ranking
Problem from Binary Comparisons*, American Mathematical Monthly 64 (1957), 28–33 (not read;
unverified). -/
theorem fits_up_to_constant {σ : ℝ} (hσ : 0 < σ) {w P : ι → ι → ℝ} (hw : ∀ i j, w i j = w j i)
    (hw0 : ∀ i j, 0 ≤ w i j) (hconn : ∀ i j, Relation.ReflTransGen (fun a b ↦ 0 < w a b) i j)
    (hP : ∀ i j, P i j + P j i = 1) :
    (∀ s s', IsFit σ w P s → IsFit σ w P s' → ∃ c, ∀ k, s' k = s k + c) ∧
    ∀ sstar : EuclideanSpace ℝ ι, (∀ i j, P i j = winProb σ sstar i j) →
      ∀ s, IsFit σ w P s ↔ ∃ c, ∀ k, s k = sstar k + c := by
  have hdiff : ∀ s s', IsFit σ w P s → IsFit σ w P s' → ∃ c, ∀ k, s' k = s k + c := by
    intro s s' hs hs'
    have e := (isFit_iff hσ hw hP s).1.1 hs
    have e' := (isFit_iff hσ hw hP s').1.1 hs'
    set u : ι → ℝ := fun k ↦ s' k - s k with hu
    set T : ι → ι → ℝ := fun k j ↦
      w k j * ((u k - u j) * (winProb σ s k j - winProb σ s' k j)) with hT
    have hE : ∀ k, ∑ j, w k j * (winProb σ s k j - winProb σ s' k j) = 0 := by
      intro k
      have := congrArg₂ (· - ·) (e' k) (e k)
      simp only [sub_zero, ← sum_sub_distrib] at this
      rw [← this]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    -- the paired sum vanishes
    have hsum : ∑ k, ∑ j, T k j = 0 := by
      have h1 : ∑ k, ∑ j, w k j * (u k * (winProb σ s k j - winProb σ s' k j)) = 0 := by
        refine sum_eq_zero fun k _ ↦ ?_
        have : ∑ j, w k j * (u k * (winProb σ s k j - winProb σ s' k j)) =
            u k * ∑ j, w k j * (winProb σ s k j - winProb σ s' k j) := by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
        rw [this, hE k, mul_zero]
      have h2 : ∑ k, ∑ j, w k j * (u j * (winProb σ s k j - winProb σ s' k j)) = 0 := by
        rw [sum_comm]
        refine sum_eq_zero fun j _ ↦ ?_
        have : ∑ k, w k j * (u j * (winProb σ s k j - winProb σ s' k j)) =
            -(u j * ∑ k, w j k * (winProb σ s j k - winProb σ s' j k)) := by
          rw [mul_sum, ← sum_neg_distrib]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [hw k j, winProb_swap σ s j k, winProb_swap σ s' j k]
          ring
        rw [this, hE j, mul_zero, neg_zero]
      have : ∑ k, ∑ j, T k j = ∑ k, ∑ j, w k j * (u k * (winProb σ s k j - winProb σ s' k j)) -
          ∑ k, ∑ j, w k j * (u j * (winProb σ s k j - winProb σ s' k j)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun j _ ↦ by simp only [hT]; ring
      rw [this, h1, h2, sub_zero]
    -- every term is nonpositive, so every term vanishes
    have hterm : ∀ k j, T k j = (s' k - s' j - (s k - s j)) * w k j *
        (sigmoid ((s k - s j) / σ) - sigmoid ((s' k - s' j) / σ)) := by
      intro k j; simp only [hT, hu, winProb_eq]; ring
    have hnonpos : ∀ k j, T k j ≤ 0 := by
      intro k j
      rw [hterm]
      have := (mul_sigmoid_sub_nonpos hσ (s k - s j) (s' k - s' j)).1
      nlinarith [hw0 k j]
    have hzero : ∀ k j, T k j = 0 := by
      intro k j
      have hk := (sum_eq_zero_iff_of_nonpos fun k _ ↦ sum_nonpos fun j _ ↦ hnonpos k j).1 hsum k
        (mem_univ k)
      exact (sum_eq_zero_iff_of_nonpos fun j _ ↦ hnonpos k j).1 hk j (mem_univ j)
    have hedge : ∀ a b, 0 < w a b → u a = u b := by
      intro a b hab
      have h0 := hzero a b
      rw [hterm] at h0
      have h0' : (s' a - s' b - (s a - s b)) * (sigmoid ((s a - s b) / σ) -
          sigmoid ((s' a - s' b) / σ)) = 0 := by
        have : w a b * ((s' a - s' b - (s a - s b)) * (sigmoid ((s a - s b) / σ) -
            sigmoid ((s' a - s' b) / σ))) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hab.ne'
      have := (mul_sigmoid_sub_nonpos hσ (s a - s b) (s' a - s' b)).2 h0'
      simp only [hu]
      linarith
    have hconst : ∀ a b, u a = u b := by
      intro a b
      induction hconn a b with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hedge _ _ hbc)
    by_cases hne : Nonempty ι
    · obtain ⟨a⟩ := hne
      exact ⟨u a, fun k ↦ by have := hconst k a; simp only [hu] at this; linarith⟩
    · exact ⟨0, fun k ↦ absurd ⟨k⟩ hne⟩
  refine ⟨hdiff, fun sstar hstar s ↦ ⟨fun hs ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩⟩
  · have hfit : IsFit σ w P sstar := (isFit_iff hσ hw hP sstar).1.2 fun k ↦
      sum_eq_zero fun j _ ↦ by rw [hstar k j, sub_self, mul_zero]
    exact hdiff sstar s hfit hs
  · refine (isFit_iff hσ hw hP s).1.2 fun k ↦ sum_eq_zero fun j _ ↦ ?_
    rw [hstar k j, winProb_eq, winProb_eq, hc k, hc j]
    ring_nf

/-! ### A cycle of three players -/

-- The three score equations of the cycle.
private theorem cycle_equations {σ : ℝ} (hσ : 0 < σ) {w P : Fin 3 → Fin 3 → ℝ} {q a c : ℝ}
    (hw : ∀ i j, w i j = w j i) (hw01 : w 0 1 = a) (hw12 : w 1 2 = c) (hw20 : w 2 0 = c)
    (hP : ∀ i j, P i j + P j i = 1) (h01 : P 0 1 = q) (h12 : P 1 2 = q) (h20 : P 2 0 = q)
    (s : EuclideanSpace ℝ (Fin 3)) :
    IsFit σ w P s ↔ a * (q - winProb σ s 0 1) - c * (q - winProb σ s 2 0) = 0 ∧
      -(a * (q - winProb σ s 0 1)) + c * (q - winProb σ s 1 2) = 0 ∧
      c * (q - winProb σ s 2 0) - c * (q - winProb σ s 1 2) = 0 := by
  have hdiag : ∀ k, P k k - winProb σ s k k = 0 := by
    intro k
    have h := hP k k
    rw [winProb_eq, sub_self, zero_div, sigmoid_zero]
    linarith
  have hrev : ∀ i j, P i j = q → P j i - winProb σ s j i = -(q - winProb σ s i j) := by
    intro i j hij
    rw [winProb_swap σ s i j]
    linarith [hP i j]
  have S0 : ∑ j, w 0 j * (P 0 j - winProb σ s 0 j) =
      a * (q - winProb σ s 0 1) - c * (q - winProb σ s 2 0) := by
    rw [Fin.sum_univ_three, hdiag 0, hrev 2 0 h20, h01, hw01, hw 0 2, hw20]
    ring
  have S1 : ∑ j, w 1 j * (P 1 j - winProb σ s 1 j) =
      -(a * (q - winProb σ s 0 1)) + c * (q - winProb σ s 1 2) := by
    rw [Fin.sum_univ_three, hdiag 1, hrev 0 1 h01, h12, hw 1 0, hw01, hw12]
    ring
  have S2 : ∑ j, w 2 j * (P 2 j - winProb σ s 2 j) =
      c * (q - winProb σ s 2 0) - c * (q - winProb σ s 1 2) := by
    rw [Fin.sum_univ_three, hdiag 2, hrev 1 2 h12, h20, hw20, hw 2 1, hw12]
    ring
  rw [(isFit_iff hσ hw hP s).1]
  constructor
  · intro h
    exact ⟨S0 ▸ h 0, S1 ▸ h 1, S2 ▸ h 2⟩
  · rintro ⟨e0, e1, e2⟩ k
    fin_cases k
    · exact S0.trans e0
    · exact S1.trans e1
    · exact S2.trans e2

/-- **For three players each of whom beats the next with probability $q$, a scale $\sigma > 0$ and
weights $a$ on the pair $\{0, 1\}$ and $c$ on the pairs $\{1, 2\}$ and $\{2, 0\}$: for $0 < q < 1$
and $a, c > 0$ there is a fit; for $q > 1/2$ and $a > c > 0$ every fit has $s_1 < s_2 < s_0$; for
$a = c > 0$ every fit has equal ratings.** Let $\sigma > 0$ and let $P(i, j)$, for
$i, j \in \{0, 1, 2\}$, satisfy $P(i, j) + P(j, i) = 1$ and $P(0, 1) = P(1, 2) = P(2, 0) = q$. Let
$w(i, j) = w(j, i)$ be real weights with $w(0, 1) = a$ and $w(1, 2) = w(2, 0) = c$; the weights
$w(i, i)$ are arbitrary. For ratings $s$ let $P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$, and
call $s$ a fit when the gradient of $\sum_{i, j} w(i, j) P(i, j) (-\log P_s(i \succ j))$ vanishes at
$s$. Then:

1. if $0 < q < 1$, $a > 0$ and $c > 0$, there is a fit;
2. if $q > 1/2$ and $0 < c < a$, every fit has $s_1 < s_2 < s_0$: the winner of the pair compared
   most is first, and its loser is last;
3. if $a = c > 0$, every fit has $s_0 = s_1 = s_2$.

Source: derived here. -/
theorem cycle_schedule_decides {σ : ℝ} (hσ : 0 < σ) {w P : Fin 3 → Fin 3 → ℝ} {q a c : ℝ}
    (hw : ∀ i j, w i j = w j i) (hw01 : w 0 1 = a) (hw12 : w 1 2 = c) (hw20 : w 2 0 = c)
    (hP : ∀ i j, P i j + P j i = 1) (h01 : P 0 1 = q) (h12 : P 1 2 = q) (h20 : P 2 0 = q) :
    (0 < q → q < 1 → 0 < a → 0 < c → ∃ s, IsFit σ w P s) ∧
    ∀ s, IsFit σ w P s →
      (1 / 2 < q → 0 < c → c < a → s 1 < s 2 ∧ s 2 < s 0) ∧
      (0 < a → a = c → s 0 = s 1 ∧ s 1 = s 2) := by
  have heq := cycle_equations hσ hw hw01 hw12 hw20 hP h01 h12 h20
  refine ⟨fun hq0 hq1 ha hc ↦ ?_, fun s hs ↦ ?_⟩
  · -- a zero of `a (q - σ(x)) - c (q - σ(-x/2))` by the intermediate value theorem
    set h : ℝ → ℝ := fun x ↦ a * (q - sigmoid x) - c * (q - sigmoid (-x / 2)) with hh
    have hcont : Continuous h := by fun_prop
    have htop : Tendsto h atTop (𝓝 (a * (q - 1) - c * (q - 0))) := by
      refine ((tendsto_sigmoid_atTop.const_sub q).const_mul a).sub
        ((((tendsto_sigmoid_atBot.comp ?_)).const_sub q).const_mul c)
      exact (tendsto_neg_atTop_atBot.atBot_div_const two_pos)
    have hbot : Tendsto h atBot (𝓝 (a * (q - 0) - c * (q - 1))) := by
      refine ((tendsto_sigmoid_atBot.const_sub q).const_mul a).sub
        ((((tendsto_sigmoid_atTop.comp ?_)).const_sub q).const_mul c)
      exact (tendsto_neg_atBot_atTop.atTop_div_const two_pos)
    obtain ⟨X, hX⟩ := (htop.eventually (gt_mem_nhds (show a * (q - 1) - c * (q - 0) < 0 by
      nlinarith))).exists
    obtain ⟨Y, hY⟩ := (hbot.eventually (lt_mem_nhds (show 0 < a * (q - 0) - c * (q - 1) by
      nlinarith))).exists
    obtain ⟨x, hx⟩ := intermediate_value_univ X Y hcont ⟨hX.le, hY.le⟩
    refine ⟨WithLp.toLp 2 ![0, -(σ * x), -(σ * x) / 2], (heq _).2 ?_⟩
    have p01 : winProb σ (WithLp.toLp 2 ![0, -(σ * x), -(σ * x) / 2]) 0 1 = sigmoid x := by
      rw [winProb_eq]; congr 1; simp; field_simp
    have p12 : winProb σ (WithLp.toLp 2 ![0, -(σ * x), -(σ * x) / 2]) 1 2 = sigmoid (-x / 2) := by
      rw [winProb_eq]; congr 1; simp; field_simp; ring
    have p20 : winProb σ (WithLp.toLp 2 ![0, -(σ * x), -(σ * x) / 2]) 2 0 = sigmoid (-x / 2) := by
      rw [winProb_eq]; congr 1; simp; field_simp
    rw [p01, p12, p20]
    simp only [hh] at hx
    exact ⟨by linarith, by linarith, by ring⟩
  obtain ⟨e0, e1, e2⟩ := (heq s).1 hs
  -- the three rating differences along the cycle
  set d1 := s 0 - s 1 with hd1
  set d2 := s 1 - s 2 with hd2
  set d3 := s 2 - s 0 with hd3
  have hp01 : winProb σ s 0 1 = sigmoid (d1 / σ) := rfl
  have hp12 : winProb σ s 1 2 = sigmoid (d2 / σ) := rfl
  have hp20 : winProb σ s 2 0 = sigmoid (d3 / σ) := rfl
  have hsum : d1 + d2 + d3 = 0 := by simp only [hd1, hd2, hd3]; ring
  have hinj : ∀ x y : ℝ, sigmoid (x / σ) = sigmoid (y / σ) → x = y := by
    intro x y hxy
    have := sigmoid_strictMono.injective hxy
    field_simp at this
    linarith
  refine ⟨fun hq hc hca ↦ ?_, fun ha hac ↦ ?_⟩
  · have h23 : d2 = d3 := by
      apply hinj
      rw [← hp12, ← hp20]
      have : c * (q - winProb σ s 2 0) = c * (q - winProb σ s 1 2) := by linarith
      have := mul_left_cancel₀ hc.ne' this
      linarith
    have hneg : d2 < 0 := by
      by_contra hge
      push Not at hge
      have hd1le : d1 ≤ 0 := by linarith
      have hp1 : sigmoid (d1 / σ) ≤ 1 / 2 := by
        rw [one_div, ← sigmoid_zero]
        exact sigmoid_strictMono.monotone (div_nonpos_of_nonpos_of_nonneg hd1le hσ.le)
      have hg1 : 0 < q - sigmoid (d1 / σ) := by linarith
      have hg2 : q - sigmoid (d1 / σ) < q - sigmoid (d2 / σ) := by
        rw [hp01, hp12] at e1
        nlinarith
      have : d2 / σ < d1 / σ := sigmoid_strictMono.lt_iff_lt.1 (by linarith)
      have : d2 < d1 := (div_lt_div_iff_of_pos_right hσ).1 this
      linarith
    constructor
    · simp only [hd2] at hneg; linarith
    · have : d3 < 0 := by linarith
      simp only [hd3] at this; linarith
  · subst hac
    have g12 : sigmoid (d1 / σ) = sigmoid (d2 / σ) := by
      rw [← hp01, ← hp12]
      have := mul_left_cancel₀ ha.ne' (show a * (q - winProb σ s 0 1) = a * (q - winProb σ s 1 2)
        by linarith)
      linarith
    have g13 : sigmoid (d1 / σ) = sigmoid (d3 / σ) := by
      rw [← hp01, ← hp20]
      have := mul_left_cancel₀ ha.ne' (show a * (q - winProb σ s 0 1) = a * (q - winProb σ s 2 0)
        by linarith)
      linarith
    have := hinj _ _ g12
    have := hinj _ _ g13
    constructor
    · have : d1 = 0 := by linarith
      simp only [hd1] at this; linarith
    · have : d2 = 0 := by linarith
      simp only [hd2] at this; linarith

/-! ### A common opponent -/

-- The logistic function at the log-odds of `p ∈ (0, 1)` is `p`.
private theorem sigmoid_log_odds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    sigmoid (log (p / (1 - p))) = p := by
  have h1 : 0 < 1 - p := by linarith
  rw [sigmoid_def, exp_neg, exp_log (div_pos hp0 h1), inv_div]
  field_simp
  ring

/-- **For a scale $\sigma > 0$, when comparisons are only against $o$, with positive symmetric
weights and $0 < P(i, o) < 1$ for each $i \ne o$, and complementary win probabilities, a fit exists,
the fits are the ratings with $s_i - s_o = \sigma \log(P(i, o)/(1 - P(i, o)))$ for every $i \ne o$,
and they order the players other than $o$ by their probability of beating $o$.** Let $\iota$ be a
finite set of players, $\sigma > 0$ a scale, $P(i, j)$ reals with $P(i, j) + P(j, i) = 1$ for all
$i, j$ (so $P(i, i) = 1/2$), read as the probability that $i$ beats $j$, and $w(i, j) = w(j, i)$
real weights, read as the shares of the games between $i$ and $j$. For ratings
$s \in \mathbb{R}^\iota$ let $P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$, and call $s$ a fit
when the gradient of $L(s) = \sum_{i, j} w(i, j) P(i, j) (-\log P_s(i \succ j))$ vanishes at $s$.
Let $o$ be a player with $w(i, o) > 0$ and $0 < P(i, o) < 1$ for every $i \ne o$, and $w(i, j) = 0$
for distinct $i, j$ both different from $o$. Then:

1. $s$ is a fit if and only if $s_i - s_o = \sigma \log\bigl(P(i, o)/(1 - P(i, o))\bigr)$ for every
   $i \ne o$;
2. there is a fit;
3. in every fit, for $i, j \ne o$: $s_i < s_j$ if and only if $P(i, o) < P(j, o)$.

Source: derived here. -/
theorem common_opponent_fits {σ : ℝ} (hσ : 0 < σ) {w P : ι → ι → ℝ} (o : ι)
    (hw : ∀ i j, w i j = w j i) (hwo : ∀ i j, i ≠ o → j ≠ o → i ≠ j → w i j = 0)
    (hpos : ∀ i, i ≠ o → 0 < w i o) (hP : ∀ i j, P i j + P j i = 1)
    (hP01 : ∀ i, i ≠ o → 0 < P i o ∧ P i o < 1) :
    (∀ s : EuclideanSpace ℝ ι,
      IsFit σ w P s ↔ ∀ i, i ≠ o → s i - s o = σ * log (P i o / (1 - P i o))) ∧
    (∃ s, IsFit σ w P s) ∧
    ∀ s, IsFit σ w P s → ∀ i j, i ≠ o → j ≠ o → (s i < s j ↔ P i o < P j o) := by
  classical
  have hdiag : ∀ (s : EuclideanSpace ℝ ι) k, P k k - winProb σ s k k = 0 := by
    intro s k
    have h := hP k k
    rw [winProb_eq, sub_self, zero_div, sigmoid_zero]
    linarith
  -- the equation of a player other than `o`, and the equation of `o`
  have hother : ∀ (s : EuclideanSpace ℝ ι) k, k ≠ o →
      ∑ j, w k j * (P k j - winProb σ s k j) = w k o * (P k o - winProb σ s k o) := by
    intro s k hk
    refine Fintype.sum_eq_single o fun j hj ↦ ?_
    by_cases hjk : j = k
    · rw [hjk, hdiag s k, mul_zero]
    · rw [hwo k j hk hj (Ne.symm hjk), zero_mul]
  have hopp : ∀ s : EuclideanSpace ℝ ι, ∑ j, w o j * (P o j - winProb σ s o j) =
      -∑ j, w j o * (P j o - winProb σ s j o) := by
    intro s
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have hPoj : P o j = 1 - P j o := by linarith [hP j o]
    rw [hw o j, winProb_swap σ s j o, hPoj]
    ring
  -- one equation is the log-odds
  have hone : ∀ (s : EuclideanSpace ℝ ι) k, k ≠ o →
      (P k o - winProb σ s k o = 0 ↔ s k - s o = σ * log (P k o / (1 - P k o))) := by
    intro s k hk
    obtain ⟨h0, h1⟩ := hP01 k hk
    rw [winProb_eq, sub_eq_zero]
    constructor
    · intro h
      have := sigmoid_strictMono.injective ((sigmoid_log_odds h0 h1).trans h)
      rw [this]; field_simp
    · intro h
      rw [h, mul_div_cancel_left₀ _ hσ.ne', sigmoid_log_odds h0 h1]
  have hiff : ∀ s : EuclideanSpace ℝ ι,
      IsFit σ w P s ↔ ∀ i, i ≠ o → s i - s o = σ * log (P i o / (1 - P i o)) := by
    intro s
    rw [(isFit_iff hσ hw hP s).1]
    constructor
    · intro h i hi
      have := (hother s i hi).symm.trans (h i)
      exact (hone s i hi).1 ((mul_eq_zero.1 this).resolve_left (hpos i hi).ne')
    · intro h k
      have hk0 : ∀ i, i ≠ o → P i o - winProb σ s i o = 0 := fun i hi ↦ (hone s i hi).2 (h i hi)
      by_cases hk : k = o
      · rw [hk, hopp s, neg_eq_zero]
        refine sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j = o
        · rw [hj, hdiag s o, mul_zero]
        · rw [hk0 j hj, mul_zero]
      · rw [hother s k hk, hk0 k hk, mul_zero]
  refine ⟨hiff, ⟨WithLp.toLp 2 fun i ↦ if i = o then 0 else σ * log (P i o / (1 - P i o)),
    (hiff _).2 fun i hi ↦ by simp [hi]⟩, fun s hs i j hi hj ↦ ?_⟩
  have hsi := (hiff s).1 hs i hi
  have hsj := (hiff s).1 hs j hj
  obtain ⟨hi0, hi1⟩ := hP01 i hi
  obtain ⟨hj0, hj1⟩ := hP01 j hj
  have hpi : 0 < P i o / (1 - P i o) := div_pos hi0 (by linarith)
  have hpj : 0 < P j o / (1 - P j o) := div_pos hj0 (by linarith)
  have h1 : s i < s j ↔ log (P i o / (1 - P i o)) < log (P j o / (1 - P j o)) := by
    have hm : σ * log (P i o / (1 - P i o)) < σ * log (P j o / (1 - P j o)) ↔
        log (P i o / (1 - P i o)) < log (P j o / (1 - P j o)) := mul_lt_mul_iff_of_pos_left hσ
    rw [← hm]
    constructor <;> intro h <;> linarith
  rw [h1, log_lt_log_iff hpi hpj, div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

end Cslib.MachineLearning.EloRating
