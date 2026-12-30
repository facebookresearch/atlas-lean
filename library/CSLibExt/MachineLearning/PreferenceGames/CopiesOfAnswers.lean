/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.PreferenceGames.UnregularizedGame
public import CSLibExt.MachineLearning.PreferenceGames.RegularizedNash

/-!
# Copies of an answer: the images of the Nash policies and the mean win rates

A language model can write the same answer in many ways. Let $X$ be a finite set of meanings,
$Y$ a finite set of texts and $f : Y \to X$ the meaning of each text; the texts of meaning $x$
are the copies of $x$. Preferences $P(x, x')$ between meanings give the preferences
$P(f(y), f(y'))$ between texts. A law $\nu$ on the texts has the image law $f_* \nu$ on the
meanings, $f_* \nu(x) = \sum_{f(y) = x} \nu(y)$.

* `isVonNeumannWinner_copies`: if $f$ is surjective, a law $\nu$ on the texts is a von Neumann
  winner for the preferences between texts if and only if $f_* \nu$ is one for the preferences
  between meanings, and every von Neumann winner on the meanings is such an image. So the images
  of the Nash policies do not depend on the numbers of copies.
* `optimalPolicy_copies`: for a reward $r$ on the meanings, a reference law $\mu$ on the texts and
  any real coefficient $\beta$, the image of the tilted policy
  $\pi(y) \propto \mu(y) e^{r(f(y)) / \beta}$ is the tilted policy for $r$ and $f_* \mu$, and
  $\pi(y)$ is $\mu(y) / f_* \mu(f(y))$ times the mass of $f(y)$ under that policy.
* `bestResponse_copies_apply` and `bestResponse_copies`: the same for the tilt $T(\pi)(y) \propto
  \mu(y) \exp(\mathcal{P}(y \succ \pi) / \tau)$ of the regularized preference game, with any real
  $\tau$; and a law $\pi$ on the texts solves $\pi = T(\pi)$ if and only if its image solves the
  same equation on the meanings with the reference $f_* \mu$ and $\pi(y) = \mu(y)\, f_* \pi(f(y)) /
  f_* \mu(f(y))$ for every text $y$, read as $0$ when $f_* \mu(f(y)) = 0$. So copies act only
  through the mass that the reference gives to a meaning.
* `meanWinRate_eq`: the mean win rate of a text against a uniformly drawn text,
  $B(y) = \frac{1}{|Y|} \sum_{y'} P(f(y), f(y'))$, is
  $\frac{1}{|Y|} \sum_x |f^{-1}(x)|\, P(f(y), x)$, so it depends on the numbers of copies.
* `copies_change_mean_winner`: if $P(x', z) < P(x, z)$ for every meaning $x' \ne x$, there is a
  constant $K$ such that, whenever the copies of $z$ are more than $K$ times the other texts, the
  copies of $x$ have a strictly larger mean win rate than every text with a different meaning. When
  $x \ne z$, the hypothesis at $x' = z$ reads $P(z, z) < P(x, z)$, so that $x$ beats $z$ if
  $P(z, z) = 1/2$.

Preferences that depend on the wording are not treated.

## Implementation notes

The image law at $x$ is the sum of the masses of the copies of $x$, and a mean under $\nu$ of a
function of the meaning is the mean under $f_* \nu$; this gives the first items, with a section
of $f$ for the existence of a preimage. For the mean win rates, the difference of the sums of
preferences of $x$ and of $x'$ is at least $|f^{-1}(z)| (P(x, z) - P(x', z))$ minus
$\sum_u |P(x, u) - P(x', u)|$ times the number of the other texts.

## References

* T. N. Tideman, *Independence of Clones as a Criterion for Voting Rules*, Social Choice and Welfare
  4, 1987 (not read; unverified).
* F. Brandl, F. Brandt and H. G. Seedig, *Consistent Probabilistic Social Choice*, Econometrica 84,
  2016 (not read; unverified).
-/

@[expose] public section

universe u

namespace Cslib.MachineLearning.PreferenceGame.CopiesOfAnswers

open Finset KLRegularizedReward

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Mean win rate of a text against a uniformly drawn text.** Let $X$ and $Y$ be finite sets
(meanings and texts), $f : Y \to X$ the meaning of each text and $P : X \times X \to \mathbb{R}$
preferences between meanings. The mean win rate of $y \in Y$ is $B(y) = \frac{1}{|Y|} \sum_{y' \in
Y} P(f(y), f(y'))$, read as $0$ when $Y$ is empty.

Source: introduced here. -/
noncomputable def meanWinRate (P : X → X → ℝ) (f : Y → X) (y : Y) : ℝ :=
  (∑ y', P (f y) (f y')) / Fintype.card Y

/-! ### Images of laws -/

omit [Fintype X] in
-- The image law at `x` is the mass of the copies of `x`.
private lemma map_toReal (ν : PMF Y) (f : Y → X) (x : X) [DecidableEq X] :
    ((ν.map f) x).toReal = ∑ y ∈ univ.filter (fun y => f y = x), (ν y).toReal := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun y _ => ?_), sum_filter]
  · refine sum_congr rfl fun y _ => ?_
    by_cases h : f y = x
    · simp [h]
    · simp [h, Ne.symm h]
  · split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

-- A mean under a law, of a function of the meaning, is the mean under the image law.
private lemma sum_map (ν : PMF Y) (f : Y → X) (g : X → ℝ) :
    ∑ y, (ν y).toReal * g (f y) = ∑ x, ((ν.map f) x).toReal * g x := by
  classical
  simp only [map_toReal, sum_mul]
  rw [← sum_fiberwise univ f fun y => (ν y).toReal * g (f y)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
  rw [(mem_filter.1 hy).2]

-- Two laws with the same real masses are equal.
private lemma pmf_ext_toReal {Z : Type*} {p q : PMF Z} (h : ∀ a, (p a).toReal = (q a).toReal) :
    p = q :=
  PMF.ext fun a => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).1 (h a)

omit [Fintype X] [Fintype Y] in
-- The mass of a text is at most the mass of its meaning.
private lemma toReal_le_map [Finite Y] (ν : PMF Y) (f : Y → X) (y : Y) :
    (ν y).toReal ≤ ((ν.map f) (f y)).toReal := by
  classical
  have := Fintype.ofFinite Y
  rw [map_toReal]
  exact single_le_sum (f := fun y' => (ν y').toReal) (fun _ _ => ENNReal.toReal_nonneg)
    (mem_filter.2 ⟨mem_univ _, rfl⟩)

/-! ### Nash policies -/

/-- **For a surjective map from texts to meanings, copies do not change the images of the von
Neumann winners.** Let $X$ and $Y$ be finite sets (meanings and texts) and $f : Y \to X$. For a law
$\nu$ on $Y$ let $f_* \nu(x) = \sum_{y : f(y) = x} \nu(y)$ be its image on $X$. Let $P : X \times X
\to \mathbb{R}$, and for laws $\pi, \pi'$ on a finite set with preferences $Q$ write
$\mathcal{P}_Q(\pi \succ \pi') = \sum_{a, b} \pi(a) \pi'(b) Q(a, b)$; a law $\pi$ is a von Neumann
winner for $Q$ if $\mathcal{P}_Q(\pi \succ \pi') \ge 1/2$ for every law $\pi'$. Assume that $f$ is
surjective. Then:

1. a law $\nu$ on $Y$ is a von Neumann winner for $(y, y') \mapsto P(f(y), f(y'))$ if and only if
   $f_* \nu$ is a von Neumann winner for $P$;
2. every von Neumann winner $\pi$ for $P$ is $f_* \nu$ for some von Neumann winner $\nu$ for
   $(y, y') \mapsto P(f(y), f(y'))$.

Source: for preferences given by majority margins, item 1 is the consistency of maximal lotteries
under clones, known from F. Brandl, F. Brandt and H. G. Seedig, *Consistent Probabilistic Social
Choice*, Econometrica 84, 2016 (not read; unverified). Derived here: arbitrary real preferences,
item 2 and the proofs. -/
theorem isVonNeumannWinner_copies {P : X → X → ℝ} {f : Y → X} (hf : Function.Surjective f) :
    (∀ ν : PMF Y, Unregularized.IsVonNeumannWinner (fun y y' => P (f y) (f y')) ν ↔
      Unregularized.IsVonNeumannWinner P (ν.map f)) ∧
    ∀ π : PMF X, Unregularized.IsVonNeumannWinner P π →
      ∃ ν : PMF Y, Unregularized.IsVonNeumannWinner (fun y y' => P (f y) (f y')) ν ∧
        ν.map f = π := by
  have hiff : ∀ ν : PMF Y, Unregularized.IsVonNeumannWinner (fun y y' => P (f y) (f y')) ν ↔
      Unregularized.IsVonNeumannWinner P (ν.map f) := by
    intro ν
    rw [Unregularized.isVonNeumannWinner_iff_forall_pure,
      Unregularized.isVonNeumannWinner_iff_forall_pure]
    constructor
    · intro h x
      obtain ⟨y, rfl⟩ := hf x
      exact sum_map ν f (fun x' => P x' (f y)) ▸ h y
    · intro h y
      have := h (f y)
      rwa [← sum_map ν f (fun x' => P x' (f y))] at this
  refine ⟨hiff, fun π hπ => ⟨π.map (Function.surjInv hf), ?_, ?_⟩⟩
  · have e : (π.map (Function.surjInv hf)).map f = π := by
      rw [PMF.map_comp, Function.comp_def]
      simp only [Function.surjInv_eq hf]
      exact PMF.map_id π
    rw [hiff, e]
    exact hπ
  · rw [PMF.map_comp, Function.comp_def]
    simp only [Function.surjInv_eq hf]
    exact PMF.map_id π

/-! ### Policies with a relative-entropy penalty -/

/-- **Copies act on the tilted policy only through the reference mass of a meaning.** Let $X$ and
$Y$ be finite sets (meanings and texts) and $f : Y \to X$. For a law $\nu$ on $Y$ let $f_* \nu(x) =
\sum_{y : f(y) = x} \nu(y)$ be its image on $X$. Let $r : X \to \mathbb{R}$, $\mu$ a law on $Y$ and
$\beta \in \mathbb{R}$. Let $\pi(y) = \mu(y) e^{r(f(y)) / \beta} / \sum_{y'} \mu(y') e^{r(f(y')) /
\beta}$ and $\rho(x) = f_* \mu(x) e^{r(x) / \beta} / \sum_{x'} f_* \mu(x') e^{r(x') / \beta}$, with
$t / 0 = 0$. Then:

1. $f_* \pi = \rho$;
2. $\pi(y) = \mu(y)\, \rho(f(y)) / f_* \mu(f(y))$ for every $y \in Y$ (read as $0$ when
   $f_* \mu(f(y)) = 0$).

Source: derived here. -/
theorem optimalPolicy_copies (r : X → ℝ) (μ : PMF Y) (f : Y → X) (β : ℝ) :
    (optimalPolicy (fun q : Unit × Y => r (f q.2)) (fun _ => μ) β ()).map f =
      optimalPolicy (fun q : Unit × X => r q.2) (fun _ => μ.map f) β () ∧
    ∀ y, (optimalPolicy (fun q : Unit × Y => r (f q.2)) (fun _ => μ) β () y).toReal =
      (μ y).toReal * (optimalPolicy (fun q : Unit × X => r q.2) (fun _ => μ.map f) β ()
        (f y)).toReal / ((μ.map f) (f y)).toReal := by
  classical
  -- The two normalizers agree.
  have hZ : partitionFunction (fun q : Unit × Y => r (f q.2)) (fun _ => μ) β () =
      partitionFunction (fun q : Unit × X => r q.2) (fun _ => μ.map f) β () := by
    simp only [partitionFunction]
    exact sum_map μ f fun x => Real.exp (r x / β)
  set Z := partitionFunction (fun q : Unit × X => r q.2) (fun _ => μ.map f) β () with hZdef
  have hZpos : 0 < Z := partitionFunction_pos _ _ _ _
  have hY : ∀ y, (optimalPolicy (fun q : Unit × Y => r (f q.2)) (fun _ => μ) β () y).toReal =
      (μ y).toReal * Real.exp (r (f y) / β) / Z := fun y => by
    rw [optimalPolicy_toReal, hZ]
  have hX : ∀ x, (optimalPolicy (fun q : Unit × X => r q.2) (fun _ => μ.map f) β () x).toReal =
      ((μ.map f) x).toReal * Real.exp (r x / β) / Z := fun x => by
    rw [optimalPolicy_toReal]
  refine ⟨pmf_ext_toReal fun x => ?_, fun y => ?_⟩
  · rw [hX, map_toReal, map_toReal, sum_mul, sum_div]
    refine sum_congr rfl fun y hy => ?_
    rw [hY, (mem_filter.1 hy).2]
  · rw [hY, hX]
    by_cases hm : ((μ.map f) (f y)).toReal = 0
    · have h0 : (μ y).toReal = 0 :=
        le_antisymm (hm ▸ toReal_le_map μ f y) ENNReal.toReal_nonneg
      rw [h0, hm]
      simp
    · field_simp

-- The preference of a text over a law on texts is that of its meaning over the image law.
private lemma preferenceAgainst_copies (P : X → X → ℝ) (f : Y → X) (π : PMF Y) (y : Y) :
    preferenceAgainst (fun y y' => P (f y) (f y')) π y = preferenceAgainst P (π.map f) (f y) := by
  simp only [preferenceAgainst]
  exact sum_map π f fun x => P (f y) x

/-- **Copies act on the tilt of the regularized preference game only through the reference mass of a
meaning.** Let $X$ and $Y$ be finite sets (meanings and texts) and $f : Y \to X$. For a law $\nu$ on
$Y$ let $f_* \nu(x) = \sum_{y : f(y) = x} \nu(y)$ be its image on $X$. Let $P : X \times X \to
\mathbb{R}$, $\mu$ a law on $Y$ and $\tau \in \mathbb{R}$. For a finite set with preferences $Q$, a
reference law $m$ and a law $\pi$, let $T_{Q, m}(\pi)(a) = m(a) e^{\mathcal{P}_Q(a \succ \pi) /
\tau} / \sum_b m(b) e^{\mathcal{P}_Q(b \succ \pi) / \tau}$, where $\mathcal{P}_Q(a \succ \pi) =
\sum_b \pi(b) Q(a, b)$. Let $Q(y, y') = P(f(y), f(y'))$. Then for every law $\pi$ on $Y$:

1. $f_* T_{Q, \mu}(\pi) = T_{P, f_* \mu}(f_* \pi)$;
2. $T_{Q, \mu}(\pi)(y) = \mu(y)\, T_{P, f_* \mu}(f_* \pi)(f(y)) / f_* \mu(f(y))$ for every
   $y \in Y$ (read as $0$ when $f_* \mu(f(y)) = 0$).

Source: derived here. -/
theorem bestResponse_copies_apply (P : X → X → ℝ) (μ : PMF Y) (f : Y → X) (τ : ℝ) (π : PMF Y) :
    (bestResponse (fun y y' => P (f y) (f y')) μ τ π).map f =
      bestResponse P (μ.map f) τ (π.map f) ∧
    ∀ y, (bestResponse (fun y y' => P (f y) (f y')) μ τ π y).toReal =
      (μ y).toReal * (bestResponse P (μ.map f) τ (π.map f) (f y)).toReal /
        ((μ.map f) (f y)).toReal := by
  have e : bestResponse (fun y y' => P (f y) (f y')) μ τ π =
      optimalPolicy (fun q : Unit × Y => preferenceAgainst P (π.map f) (f q.2)) (fun _ => μ) τ ()
      := by
    simp only [bestResponse, preferenceAgainst_copies]
  rw [e]
  exact optimalPolicy_copies (preferenceAgainst P (π.map f)) μ f τ

/-- **A law on texts is a fixed point of the tilt of the regularized preference game if and only if
its image on the meanings is one and every meaning shares its mass among its copies like the
reference.** Let $X$ and $Y$ be finite sets (meanings and texts) and $f : Y \to X$. For a law $\nu$
on $Y$ let $f_* \nu(x) = \sum_{y : f(y) = x} \nu(y)$ be its image on $X$. Let
$P : X \times X \to \mathbb{R}$, $\mu$ a law on $Y$ and $\tau \in \mathbb{R}$. For a finite set
with preferences $Q$, a reference law $m$ and a law $\pi$, let $T_{Q, m}(\pi)(a) = m(a)
e^{\mathcal{P}_Q(a \succ \pi) / \tau} / \sum_b m(b) e^{\mathcal{P}_Q(b \succ \pi) / \tau}$, where
$\mathcal{P}_Q(a \succ \pi) = \sum_b \pi(b) Q(a, b)$. Let $Q(y, y') = P(f(y), f(y'))$. Then a law
$\pi$ on $Y$ satisfies $T_{Q, \mu}(\pi) = \pi$ if and only if

1. $T_{P, f_* \mu}(f_* \pi) = f_* \pi$, and
2. $\pi(y) = \mu(y)\, f_* \pi(f(y)) / f_* \mu(f(y))$ for every $y \in Y$ (read as $0$ when
   $f_* \mu(f(y)) = 0$).

Source: derived here. -/
theorem bestResponse_copies (P : X → X → ℝ) (μ : PMF Y) (f : Y → X) (τ : ℝ) (π : PMF Y) :
    bestResponse (fun y y' => P (f y) (f y')) μ τ π = π ↔
      bestResponse P (μ.map f) τ (π.map f) = π.map f ∧
      ∀ y, (π y).toReal = (μ y).toReal * ((π.map f) (f y)).toReal / ((μ.map f) (f y)).toReal := by
  obtain ⟨h1, h2⟩ := bestResponse_copies_apply P μ f τ π
  constructor
  · intro h
    have hmap : bestResponse P (μ.map f) τ (π.map f) = π.map f := by rw [← h1, h]
    refine ⟨hmap, fun y => ?_⟩
    rw [← hmap]
    conv_lhs => rw [← h]
    exact h2 y
  · rintro ⟨hmap, hratio⟩
    refine pmf_ext_toReal fun y => ?_
    rw [h2, hmap, hratio]

/-! ### Mean win rates -/

/-- **The mean win rate of a text is a mean over the meanings, weighted by their numbers of
copies.** Let $X$ and $Y$ be finite sets (meanings and texts) and $f : Y \to X$. Let
$P : X \times X \to \mathbb{R}$ and, for $y \in Y$, let
$B(y) = \frac{1}{|Y|} \sum_{y' \in Y} P(f(y), f(y'))$. Then
$$B(y) = \frac{1}{|Y|} \sum_{x \in X} |f^{-1}(x)|\, P(f(y), x).$$

Source: derived here. -/
theorem meanWinRate_eq [DecidableEq X] (P : X → X → ℝ) (f : Y → X) (y : Y) :
    meanWinRate P f y =
      (∑ x, ((univ.filter fun y' => f y' = x).card : ℝ) * P (f y) x) / Fintype.card Y := by
  rw [meanWinRate, ← sum_fiberwise univ f fun y' => P (f y) (f y')]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun y' hy' => by rw [(mem_filter.1 hy').2]

omit [Fintype X] [Fintype Y] in
/-- **If $x$ is preferred to $z$ more than every other meaning is, enough copies of $z$ give every
copy of $x$ a strictly larger mean win rate than every text with a different meaning.** Let $X$ be a
finite set (meanings), $P : X \times X \to \mathbb{R}$, and $x, z \in X$ with $P(x', z) < P(x, z)$
for every $x' \ne x$. Then there is $K \in \mathbb{R}$ such that, for every finite set $Y$ (texts)
and every $f : Y \to X$ with $K\, |\{y : f(y) \ne z\}| < |\{y : f(y) = z\}|$, every $y$ with
$f(y) = x$ and every $y'$ with $f(y') \ne x$ satisfy $B(y') < B(y)$, where
$B(y) = \frac{1}{|Y|} \sum_{w \in Y} P(f(y), f(w))$.

Source: derived here. It shows that the text of best mean win rate fails the independence of clones,
a criterion for voting rules introduced by T. N. Tideman, *Independence of Clones as a Criterion for
Voting Rules*, Social Choice and Welfare 4, 1987 (not read; unverified). -/
theorem copies_change_mean_winner [Finite X] [DecidableEq X] {P : X → X → ℝ} {x z : X}
    (hz : ∀ x', x' ≠ x → P x' z < P x z) :
    ∃ K : ℝ, ∀ {Y : Type u} [Fintype Y] (f : Y → X),
      K * ((univ.filter fun y => f y ≠ z).card : ℝ) < (univ.filter fun y => f y = z).card →
      ∀ y y', f y = x → f y' ≠ x → meanWinRate P f y' < meanWinRate P f y := by
  have := Fintype.ofFinite X
  -- The constant: for each other meaning, the total gap of preferences over the gap at `z`.
  set D : X → ℝ := fun x' => ∑ u, |P x u - P x' u| with hD
  refine ⟨∑ x' ∈ univ.filter (· ≠ x), D x' / (P x z - P x' z), fun {Y} _ f hK y y' hy hy' => ?_⟩
  set x' := f y' with hx'
  have hδ : 0 < P x z - P x' z := sub_pos.2 (hz x' hy')
  have hD0 : 0 ≤ D x' := sum_nonneg fun u _ => abs_nonneg _
  set S : ℝ := ((univ.filter fun y => f y ≠ z).card : ℝ) with hS
  set c : ℝ := ((univ.filter fun y => f y = z).card : ℝ) with hc
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  -- The constant is at least the ratio for `x'`.
  have hKx : D x' / (P x z - P x' z) ≤ ∑ x'' ∈ univ.filter (· ≠ x), D x'' / (P x z - P x'' z) :=
    single_le_sum (f := fun x'' => D x'' / (P x z - P x'' z))
      (fun x'' hx'' => div_nonneg (sum_nonneg fun u _ => abs_nonneg _)
        (sub_pos.2 (hz x'' (mem_filter.1 hx'').2)).le) (mem_filter.2 ⟨mem_univ _, hy'⟩)
  have hcmp : D x' * S < c * (P x z - P x' z) := by
    have h1 : D x' / (P x z - P x' z) * S < c :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hKx hS0) hK
    rwa [div_mul_eq_mul_div, div_lt_iff₀ hδ] at h1
  -- The difference of the sums of preferences is positive.
  have hsplit : ∑ w, (P x (f w) - P x' (f w)) =
      ∑ w ∈ univ.filter (fun w => f w = z), (P x (f w) - P x' (f w)) +
        ∑ w ∈ univ.filter (fun w => ¬ f w = z), (P x (f w) - P x' (f w)) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have h1 : ∑ w ∈ univ.filter (fun w => f w = z), (P x (f w) - P x' (f w)) =
      c * (P x z - P x' z) := by
    rw [hc, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2]
  have h2 : -(D x' * S) ≤ ∑ w ∈ univ.filter (fun w => ¬ f w = z), (P x (f w) - P x' (f w)) := by
    rw [hS, mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_neg_distrib]
    refine sum_le_sum fun w _ => ?_
    have := single_le_sum (f := fun u => |P x u - P x' u|) (fun _ _ => abs_nonneg _)
      (mem_univ (f w))
    have := neg_abs_le (P x (f w) - P x' (f w))
    simp only [hD] at *
    linarith
  have hpos : ∑ w, P x' (f w) < ∑ w, P x (f w) := by
    have : 0 < ∑ w, (P x (f w) - P x' (f w)) := by
      rw [hsplit, h1]
      linarith
    rw [sum_sub_distrib] at this
    linarith
  have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨y⟩)
  rw [meanWinRate, meanWinRate, ← hx', hy]
  exact div_lt_div_of_pos_right hpos hcard

end Cslib.MachineLearning.PreferenceGame.CopiesOfAnswers
