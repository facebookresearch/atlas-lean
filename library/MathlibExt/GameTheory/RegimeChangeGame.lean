/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# A regime-change game with uniform noise

A continuum of players, for example many language-model agents deciding whether to join an attack,
face a regime of strength $\theta$. At each state $\theta$ the signals are distributed uniformly
across the players on $[\theta - \sigma/2, \theta + \sigma/2]$, $\sigma > 0$, and by assumption a
player believes $\theta$ uniform on $[x - \sigma/2, x + \sigma/2]$ after the signal $x$: this is the
posterior for the flat improper prior on $\mathbb{R}$, which is not itself modelled. Under a
threshold rule the players with signals at most $x_0$ attack; the regime falls when the share of
attackers is at least $\theta$; an attack pays $1 - c$ if the regime falls and $-c$ otherwise, with
$c \in (0, 1)$, and not attacking pays $0$. Which thresholds are equilibria, and when does the
regime fall?

* `share_eq`: for $\sigma > 0$, under the threshold $x_0$ the share of attackers at $\theta$ is
  $(x_0 - \theta)/\sigma + 1/2$ clamped to $[0, 1]$.
* `measureReal_share_le`: for $\sigma > 0$, the player with the signal $x_0$ believes that
  share uniform on $[0, 1]$.
* `fallProb_eq`: for $\sigma > 0$, the regime falls exactly at the states up to a fall point
  $\theta^*$, and a player with the signal $x$ expects a fall with probability
  $(\theta^* - x)/\sigma + 1/2$ clamped to $[0, 1]$.
* `fallPoint_eq`: for $\sigma > 0$ and $c \in (0, 1)$, under the threshold
  $(1 - c) + \sigma (1/2 - c)$ the fall point is $1 - c$.
* `isEquilibriumThreshold_iff`: for $\sigma > 0$ and $c \in (0, 1)$, among threshold rules the
  unique equilibrium threshold is $(1 - c) + \sigma (1/2 - c)$.

**Reading.** For signals uniform across the players on $[\theta - \sigma/2, \theta + \sigma/2]$ with
$\sigma > 0$, players who believe $\theta$ uniform on an interval of length $\sigma$ around their
signal, and an attack cost $c \in (0, 1)$, the only threshold rule that is an equilibrium makes the
regime fall exactly when $\theta \le 1 - c$, whatever the size of the noise. With $c = 3/10$ the
threshold is $71/100$ for $\sigma = 1/20$ and $11/10$ for $\sigma = 2$, and in both cases the regime
falls exactly for $\theta \le 7/10$. At the marginal signal the belief about the share of attackers
is uniform on $[0, 1]$ for every $\sigma > 0$.

## References

* S. Morris and H. S. Shin, *Unique equilibrium in a model of self-fulfilling currency attacks*,
  American Economic Review 88 (1998).
* H. Carlsson and E. van Damme, *Global games and equilibrium selection*, Econometrica 61 (1993).
* S. Morris and H. S. Shin, *Global games: theory and applications*, in *Advances in Economics and
  Econometrics*, Cambridge University Press (2003).
-/

@[expose] public section

namespace MathlibExt.GameTheory.RegimeChangeGame

open MeasureTheory ProbabilityTheory Set

/-- **The uniform law on $[c - \sigma/2, c + \sigma/2]$**, Lebesgue measure conditioned on that
interval. It is the distribution of the signals across the players at the state $c$, and by
assumption the belief about the state of a player with the signal $c$, the posterior for the flat
improper prior on $\mathbb{R}$. For $\sigma \le 0$ it is the zero measure.

Source: introduced here as notation. -/
noncomputable def uniformAround (σ c : ℝ) : Measure ℝ :=
  volume[|Icc (c - σ / 2) (c + σ / 2)]

/-- **The share of attackers at the state $\theta$ when the players with signals at most $x_0$
attack**, for signals uniform on $[\theta - \sigma/2, \theta + \sigma/2]$ given $\theta$,
$\sigma > 0$. For $\sigma \le 0$ it is $0$.

Source: introduced here as notation. -/
noncomputable def share (σ x₀ θ : ℝ) : ℝ :=
  (uniformAround σ θ).real (Iic x₀)

/-- **The probability that the regime falls, for a player with the signal $x$ who believes $\theta$
uniform on $[x - \sigma/2, x + \sigma/2]$, when the players with signals at most $x_0$ attack.** The
regime falls at $\theta$ when the share of attackers is at least $\theta$. For $\sigma \le 0$ it is
$0$.

Source: introduced here as notation. -/
noncomputable def fallProb (σ x₀ x : ℝ) : ℝ :=
  (uniformAround σ x).real {θ | θ ≤ share σ x₀ θ}

/-- **The gain of attacking over not attacking, for a player with the signal $x$ who believes
$\theta$ uniform on $[x - \sigma/2, x + \sigma/2]$, when the players with signals at most $x_0$
attack.** An attack pays $1 - c$ if the regime falls and $-c$ otherwise; not attacking pays $0$. For
$\sigma \le 0$ it is $0$.

Source: introduced here as notation. -/
noncomputable def attackGain (c σ x₀ x : ℝ) : ℝ :=
  ∫ θ, (if θ ≤ share σ x₀ θ then 1 - c else -c) ∂(uniformAround σ x)

/-- **An equilibrium threshold of the regime-change game.** The threshold rule in which the players
with signals at most $x_0$ attack is an equilibrium when attacking is a best reply for every signal
below $x_0$ and not attacking is a best reply for every signal above $x_0$, for players who believe
$\theta$ uniform on $[x - \sigma/2, x + \sigma/2]$ and pay $c$ for an attack; the single signal
$x_0$ is left out. The condition is meant for $\sigma > 0$; for $\sigma \le 0$ every threshold
satisfies it.

Source: in substance, the threshold equilibria of S. Morris and H. S. Shin, *Unique equilibrium in a
model of self-fulfilling currency attacks*, American Economic Review 88 (1998); written here through
the gain of attacking. -/
def IsEquilibriumThreshold (c σ x₀ : ℝ) : Prop :=
  (∀ x < x₀, 0 ≤ attackGain c σ x₀ x) ∧ ∀ x, x₀ < x → attackGain c σ x₀ x ≤ 0

/-- **The fall point $\max(0, \min(1, (x_0 + \sigma/2)/(1 + \sigma)))$ of the threshold $x_0$.** For
$\sigma > 0$ it is the largest state at which the regime falls when the players with signals at most
$x_0$ attack.

Source: introduced here as notation. -/
noncomputable def fallPoint (σ x₀ : ℝ) : ℝ :=
  max 0 (min 1 ((x₀ + σ / 2) / (1 + σ)))

/-! ### Helper lemmas -/

-- The uniform law on an interval of length σ > 0 gives the set `Iic t` the clamped value.
private lemma uniformAround_Iic {σ : ℝ} (hσ : 0 < σ) (c t : ℝ) :
    (uniformAround σ c).real (Iic t) = max 0 (min 1 ((t - c) / σ + 1 / 2)) := by
  have hI : Icc (c - σ / 2) (c + σ / 2) ∩ Iic t = Icc (c - σ / 2) (min (c + σ / 2) t) := by
    ext θ
    simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]
    tauto
  rw [measureReal_def, uniformAround, cond_apply measurableSet_Icc, hI, Real.volume_Icc,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal']
  have h2 : c + σ / 2 - (c - σ / 2) = σ := by ring
  rw [h2]
  rcases le_total t (c - σ / 2) with h | h
  · have h1 : min (c + σ / 2) t - (c - σ / 2) ≤ 0 := by
      have := min_le_right (c + σ / 2) t
      linarith
    have h3 : (t - c) / σ + 1 / 2 ≤ 0 := by
      rw [div_add' _ _ _ hσ.ne', div_nonpos_iff]
      right
      constructor <;> linarith
    rw [max_eq_right h1, max_eq_left ((min_le_right _ _).trans h3)]
    ring
  · rcases le_total t (c + σ / 2) with h' | h'
    · rw [min_eq_right h', max_eq_left (by linarith), min_eq_right, max_eq_right]
      · field_simp
        ring
      · rw [div_add' _ _ _ hσ.ne']
        exact div_nonneg (by linarith) hσ.le
      · rw [div_add' _ _ _ hσ.ne', div_le_one hσ]
        linarith
    · rw [min_eq_left h', max_eq_left (by linarith), min_eq_left, max_eq_right zero_le_one]
      · field_simp
        ring
      · rw [div_add' _ _ _ hσ.ne', le_div_iff₀ hσ]
        linarith

/-- **When the players with signals at most $x_0$ attack and the signals are uniform on
$[\theta - \sigma/2, \theta + \sigma/2]$ given $\theta$, $\sigma > 0$, the share of attackers at
$\theta$ is $(x_0 - \theta)/\sigma + 1/2$ clamped to $[0, 1]$.**

Source: derived here. -/
theorem share_eq {σ : ℝ} (hσ : 0 < σ) (x₀ θ : ℝ) :
    share σ x₀ θ = max 0 (min 1 ((x₀ - θ) / σ + 1 / 2)) :=
  uniformAround_Iic hσ θ x₀

-- The regime falls at θ exactly when θ is at most the fall point.
private lemma falls_iff {σ : ℝ} (hσ : 0 < σ) (x₀ θ : ℝ) :
    θ ≤ share σ x₀ θ ↔ θ ≤ fallPoint σ x₀ := by
  rw [share_eq hσ, fallPoint]
  have key : θ ≤ (x₀ - θ) / σ + 1 / 2 ↔ θ ≤ (x₀ + σ / 2) / (1 + σ) := by
    rw [div_add' _ _ _ hσ.ne', le_div_iff₀ hσ, le_div_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
  simp only [le_max_iff, le_min_iff, key]

-- The uniform law on an interval of positive length is a probability measure.
private lemma isProbabilityMeasure_uniformAround {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    IsProbabilityMeasure (uniformAround σ c) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

-- The set of states at which the regime falls.
private lemma fallSet_eq {σ : ℝ} (hσ : 0 < σ) (x₀ : ℝ) :
    {θ | θ ≤ share σ x₀ θ} = Iic (fallPoint σ x₀) := by
  ext θ
  exact falls_iff hσ x₀ θ

-- The gain of attacking is the probability of a fall minus the cost.
private lemma attackGain_eq {σ : ℝ} (hσ : 0 < σ) (c x₀ x : ℝ) :
    attackGain c σ x₀ x = fallProb σ x₀ x - c := by
  have := isProbabilityMeasure_uniformAround hσ x
  have h : (fun θ => if θ ≤ share σ x₀ θ then 1 - c else -c) =
      fun θ => (Iic (fallPoint σ x₀)).indicator 1 θ - c := by
    funext θ
    by_cases hθ : θ ≤ fallPoint σ x₀
    · simp [indicator, hθ, (falls_iff hσ x₀ θ).2 hθ]
    · have : ¬ θ ≤ share σ x₀ θ := fun h' => hθ ((falls_iff hσ x₀ θ).1 h')
      simp [indicator, hθ, this]
  rw [attackGain, h, integral_sub _ (integrable_const c), integral_indicator_one measurableSet_Iic,
    integral_const, fallProb, fallSet_eq hσ]
  · simp
  · exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic

-- A clamped value strictly between 0 and 1 is the value itself.
private lemma eq_of_clamp_eq {u c : ℝ} (hc : 0 < c) (hc1 : c < 1) (h : max 0 (min 1 u) = c) :
    u = c := by
  rcases le_total u 0 with hu | hu
  · rw [min_eq_right (by linarith), max_eq_left hu] at h
    linarith
  · rcases le_total u 1 with hu1 | hu1
    · rwa [min_eq_right hu1, max_eq_right hu] at h
    · rw [min_eq_left hu1, max_eq_right zero_le_one] at h
      linarith

/-! ### Documented results -/

/-- **In the regime-change game with signals uniform across the players on
$[\theta - \sigma/2, \theta + \sigma/2]$ at the state $\theta$, $\sigma > 0$, under the threshold
$x_0$, the player with the signal $x_0$ who believes $\theta$ uniform on
$[x_0 - \sigma/2, x_0 + \sigma/2]$ believes the share of attackers uniform on $[0, 1]$.** A
continuum of players face a regime of strength $\theta$. At each state $\theta$ the signals are
distributed uniformly across the players on $[\theta - \sigma/2, \theta + \sigma/2]$, $\sigma > 0$;
by assumption a player with the signal $x$ believes $\theta$ uniform on
$[x - \sigma/2, x + \sigma/2]$, the posterior for the flat improper prior on $\mathbb{R}$, which is
not itself modelled. Under a threshold rule the players with signals at most $x_0$ attack; the
regime falls when the share of attackers is at least $\theta$, and an attack pays $1 - c$ if the
regime falls and $-c$ otherwise, while not attacking pays $0$. For every $s \in [0, 1]$, that player
gives probability $s$ to a share of attackers at most $s$.

Source: in substance, the uniform belief about the share at the marginal signal is in S. Morris and
H. S. Shin, *Global games: theory and applications*, in *Advances in Economics and Econometrics*,
Cambridge University Press (2003). The statement is written here for uniform signals, and its proof
is derived here. -/
theorem measureReal_share_le {σ : ℝ} (hσ : 0 < σ) (x₀ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (uniformAround σ x₀).real {θ | share σ x₀ θ ≤ s} = s := by
  obtain ⟨hs0, hs1⟩ := hs
  have hmeas : MeasurableSet {θ | share σ x₀ θ ≤ s} := by
    have : {θ | share σ x₀ θ ≤ s} = {θ | max 0 (min 1 ((x₀ - θ) / σ + 1 / 2)) ≤ s} := by
      ext θ
      simp [share_eq hσ]
    rw [this]
    exact measurableSet_le (by fun_prop) measurable_const
  have hset : Icc (x₀ - σ / 2) (x₀ + σ / 2) ∩ {θ | share σ x₀ θ ≤ s} =
      Icc (x₀ + σ / 2 - s * σ) (x₀ + σ / 2) := by
    ext θ
    simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq, share_eq hσ]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hL0 : 0 ≤ (x₀ - θ) / σ + 1 / 2 := by
        rw [div_add' _ _ _ hσ.ne']
        exact div_nonneg (by linarith) hσ.le
      have hL1 : (x₀ - θ) / σ + 1 / 2 ≤ 1 := by
        rw [div_add' _ _ _ hσ.ne', div_le_one hσ]
        linarith
      rw [min_eq_right hL1, max_eq_right hL0, div_add' _ _ _ hσ.ne', div_le_iff₀ hσ] at h3
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨by nlinarith, h2⟩, ?_⟩
      have hL0 : 0 ≤ (x₀ - θ) / σ + 1 / 2 := by
        rw [div_add' _ _ _ hσ.ne']
        exact div_nonneg (by linarith) hσ.le
      have hL1 : (x₀ - θ) / σ + 1 / 2 ≤ 1 := by
        rw [div_add' _ _ _ hσ.ne', div_le_one hσ]
        nlinarith
      rw [min_eq_right hL1, max_eq_right hL0, div_add' _ _ _ hσ.ne', div_le_iff₀ hσ]
      linarith
  rw [measureReal_def, uniformAround, cond_apply measurableSet_Icc, hset, Real.volume_Icc,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by nlinarith)]
  have e : x₀ + σ / 2 - (x₀ + σ / 2 - s * σ) = s * σ := by ring
  have e2 : x₀ + σ / 2 - (x₀ - σ / 2) = σ := by ring
  rw [e, e2]
  field_simp

/-- **In the regime-change game with signals uniform across the players on
$[\theta - \sigma/2, \theta + \sigma/2]$ at the state $\theta$, $\sigma > 0$, under the threshold
$x_0$, the regime falls exactly at the states up to the fall point $\theta^*$, and a player with the
signal $x$ who believes $\theta$ uniform on $[x - \sigma/2, x + \sigma/2]$ expects a fall with
probability $(\theta^* - x)/\sigma + 1/2$ clamped to $[0, 1]$.** A continuum of players face a
regime of strength $\theta$. At each state $\theta$ the signals are distributed uniformly across the
players on $[\theta - \sigma/2, \theta + \sigma/2]$, $\sigma > 0$; by assumption a player with the
signal $x$ believes $\theta$ uniform on $[x - \sigma/2, x + \sigma/2]$, the posterior for the flat
improper prior on $\mathbb{R}$, which is not itself modelled. Under a threshold rule the players
with signals at most $x_0$ attack; the regime falls when the share of attackers is at least
$\theta$, and an attack pays $1 - c$ if the regime falls and $-c$ otherwise, while not attacking
pays $0$.

Source: derived here. -/
theorem fallProb_eq {σ : ℝ} (hσ : 0 < σ) (x₀ x : ℝ) :
    {θ | θ ≤ share σ x₀ θ} = Iic (fallPoint σ x₀) ∧
      fallProb σ x₀ x = max 0 (min 1 ((fallPoint σ x₀ - x) / σ + 1 / 2)) := by
  refine ⟨fallSet_eq hσ x₀, ?_⟩
  rw [fallProb, fallSet_eq hσ, uniformAround_Iic hσ]

/-- **In the regime-change game with signals uniform across the players on
$[\theta - \sigma/2, \theta + \sigma/2]$ at the state $\theta$, $\sigma > 0$, and an attack cost
$c \in (0, 1)$, under the threshold $(1 - c) + \sigma (1/2 - c)$ the fall point is $1 - c$.** A
continuum of players face a regime of strength $\theta$. At each state $\theta$ the signals are
distributed uniformly across the players on $[\theta - \sigma/2, \theta + \sigma/2]$, $\sigma > 0$;
by assumption a player with the signal $x$ believes $\theta$ uniform on
$[x - \sigma/2, x + \sigma/2]$, the posterior for the flat improper prior on $\mathbb{R}$, which is
not itself modelled. Under a threshold rule the players with signals at most $x_0$ attack; the
regime falls when the share of attackers is at least $\theta$, and an attack pays $1 - c$ if the
regime falls and $-c$ otherwise, while not attacking pays $0$. The fall point of a threshold $x_0$
is $\max(0, \min(1, (x_0 + \sigma/2)/(1 + \sigma)))$; for $x_0 = (1 - c) + \sigma (1/2 - c)$ it is
$1 - c$.

Source: in substance, S. Morris and H. S. Shin, *Unique equilibrium in a model of self-fulfilling
currency attacks*, American Economic Review 88 (1998). The statement is written here for uniform
signals and every $\sigma > 0$, and its proof is derived here. -/
theorem fallPoint_eq {c σ : ℝ} (hc : 0 < c) (hc1 : c < 1) (hσ : 0 < σ) :
    fallPoint σ (1 - c + σ * (1 / 2 - c)) = 1 - c := by
  have h : (1 - c + σ * (1 / 2 - c) + σ / 2) / (1 + σ) = 1 - c := by
    rw [div_eq_iff (by linarith)]
    ring
  rw [fallPoint, h, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- **In the regime-change game with signals uniform across the players on
$[\theta - \sigma/2, \theta + \sigma/2]$ at the state $\theta$, $\sigma > 0$, and an attack cost
$c \in (0, 1)$, among threshold rules the unique equilibrium threshold is
$(1 - c) + \sigma (1/2 - c)$, for players who believe $\theta$ uniform on
$[x - \sigma/2, x + \sigma/2]$ after the signal $x$.** A continuum of players face a regime of
strength $\theta$. At each state $\theta$ the signals are distributed uniformly across the players
on $[\theta - \sigma/2, \theta + \sigma/2]$, $\sigma > 0$; by assumption a player with the signal
$x$ believes $\theta$ uniform on $[x - \sigma/2, x + \sigma/2]$, the posterior for the flat improper
prior on $\mathbb{R}$, which is not itself modelled. Under a threshold rule the players with signals
at most $x_0$ attack; the regime falls when the share of attackers is at least $\theta$, and an
attack pays $1 - c$ if the regime falls and $-c$ otherwise, while not attacking pays $0$. A
threshold $x_0$ is an equilibrium threshold if and only if $x_0 = (1 - c) + \sigma (1/2 - c)$.

Source: in substance, the unique threshold equilibrium of a currency attack with noisy signals is in
S. Morris and H. S. Shin, *Unique equilibrium in a model of self-fulfilling currency attacks*,
American Economic Review 88 (1998); selection of an equilibrium by noisy signals goes back to H.
Carlsson and E. van Damme, *Global games and equilibrium selection*, Econometrica 61 (1993). The
statement is written here for uniform signals and every $\sigma > 0$, and its proof is derived here.
-/
theorem isEquilibriumThreshold_iff {c σ : ℝ} (hc : 0 < c) (hc1 : c < 1) (hσ : 0 < σ) (x₀ : ℝ) :
    IsEquilibriumThreshold c σ x₀ ↔ x₀ = 1 - c + σ * (1 / 2 - c) := by
  have hf : ∀ x, attackGain c σ x₀ x =
      max 0 (min 1 ((fallPoint σ x₀ - x) / σ + 1 / 2)) - c := fun x => by
    rw [attackGain_eq hσ, (fallProb_eq hσ x₀ x).2]
  simp only [IsEquilibriumThreshold, hf, sub_nonneg, sub_nonpos]
  constructor
  · rintro ⟨hlow, hhigh⟩
    -- by continuity the marginal type is indifferent
    have hcont : Continuous fun x => max 0 (min 1 ((fallPoint σ x₀ - x) / σ + 1 / 2)) := by
      fun_prop
    have h1 : c ≤ max 0 (min 1 ((fallPoint σ x₀ - x₀) / σ + 1 / 2)) :=
      ge_of_tendsto ((hcont.tendsto x₀).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall (s := Iio x₀) fun x hx => hlow x hx)
    have h2 : max 0 (min 1 ((fallPoint σ x₀ - x₀) / σ + 1 / 2)) ≤ c :=
      le_of_tendsto ((hcont.tendsto x₀).mono_left
        (nhdsWithin_le_nhds (s := Ioi x₀)))
        (eventually_nhdsWithin_of_forall (s := Ioi x₀) fun x hx => hhigh x hx)
    have hL := eq_of_clamp_eq hc hc1 (le_antisymm h2 h1)
    have hF : fallPoint σ x₀ = x₀ + σ * (c - 1 / 2) := by
      rw [div_add' _ _ _ hσ.ne', div_eq_iff hσ.ne'] at hL
      linarith
    have hu := hF
    rw [fallPoint] at hu
    rcases le_total ((x₀ + σ / 2) / (1 + σ)) 0 with h0 | h0
    · rw [min_eq_right (by linarith), max_eq_left h0] at hu
      rw [div_nonpos_iff] at h0
      rcases h0 with ⟨-, h0⟩ | ⟨h0, -⟩
      · linarith
      · nlinarith [mul_pos hσ (sub_pos.2 hc1)]
    · rcases le_total ((x₀ + σ / 2) / (1 + σ)) 1 with h1' | h1'
      · rw [min_eq_right h1', max_eq_right h0, div_eq_iff (by linarith)] at hu
        nlinarith
      · rw [min_eq_left h1', max_eq_right zero_le_one] at hu
        rw [le_div_iff₀ (by linarith)] at h1'
        nlinarith
  · rintro rfl
    rw [fallPoint_eq hc hc1 hσ]
    have hmid : (1 - c - (1 - c + σ * (1 / 2 - c))) / σ + 1 / 2 = c := by
      field_simp
      ring
    constructor
    · intro x hx
      have hL : c < (1 - c - x) / σ + 1 / 2 := by
        have := div_lt_div_of_pos_right (by linarith : 1 - c - (1 - c + σ * (1 / 2 - c)) <
          1 - c - x) hσ
        linarith
      exact le_max_of_le_right (le_min hc1.le hL.le)
    · intro x hx
      have hL : (1 - c - x) / σ + 1 / 2 < c := by
        have := div_lt_div_of_pos_right (by linarith : 1 - c - x <
          1 - c - (1 - c + σ * (1 / 2 - c))) hσ
        linarith
      exact max_le hc.le ((min_le_right _ _).trans hL.le)

end MathlibExt.GameTheory.RegimeChangeGame

end
