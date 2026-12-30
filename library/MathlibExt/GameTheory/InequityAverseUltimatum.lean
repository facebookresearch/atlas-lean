/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ContinuousUltimatum
import Mathlib.Tactic

/-!
# The ultimatum game with inequity-averse players: offers refused below α/(1 + 2α)

Two players split one unit: the proposer demands a share $x \in [0, 1]$, the offer to the responder
being $1 - x$; if the responder accepts, the proposer gets $x$ and the responder $1 - x$, and if it
refuses both get $0$. A player with envy $\alpha$ and guilt $\beta$ values the split (own, other)
at own $- \alpha \max(\text{other} - \text{own}, 0) - \beta \max(\text{own} - \text{other}, 0)$.
For a responder with envy $\alpha_R \ge 0$ and guilt $\beta_R < 1$ and a proposer with envy
$\alpha_P \ge 0$, in every pure subgame-perfect equilibrium the responder accepts every offer above
$\alpha_R/(1 + 2\alpha_R)$ and refuses every offer below it, and the proposer offers
$\alpha_R/(1 + 2\alpha_R)$ when its guilt is below $1/2$ and $1/2$ when it is above $1/2$; with
guilt exactly $1/2$ it demands any share between $1/2$ and the largest accepted one.

* `fsUtility`: the utility of a player with envy $\alpha$ and guilt $\beta$.
* `payoffs`, `strategicForm`, `IsSubgamePerfect`: the payoffs of a response, $0$ for both after a
  refusal; the strategic form on demands in $[0, 1]$ and full response plans; pure subgame
  perfection.
* `accept_iff`: a responder with envy $\alpha \ge 0$ and guilt $\beta < 1$ weakly prefers
  accepting a demand $x$ exactly when the offer $1 - x$ is at least $\alpha/(1 + 2\alpha)$, strictly
  exactly when it is above.
* `isSubgamePerfect_iff_of_lt`: for $\alpha_P \ge 0$, $\beta_P < 1/2$, $\alpha_R \ge 0$ and
  $\beta_R < 1$, the pure subgame-perfect profiles are those in which the responder accepts exactly
  the offers of at least $\alpha_R/(1 + 2\alpha_R)$ and the proposer offers
  $\alpha_R/(1 + 2\alpha_R)$.
* `isSubgamePerfect_iff_of_gt`: for $\alpha_P \ge 0$, $\beta_P > 1/2$, $\alpha_R \ge 0$ and
  $\beta_R < 1$, those in which the responder accepts every offer above and refuses every offer
  below $\alpha_R/(1 + 2\alpha_R)$ and the proposer offers $1/2$.
* `isSubgamePerfect_iff_of_eq`: for $\alpha_P \ge 0$, $\beta_P = 1/2$, $\alpha_R \ge 0$ and
  $\beta_R < 1$, those in which the responder accepts every offer above and refuses every offer
  below $\alpha_R/(1 + 2\alpha_R)$ and the proposer's demand, between $1/2$ and the largest accepted
  demand, is accepted.

**Reading.** A responder with envy $1$ and guilt below $1$ refuses every offer below $1/3$, such as
$0.3$, although it would get money; a proposer with guilt below $1/2$ then offers exactly $1/3$ and
keeps $2/3$. With envy $2$ the threshold is $2/5$. A responder without envy has the threshold $0$,
and a proposer with guilt below $1/2$ then offers nothing.

## References

* E. Fehr and K. M. Schmidt, *A theory of fairness, competition, and cooperation*, The Quarterly
  Journal of Economics 114 (1999).
* W. Güth, R. Schmittberger and B. Schwarze, *An experimental analysis of ultimatum bargaining*,
  Journal of Economic Behavior and Organization 3 (1982).
* R. Selten, *Spieltheoretische Behandlung eines Oligopolmodells mit Nachfrageträgheit*,
  Zeitschrift für die gesamte Staatswissenschaft 121 (1965).
-/

@[expose] public section

namespace MathlibExt.GameTheory.InequityAverseUltimatum

open scoped unitInterval
open MathlibExt.GameTheory.ContinuousUltimatum (Strategy profile)

/-- **The utility of a player with envy $\alpha$ and guilt $\beta$: own
$- \alpha \max(\text{other} - \text{own}, 0) - \beta \max(\text{own} - \text{other}, 0)$.** For
reals $\alpha$, $\beta$ and the shares own and other of a player and of the other player, the
player's money minus $\alpha$ times the amount by which it is behind and minus $\beta$ times the
amount by which it is ahead.

Source: the inequity-averse utility of E. Fehr and K. M. Schmidt, *A theory of fairness,
competition, and cooperation*, The Quarterly Journal of Economics 114 (1999), for two players. -/
noncomputable def fsUtility (α β own other : ℝ) : ℝ :=
  own - α * max (other - own) 0 - β * max (own - other) 0

/-- **The payoffs of a response to a demand $x$: the utilities of the split $(x, 1 - x)$ if the
responder accepts, and $0$ for both if it refuses.** For the envies and guilts of the proposer and
of the responder, a demand $x \in [0, 1]$ and a response, the pair of the proposer's utility of the
split $(x, 1 - x)$ and the responder's utility of $(1 - x, x)$ when the response is to accept, and
$(0, 0)$ when it is to refuse; $0$ is the utility of the split $(0, 0)$ for every envy and guilt.

Source: the ultimatum game of W. Güth, R. Schmittberger and B. Schwarze, *An experimental analysis
of ultimatum bargaining*, Journal of Economic Behavior and Organization 3 (1982), with the utilities
of E. Fehr and K. M. Schmidt, *A theory of fairness, competition, and cooperation*, The Quarterly
Journal of Economics 114 (1999). -/
noncomputable def payoffs (αP βP αR βR : ℝ) (x : I) (accept : Bool) : ℝ × ℝ :=
  if accept then (fsUtility αP βP x (1 - x), fsUtility αR βR (1 - x) x) else (0, 0)

/-- **The strategic form of the ultimatum game with inequity-averse players.** A demand
$x \in [0, 1]$ of the proposer and a full response plan $f$ of the responder, a response to every
demand, give the payoffs of the response $f(x)$ to the demand $x$.

Source: the ultimatum game of W. Güth, R. Schmittberger and B. Schwarze, *An experimental analysis
of ultimatum bargaining*, Journal of Economic Behavior and Organization 3 (1982), with the pure
strategies of the continuous ultimatum game on $[0, 1]$ and the utilities of E. Fehr and K. M.
Schmidt, *A theory of fairness, competition, and cooperation*, The Quarterly Journal of Economics
114 (1999). -/
noncomputable def strategicForm (αP βP αR βR : ℝ) : StrategicGame Bool Strategy where
  payoff
    | false, s => (payoffs αP βP αR βR (s false) (s true (s false))).1
    | true, s => (payoffs αP βP αR βR (s false) (s true (s false))).2
  strategy_nonempty i := by cases i <;> infer_instance

/-- **Pure subgame perfection in the ultimatum game with inequity-averse players.** A pure profile,
a demand and a response plan, is subgame perfect when it is a Nash equilibrium of the strategic form
and, after every demand, reached or not, the response of the plan gives the responder at least the
payoff of the other response.

Source: the subgame perfection of R. Selten, *Spieltheoretische Behandlung eines Oligopolmodells mit
Nachfrageträgheit*, Zeitschrift für die gesamte Staatswissenschaft 121 (1965), for the pure
strategies of this game. -/
def IsSubgamePerfect (αP βP αR βR : ℝ) (s : (i : Bool) → Strategy i) : Prop :=
  (strategicForm αP βP αR βR).IsNash s ∧
    ∀ (y : I) (r : Bool), (payoffs αP βP αR βR y r).2 ≤ (payoffs αP βP αR βR y (s true y)).2

-- The threshold lies in `[0, 1/2)`.
private lemma threshold_mem {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ α / (1 + 2 * α) ∧ α / (1 + 2 * α) < 1 / 2 := by
  have h : 0 < 1 + 2 * α := by linarith
  refine ⟨div_nonneg hα h.le, ?_⟩
  rw [div_lt_iff₀ h]
  linarith

-- The proposer's utility from an accepted demand of at least one half.
private lemma prop_of_ge {αP βP : ℝ} {x : ℝ} (hx : 1 / 2 ≤ x) :
    fsUtility αP βP x (1 - x) = x - βP * (2 * x - 1) := by
  unfold fsUtility
  rw [max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

-- The proposer's utility from an accepted demand below one half is at most the demand.
private lemma prop_of_lt {αP βP : ℝ} (hαP : 0 ≤ αP) {x : ℝ} (hx : x < 1 / 2) :
    fsUtility αP βP x (1 - x) ≤ x := by
  unfold fsUtility
  rw [max_eq_left (by linarith), max_eq_right (by linarith)]
  nlinarith

-- The two payoffs of a response.
private lemma payoffs_true (αP βP αR βR : ℝ) (x : I) :
    payoffs αP βP αR βR x true = (fsUtility αP βP x (1 - x), fsUtility αR βR (1 - x) x) := rfl

private lemma payoffs_false (αP βP αR βR : ℝ) (x : I) : payoffs αP βP αR βR x false = (0, 0) := rfl

/-- **A responder with envy $\alpha \ge 0$ and guilt $\beta < 1$ weakly prefers accepting a demand
$x$ to refusing it exactly when the offer $1 - x$ is at least $\alpha/(1 + 2\alpha)$, and strictly
prefers it exactly when the offer is above $\alpha/(1 + 2\alpha)$.** Let $\alpha \ge 0$, $\beta < 1$
and $x \in [0, 1]$, and let $u$ be the responder's utility of the split $(1 - x, x)$, the payoff of
accepting; refusing pays $0$. Then:

1. $0 \le u$ if and only if $\alpha/(1 + 2\alpha) \le 1 - x$;
2. $0 < u$ if and only if $\alpha/(1 + 2\alpha) < 1 - x$.

Source: in substance, the rejection of low offers by inequity-averse responders in E. Fehr and K. M.
Schmidt, *A theory of fairness, competition, and cooperation*, The Quarterly Journal of Economics
114 (1999). Derived here: the statement for every demand, envy $\alpha \ge 0$ and guilt
$\beta < 1$. -/
theorem accept_iff {αR βR : ℝ} (hαR : 0 ≤ αR) (hβR : βR < 1) (x : I) :
    (0 ≤ fsUtility αR βR (1 - x) x ↔ αR / (1 + 2 * αR) ≤ 1 - x) ∧
      (0 < fsUtility αR βR (1 - x) x ↔ αR / (1 + 2 * αR) < 1 - x) := by
  obtain ⟨ht0, ht1⟩ := threshold_mem hαR
  have hx0 : (0 : ℝ) ≤ x := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  rcases le_or_gt (x : ℝ) (1 / 2) with hx | hx
  · -- the responder gets at least half: its utility is positive
    have hu : fsUtility αR βR (1 - x) x = (1 - x) - βR * (1 - 2 * x) := by
      unfold fsUtility
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    have hpos : 0 < fsUtility αR βR (1 - x) x := by
      rw [hu]
      rcases le_or_gt βR 0 with hb | hb
      · nlinarith
      · nlinarith
    exact ⟨⟨fun _ => by linarith, fun _ => hpos.le⟩, ⟨fun _ => by linarith, fun _ => hpos⟩⟩
  · -- the responder gets less than half: its utility is `(1 + 2α)(1 - x) - α`
    have hu : fsUtility αR βR (1 - x) x = (1 + 2 * αR) * (1 - x) - αR := by
      unfold fsUtility
      rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    have h : 0 < 1 + 2 * αR := by linarith
    rw [hu]
    rw [div_le_iff₀ h, div_lt_iff₀ h]
    constructor <;> constructor <;> intro h' <;> linarith

-- Subgame perfection as optimality of the proposer's demand and of every response.
private lemma isSubgamePerfect_iff' {αP βP αR βR : ℝ} (s : (i : Bool) → Strategy i) :
    IsSubgamePerfect αP βP αR βR s ↔
      (∀ x : I, (payoffs αP βP αR βR x (s true x)).1 ≤
        (payoffs αP βP αR βR (s false) (s true (s false))).1) ∧
      ∀ (y : I) (r : Bool), (payoffs αP βP αR βR y r).2 ≤ (payoffs αP βP αR βR y (s true y)).2 := by
  unfold IsSubgamePerfect
  rw [StrategicGame.isNash_iff_update_le]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, h2⟩
    simpa [strategicForm] using h1 false x
  · rintro ⟨h1, h2⟩
    refine ⟨fun i t => ?_, h2⟩
    cases i
    · simpa [strategicForm] using h1 t
    · simpa [strategicForm] using h2 (s false) (t (s false))

-- The responses forced by optimality: accept above the threshold, reject below it.
private lemma responses {αP βP αR βR : ℝ} (hαR : 0 ≤ αR) (hβR : βR < 1) {f : I → Bool}
    (h : ∀ (y : I) (r : Bool), (payoffs αP βP αR βR y r).2 ≤ (payoffs αP βP αR βR y (f y)).2) :
    (∀ x : I, αR / (1 + 2 * αR) < 1 - x → f x = true) ∧
      (∀ x : I, 1 - x < αR / (1 + 2 * αR) → f x = false) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hpos := (accept_iff hαR hβR x).2.2 hx
    by_contra hf
    have := h x true
    rw [Bool.not_eq_true] at hf
    rw [hf, payoffs_true, payoffs_false] at this
    simp at this
    linarith
  · have hneg : fsUtility αR βR (1 - x) x < 0 := by
      by_contra hc
      have := (accept_iff hαR hβR x).1.1 (not_lt.1 hc)
      linarith
    by_contra hf
    have := h x false
    rw [Bool.not_eq_false] at hf
    rw [hf, payoffs_true, payoffs_false] at this
    simp at this
    linarith

-- Responses that accept above the threshold and reject below it are optimal.
private lemma responses_optimal {αP βP αR βR : ℝ} (hαR : 0 ≤ αR) (hβR : βR < 1) {f : I → Bool}
    (hacc : ∀ x : I, αR / (1 + 2 * αR) < 1 - x → f x = true)
    (hrej : ∀ x : I, 1 - x < αR / (1 + 2 * αR) → f x = false) :
    ∀ (y : I) (r : Bool), (payoffs αP βP αR βR y r).2 ≤ (payoffs αP βP αR βR y (f y)).2 := by
  intro y r
  rcases lt_trichotomy (αR / (1 + 2 * αR)) (1 - y) with h | h | h
  · rw [hacc y h]
    have := (accept_iff hαR hβR y).1.2 h.le
    cases r <;> simp only [payoffs_true, payoffs_false] <;> linarith
  · have h0 := (accept_iff hαR hβR y).1.2 h.le
    have h1 : ¬ 0 < fsUtility αR βR (1 - y) y := fun hp =>
      lt_irrefl _ (h ▸ (accept_iff hαR hβR y).2.1 hp)
    have hz : fsUtility αR βR (1 - y) y = 0 := le_antisymm (not_lt.1 h1) h0
    cases r <;> cases f y <;> simp [payoffs_true, payoffs_false, hz]
  · rw [hrej y h]
    have hneg : fsUtility αR βR (1 - y) y < 0 := by
      by_contra hc
      have := (accept_iff hαR hβR y).1.1 (not_lt.1 hc)
      linarith
    cases r <;> simp only [payoffs_true, payoffs_false] <;> linarith

-- The demand one half, as a point of the unit interval.
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

-- Under optimality the proposer's demand is accepted.
private lemma accepted {αP βP αR βR : ℝ} (hαR : 0 ≤ αR) {s : (i : Bool) → Strategy i}
    (hacc : ∀ x : I, αR / (1 + 2 * αR) < 1 - x → s true x = true)
    (hP : ∀ x : I, (payoffs αP βP αR βR x (s true x)).1 ≤
      (payoffs αP βP αR βR (s false) (s true (s false))).1) :
    s true (s false) = true ∧ 1 / 2 ≤ (payoffs αP βP αR βR (s false) (s true (s false))).1 := by
  have hh : s true half = true := hacc half (by
    have := (threshold_mem hαR).2; simp only [half]; linarith)
  have h12 := hP half
  rw [hh, payoffs_true] at h12
  have hv : fsUtility αP βP (half : ℝ) (1 - half) = 1 / 2 := by
    rw [prop_of_ge (by simp [half])]; simp [half]
  simp only at h12
  rw [hv] at h12
  refine ⟨?_, h12⟩
  by_contra hf
  rw [Bool.not_eq_true] at hf
  rw [hf, payoffs_false] at h12
  simp at h12
  linarith

/-- **In the ultimatum game with a proposer of envy $\alpha_P \ge 0$ and guilt $\beta_P < 1/2$ and a
responder of envy $\alpha_R \ge 0$ and guilt $\beta_R < 1$, a pure profile is subgame perfect
exactly when the responder accepts the offers of at least $\alpha_R/(1 + 2\alpha_R)$ and refuses the
others, and the proposer offers $\alpha_R/(1 + 2\alpha_R)$.** Let the proposer have envy
$\alpha_P \ge 0$ and guilt $\beta_P$, and the responder envy $\alpha_R \ge 0$ and guilt
$\beta_R < 1$; write $t = \alpha_R/(1 + 2\alpha_R)$, and let $s$ be a pure profile, a demand $s_P$
and a response plan $s_R$. If $\beta_P < 1/2$, the profile is subgame perfect if and only if:

1. for every demand $x$, the plan accepts $x$ if and only if $t \le 1 - x$;
2. the proposer's offer $1 - s_P$ is $t$.

So the plan must accept the offer $t$ itself; the statement holds for every proposer's envy
$\alpha_P \ge 0$.

Source: in substance, the offers of an inequity-averse proposer to an inequity-averse responder in
E. Fehr and K. M. Schmidt, *A theory of fairness, competition, and cooperation*, The Quarterly
Journal of Economics 114 (1999). Derived here: the statement for pure strategies with every demand
in $[0, 1]$. -/
theorem isSubgamePerfect_iff_of_lt {αP βP αR βR : ℝ} (hαP : 0 ≤ αP) (hβP : βP < 1 / 2)
    (hαR : 0 ≤ αR) (hβR : βR < 1) (s : (i : Bool) → Strategy i) :
    IsSubgamePerfect αP βP αR βR s ↔
      (∀ x : I, s true x = true ↔ αR / (1 + 2 * αR) ≤ 1 - x) ∧
        1 - (s false : ℝ) = αR / (1 + 2 * αR) := by
  obtain ⟨ht0, ht1⟩ := threshold_mem hαR
  rw [isSubgamePerfect_iff']
  constructor
  · rintro ⟨hP, hR⟩
    obtain ⟨hacc, hrej⟩ := responses hαR hβR hR
    obtain ⟨hf0, hv⟩ := accepted hαR hacc hP
    have hx0 : αR / (1 + 2 * αR) ≤ 1 - (s false : ℝ) := by
      by_contra hc
      have := hrej (s false) (not_le.1 hc)
      rw [hf0] at this; exact Bool.noConfusion this
    have heq : 1 - (s false : ℝ) = αR / (1 + 2 * αR) := by
      by_contra hne
      have hlt : αR / (1 + 2 * αR) < 1 - (s false : ℝ) := lt_of_le_of_ne hx0 (Ne.symm hne)
      -- a slightly larger demand is still accepted and pays the proposer more
      set m : ℝ := max (s false : ℝ) (1 / 2) with hm
      have hm1 : m < 1 - αR / (1 + 2 * αR) := by
        rw [hm]; apply max_lt <;> linarith
      set z : ℝ := (m + (1 - αR / (1 + 2 * αR))) / 2 with hz
      have hz0 : 0 ≤ z := by
        have : (0 : ℝ) ≤ m := le_trans (by norm_num) (le_max_right _ _)
        rw [hz]; linarith
      have hz1 : z ≤ 1 := by rw [hz]; linarith
      let x' : I := ⟨z, hz0, hz1⟩
      have hx'acc : s true x' = true := hacc x' (by simp only [x']; rw [hz]; linarith)
      have := hP x'
      rw [hx'acc, hf0, payoffs_true, payoffs_true] at this
      simp only at this
      have hzh : 1 / 2 ≤ z := by
        have : (1 / 2 : ℝ) ≤ m := le_max_right _ _
        rw [hz]; linarith
      have hPz : fsUtility αP βP (x' : ℝ) (1 - x') = z - βP * (2 * z - 1) := prop_of_ge hzh
      rw [hPz] at this
      rcases le_or_gt (1 / 2) (s false : ℝ) with h2 | h2
      · rw [prop_of_ge h2] at this
        have hzx : (s false : ℝ) < z := by
          have : (s false : ℝ) ≤ m := le_max_left _ _
          rw [hz]; linarith
        nlinarith
      · have := prop_of_lt (βP := βP) hαP h2
        nlinarith
    refine ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩, heq⟩
    · by_contra hc
      have := hrej x (not_le.1 hc)
      rw [hx] at this; exact Bool.noConfusion this
    · rcases lt_or_eq_of_le hx with h | h
      · exact hacc x h
      · have : x = s false := Subtype.ext (by linarith)
        rw [this]; exact hf0
  · rintro ⟨hf, heq⟩
    have hacc : ∀ x : I, αR / (1 + 2 * αR) < 1 - x → s true x = true := fun x hx => (hf x).2 hx.le
    have hrej : ∀ x : I, 1 - x < αR / (1 + 2 * αR) → s true x = false := fun x hx => by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      have := (hf x).1 hc
      linarith
    refine ⟨fun x => ?_, responses_optimal hαR hβR hacc hrej⟩
    have hf0 : s true (s false) = true := (hf _).2 heq.ge
    have hs : 1 / 2 ≤ (s false : ℝ) := by linarith
    rw [hf0, payoffs_true]
    simp only
    rw [prop_of_ge hs]
    have hx0 : (0 : ℝ) ≤ x := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    cases hfx : s true x
    · rw [payoffs_false]; simp only; nlinarith
    · rw [payoffs_true]; simp only
      have hxa := (hf x).1 hfx
      rcases le_or_gt (1 / 2) (x : ℝ) with h2 | h2
      · rw [prop_of_ge h2]; nlinarith
      · have := prop_of_lt (βP := βP) hαP h2
        nlinarith

/-- **In the ultimatum game with a proposer of envy $\alpha_P \ge 0$ and guilt $\beta_P > 1/2$ and a
responder of envy $\alpha_R \ge 0$ and guilt $\beta_R < 1$, a pure profile is subgame perfect
exactly when the responder accepts every offer above $\alpha_R/(1 + 2\alpha_R)$ and refuses every
offer below it, and the proposer offers $1/2$.** Let the proposer have envy $\alpha_P \ge 0$ and
guilt $\beta_P$, and the responder envy $\alpha_R \ge 0$ and guilt $\beta_R < 1$; write
$t = \alpha_R/(1 + 2\alpha_R)$, and let $s$ be a pure profile, a demand $s_P$ and a response plan
$s_R$. If $\beta_P > 1/2$, the profile is subgame perfect if and only if:

1. the plan accepts every demand $x$ with $t < 1 - x$;
2. the plan refuses every demand $x$ with $1 - x < t$;
3. the proposer demands $1/2$.

The response to the offer $t$ itself is free; the statement holds for every proposer's envy
$\alpha_P \ge 0$.

Source: in substance, the equal split offered by a proposer with guilt above one half in E. Fehr and
K. M. Schmidt, *A theory of fairness, competition, and cooperation*, The Quarterly Journal of
Economics 114 (1999). Derived here: the statement for pure strategies with every demand in
$[0, 1]$. -/
theorem isSubgamePerfect_iff_of_gt {αP βP αR βR : ℝ} (hαP : 0 ≤ αP) (hβP : 1 / 2 < βP)
    (hαR : 0 ≤ αR) (hβR : βR < 1) (s : (i : Bool) → Strategy i) :
    IsSubgamePerfect αP βP αR βR s ↔
      (∀ x : I, αR / (1 + 2 * αR) < 1 - x → s true x = true) ∧
      (∀ x : I, 1 - x < αR / (1 + 2 * αR) → s true x = false) ∧ (s false : ℝ) = 1 / 2 := by
  obtain ⟨ht0, ht1⟩ := threshold_mem hαR
  rw [isSubgamePerfect_iff']
  constructor
  · rintro ⟨hP, hR⟩
    obtain ⟨hacc, hrej⟩ := responses hαR hβR hR
    obtain ⟨hf0, hv⟩ := accepted hαR hacc hP
    refine ⟨hacc, hrej, ?_⟩
    rw [hf0, payoffs_true] at hv
    simp only at hv
    rcases lt_trichotomy (s false : ℝ) (1 / 2) with h | h | h
    · have := prop_of_lt (βP := βP) hαP h
      linarith
    · exact h
    · rw [prop_of_ge h.le] at hv
      nlinarith
  · rintro ⟨hacc, hrej, hs⟩
    refine ⟨fun x => ?_, responses_optimal hαR hβR hacc hrej⟩
    have hf0 : s true (s false) = true := hacc _ (by rw [hs]; linarith)
    rw [hf0, payoffs_true]
    simp only
    rw [prop_of_ge hs.ge, hs]
    have hx0 : (0 : ℝ) ≤ x := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    cases hfx : s true x
    · rw [payoffs_false]; simp only; norm_num
    · rw [payoffs_true]; simp only
      rcases le_or_gt (1 / 2) (x : ℝ) with h2 | h2
      · rw [prop_of_ge h2]; nlinarith
      · have := prop_of_lt (βP := βP) hαP h2
        linarith

/-- **In the ultimatum game with a proposer of envy $\alpha_P \ge 0$ and guilt $\beta_P = 1/2$ and a
responder of envy $\alpha_R \ge 0$ and guilt $\beta_R < 1$, a pure profile is subgame perfect
exactly when the responder accepts every offer above $\alpha_R/(1 + 2\alpha_R)$ and refuses every
offer below it, and the proposer's demand, between $1/2$ and the largest accepted demand, is
accepted.** Let the proposer have envy $\alpha_P \ge 0$ and guilt $\beta_P$, and the responder envy
$\alpha_R \ge 0$ and guilt $\beta_R < 1$; write $t = \alpha_R/(1 + 2\alpha_R)$, and let $s$ be a
pure profile, a demand $s_P$ and a response plan $s_R$. If $\beta_P = 1/2$, the profile is subgame
perfect if and only if:

1. the plan accepts every demand $x$ with $t < 1 - x$;
2. the plan refuses every demand $x$ with $1 - x < t$;
3. the demand $s_P$ is at least $1/2$;
4. the offer $1 - s_P$ is at least $t$;
5. the plan accepts the demand $s_P$.

The statement holds for every proposer's envy $\alpha_P \ge 0$.

Source: in substance, the offers of a proposer with guilt one half in E. Fehr and K. M. Schmidt, *A
theory of fairness, competition, and cooperation*, The Quarterly Journal of Economics 114 (1999).
Derived here: the statement for pure strategies with every demand in $[0, 1]$. -/
theorem isSubgamePerfect_iff_of_eq {αP βP αR βR : ℝ} (hαP : 0 ≤ αP) (hβP : βP = 1 / 2)
    (hαR : 0 ≤ αR) (hβR : βR < 1) (s : (i : Bool) → Strategy i) :
    IsSubgamePerfect αP βP αR βR s ↔
      (∀ x : I, αR / (1 + 2 * αR) < 1 - x → s true x = true) ∧
      (∀ x : I, 1 - x < αR / (1 + 2 * αR) → s true x = false) ∧
      1 / 2 ≤ (s false : ℝ) ∧ αR / (1 + 2 * αR) ≤ 1 - s false ∧ s true (s false) = true := by
  obtain ⟨ht0, ht1⟩ := threshold_mem hαR
  rw [isSubgamePerfect_iff']
  constructor
  · rintro ⟨hP, hR⟩
    obtain ⟨hacc, hrej⟩ := responses hαR hβR hR
    obtain ⟨hf0, hv⟩ := accepted hαR hacc hP
    have hx0 : αR / (1 + 2 * αR) ≤ 1 - (s false : ℝ) := by
      by_contra hc
      have := hrej (s false) (not_le.1 hc)
      rw [hf0] at this; exact Bool.noConfusion this
    refine ⟨hacc, hrej, ?_, hx0, hf0⟩
    rw [hf0, payoffs_true] at hv
    simp only at hv
    by_contra hc
    have := prop_of_lt (βP := βP) hαP (not_le.1 hc)
    linarith
  · rintro ⟨hacc, hrej, hs, -, hf0⟩
    refine ⟨fun x => ?_, responses_optimal hαR hβR hacc hrej⟩
    rw [hf0, payoffs_true]
    simp only
    rw [prop_of_ge hs, hβP]
    have hx0 : (0 : ℝ) ≤ x := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    cases hfx : s true x
    · rw [payoffs_false]; simp only; linarith
    · rw [payoffs_true]; simp only
      rcases le_or_gt (1 / 2) (x : ℝ) with h2 | h2
      · rw [prop_of_ge h2]; linarith
      · have := prop_of_lt (βP := (1 / 2 : ℝ)) hαP h2
        linarith

end MathlibExt.GameTheory.InequityAverseUltimatum
