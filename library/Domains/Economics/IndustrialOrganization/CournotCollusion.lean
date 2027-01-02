/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Cournot
public import MathlibExt.GameTheory.DiscountedRepeatedGame
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# How patient must Cournot duopolists be to collude?

Two firms produce outputs in $[0, 1]$ at every date, simultaneously; the inverse demand is $2 - Q$
for the total output $Q$ and the marginal cost is $1$, so a firm producing $q$ against $r$ earns
$q(1 - q - r)$. The firms use pure strategies and observe all past outputs before each date. Payoffs
are discounted at $\delta$ with $0 \le \delta < 1$. Producing $1/4$ each, half the monopoly output,
earns $1/8$ per firm; the Cournot outputs $1/3$ earn $1/9$.

* `Output`, `stage`, `both`, `monopoly`, `nash`: the stage game on the perfectly monitored
  repetition of `MathlibExt.GameTheory.DiscountedRepeatedGame`, and its symmetric profiles.
* `grim`, `grim_isSubgamePerfect_iff`: for $0 \le \delta < 1$, Nash reversion (produce $1/4$ as
  long as both firms produced $1/4$ at every past date, and $1/3$ forever after any other output)
  is subgame perfect exactly when $\delta \ge 9/17$.
* `target`, `phase`, `stickCarrot`, `stickCarrot_isSubgamePerfect_iff`: for $0 \le \delta < 1$ and
  $x \in [0, 1]$, the one-period symmetric punishment (produce $1/4$; after any output other than
  the prescribed one, both firms produce $x$ for one date and then $1/4$ again) is subgame perfect
  exactly when two explicit inequalities in $\delta$ and $x$ hold.
* `exists_stickCarrot_isSubgamePerfect_iff`, `stickCarrot_isSubgamePerfect_iff_of_eq`: for
  $0 \le \delta < 1$, some one-period symmetric punishment is subgame perfect exactly when
  $\delta \ge 9/32$; at $\delta = 9/32$ only the punishment output $x = 5/12$ works.
* `le_of_isSubgamePerfect`: for $0 \le \delta < 1$, every subgame-perfect profile whose path
  produces $1/4$ each at every date has $\delta \ge 1/9$.

**Reading.** For $0 \le \delta < 1$, a punishment of one date at a common output sustains $1/4$ each
exactly from $\delta = 9/32$ on, where only the output $5/12$, above the Cournot output $1/3$,
works, while the threat of the Cournot outputs forever needs $\delta \ge 9/17$. For
$0 \le \delta < 1/9$ no subgame-perfect profile produces $1/4$ each at every date of its path.

## References

* R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press, 1992, §2.3.C.
* J. W. Friedman, *A non-cooperative equilibrium for supergames*, Rev. Econ. Stud. 38(1) (1971),
  1–12.
* D. Abreu, *Extremal equilibria of oligopolistic supergames*, Journal of Economic Theory 39(1)
  (1986), 191–225.
-/

@[expose] public section

namespace MathlibExt.Economics.CournotCollusion

open Set MathlibExt.GameTheory MathlibExt.GameTheory.DiscountedRepeatedGame MathlibExt.DiscountedSum

/-- **The outputs of a firm.** Each of the two firms produces an output in $[0, 1]$.

Source: in substance R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press,
1992, §2.3.C, for the Cournot duopoly with linear demand. -/
abbrev Output : Fin 2 → Type := fun _ => Icc (0 : ℝ) 1

/-- **The stage game.** Two firms produce outputs $q_0, q_1 \in [0, 1]$ simultaneously; firm $i$
earns $q_i(2 - (q_0 + q_1)) - q_i$, the profit with inverse demand $2 - Q$ and marginal cost $1$.

Source: in substance R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press,
1992, §2.3.C. -/
noncomputable def stage : StrategicGame (Fin 2) Output where
  payoff i q := Cournot.profit 2 1 1 (q i) (q (i + 1))
  strategy_nonempty _ := ⟨⟨0, le_rfl, zero_le_one⟩⟩

/-- **The symmetric profile.** Both firms produce the output $x$.

Source: in substance R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press,
1992, §2.3.C. -/
def both (x : Icc (0 : ℝ) 1) : Joint Output := fun _ => x

/-- **Half the monopoly output.** The output $1/4$, half of the monopoly output $1/2$ of the stage
game.

Source: in substance R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press,
1992, §2.3.C. -/
noncomputable def monopoly : Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩

/-- **The Cournot output.** The output $1/3$, the Cournot output of the stage game.

Source: in substance R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press,
1992, §2.3.C. -/
noncomputable def nash : Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩

/-- **Nash reversion.** Both firms produce $1/4$ after every history in which both produced $1/4$
at every date, and the Cournot output $1/3$ after every other history.

Source: in substance J. W. Friedman, *A non-cooperative equilibrium for supergames*, Rev. Econ.
Stud. 38(1) (1971), 1–12, and R. Gibbons, *Game Theory for Applied Economists*, Princeton University
Press, 1992, §2.3.C. -/
noncomputable def grim : Policy Output := fun h =>
  if ∀ p ∈ h, p = both monopoly then both monopoly else both nash

/-- **The prescribed profile of a phase.** In the collusive phase both firms produce $1/4$; in
the punishment phase both produce $x$.

Source: in substance D. Abreu, *Extremal equilibria of oligopolistic supergames*, Journal of
Economic Theory 39(1) (1986), 191–225, for stick-and-carrot punishments. -/
noncomputable def target (x : Icc (0 : ℝ) 1) (c : Bool) : Joint Output :=
  if c then both monopoly else both x

/-- **The phase after a history.** The empty history is collusive. After the joint output $p$
following a history $h$, the phase is collusive if $p$ is the profile prescribed after $h$, and
the punishment phase otherwise.

Source: in substance D. Abreu, *Extremal equilibria of oligopolistic supergames*, Journal of
Economic Theory 39(1) (1986), 191–225. -/
noncomputable def phase (x : Icc (0 : ℝ) 1) : History Output → Bool
  | [] => true
  | p :: h => decide (p = target x (phase x h))

/-- **The one-period symmetric punishment.** Both firms produce the profile prescribed by the
phase: $1/4$ each in the collusive phase and $x$ each in the punishment phase. A deviation from
the prescribed profile, also during a punishment, starts one date of punishment, after which
collusion resumes.

Source: in substance D. Abreu, *Extremal equilibria of oligopolistic supergames*, Journal of
Economic Theory 39(1) (1986), 191–225. -/
noncomputable def stickCarrot (x : Icc (0 : ℝ) 1) : Policy Output := fun h => target x (phase x h)

/-! ### Stage payoffs -/

private theorem payoff_both (x : Icc (0 : ℝ) 1) (i : Fin 2) :
    stage.payoff i (both x) = (x : ℝ) * (1 - 2 * x) := by
  simp only [stage, both, Cournot.profit]
  ring

private theorem add_one_ne (i : Fin 2) : i + 1 ≠ i := by fin_cases i <;> decide

private theorem payoff_update (x a : Icc (0 : ℝ) 1) (i : Fin 2) :
    stage.payoff i (Function.update (both x) i a) = (a : ℝ) * (1 - a - x) := by
  simp only [stage, Function.update_self, Function.update_of_ne (add_one_ne i), both,
    Cournot.profit]
  ring

private theorem abs_payoff_le (i : Fin 2) (q : Joint Output) : |stage.payoff i q| ≤ 1 := by
  simp only [stage, Cournot.profit]
  have h1 := (q i).2
  have h2 := (q (i + 1)).2
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

private theorem update_eq_both_iff (x a : Icc (0 : ℝ) 1) (i : Fin 2) :
    Function.update (both x) i a = both x ↔ a = x := by
  constructor
  · intro h
    have := congrFun h i
    simpa [both] using this
  · rintro rfl
    funext j
    by_cases hj : j = i
    · subst hj; simp [both]
    · simp [Function.update_of_ne hj, both]

private theorem both_inj {x y : Icc (0 : ℝ) 1} : both x = both y ↔ x = y := by
  constructor
  · intro h; exact congrFun h 0
  · rintro rfl; rfl

/-! ### Values of stationary play -/

-- If the policy keeps a property of histories and plays `p` wherever it holds, it plays `p`
-- along its whole path from a history with the property.
private theorem play_eq {σ : Policy Output} {P : History Output → Prop} {p : Joint Output}
    (hP : ∀ h, P h → P (σ h :: h)) (hσ : ∀ h, P h → σ h = p) :
    ∀ n h, P h → σ (historyAt σ h n) = p ∧ P (historyAt σ h n)
  | 0, h, hh => ⟨hσ h hh, hh⟩
  | n + 1, h, hh => play_eq hP hσ n (σ h :: h) (hP h hh)

-- The value of a play that repeats one joint output is its stage payoff.
private theorem value_of_play_eq {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) {σ : Policy Output}
    {h : History Output} {p : Joint Output} (hp : ∀ n, σ (historyAt σ h n) = p) (i : Fin 2) :
    value stage δ σ h i = stage.payoff i p := by
  unfold value discountedValue
  simp_rw [hp]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hδ h1]
  field_simp [(sub_pos.2 h1).ne']

private theorem grim_of_collusive {h : History Output} (hh : ∀ p ∈ h, p = both monopoly) :
    grim h = both monopoly := by
  unfold grim; exact ite_eq_left hh

private theorem grim_of_not {h : History Output} (hh : ¬ ∀ p ∈ h, p = both monopoly) :
    grim h = both nash := by
  unfold grim; exact ite_eq_right hh

private theorem value_grim_collusive {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) {h : History Output}
    (hh : ∀ p ∈ h, p = both monopoly) (i : Fin 2) : value stage δ grim h i = 1 / 8 := by
  have hP : ∀ k : History Output, (∀ p ∈ k, p = both monopoly) →
      ∀ p ∈ grim k :: k, p = both monopoly := by
    intro k hk p hp
    rw [grim_of_collusive hk, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact hk p hp
  have hσ : ∀ k : History Output, (∀ p ∈ k, p = both monopoly) → grim k = both monopoly := by
    intro k hk; exact grim_of_collusive hk
  rw [value_of_play_eq hδ h1 (fun n => (play_eq hP hσ n h hh).1), payoff_both]
  simp only [monopoly]
  norm_num

private theorem value_grim_punished {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) {h : History Output}
    (hh : ¬ ∀ p ∈ h, p = both monopoly) (i : Fin 2) : value stage δ grim h i = 1 / 9 := by
  have hP : ∀ k : History Output, (¬ ∀ p ∈ k, p = both monopoly) →
      ¬ ∀ p ∈ grim k :: k, p = both monopoly := by
    intro k hk h'
    exact hk fun p hp => h' p (List.mem_cons_of_mem _ hp)
  have hσ : ∀ k : History Output, (¬ ∀ p ∈ k, p = both monopoly) → grim k = both nash := by
    intro k hk; exact grim_of_not hk
  rw [value_of_play_eq hδ h1 (fun n => (play_eq hP hσ n h hh).1), payoff_both]
  simp only [nash]
  norm_num

/-! ### Nash reversion -/

/-- **In the repeated Cournot duopoly with profits $q(1 - q - r)$ for outputs in $[0, 1]$, observed
outputs and discount $0 \le \delta < 1$, Nash reversion, which produces $1/4$ each and the Cournot
output $1/3$ forever after any other output, is subgame perfect exactly when $\delta \ge 9/17$.**
For $0 \le \delta < 1$, the profile where both firms produce $1/4$ as long as both produced $1/4$ at
every past date, and $1/3$ forever otherwise, is subgame perfect exactly when $\delta \ge 9/17$.

Source: R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press, 1992, §2.3.C.
-/
theorem grim_isSubgamePerfect_iff {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) :
    IsSubgamePerfect stage δ grim ↔ 9 / 17 ≤ δ := by
  rw [isSubgamePerfect_iff_oneShot stage hδ h1 abs_payoff_le]
  constructor
  · intro hs
    let a : Icc (0 : ℝ) 1 := ⟨3 / 8, by norm_num, by norm_num⟩
    have h0 : ∀ p ∈ ([] : History Output), p = both monopoly := by simp
    have h := hs [] 0 a
    simp only at h
    have hg : grim [] = both monopoly := by simp [grim]
    have hne : ¬ ∀ p ∈ Function.update (grim []) 0 a :: [], p = both monopoly := by
      intro hall
      have := hall _ List.mem_cons_self
      rw [hg, update_eq_both_iff] at this
      have := congrArg Subtype.val this
      simp [a, monopoly] at this
      norm_num at this
    rw [value_grim_collusive hδ h1 h0, value_grim_punished hδ h1 hne, hg, payoff_update] at h
    simp only [a, monopoly] at h
    linarith
  · intro hδ' h i a
    simp only
    by_cases hh : ∀ p ∈ h, p = both monopoly
    · have hg : grim h = both monopoly := grim_of_collusive hh
      rw [value_grim_collusive hδ h1 hh, hg]
      by_cases ha : a = monopoly
      · subst ha
        have hb : ∀ p ∈ Function.update (both monopoly) i monopoly :: h, p = both monopoly := by
          rw [(update_eq_both_iff _ _ _).2 rfl]
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · rfl
          · exact hh p hp
        rw [value_grim_collusive hδ h1 hb, (update_eq_both_iff _ _ _).2 rfl, payoff_both]
        simp only [monopoly]
        linarith
      · have hb : ¬ ∀ p ∈ Function.update (both monopoly) i a :: h, p = both monopoly := by
          intro hall
          exact ha ((update_eq_both_iff _ _ _).1 (hall _ List.mem_cons_self))
        rw [value_grim_punished hδ h1 hb, payoff_update]
        have ha0 := a.2.1
        have hsq : (a : ℝ) * (1 - a - 1 / 4) ≤ 9 / 64 := by nlinarith [sq_nonneg ((a : ℝ) - 3 / 8)]
        simp only [monopoly]
        nlinarith
    · have hg : grim h = both nash := grim_of_not hh
      have hb : ¬ ∀ p ∈ Function.update (grim h) i a :: h, p = both monopoly := by
        intro hall
        exact hh fun p hp => hall p (List.mem_cons_of_mem _ hp)
      rw [value_grim_punished hδ h1 hb, value_grim_punished hδ h1 hh, hg, payoff_update]
      have hsq : (a : ℝ) * (1 - a - 1 / 3) ≤ 1 / 9 := by nlinarith [sq_nonneg ((a : ℝ) - 1 / 3)]
      simp only [nash]
      nlinarith

/-! ### A one-period symmetric punishment -/

private theorem phase_cons (x : Icc (0 : ℝ) 1) (p : Joint Output) (h : History Output) :
    phase x (p :: h) = decide (p = target x (phase x h)) := rfl

private theorem stickCarrot_of_true {x : Icc (0 : ℝ) 1} {h : History Output}
    (hh : phase x h = true) : stickCarrot x h = both monopoly := by
  simp [stickCarrot, target, hh]

private theorem stickCarrot_of_false {x : Icc (0 : ℝ) 1} {h : History Output}
    (hh : phase x h = false) : stickCarrot x h = both x := by
  simp [stickCarrot, target, hh]

private theorem value_carrot {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) {x : Icc (0 : ℝ) 1}
    {h : History Output} (hh : phase x h = true) (i : Fin 2) :
    value stage δ (stickCarrot x) h i = 1 / 8 := by
  have hP : ∀ k : History Output, phase x k = true → phase x (stickCarrot x k :: k) = true := by
    intro k hk
    rw [phase_cons, stickCarrot_of_true hk, hk]
    simp [target]
  have hσ : ∀ k : History Output, phase x k = true → stickCarrot x k = both monopoly :=
    fun k hk => stickCarrot_of_true hk
  rw [value_of_play_eq hδ h1 (fun n => (play_eq hP hσ n h hh).1), payoff_both]
  simp only [monopoly]
  norm_num

private theorem value_stick {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) {x : Icc (0 : ℝ) 1}
    {h : History Output} (hh : phase x h = false) (i : Fin 2) :
    value stage δ (stickCarrot x) h i = (1 - δ) * ((x : ℝ) * (1 - 2 * x)) + δ * (1 / 8) := by
  rw [value_rec stage hδ h1 (stickCarrot x) h i (abs_payoff_le i), stickCarrot_of_false hh,
    payoff_both]
  have hn : phase x (both x :: h) = true := by
    rw [phase_cons, hh]
    simp [target]
  rw [value_carrot hδ h1 hn i]

-- Every output other than `x` earns at most `V` against `x` exactly when the best reply does.
private theorem sq_le_of_forall_ne {x : Icc (0 : ℝ) 1} {V : ℝ}
    (h : ∀ a : Icc (0 : ℝ) 1, a ≠ x → (a : ℝ) * (1 - a - x) ≤ V) : (1 - (x : ℝ)) ^ 2 / 4 ≤ V := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 := x.2.1
  have hx1 := x.2.2
  set m : ℝ := (1 - x) / 2 with hm
  set d : ℝ := (1 - (x : ℝ)) ^ 2 / 4 - V with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set t : ℝ := min (1 / 2) (d / 2) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ d / 2 := min_le_right _ _
  obtain ⟨s, hs0, hs1, hsx⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ t ∧ m + s ≠ x := by
    by_cases hmt : m + t = x
    · exact ⟨t / 2, by linarith, by linarith, by intro h'; linarith⟩
    · exact ⟨t, ht0, le_rfl, hmt⟩
  have ha : (0 : ℝ) ≤ m + s ∧ m + s ≤ 1 := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  have key := h ⟨m + s, ha⟩ (fun h' => hsx (congrArg Subtype.val h'))
  simp only at key
  have hval : (m + s) * (1 - (m + s) - x) = m ^ 2 - s ^ 2 := by rw [hm]; ring
  have hs2 : s ^ 2 < d := by nlinarith
  have hm2 : m ^ 2 = (1 - (x : ℝ)) ^ 2 / 4 := by rw [hm]; ring
  linarith

/-- **In the repeated Cournot duopoly with profits $q(1 - q - r)$ for outputs in $[0, 1]$, observed
outputs and discount $0 \le \delta < 1$, producing $1/4$ each with one date at $x \in [0, 1]$ each
after any deviation is subgame perfect exactly when $(1 - \delta)\,9/64 + \delta V \le 1/8$ and
$(1 - x)^2/4 \le V$, with $V = (1 - \delta)x(1 - 2x) + \delta/8$.** Here $V$ is the value of the
punishment phase. The profile where both firms produce $1/4$, and after any output other than the
prescribed one both produce $x$ for one date and then $1/4$ again, is subgame perfect exactly when
$(1 - \delta)\,9/64 + \delta V \le 1/8$ and $(1 - x)^2/4 \le V$.

Source: in substance, the profiles with one date of punishment and their two incentive conditions
are in R. Gibbons, *Game Theory for Applied Economists*, Princeton University Press (1992), §2.3.C,
after D. Abreu, *Extremal equilibria of oligopolistic supergames*, Journal of Economic Theory 39(1)
(1986), 191–225. The statement is written here for every punishment output in $[0, 1]$, and its
proof is derived here.
-/
theorem stickCarrot_isSubgamePerfect_iff {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1)
    (x : Icc (0 : ℝ) 1) :
    IsSubgamePerfect stage δ (stickCarrot x) ↔
      (1 - δ) * (9 / 64) + δ * ((1 - δ) * ((x : ℝ) * (1 - 2 * x)) + δ * (1 / 8)) ≤ 1 / 8 ∧
        (1 - (x : ℝ)) ^ 2 / 4 ≤ (1 - δ) * ((x : ℝ) * (1 - 2 * x)) + δ * (1 / 8) := by
  set V := (1 - δ) * ((x : ℝ) * (1 - 2 * x)) + δ * (1 / 8) with hV
  have hx0 := x.2.1
  have hx1 := x.2.2
  rw [isSubgamePerfect_iff_oneShot stage hδ h1 abs_payoff_le]
  have hph0 : phase x [] = true := rfl
  have hmono : (monopoly : ℝ) = 1 / 4 := rfl
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · let a : Icc (0 : ℝ) 1 := ⟨3 / 8, by norm_num, by norm_num⟩
      have h := hs [] 0 a
      simp only at h
      have hne : phase x (Function.update (stickCarrot x []) 0 a :: []) = false := by
        rw [phase_cons, hph0, stickCarrot_of_true hph0]
        simp only [target, ↓reduceIte, decide_eq_false_iff_not]
        rw [update_eq_both_iff]
        intro h'
        have := congrArg Subtype.val h'
        simp [a, monopoly] at this
        norm_num at this
      rw [value_carrot hδ h1 hph0, value_stick hδ h1 hne, stickCarrot_of_true hph0,
        payoff_update] at h
      simp only [a, hmono] at h
      rw [hV]
      linarith
    · have hn : phase x [both nash] = false := by
        rw [phase_cons, hph0]
        simp only [target, ↓reduceIte, decide_eq_false_iff_not, both_inj]
        intro h'
        have := congrArg Subtype.val h'
        simp [nash, monopoly] at this
      refine sq_le_of_forall_ne fun a ha => ?_
      have h := hs [both nash] 0 a
      simp only at h
      have hne : phase x (Function.update (stickCarrot x [both nash]) 0 a :: [both nash]) =
          false := by
        rw [phase_cons, hn, stickCarrot_of_false hn]
        simp only [target, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
        rw [update_eq_both_iff]
        exact ha
      rw [value_stick hδ h1 hn, value_stick hδ h1 hne, stickCarrot_of_false hn,
        payoff_update] at h
      rw [← hV] at h
      nlinarith
  · rintro ⟨hc1, hc2⟩ h i a
    simp only
    cases hph : phase x h
    · rw [stickCarrot_of_false hph, value_stick hδ h1 hph, ← hV]
      by_cases ha : a = x
      · subst ha
        have hn : phase a (Function.update (both a) i a :: h) = true := by
          rw [phase_cons, hph, (update_eq_both_iff _ _ _).2 rfl]
          simp [target]
        rw [value_carrot hδ h1 hn, (update_eq_both_iff _ _ _).2 rfl, payoff_both, hV]
      · have hn : phase x (Function.update (both x) i a :: h) = false := by
          rw [phase_cons, hph]
          simp only [target, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          rw [update_eq_both_iff]
          exact ha
        rw [value_stick hδ h1 hn, ← hV, payoff_update]
        have hsq : (a : ℝ) * (1 - a - x) ≤ (1 - (x : ℝ)) ^ 2 / 4 := by
          nlinarith [sq_nonneg ((a : ℝ) - (1 - x) / 2)]
        nlinarith
    · rw [stickCarrot_of_true hph, value_carrot hδ h1 hph]
      by_cases ha : a = monopoly
      · subst ha
        have hn : phase x (Function.update (both monopoly) i monopoly :: h) = true := by
          rw [phase_cons, hph, (update_eq_both_iff _ _ _).2 rfl]
          simp [target]
        rw [value_carrot hδ h1 hn, (update_eq_both_iff _ _ _).2 rfl, payoff_both, hmono]
        linarith
      · have hn : phase x (Function.update (both monopoly) i a :: h) = false := by
          rw [phase_cons, hph]
          simp only [target, ↓reduceIte, decide_eq_false_iff_not]
          rw [update_eq_both_iff]
          exact ha
        rw [value_stick hδ h1 hn, ← hV, payoff_update, hmono]
        have hsq : (a : ℝ) * (1 - a - 1 / 4) ≤ 9 / 64 := by
          nlinarith [sq_nonneg ((a : ℝ) - 3 / 8)]
        nlinarith

-- The two conditions of a one-period symmetric punishment, rewritten.
private theorem conditions_iff {δ x : ℝ} (h1 : δ < 1) :
    ((1 - δ) * (9 / 64) + δ * ((1 - δ) * (x * (1 - 2 * x)) + δ * (1 / 8)) ≤ 1 / 8 ∧
      (1 - x) ^ 2 / 4 ≤ (1 - δ) * (x * (1 - 2 * x)) + δ * (1 / 8)) ↔
      (1 / 64 ≤ δ * (2 * (x - 1 / 4) ^ 2) ∧ (3 * x - 1) ^ 2 / 4 ≤ δ * (2 * (x - 1 / 4) ^ 2)) := by
  have hpos : 0 < 1 - δ := by linarith
  have e1 : 1 / 8 - ((1 - δ) * (9 / 64) + δ * ((1 - δ) * (x * (1 - 2 * x)) + δ * (1 / 8))) =
      (1 - δ) * (δ * (2 * (x - 1 / 4) ^ 2) - 1 / 64) := by ring
  have e2 : (1 - δ) * (x * (1 - 2 * x)) + δ * (1 / 8) - (1 - x) ^ 2 / 4 =
      δ * (2 * (x - 1 / 4) ^ 2) - (3 * x - 1) ^ 2 / 4 := by ring
  constructor
  · rintro ⟨c1, c2⟩
    refine ⟨?_, by linarith⟩
    have : 0 ≤ (1 - δ) * (δ * (2 * (x - 1 / 4) ^ 2) - 1 / 64) := by linarith
    have := (mul_nonneg_iff_of_pos_left hpos).1 this
    linarith
  · rintro ⟨c1, c2⟩
    refine ⟨?_, by linarith⟩
    have : 0 ≤ (1 - δ) * (δ * (2 * (x - 1 / 4) ^ 2) - 1 / 64) :=
      mul_nonneg hpos.le (by linarith)
    linarith

-- With discount below `9/32` the two conditions fail for every output.
private theorem not_conditions {δ x : ℝ} (h : δ < 9 / 32) :
    ¬ (1 / 64 ≤ δ * (2 * (x - 1 / 4) ^ 2) ∧ (3 * x - 1) ^ 2 / 4 ≤ δ * (2 * (x - 1 / 4) ^ 2)) := by
  rintro ⟨c1, c2⟩
  set u := x - 1 / 4 with hu
  have hD : 0 < 2 * u ^ 2 := by
    rcases (sq_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0] at c1; linarith
    · linarith
  have hlt : δ * (2 * u ^ 2) < 9 / 32 * (2 * u ^ 2) := mul_lt_mul_of_pos_right h hD
  have hx : 3 * x - 1 = 3 * u - 1 / 4 := by rw [hu]; ring
  rw [hx] at c2
  have q1 : 1 / 36 < u ^ 2 := by nlinarith
  have q2 : (u - 1 / 18) * (u - 1 / 6) < 0 := by nlinarith
  rcases lt_or_gt_of_ne (show u - 1 / 18 ≠ 0 by intro h0; rw [h0] at q2; simp at q2) with h3 | h3
  · nlinarith
  · have h4 : u - 1 / 6 < 0 := by
      by_contra h5; rw [not_lt] at h5; nlinarith
    nlinarith

/-- **In the repeated Cournot duopoly with profits $q(1 - q - r)$ for outputs in $[0, 1]$, observed
outputs and discount $0 \le \delta < 1$, one date at some common output after any deviation sustains
$1/4$ each as a subgame-perfect profile exactly when $\delta \ge 9/32$.** For $0 \le \delta < 1$,
some punishment output $x \in [0, 1]$ makes the one-period symmetric punishment subgame perfect
exactly when $\delta \ge 9/32$.

Source: the profiles are, in substance, those of R. Gibbons, *Game Theory for Applied Economists*,
Princeton University Press (1992), §2.3.C, after D. Abreu, *Extremal equilibria of oligopolistic
supergames*, Journal of Economic Theory 39(1) (1986), 191–225. Derived here: the threshold $9/32$
and its proof. -/
theorem exists_stickCarrot_isSubgamePerfect_iff {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) :
    (∃ x : Icc (0 : ℝ) 1, IsSubgamePerfect stage δ (stickCarrot x)) ↔ 9 / 32 ≤ δ := by
  constructor
  · rintro ⟨x, hx⟩
    rw [stickCarrot_isSubgamePerfect_iff hδ h1, conditions_iff h1] at hx
    by_contra h
    exact not_conditions (lt_of_not_ge h) hx
  · intro h
    refine ⟨⟨5 / 12, by norm_num, by norm_num⟩, ?_⟩
    rw [stickCarrot_isSubgamePerfect_iff hδ h1, conditions_iff h1]
    simp only
    constructor <;> nlinarith

/-- **In the repeated Cournot duopoly with profits $q(1 - q - r)$ for outputs in $[0, 1]$, observed
outputs and discount $9/32$, one date at the output $x \in [0, 1]$ each after any deviation sustains
$1/4$ each as a subgame-perfect profile exactly when $x = 5/12$.** For $\delta = 9/32$, the
one-period symmetric punishment with output $x \in [0, 1]$ is subgame perfect exactly when
$x = 5/12$.

Source: the profiles are, in substance, those of R. Gibbons, *Game Theory for Applied Economists*,
Princeton University Press (1992), §2.3.C, after D. Abreu, *Extremal equilibria of oligopolistic
supergames*, Journal of Economic Theory 39(1) (1986), 191–225. Derived here: the only punishment
output at the threshold, and the proof. -/
theorem stickCarrot_isSubgamePerfect_iff_of_eq (x : Icc (0 : ℝ) 1) :
    IsSubgamePerfect stage (9 / 32) (stickCarrot x) ↔ (x : ℝ) = 5 / 12 := by
  rw [stickCarrot_isSubgamePerfect_iff (by norm_num) (by norm_num), conditions_iff (by norm_num)]
  constructor
  · rintro ⟨c1, c2⟩
    set u := (x : ℝ) - 1 / 4 with hu
    have hx : 3 * (x : ℝ) - 1 = 3 * u - 1 / 4 := by rw [hu]; ring
    rw [hx] at c2
    have q1 : 1 / 36 ≤ u ^ 2 := by nlinarith
    have q2 : (u - 1 / 18) * (u - 1 / 6) ≤ 0 := by nlinarith
    have hu1 : u ≤ 1 / 6 := by
      by_contra h5; rw [not_le] at h5
      have : 0 < (u - 1 / 18) * (u - 1 / 6) := mul_pos (by linarith) (by linarith)
      linarith
    have hu2 : 1 / 18 ≤ u := by
      by_contra h5; rw [not_le] at h5
      have : 0 < (u - 1 / 18) * (u - 1 / 6) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    have hu3 : u = 1 / 6 := by nlinarith
    linarith
  · intro hx
    rw [hx]
    constructor <;> norm_num

/-! ### Every subgame-perfect profile -/

-- In a subgame-perfect profile every firm earns at least `0`: it can stop producing.
private theorem value_nonneg {δ : ℝ} {σ : Policy Output}
    (hs : IsSubgamePerfect stage δ σ) (h : History Output) (i : Fin 2) :
    0 ≤ value stage δ σ h i := by
  have h0 := hs h i (fun _ => ⟨0, le_rfl, zero_le_one⟩)
  have hz : value stage δ (deviate σ i fun _ => ⟨0, le_rfl, zero_le_one⟩) h i = 0 := by
    unfold value discountedValue
    have : ∀ n, stage.payoff i ((deviate σ i fun _ => ⟨0, le_rfl, zero_le_one⟩)
        (historyAt (deviate σ i fun _ => ⟨0, le_rfl, zero_le_one⟩) h n)) = 0 := by
      intro n
      simp [stage, deviate, Cournot.profit]
    simp only [this, mul_zero, tsum_zero]
  linarith

/-- **In the repeated Cournot duopoly with profits $q(1 - q - r)$ for outputs in $[0, 1]$, observed
outputs and discount $0 \le \delta < 1$, a pure subgame-perfect profile that produces $1/4$ each at
every date of its path needs $\delta \ge 1/9$.** For $0 \le \delta < 1$, every subgame-perfect
profile in which both firms produce $1/4$ at every date of its path from the start has
$\delta \ge 1/9$.

Source: derived here. -/
theorem le_of_isSubgamePerfect {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1) {σ : Policy Output}
    (hs : IsSubgamePerfect stage δ σ) (hpath : ∀ n, σ (historyAt σ [] n) = both monopoly) :
    1 / 9 ≤ δ := by
  have hos := (isSubgamePerfect_iff_oneShot stage hδ h1 abs_payoff_le σ).1 hs
  let a : Icc (0 : ℝ) 1 := ⟨3 / 8, by norm_num, by norm_num⟩
  have h := hos [] 0 a
  simp only at h
  have h0 : σ [] = both monopoly := hpath 0
  rw [value_of_play_eq hδ h1 hpath, payoff_both, h0, payoff_update] at h
  have hv := value_nonneg hs (Function.update (both monopoly) 0 a :: []) 0
  have ha : ((a : Icc (0 : ℝ) 1) : ℝ) = 3 / 8 := rfl
  have hm : (monopoly : ℝ) = 1 / 4 := rfl
  rw [ha, hm] at h
  nlinarith [mul_nonneg hδ hv]

end MathlibExt.Economics.CournotCollusion
