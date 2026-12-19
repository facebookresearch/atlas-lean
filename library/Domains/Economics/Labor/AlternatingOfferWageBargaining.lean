/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.OnTheJobSearch
public import MathlibExt.GameTheory.StrategicGame

/-!
# Market equilibrium with alternating-offer wage bargaining

Shimer's market equilibrium of the on-the-job search economy in which wages are bargained. A
worker and a firm who meet set the wage of their match by an alternating-offer game with a risk of
breakdown, whose payoffs are the economy's values of employment, unemployment and filled jobs
given its wage distribution. An assignment of wages to firms is a market equilibrium if every
firm's wage is approximately the agreed wage of a subgame perfect equilibrium of that game for some
breakdown probability, as the graph's page states it. The source asks for such an equilibrium for
every small enough breakdown probability; `IsSmallBreakdownMarketEquilibriumGiven` states that
condition for given values.

## Main definitions

* `Domains.Economics.Labor.AlternatingOfferWageBargaining.IsMarketEquilibrium`: the market
  equilibria of the economy.

## Implementation notes

A history of the bargaining game is the list of the offers made and rejected so far, oldest first:
negotiations go on only after a rejection that does not end in breakdown. The firm proposes at the
histories of even length, the odd stages, and the worker at those of odd length. A strategy of the
firm gives its offer at each of its histories and its response to every demand at each of the
worker's, and a strategy of the worker the converse; strategies are pure. The expected payoffs of a
pair of strategies after a history follow the first accepted proposal: if it is the `K`-th, the
negotiations break down before it with probability `1 - (1 - δ)^K`; if none is accepted, the
payoffs are those of breakdown, which then happens with probability one when `δ > 0`. A profile is
subgame perfect when, after every history, before the proposal and before the response to every
offer, it is a Nash equilibrium (`MathlibExt.GameTheory.StrategicGame.IsNash`) of the strategic
form of the game from there, as `ExtensiveFormGame.IsSubgamePerfect` defines subgame perfection for
extensive-form games. Those games are inductive trees, so every play is finite, and
`ExtensiveFormGame.IsSubgamePerfect` needs finite action sets; they cannot carry this game, which
has an infinite horizon and a continuum of offers.

The values `E`, `U` and `J` are those that
`WantedExt.Economics.OnTheJobSearchWanted.onTheJobSearchValues` constructs for the wage law of the
assignment, the push-forward of normalized Lebesgue measure on the firms `[0, v]`.

## References

* [R. Shimer, *On-the-job search and strategic bargaining* (§2.2, pp. 815–817)][shimer2006onthejob]
-/

@[expose] public section

open MeasureTheory Set

namespace Domains.Economics.Labor.AlternatingOfferWageBargaining

-- A strategy of the firm: its offer after each history of even length, and whether it accepts a
-- demand after each history of odd length.
structure FirmStrategy where
  offer : List ℝ → ℝ
  accept : List ℝ → ℝ → Bool

-- A strategy of the worker: whether she accepts an offer after each history of even length, and her
-- demand after each history of odd length.
structure WorkerStrategy where
  accept : List ℝ → ℝ → Bool
  demand : List ℝ → ℝ

-- The proposal made after the history `h`: the firm's offer at even length, else the worker's
-- demand.
def proposal (f : FirmStrategy) (g : WorkerStrategy) (h : List ℝ) : ℝ :=
  if Even h.length then f.offer h else g.demand h

-- Whether the proposal `w` made after the history `h` is accepted.
def accepts (f : FirmStrategy) (g : WorkerStrategy) (h : List ℝ) (w : ℝ) : Bool :=
  if Even h.length then g.accept h w else f.accept h w

-- The history after the history `h` and `n` further rejected proposals.
def play (f : FirmStrategy) (g : WorkerStrategy) (h : List ℝ) : ℕ → List ℝ
  | 0 => h
  | n + 1 => play f g h n ++ [proposal f g (play f g h n)]

-- The `n`-th proposal after the history `h` is accepted.
def AcceptedAt (f : FirmStrategy) (g : WorkerStrategy) (h : List ℝ) (n : ℕ) : Prop :=
  accepts f g (play f g h n) (proposal f g (play f g h n)) = true

-- The expected payoffs of the worker and the firm after the history `h`, with breakdown
-- probability `δ`, payoffs `E w` and `J w` on agreement at `w` and `U` and `0` on breakdown.
noncomputable def payoffs (E : ℝ → ℝ) (U : ℝ) (J : ℝ → ℝ) (δ : ℝ) (f : FirmStrategy)
    (g : WorkerStrategy) (h : List ℝ) : ℝ × ℝ := by
  classical
  exact if hK : ∃ n, AcceptedAt f g h n then
    ((1 - (1 - δ) ^ Nat.find hK) * U +
        (1 - δ) ^ Nat.find hK * E (proposal f g (play f g h (Nat.find hK))),
      (1 - δ) ^ Nat.find hK * J (proposal f g (play f g h (Nat.find hK))))
  else (U, 0)

-- The payoffs when the `n`-th proposal after the history `h` is the first one accepted.
theorem payoffs_of_first {E : ℝ → ℝ} {U : ℝ} {J : ℝ → ℝ} {δ : ℝ} {f : FirmStrategy}
    {g : WorkerStrategy} {h : List ℝ} {n : ℕ} (hn : AcceptedAt f g h n)
    (hmin : ∀ m < n, ¬ AcceptedAt f g h m) :
    payoffs E U J δ f g h =
      ((1 - (1 - δ) ^ n) * U + (1 - δ) ^ n * E (proposal f g (play f g h n)),
        (1 - δ) ^ n * J (proposal f g (play f g h n))) := by
  classical
  unfold payoffs
  split_ifs with hK
  · rw [(Nat.find_eq_iff hK).2 ⟨hn, hmin⟩]
  · exact absurd ⟨n, hn⟩ hK

-- The payoffs when no proposal after the history `h` is accepted.
theorem payoffs_of_forall_not {E : ℝ → ℝ} {U : ℝ} {J : ℝ → ℝ} {δ : ℝ} {f : FirmStrategy}
    {g : WorkerStrategy} {h : List ℝ} (hnone : ∀ n, ¬ AcceptedAt f g h n) :
    payoffs E U J δ f g h = (U, 0) := by
  classical
  unfold payoffs
  split_ifs with hK
  · exact absurd hK fun ⟨n, hn⟩ => hnone n hn
  · rfl

-- The expected payoffs after the history `h` and the proposal `w`, before the response.
noncomputable def responsePayoffs (E : ℝ → ℝ) (U : ℝ) (J : ℝ → ℝ) (δ : ℝ) (f : FirmStrategy)
    (g : WorkerStrategy) (h : List ℝ) (w : ℝ) : ℝ × ℝ :=
  if accepts f g h w then (E w, J w)
  else (δ * U + (1 - δ) * (payoffs E U J δ f g (h ++ [w])).1,
    (1 - δ) * (payoffs E U J δ f g (h ++ [w])).2)

-- The two players.
inductive Player
  | firm
  | worker
  deriving DecidableEq

-- The strategies of each player.
def Strategy : Player → Type
  | .firm => FirmStrategy
  | .worker => WorkerStrategy

-- The profile of the firm's strategy `f` and the worker's strategy `g`.
def profile (f : FirmStrategy) (g : WorkerStrategy) : ∀ i, Strategy i
  | .firm => f
  | .worker => g

-- Each player has a strategy.
theorem nonempty_strategy (i : Player) : Nonempty (Strategy i) := by
  cases i
  · exact ⟨(⟨fun _ => 0, fun _ _ => false⟩ : FirmStrategy)⟩
  · exact ⟨(⟨fun _ _ => false, fun _ => 0⟩ : WorkerStrategy)⟩

-- A player's entry in a pair of payoffs to the worker and the firm.
def payoffOf : Player → ℝ × ℝ → ℝ
  | .firm, x => x.2
  | .worker, x => x.1

-- The strategic form of the game after the history `h`, before its proposal.
noncomputable def continuationGame (E : ℝ → ℝ) (U : ℝ) (J : ℝ → ℝ) (δ : ℝ) (h : List ℝ) :
    MathlibExt.GameTheory.StrategicGame Player Strategy where
  payoff i σ := payoffOf i (payoffs E U J δ (σ .firm) (σ .worker) h)
  strategy_nonempty := nonempty_strategy

-- The strategic form of the game after the history `h` and the proposal `w`, before the response.
noncomputable def responseGame (E : ℝ → ℝ) (U : ℝ) (J : ℝ → ℝ) (δ : ℝ) (h : List ℝ) (w : ℝ) :
    MathlibExt.GameTheory.StrategicGame Player Strategy where
  payoff i σ := payoffOf i (responsePayoffs E U J δ (σ .firm) (σ .worker) h w)
  strategy_nonempty := nonempty_strategy

-- After every history, before a proposal and before each response, the profile is a Nash
-- equilibrium of the game's strategic form there.
def IsSubgamePerfect (E : ℝ → ℝ) (U : ℝ) (J : ℝ → ℝ) (δ : ℝ) (f : FirmStrategy)
    (g : WorkerStrategy) : Prop :=
  (∀ h : List ℝ, (continuationGame E U J δ h).IsNash (profile f g)) ∧
    ∀ (h : List ℝ) (w : ℝ), (responseGame E U J δ h w).IsNash (profile f g)

-- Subgame perfection, deviation by deviation.
theorem isSubgamePerfect_iff {E : ℝ → ℝ} {U : ℝ} {J : ℝ → ℝ} {δ : ℝ} {f : FirmStrategy}
    {g : WorkerStrategy} :
    IsSubgamePerfect E U J δ f g ↔
      (∀ (h : List ℝ) (f' : FirmStrategy),
          (payoffs E U J δ f' g h).2 ≤ (payoffs E U J δ f g h).2) ∧
        (∀ (h : List ℝ) (g' : WorkerStrategy),
          (payoffs E U J δ f g' h).1 ≤ (payoffs E U J δ f g h).1) ∧
        (∀ (h : List ℝ) (w : ℝ) (f' : FirmStrategy),
          (responsePayoffs E U J δ f' g h w).2 ≤ (responsePayoffs E U J δ f g h w).2) ∧
        ∀ (h : List ℝ) (w : ℝ) (g' : WorkerStrategy),
          (responsePayoffs E U J δ f g' h w).1 ≤ (responsePayoffs E U J δ f g h w).1 := by
  simp only [IsSubgamePerfect, MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h f' => h1 h .firm f', fun h g' => h1 h .worker g', fun h w f' => h2 h w .firm f',
      fun h w g' => h2 h w .worker g'⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun h i t => ?_, fun h w i t => ?_⟩
    · cases i
      · exact h1 h t
      · exact h2 h t
    · cases i
      · exact h3 h w t
      · exact h4 h w t

-- From the start of the game, a proposal is accepted and the first accepted one is `w`.
def AgreesOn (f : FirmStrategy) (g : WorkerStrategy) (w : ℝ) : Prop :=
  ∃ n, AcceptedAt f g [] n ∧ (∀ m < n, ¬ AcceptedAt f g [] m) ∧ proposal f g (play f g [] n) = w

-- The page's condition: for every `ε > 0` and every firm `j ∈ [0, v]` there is `δ ∈ (0, 1)` for
-- which the game with payoffs `E`, `U` and `J` and breakdown probability `δ` has a subgame perfect
-- equilibrium agreeing on a wage within `ε` of `W j`.
def IsMarketEquilibriumGiven (v : ℝ) (W : ℝ → ℝ) (E : ℝ → ℝ) (U : ℝ) (J : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ j ∈ Icc 0 v, ∃ δ ∈ Ioo 0 1, ∃ (f : FirmStrategy) (g : WorkerStrategy),
    IsSubgamePerfect E U J δ f g ∧ ∃ w, AgreesOn f g w ∧ |w - W j| < ε

-- The source's quantifier (Shimer, §2.2, p. 817): for every `ε > 0` and every firm `j ∈ [0, v]`
-- there is `δ₀ > 0` such that for every `δ ∈ (0, δ₀)` the game has a subgame perfect equilibrium
-- agreeing on a wage within `ε` of `W j`.
def IsSmallBreakdownMarketEquilibriumGiven (v : ℝ) (W : ℝ → ℝ) (E : ℝ → ℝ) (U : ℝ)
    (J : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ j ∈ Icc 0 v, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
    ∃ (f : FirmStrategy) (g : WorkerStrategy),
      IsSubgamePerfect E U J δ f g ∧ ∃ w, AgreesOn f g w ∧ |w - W j| < ε

-- The law of the wages of the firms `j ∈ [0, v]`, drawn uniformly.
noncomputable def wageLaw (v : ℝ) (W : ℝ → ℝ) : Measure ℝ :=
  (ProbabilityTheory.cond volume (Icc 0 v)).map W

-- For `v > 0` the law of the wages is a probability measure.
theorem isProbabilityMeasure_wageLaw {v : ℝ} (hv : 0 < v) (W : ℝ → ℝ) :
    IsProbabilityMeasure (wageLaw v W) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (Icc 0 v)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp [hv]) (by simp)
  unfold wageLaw
  infer_instance

-- The docstring of `IsMarketEquilibrium` describes these declarations.
attribute [nolint docBlame] FirmStrategy FirmStrategy.offer FirmStrategy.accept WorkerStrategy
  WorkerStrategy.accept WorkerStrategy.demand proposal accepts play AcceptedAt payoffs
  responsePayoffs Player Strategy profile payoffOf continuationGame responseGame IsSubgamePerfect
  AgreesOn IsMarketEquilibriumGiven IsSmallBreakdownMarketEquilibriumGiven wageLaw

/-- **Market equilibrium with alternating-offer wage bargaining.** In the on-the-job search economy
with firms $j \in [0, v]$, discount rate $r$, separation rate $s$ and contact rate $\lambda$, where
$v, r, s, \lambda > 0$, and with unemployment income $z$ below output $x$, let $W(j)$ be the wage of
firm $j$, measurable in $j$; let $\mu$, the law of $W$ under normalized Lebesgue measure on
$[0, v]$, give no mass outside $[w_{\min}, w_{\max}]$, where $w_{\min} \le w_{\max}$; let $F$ be its
distribution function; and let $E$, $U$ and $J$ be the values of employment, unemployment and
filled jobs given $F$ that `WantedExt.Economics.OnTheJobSearchWanted.onTheJobSearchValues`
constructs, which satisfy the economy's value equations; a worker who meets a new firm while
employed chooses between employers with no recall and bargains anew with a new employer, and keeps
her wage if she stays.

A worker and a firm who meet set a wage by the following game in artificial time
$t = 1, 2, 3, \dots$ with breakdown probability $\delta \in (0, 1)$, treating $F$, and hence $E$,
$U$ and $J$, as given. In each odd stage the firm offers a wage $w$, any real number; if the worker
accepts, the game ends with payoffs $E(w)$ to the worker and $J(w)$ to the firm. If she rejects,
negotiations break down with probability $\delta$, leaving the worker with $U$ and the firm with
$0$; otherwise the next, even, stage starts, in which the worker demands a wage that the firm
accepts or rejects, rejection again leading to breakdown with probability $\delta$ and otherwise to
the next odd stage.

A strategy of a player specifies an action, an offer or an acceptance or rejection, after every
history of offers and responses, and a *subgame perfect equilibrium* is a pair of strategies such
that after every history each player's continuation strategy maximizes that player's expected
payoff given the other's. The assignment $W$ is a *market equilibrium* if for every
$\varepsilon > 0$ and every firm $j \in [0, v]$ there is $\delta \in (0, 1)$ such that the game
with breakdown probability $\delta$ has a subgame perfect equilibrium in which a wage is agreed,
within $\varepsilon$ of $W(j)$.

Source: [R. Shimer, *On-the-job search and strategic bargaining*
(§2.2, pp. 815–817)][shimer2006onthejob], for the economy of §2.1 (p. 814), whose wage
distribution has a support $[\underline w, \bar w]$. The source requires such an equilibrium for
every sufficiently small $\delta > 0$ (§2.2, p. 817), a stronger condition; this definition follows
the graph's page. The expected payoffs of the game are written here. -/
def IsMarketEquilibrium (v r s lam x z wMin wMax : ℝ) (hv : 0 < v) (hr : 0 < r) (hs : 0 < s)
    (hlam : 0 < lam) (hz : z < x) (hBounds : wMin ≤ wMax) (W : ℝ → ℝ) (hW : Measurable W)
    (hSupport : wageLaw v W (Icc wMin wMax)ᶜ = 0) : Prop :=
  haveI := isProbabilityMeasure_wageLaw hv W
  let V := WantedExt.Economics.OnTheJobSearchWanted.onTheJobSearchValues v r s lam x z wMin wMax
    hv hr hs hlam hz hBounds W hW (wageLaw v W) rfl hSupport (ProbabilityTheory.cdf (wageLaw v W))
    rfl
  IsMarketEquilibriumGiven v W V.1 V.2.1 V.2.2.1

end Domains.Economics.Labor.AlternatingOfferWageBargaining
