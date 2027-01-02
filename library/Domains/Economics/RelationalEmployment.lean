/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Self-enforcing relational employment contracts

Baker, Gibbons and Murphy's model of a relational contract between an upstream party, who takes
costly actions and produces a good with an asset, and a downstream party, who owns the asset under
employment. Each period an outcome has labels `i, j ∈ {H, L}`, with the good's value `Q_i` to the
downstream party and its value `P_j` in an alternative use, and with weights `q(a)` of `i = H` and
`p(a)` of `j = H` (probabilities in the source) under the upstream party's actions `a`; both
parties discount at the interest rate `r`. A relational-employment contract pays a salary `s` each
period and a bonus `b_{ij}` on the outcome labelled `(i, j)`; it is self-enforcing when neither
party prefers to renege on a bonus, a party that reneges triggering spot governance forever, under
the ownership that is then efficient. Some salary makes the contract self-enforcing exactly when
the spread of the bonuses is at most the present value of the surplus over the best spot fallback.

## Main statements

* `exists_salary_selfEnforcing_iff`: for given bonuses there is a salary for which the
  relational-employment contract is self-enforcing if and only if
  `max_{i,j} b_{ij} - min_{i,j} b_{ij} ≤ (S_RE - max(S_SE, S_SO)) / r`.

## Implementation notes

Self-enforcement is encoded as the source encodes it. In the trigger-strategy equilibria of the
repeated game, a party that reneges on a bonus is refused any new relational contract, so the
parties live under spot governance forever after, with the asset sold (at a price `π`) if spot
outsourcing is then efficient; honoring a bonus is therefore preferred to reneging at every
realization exactly when the source's constraints hold: `-b_{ij} + D_RE / r ≥ D_SE / r` for the
downstream party and `b_{ij} + U_RE / r ≥ U_SE / r` for the upstream party, its (6) and (7), when
the downstream party keeps the asset, and the same with `D_SO / r + π` and `U_SO / r - π` on the
right when he sells it. `SelfEnforcing` is these constraints; the repeated game itself is not
modelled. Where spot employment and spot outsourcing give the same surplus, both ownerships are
efficient, and the theorem holds for either.

The payoffs are the source's expectations under given actions: the spot-outsourcing payoffs
`U_SO` and `D_SO` of the price `(Q_i + P_j) / 2` (its (2) and (3)), the spot-employment payoffs
`U_SE = 0` and `D_SE = Q_L`, and the relational-employment payoffs `U_RE` and `D_RE` (its (4) and
(5)). The theorem holds for any actions `a^SO` and `a^RE`, in particular for the upstream party's
optimal ones, and uses no property of the values, the weights or the cost: the salary moves
`U_RE` and `D_RE` in opposite directions and leaves their sum `S_RE` unchanged, so it only shifts
slack between the two parties' constraints.

## References

* G. Baker, R. Gibbons and K. J. Murphy, *Relational contracts and the theory of the firm*,
  Quarterly Journal of Economics 117(1) (2002) 39–84; numbering of the authors' version, marked
  as forthcoming in the Quarterly Journal of Economics and dated June 2001 (the version read):
  Section II, Section III.A–C, equations (1)–(10) and the sufficiency argument after (10).
-/

@[expose] public noncomputable section

namespace Domains.Economics.RelationalEmployment

-- The two values of each realization, high and low.
inductive Level
  | high
  | low
  deriving DecidableEq

-- The environment: the values `Q_L, Q_H` of the good to the downstream party and `P_L, P_H` in its
-- alternative use, the interest rate `r`, and, for the upstream party's actions `a`, the cost
-- `c(a)` and the weights `q(a)` and `p(a)` of the high values `Q_H` and `P_H` (probabilities in
-- the source).
structure Model (Act : Type*) where
  /-- The low value `Q_L` of the good to the downstream party. -/
  QL : ℝ
  /-- The high value `Q_H` of the good to the downstream party. -/
  QH : ℝ
  /-- The low value `P_L` of the good in its alternative use. -/
  PL : ℝ
  /-- The high value `P_H` of the good in its alternative use. -/
  PH : ℝ
  /-- The interest rate `r`. -/
  r : ℝ
  /-- The cost `c(a)` of the upstream party's actions `a`. -/
  c : Act → ℝ
  /-- The weight `q(a)` of the high value `Q_H` under the upstream party's actions `a`. -/
  q : Act → ℝ
  /-- The weight `p(a)` of the high value `P_H` under the upstream party's actions `a`. -/
  p : Act → ℝ

namespace Model

variable {Act : Type*} (M : Model Act)

-- The weight `w_{ij}(a)` of the realization `(Q_i, P_j)`, the product of the weights of its two
-- values (in the source, its probability, the two values being independent given the actions).
def prob (a : Act) (i j : Level) : ℝ :=
  (match i with
    | .high => M.q a
    | .low => 1 - M.q a) *
  (match j with
    | .high => M.p a
    | .low => 1 - M.p a)

-- The upstream party's payoff under spot outsourcing (the source's expected payoff),
-- `(1/2)[Q_L + q(a) ΔQ] + (1/2)[P_L + p(a) ΔP] - c(a)`, from the price `(Q_i + P_j) / 2`.
def uSO (a : Act) : ℝ :=
  (M.QL + M.q a * (M.QH - M.QL)) / 2 + (M.PL + M.p a * (M.PH - M.PL)) / 2 - M.c a

-- The downstream party's payoff under spot outsourcing (the source's expected payoff),
-- `(1/2)[Q_L + q(a) ΔQ] - (1/2)[P_L + p(a) ΔP]`.
def dSO (a : Act) : ℝ :=
  (M.QL + M.q a * (M.QH - M.QL)) / 2 - (M.PL + M.p a * (M.PH - M.PL)) / 2

-- The total surplus under spot outsourcing, `S_SO = Q_L + q(a) ΔQ - c(a)`.
def sSO (a : Act) : ℝ :=
  M.QL + M.q a * (M.QH - M.QL) - M.c a

-- The upstream party's payoff under spot employment, `U_SE = 0`.
def uSE (_ : Model Act) : ℝ := 0

-- The downstream party's payoff under spot employment, `D_SE = Q_L`.
def dSE : ℝ := M.QL

-- The total surplus under spot employment, `S_SE = Q_L`.
def sSE : ℝ := M.QL

-- The upstream party's payoff under the relational-employment contract `(s, {b_{ij}})` (the
-- source's expected payoff),
-- `U_RE = s + ∑_{i,j} b_{ij} w_{ij}(a) - c(a)`.
def uRE (b : Level → Level → ℝ) (a : Act) (s : ℝ) : ℝ :=
  s + (b .high .high * M.prob a .high .high + b .high .low * M.prob a .high .low +
    b .low .high * M.prob a .low .high + b .low .low * M.prob a .low .low) - M.c a

-- The downstream party's payoff under the relational-employment contract (the source's expected
-- payoff),
-- `D_RE = Q_L + q(a) ΔQ - (U_RE + c(a))`.
def dRE (b : Level → Level → ℝ) (a : Act) (s : ℝ) : ℝ :=
  M.QL + M.q a * (M.QH - M.QL) - (M.uRE b a s + M.c a)

-- The total surplus under relational employment, `S_RE = Q_L + q(a) ΔQ - c(a)`.
def sRE (a : Act) : ℝ :=
  M.QL + M.q a * (M.QH - M.QL) - M.c a

end Model

-- The ownership of the asset after a party reneges: kept by the downstream party (spot
-- employment) or sold to the upstream party (spot outsourcing).
inductive Fallback
  | keep
  | sell
  deriving DecidableEq

namespace Model

variable {Act : Type*} (M : Model Act)

-- The fallback ownership is efficient: it gives at least the surplus of the other one.
def IsEfficient (aSO : Act) : Fallback → Prop
  | .keep => M.sSO aSO ≤ M.sSE
  | .sell => M.sSE ≤ M.sSO aSO

-- The relational-employment contract `(s, {b_{ij}})` is self-enforcing, with the actions `a^SO`
-- after a sale and `a^RE` under the contract, the fallback ownership `own` and the price `π` of the
-- asset: at every realization neither party prefers to renege. The downstream party's payoff from
-- honoring the bonus `b_{ij}` is `-b_{ij} + D_RE / r` and the upstream party's `b_{ij} + U_RE / r`;
-- reneging gives `D_SE / r` and `U_SE / r` when the downstream party keeps the asset, and
-- `D_SO / r + π` and `U_SO / r - π` when he sells it.
def SelfEnforcing (b : Level → Level → ℝ) (aSO aRE : Act) (own : Fallback) (π s : ℝ) : Prop :=
  match own with
  | .keep => ∀ i j, M.dSE / M.r ≤ -b i j + M.dRE b aRE s / M.r ∧
      M.uSE / M.r ≤ b i j + M.uRE b aRE s / M.r
  | .sell => ∀ i j, M.dSO aSO / M.r + π ≤ -b i j + M.dRE b aRE s / M.r ∧
      M.uSO aSO / M.r - π ≤ b i j + M.uRE b aRE s / M.r

end Model

-- The largest bonus, `max_{i,j} b_{ij}`.
def bMax (b : Level → Level → ℝ) : ℝ :=
  max (max (b .high .high) (b .high .low)) (max (b .low .high) (b .low .low))

-- The smallest bonus, `min_{i,j} b_{ij}`.
def bMin (b : Level → Level → ℝ) : ℝ :=
  min (min (b .high .high) (b .high .low)) (min (b .low .high) (b .low .low))

-- Every bonus is at most the largest one.
theorem le_bMax (b : Level → Level → ℝ) (i j : Level) : b i j ≤ bMax b := by
  cases i <;> cases j <;> simp [bMax]

-- Every bonus is at least the smallest one.
theorem bMin_le (b : Level → Level → ℝ) (i j : Level) : bMin b ≤ b i j := by
  cases i <;> cases j <;> simp [bMin]

-- Some realization carries the largest bonus.
theorem exists_eq_bMax (b : Level → Level → ℝ) : ∃ i j, b i j = bMax b := by
  unfold bMax
  rcases max_choice (max (b .high .high) (b .high .low)) (max (b .low .high) (b .low .low))
    with h | h <;> rw [h]
  · rcases max_choice (b .high .high) (b .high .low) with h' | h' <;> rw [h']
    exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
  · rcases max_choice (b .low .high) (b .low .low) with h' | h' <;> rw [h']
    exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]

-- Some realization carries the smallest bonus.
theorem exists_eq_bMin (b : Level → Level → ℝ) : ∃ i j, b i j = bMin b := by
  unfold bMin
  rcases min_choice (min (b .high .high) (b .high .low)) (min (b .low .high) (b .low .low))
    with h | h <;> rw [h]
  · rcases min_choice (b .high .high) (b .high .low) with h' | h' <;> rw [h']
    exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
  · rcases min_choice (b .low .high) (b .low .low) with h' | h' <;> rw [h']
    exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]

-- The salary-interval argument: if a salary `s` moves the upstream payoff `u(s) = s + u(0)` and
-- leaves `u(s) + d(s) = S` unchanged, then some salary satisfies the honoring constraints
-- `rD ≤ -b_{ij} + d(s) / r` and `rU ≤ b_{ij} + u(s) / r` at every realization exactly when the
-- spread of the bonuses is at most `S / r - (rD + rU)`.
theorem exists_salary_iff (r : ℝ) (hr : 0 < r) (b : Level → Level → ℝ) (u d : ℝ → ℝ)
    (S rD rU : ℝ) (hsum : ∀ s, u s + d s = S) (hu : ∀ s, u s = s + u 0) :
    (∃ s, ∀ i j, rD ≤ -b i j + d s / r ∧ rU ≤ b i j + u s / r) ↔
      bMax b - bMin b ≤ S / r - (rD + rU) := by
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨i₁, j₁, hmax⟩ := exists_eq_bMax b
    obtain ⟨i₂, j₂, hmin⟩ := exists_eq_bMin b
    have h₁ := (h i₁ j₁).1
    have h₂ := (h i₂ j₂).2
    have hds : d s / r + u s / r = S / r := by
      rw [← hsum s, add_div, add_comm]
    rw [hmax] at h₁
    rw [hmin] at h₂
    linarith
  · intro h
    set s₀ := r * (rU - bMin b) - u 0 with hs₀
    refine ⟨s₀, fun i j => ?_⟩
    have hus : u s₀ / r = rU - bMin b := by
      rw [hu, hs₀, sub_add_cancel, mul_div_cancel_left₀ _ hr.ne']
    have hds : d s₀ / r = S / r - u s₀ / r := by
      rw [← sub_div, ← hsum s₀, add_sub_cancel_left]
    rw [hds, hus]
    have hmax := le_bMax b i j
    have hmin := bMin_le b i j
    constructor <;> linarith


/-- **Self-enforcing relational employment contracts.** An upstream and a downstream party, both
risk neutral with interest rate `r > 0` per period, trade a good produced each period with an
asset. Under the upstream party's actions `a`, at cost `c(a)`, an outcome has labels
`i, j ∈ {H, L}` and associated values `Q_i` to the downstream party and `P_j` in the alternative
use. Its real weight `w_{ij}(a)` is the product of the two label weights: `q(a)` for `i = H` or
`1 - q(a)` for `i = L`, and `p(a)` for `j = H` or `1 - p(a)` for `j = L`.
Write `ΔQ = Q_H - Q_L` and `ΔP = P_H - P_L`. Under spot outsourcing with the actions `a^SO`
the price is `(Q_i + P_j) / 2`,
so the upstream party gets `U_SO = (1/2)[Q_L + q ΔQ] + (1/2)[P_L + p ΔP] - c` and the downstream
party `D_SO = (1/2)[Q_L + q ΔQ] - (1/2)[P_L + p ΔP]`, with `q, p, c` at `a^SO`, and the surplus is
`S_SO = Q_L + q(a^SO) ΔQ - c(a^SO)`; under spot employment the upstream party gets `U_SE = 0`, the
downstream party `D_SE = Q_L`, and the surplus is `S_SE = Q_L`. A relational-employment contract
`(s, {b_{ij}})`, under which the downstream party owns the asset, pays the salary `s` each period
and the bonus `b_{ij}` on the outcome labelled `(i, j)`; with the actions `a^RE` the
upstream party gets `U_RE = s + ∑_{i,j} b_{ij} w_{ij}(a^RE) - c(a^RE)`, the downstream
party `D_RE = Q_L + q(a^RE) ΔQ - (U_RE + c(a^RE))`, and the surplus is
`S_RE = Q_L + q(a^RE) ΔQ - c(a^RE)`. With trigger strategies, a party that reneges triggers spot
governance forever, under an ownership that is then efficient: if the downstream party keeps the
asset (`S_SO ≤ S_SE`), the contract is self-enforcing when `-b_{ij} + D_RE / r ≥ D_SE / r` and
`b_{ij} + U_RE / r ≥ U_SE / r` for all `i, j`; if he sells it to the upstream party at a price `π`
(`S_SE ≤ S_SO`), when `-b_{ij} + D_RE / r ≥ D_SO / r + π` and `b_{ij} + U_RE / r ≥ U_SO / r - π`
for all `i, j`. Then for given bonuses there is a salary `s` for which the contract is
self-enforcing if and only if
`max_{i,j} b_{ij} - min_{i,j} b_{ij} ≤ (S_RE - max(S_SE, S_SO)) / r`.

Source's version: Baker, Gibbons and Murphy take `P_L < P_H < Q_L < Q_H`, so that the values
determine the labels and the bonus is paid when `(Q, P) = (Q_i, P_j)`, actions a vector with
`c(0) = q(0) = p(0) = 0`, `q` and `p` probabilities, and `a^SO` and `a^RE` the upstream party's
optimal actions under spot outsourcing and under the contract, and treat the strict cases
`S_SE > S_SO` (the asset is kept) and `S_SO > S_SE` (it is sold); the theorem holds without these
assumptions, for any values, functions and actions, and also when `S_SE = S_SO`, with either
ownership, and is stated here without them.

Source: G. Baker, R. Gibbons and K. J. Murphy, *Relational contracts and the theory of the
firm*, Quarterly Journal of Economics 117(1) (2002) 39–84; numbering of the authors' version,
marked as forthcoming in the Quarterly Journal of Economics and dated June 2001 (the version read):
Section II (the model), Section III.A–C (the governance structures, (2)–(5), the constraints
(6)–(9)) and condition (10) with the sufficiency argument after it. -/
theorem exists_salary_selfEnforcing_iff {Act : Type*} (M : Model Act) (hr : 0 < M.r)
    (b : Level → Level → ℝ) (aSO aRE : Act) (own : Fallback) (hown : M.IsEfficient aSO own)
    (π : ℝ) :
    (∃ s, M.SelfEnforcing b aSO aRE own π s) ↔
      bMax b - bMin b ≤ (M.sRE aRE - max M.sSE (M.sSO aSO)) / M.r := by
  have hsum (s : ℝ) : M.uRE b aRE s + M.dRE b aRE s = M.sRE aRE := by
    simp only [Model.dRE, Model.sRE]
    ring
  have hu (s : ℝ) : M.uRE b aRE s = s + M.uRE b aRE 0 := by
    simp only [Model.uRE]
    ring
  cases own with
  | keep =>
    have hmax : max M.sSE (M.sSO aSO) = M.dSE + M.uSE := by
      rw [max_eq_left hown]
      simp only [Model.sSE, Model.dSE, Model.uSE, add_zero]
    rw [hmax, sub_div, add_div, ← exists_salary_iff M.r hr b (M.uRE b aRE) (M.dRE b aRE)
      (M.sRE aRE) (M.dSE / M.r) (M.uSE / M.r) hsum hu]
    rfl
  | sell =>
    have hmax : max M.sSE (M.sSO aSO) = (M.dSO aSO / M.r + π + (M.uSO aSO / M.r - π)) * M.r := by
      rw [max_eq_right hown]
      field_simp
      simp only [Model.sSO, Model.dSO, Model.uSO]
      ring
    rw [hmax, sub_div, mul_div_cancel_right₀ _ hr.ne', ← exists_salary_iff M.r hr b (M.uRE b aRE)
      (M.dRE b aRE) (M.sRE aRE) (M.dSO aSO / M.r + π) (M.uSO aSO / M.r - π) hsum hu]
    rfl

end Domains.Economics.RelationalEmployment
