/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Which success promises are self-enforcing in a repeated relationship? -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RelationalSuccessPromise

/-- **A stationary salary and informal success bonus.** Working raises the success chance
from $l$ to $p$ and costs $c$. A salary $a$ is enforceable; the principal may withhold a
promised bonus $b$ after success, saving that payment but losing all future profit. Under
cooperation its per-period expected gross return before wages is $Y$. The worker needs
net expected pay at least $u$ and may not pay the firm a negative salary. Both parties
cooperate on weak incentive ties. With common discount $d$, foregone continuation profit
is $d(Y-a-pb)/(1-d)$. The outside continuation profit of the principal is zero.

`Enforces` is only the resulting system of inequalities between real numbers. The probability and
discount assumptions behind this reading, $0≤l<p≤1$ and $0<d<1$, are hypotheses of `contracts`, not
part of `Enforces`, which can also hold when the parameters are no probabilities.

The book compares discounted repeated payoffs; the stationary success-promise contract is defined
here.

Source: [A. R. Karlin and Y. Peres, *Game Theory, Alive* (§6.4.1, p. 130)][karlin2016alive]. -/
def Enforces (p l c u Y d a b : ℝ) := 0 ≤ a ∧ 0 ≤ b ∧ c ≤ (p - l) * b ∧
  u ≤ a + p * b - c ∧ b ≤ d * (Y - a - p * b) / (1 - d)

/-- **Salary interval, bonus ceiling and patience threshold.** Write $K=u+c$ and
$B=c/(p-l)$. Assume $0≤l<p≤1$, positive effort cost, nonnegative outside pay, and
$Y>\max(K,pB)$. For $0<d<1$, a feasible bonus lies between $B$ and the lesser of
$d(Y-K)/(1-d)$ and $dY/(1-d+dp)$. For each such bonus the salary ranges from
$\max(0,K-pb)$ to $Y-pb-(1-d)b/d$. Thus a contract exists exactly when $d$ reaches
both thresholds $B/(Y-K+B)$ and $B/(Y+(1-p)B)$. At the limiting discount the minimum
incentive bonus is itself attainable. The first ceiling comes from participation, the
second from the restriction against negative salaries.

The book discounts continuation returns; the credibility and bonus feasibility bounds are proved
here.

Source: [A. R. Karlin and Y. Peres, *Game Theory, Alive* (§6.4.1, p. 130)][karlin2016alive]. -/
theorem contracts (p l c u Y : ℝ) (low : 0 ≤ l) (higher : l < p) (prob : p ≤ 1)
    (effort : 0 < c) (outside : 0 ≤ u) :
    let K := u + c; let B := c / (p - l)
    let dmin := max (B / (Y - K + B)) (B / (Y + (1 - p) * B))
    Y > max K (p * B) → dmin ∈ Set.Ioo 0 1 ∧ ∀ d ∈ Set.Ioo (0 : ℝ) 1,
      let cap := min (d * (Y - K) / (1 - d)) (d * Y / (1 - d + d * p))
      let lo := fun b => max 0 (K - p * b); let hi := fun b => Y - p * b - (1 - d) * b / d
      (∀ a b, Enforces p l c u Y d a b ↔ b ∈ Set.Icc B cap ∧ a ∈ Set.Icc (lo b) (hi b)) ∧
      ((∃ a b, Enforces p l c u Y d a b) ↔ dmin ≤ d) ∧
      (dmin ≤ d → Enforces p l c u Y d (lo B) B) := by
  intro K B dmin worth
  obtain ⟨yk, yb⟩ := max_lt_iff.mp worth
  have bn : 0 < B := div_pos effort (sub_pos.mpr higher)
  have y0 : 0 < Y := by dsimp [K] at yk; linarith
  have D1 : 0 < Y - K + B := by linarith
  have D2 : 0 < Y + (1 - p) * B :=
    add_pos_of_pos_of_nonneg y0 (mul_nonneg (sub_nonneg.mpr prob) bn.le)
  refine ⟨⟨lt_of_lt_of_le (div_pos bn D1) (le_max_left ..), max_lt ((div_lt_one D1).2 (by linarith))
    ((div_lt_one D2).2 (by linarith only [yb]))⟩, ?_⟩
  intro d hd cap lo hi
  have rd := sub_pos.mpr hd.2
  have den : 0 < 1 - d + d * p :=
    add_pos_of_pos_of_nonneg rd (mul_nonneg hd.1.le (low.trans higher.le))
  have upper b : b ≤ cap ↔ lo b ≤ hi b := by
    dsimp [cap, lo, hi]; rw [le_min_iff, max_le_iff, le_div_iff₀ rd, le_div_iff₀ den]
    have clear := div_mul_cancel₀ ((1 - d) * b) hd.1.ne'
    have hleft : 0 ≤ Y - p * b - (1 - d) * b / d ↔ b * (1 - d + d * p) ≤ d * Y := by
      rw [← mul_le_mul_iff_left₀ hd.1, zero_mul]
      constructor <;> intro h <;> linarith only [h, clear]
    have hright : K - p * b ≤ Y - p * b - (1 - d) * b / d ↔ b * (1 - d) ≤ d * (Y - K) := by
      rw [← mul_le_mul_iff_left₀ hd.1]; constructor <;> intro h <;> linarith only [h, clear]
    rw [hleft, hright, and_comm]
  have credible a b : b ≤ d * (Y - a - p * b) / (1 - d) ↔ a ≤ hi b := by
    rw [le_div_iff₀ rd]; dsimp [hi]
    have e := mul_le_mul_iff_left₀ (a := d) (b := a) (c := Y - p * b - (1 - d) * b / d) hd.1
    rw [← e]
    have clear := div_mul_cancel₀ ((1 - d) * b) hd.1.ne'
    constructor <;> intro h <;> linarith only [clear, h]
  have form a b : Enforces p l c u Y d a b ↔ b ∈ Set.Icc B cap ∧ a ∈ Set.Icc (lo b) (hi b) := by
    dsimp only [Enforces]; rw [credible]; have ic : B ≤ b ↔ c ≤ (p - l) * b := by
      dsimp [B]; rw [div_le_iff₀ (sub_pos.mpr higher), mul_comm b]
    constructor
    · rintro ⟨a0, _, incentive, part, h⟩; have lb : lo b ≤ a := max_le a0 (by dsimp [K]; linarith)
      exact ⟨⟨ic.2 incentive, (upper b).2 (lb.trans h)⟩, lb, h⟩
    · rintro ⟨⟨bb, _⟩, ll, uu⟩; obtain ⟨a0, z⟩ := max_le_iff.mp ll
      dsimp [K] at z; exact ⟨a0, bn.le.trans bb, ic.1 bb, by linarith, uu⟩
  have cut : B ≤ cap ↔ dmin ≤ d := by
    dsimp [cap, dmin]; rw [le_min_iff, max_le_iff, le_div_iff₀ rd, le_div_iff₀ den,
      div_le_iff₀ D1, div_le_iff₀ D2]; constructor <;> rintro ⟨x, y⟩ <;> constructor <;> linarith
  have att (h : dmin ≤ d) := (form (lo B) B).2 ⟨⟨le_rfl, cut.2 h⟩, le_rfl, (upper B).1 (cut.2 h)⟩
  exact ⟨form,⟨fun ⟨a, b, h⟩ => cut.1 (((form a b).1 h).1.1.trans ((form a b).1 h).1.2),
    fun h => ⟨_, _, att h⟩⟩, att⟩

end MathlibExt.GameTheory.RelationalSuccessPromise
