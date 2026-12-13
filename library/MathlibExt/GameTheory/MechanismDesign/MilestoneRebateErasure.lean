/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # When a second rebate suppresses the first quantity hurdle -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MilestoneRebateErasure

/-- **Net utility from purchasing a real quantity with cumulative rebates.**
Absent bonuses a buyer with ideal quantity $v$ loses half the squared distance from
$v$. On reaching the first hurdle $a$ it receives $d^2/2$; reaching the higher
quantity $b$ earns another $R$. Eligibility includes equality at either hurdle.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
payoffs. The two bonuses and the quantity disutility are specified here. -/
def utility (a b d R v z : ℝ) :=
  -(z - v) ^ 2 / 2 + (if a≤z then d ^ 2 / 2 else 0) + (if b≤z then R else 0)

/-- **A large second rebate erases the first hurdle through a three-way tie.**
Assume $0<d<a<b$ and a nonnegative second bonus. Among buyers with ideal quantity
in $[0,a)$ and arbitrary nonnegative actual purchases, all maximizers are among the
ideal purchase and the two hurdles; comparing the three net utilities is sufficient.
The first hurdle is optimal exactly from $a-d$ through $(a+b)/2-R/(b-a)$ within
the specified taste range. It is optimal for at least one such buyer exactly when
$R≤(b-a)^2/2+d(b-a)$. At equality the buyer of ideal quantity $a-d$ is indifferent
between its ideal and both hurdles, and no other quantity maximizes its return.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns comparisons
of choices. The sharp erasure bonus for a cumulative menu is derived here. -/
theorem erase (a b d R : ℝ) (levels : 0 < d ∧ d < a ∧ a < b) (bonus : 0 ≤ R) :
    let U := utility a b d R; let K := (b - a) ^ 2 / 2 + d * (b - a)
    let best := fun v z : ℝ => 0≤R ∧ 0≤z ∧ ∀ w≥0, U v w≤U v z
    (∀ v ∈ Set.Ico (0 : ℝ) a,∀ z, best v z ↔ (z=v ∨ z=a ∨ z=b) ∧
      U v v≤U v z ∧ U v a≤U v z ∧ U v b≤U v z) ∧
      (∀ v ∈ Set.Ico (0 : ℝ) a, best v a ↔ a - d≤v ∧ v≤(a + b) / 2 - R / (b - a)) ∧
      ((∃ v ∈ Set.Ico (0 : ℝ) a, best v a) ↔ R≤K) ∧
      (R=K → ∀ z, best (a - d) z ↔ z=a - d ∨ z=a ∨ z=b) := by
  intro U K best; have ap := levels.1.trans levels.2.1; have bp := ap.trans levels.2.2
  have den := sub_pos.mpr levels.2.2
  have vals v (hv : v ∈ Set.Ico (0 : ℝ) a) : U v v=0 ∧ U v a=d ^ 2 / 2 - (a - v) ^ 2 / 2 ∧
      U v b=d ^ 2 / 2 + R - (b - v) ^ 2 / 2 := by
    dsimp [U, utility]; simp only [not_le.mpr hv.2, not_le.mpr (hv.2.trans levels.2.2),
      not_le.mpr levels.2.2, le_refl, levels.2.2.le,↓reduceIte]; refine ⟨by ring, by ring, by ring⟩
  have classify v (hv : v ∈ Set.Ico (0 : ℝ) a) z : best v z ↔ (z=v ∨ z=a ∨ z=b) ∧
      U v v≤U v z ∧ U v a≤U v z ∧ U v b≤U v z := by
    obtain ⟨v0, aa, bb⟩ := vals v hv
    have peak w (other : w≠v ∧ w≠a ∧ w≠b) : ∃ t, t ∈ ({v, a, b} : Set ℝ) ∧ U v w<U v t := by
      rcases lt_or_ge w a with low|mid
      · refine ⟨v, by simp, ?_⟩; rw [v0]; dsimp [U, utility]; simp only [not_le.mpr low,
          not_le.mpr (low.trans levels.2.2),↓reduceIte, add_zero]
        nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr other.1)]
      · rcases lt_or_ge w b with hi|upper
        · refine ⟨a, by simp, ?_⟩; rw [aa]; dsimp [U, utility]
          simp only [mid, not_le.mpr hi,↓reduceIte, add_zero]
          have strict := mul_pos (sub_pos.mpr (lt_of_le_of_ne mid (Ne.symm other.2.1)))
            (show 0<w + a - 2 * v by linarith only [mid, hv.2]); nlinarith only [strict]
        · refine ⟨b, by simp, ?_⟩; rw [bb]; dsimp [U, utility]; simp only [mid, upper,↓reduceIte]
          have strict := mul_pos (sub_pos.mpr (lt_of_le_of_ne upper (Ne.symm other.2.2)))
            (show 0<w + b - 2 * v by linarith only [upper, hv.2, levels.2.2])
          nlinarith only [strict]
    constructor
    · rintro ⟨_, nn, h⟩; refine ⟨?_, h _ hv.1, h _ ap.le, h _ bp.le⟩
      by_contra! other; obtain ⟨t, mem, up⟩ := peak z other
      rcases mem with e|e|e <;> subst t
      exacts [up.not_ge (h _ hv.1), up.not_ge (h _ ap.le), up.not_ge (h _ bp.le)]
    · rintro ⟨which, l, m, r⟩; refine ⟨bonus, ?_, ?_⟩
      · rcases which with rfl|rfl|rfl; exacts [hv.1, ap.le, bp.le]
      · intro w _; by_cases cases : w=v ∨ w=a ∨ w=b
        · rcases cases with rfl|rfl|rfl; exacts [l, m, r]
        · push Not at cases; obtain ⟨t, mem, up⟩ := peak w cases
          rcases mem with e|e|e <;> subst t; exacts [up.le.trans l, up.le.trans m, up.le.trans r]
  have first v (hv : v ∈ Set.Ico (0 : ℝ) a) : best v a ↔ a - d≤v ∧ v≤(a + b) / 2 - R / (b - a) := by
    rw [classify v hv]; obtain ⟨v0, aa, bb⟩ := vals v hv; rw [v0, aa, bb]
    simp only [true_or, le_refl, true_and, or_true]
    rw [show (v≤(a + b) / 2 - R / (b - a)) ↔ R≤((a + b) / 2 - v) * (b - a) by
      rw [← div_le_iff₀ den]; constructor <;> intro h <;> linarith only [h]]; constructor
    · rintro ⟨h, k⟩; refine ⟨?_, by linarith only [k]⟩; by_contra no
      have strict := mul_pos (sub_pos.mpr (lt_of_not_ge no))
        (show 0<a - v + d by linarith only [hv.2, levels.1])
      nlinarith only [strict, h]
    · rintro ⟨l, r⟩; have z := mul_nonneg (show 0≤d - (a - v) by linarith)
        (show 0≤d + (a - v) by linarith only [hv.2, levels.1])
      exact ⟨by nlinarith only [z], by linarith only [r]⟩
  have witness : a - d ∈ Set.Ico (0 : ℝ) a := ⟨sub_nonneg.mpr levels.2.1.le, sub_lt_self _ levels.1⟩
  have erasure : a - d≤(a + b) / 2 - R / (b - a) ↔ R≤K := by
    rw [le_sub_comm, div_le_iff₀ den]; dsimp [K]; constructor <;> intro h <;> linarith only [h]
  refine ⟨classify, first,
    ⟨fun ⟨v, h, k⟩ => erasure.1 (le_trans ((first v h).1 k).1 ((first v h).1 k).2),
    fun h => ⟨_, witness, (first _ witness).2 ⟨le_rfl, erasure.2 h⟩⟩⟩, ?_⟩
  intro eq z; rw [classify _ witness]; obtain ⟨v0, aa, bb⟩ := vals _ witness
  have one : U (a - d) a=0 := by linarith only [aa]
  have two : U (a - d) b=0 := by rw [eq] at bb; dsimp [K] at bb; nlinarith only [bb]
  rw [v0, one, two]; constructor
  · exact And.left
  · intro h; refine ⟨h, ?_⟩; rcases h with rfl|rfl|rfl <;> simp [v0, one, two]

end MathlibExt.GameTheory.MilestoneRebateErasure
