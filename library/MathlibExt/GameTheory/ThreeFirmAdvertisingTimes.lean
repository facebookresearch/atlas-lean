/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three firms choosing advertising times

A Boolean action names a time slot, with `true` for morning. Payoffs are measured in units of
one hundred thousand dollars. The three coordinates of a mixed profile are ordered by firm.
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.AdvertisingTimes

/-- **Profit of a firm at a realized advertising schedule.**
Given three Boolean time choices, with the focal firm listed first, a firm earns nothing
when either rival chooses its time. If it advertises alone in its slot, it earns two units in
the morning or three in the evening, in units of one hundred thousand dollars.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.8, p. 95, asks for a symmetric mixed equilibrium
in this monetary game. The normalized Boolean payoff table is defined here. -/
def profit (a b c : Bool) : ℝ :=
  if a = b ∨ a = c then 0 else if a then 2 else 3

private abbrev mass (x : ℝ) (a : Bool) : ℝ := if a then x else 1 - x

/-- **Independent expected advertising profit.**
Let $x,y,z$ be the morning probabilities of three firms, respectively, each in the real unit
interval. Sum the first firm's realized profit over the eight time schedules, weighting each
by the product of the three action probabilities. Evening probabilities are the complements.
The weights also define a polynomial expression for arbitrary real inputs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.8, p. 95, asks for a symmetric mixed equilibrium;
the finite expectation used to solve the exercise is defined here. -/
def expected (x y z : ℝ) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    (if a then x else 1 - x) * (if b then y else 1 - y) * (if c then z else 1 - z) * profit a b c

/-- **Expected profit after choosing a morning probability.**
Suppose a firm chooses morning with probability $x$ and its two rivals do so with probabilities
$y$ and $z$, independently, where all three probabilities are real numbers in $[0,1]$. Its
expected profit, in units of one hundred thousand dollars, is
$2x(1-y)(1-z)+3(1-x)yz$. The finite-sum identity holds algebraically for any real inputs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.8, p. 95, asks for a symmetric mixed equilibrium;
the payoff identity for unequal probabilities is proved here. -/
theorem expected_eq (x y z : ℝ) : expected x y z = x * (2 * (1 - y) * (1 - z)) +
    (1 - x) * (3 * y * z) := by
  simp [expected, profit]; ring

private abbrev Best (x y z : ℝ) := ∀ t ∈ Set.Icc (0 : ℝ) 1, expected t y z ≤ expected x y z

/-- **Nash equilibrium of the two-slot advertising game.**
For real morning weights $x,y,z$ of three firms, all three must lie in $[0,1]$. Each firm
must maximize its own expected profit among all real morning probabilities in $[0,1]$, with
the other two independent strategies held fixed. The profit is two units for sole morning
use, three for sole evening use and zero in a shared slot.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.8, p. 95, asks for a symmetric mixed equilibrium;
the deviation test allowing asymmetric profiles is defined here. -/
def IsNash (x y z : ℝ) : Prop := x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧ z ∈ Set.Icc 0 1 ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, expected t y z ≤ expected x y z) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, expected t z x ≤ expected y z x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, expected t x y ≤ expected z x y)

private def gain (y z : ℝ) : ℝ := 2 * (1 - y) * (1 - z) - 3 * y * z

-- The sign of the difference between slot payoffs determines a firm's best replies.
-- Writing out the difference also handles deviations to either endpoint.

private lemma difference (t x y z : ℝ) : expected t y z - expected x y z = (t - x) * gain y z := by
  rw [expected_eq, expected_eq]; unfold gain; ring

-- In particular an interior best reply equalizes the two pure-action payoffs.
private lemma best_iff {x y z : ℝ} (hx : x ∈ Set.Icc 0 1) : Best x y z ↔
    (0 < x → 0 ≤ gain y z) ∧ (x < 1 → gain y z ≤ 0) := by
  constructor
  · intro h
    have ha := h 0 (by constructor <;> norm_num)
    have hb := h 1 (by constructor <;> norm_num)
    constructor
    · intro hpos; by_contra! hneg
      linarith [difference 0 x y z, mul_pos hpos (neg_pos.mpr hneg)]
    · intro hlt; by_contra! hpos
      linarith [difference 1 x y z, mul_pos (sub_pos.mpr hlt) hpos]
  · rintro ⟨ha, hb⟩ t ht
    rcases le_or_gt t x with h | h
    · rcases lt_or_eq_of_le hx.1 with hpos | he
      · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (ha hpos)
        linarith [difference t x y z]
      · have e : t = x := le_antisymm h (by linarith [ht.1]); simp [e]
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (hb (h.trans_le ht.2))
      linarith [difference t x y z]

private lemma root_inside : √(6 : ℝ) - 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h₂ : (2 : ℝ) < √6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₃ : √(6 : ℝ) < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma gain_root : gain (√6 - 2) (√6 - 2) = 0 := by
  unfold gain; nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))]

private lemma rotate {x y z : ℝ} (h : IsNash x y z) : IsNash y z x :=
  ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩

-- A pure evening firm forces some rival to commit to morning, and conversely.
private lemma opposite {x y z : ℝ} (h : IsNash x y z) :
    (x = 0 → y = 1 ∨ z = 1) ∧ (x = 1 → y = 0 ∨ z = 0) := by
  obtain ⟨_, hy, hz, _, hby, _⟩ := h
  obtain ⟨h₀, h₁⟩ := (best_iff hy).mp hby
  constructor
  · rintro rfl; by_contra! he
    have d := h₁ (lt_of_le_of_ne hy.2 he.1)
    simp [gain] at d; linarith [lt_of_le_of_ne hz.2 he.2]
  · rintro rfl; by_contra! he
    have d := h₀ (lt_of_le_of_ne hy.1 (Ne.symm he.1))
    simp [gain] at d; linarith [lt_of_le_of_ne hz.1 (Ne.symm he.2)]

private lemma interior_equal {x y z : ℝ} (h : IsNash x y z)
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) (hz : z ∈ Set.Ioo 0 1) :
    x = √6 - 2 ∧ y = x ∧ z = x := by
  obtain ⟨hix, hiy, hiz, bx, by', bz⟩ := h
  have tie' {a b c : ℝ} (ht : a ∈ Set.Icc 0 1) (hi : a ∈ Set.Ioo 0 1) (hh : Best a b c) :
      gain b c = 0 := le_antisymm (((best_iff ht).mp hh).2 hi.2) (((best_iff ht).mp hh).1 hi.1)
  have e₁ := tie' hix hx bx; have e₂ := tie' hiy hy by'; have e₃ := tie' hiz hz bz
  unfold gain at e₁ e₂ e₃
  have exy : (x - y) * (2 + z) = 0 := by linarith only [e₁, e₂]
  have eyz : (y - z) * (2 + x) = 0 := by linarith only [e₂, e₃]
  have hxy := (mul_eq_zero.mp exy).resolve_right (by linarith [hz.1])
  have hyz := (mul_eq_zero.mp eyz).resolve_right (by linarith [hx.1])
  have ey : y = x := by linarith
  have ez : z = x := by linarith
  refine ⟨?_, ey, ez⟩
  rw [ey, ez] at e₁
  have hh := Real.sq_sqrt (by norm_num : 0 ≤ (6 : ℝ))
  have he : (x + 2 - √6) * (x + 2 + √6) = 0 := by nlinarith
  have := (mul_eq_zero.mp he).resolve_right (by linarith [hx.1, Real.sqrt_nonneg 6])
  linarith

private lemma boundary_best {x y z : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hz : z ∈ Set.Icc 0 1) (h₀ : x = 0 ∨ y = 0 ∨ z = 0) (h₁ : x = 1 ∨ y = 1 ∨ z = 1) :
    Best x y z := by
  rw [best_iff hx]; rcases h₀ with h | h | h <;> rcases h₁ with h' | h' | h' <;>
    simp_all [gain]

/-- **All mixed equilibria of three-firm advertising.**
Let $x,y,z$ be real morning probabilities for three independent firms; each advertises once.
Only a firm alone in its slot is paid, two units in the morning and three in the evening.
The triple is a Nash equilibrium exactly when it is feasible and either every firm uses
$\sqrt{6}-2$ or at least one firm chooses morning for certain and another chooses evening for
certain. In the latter case the remaining firm may use any probability, including an endpoint.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.8, p. 95, asks for a symmetric mixed equilibrium.
The full classification, including asymmetric and pure profiles, is proved here. -/
theorem isNash_iff (x y z : ℝ) : IsNash x y z ↔
    x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧ z ∈ Set.Icc 0 1 ∧
    ((x = √6 - 2 ∧ y = x ∧ z = x) ∨
      ((x = 0 ∨ y = 0 ∨ z = 0) ∧ (x = 1 ∨ y = 1 ∨ z = 1))) := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    have a := opposite h; have b := opposite (rotate h); have c := opposite (rotate (rotate h))
    by_cases hz : x = 0 ∨ y = 0 ∨ z = 0
    · exact .inr ⟨hz, by tauto⟩
    by_cases ho : x = 1 ∨ y = 1 ∨ z = 1
    · exact .inr ⟨by tauto, ho⟩
    left; push Not at hz ho
    have hx := h.1; have hy := h.2.1; have hzz := h.2.2.1
    exact interior_equal h ⟨lt_of_le_of_ne hx.1 (Ne.symm hz.1), lt_of_le_of_ne hx.2 ho.1⟩
      ⟨lt_of_le_of_ne hy.1 (Ne.symm hz.2.1), lt_of_le_of_ne hy.2 ho.2.1⟩
      ⟨lt_of_le_of_ne hzz.1 (Ne.symm hz.2.2), lt_of_le_of_ne hzz.2 ho.2.2⟩
  · rintro ⟨hx, hy, hz, h | ⟨h₀, h₁⟩⟩
    · rcases h with ⟨rfl, rfl, rfl⟩
      have H := (best_iff hx).mpr ⟨fun _ => gain_root.ge, fun _ => gain_root.le⟩
      exact ⟨hx, hy, hz, H, H, H⟩
    · exact ⟨hx, hy, hz, boundary_best hx hy hz h₀ h₁,
        boundary_best hy hz hx (by tauto) (by tauto), boundary_best hz hx hy (by tauto) (by tauto)⟩

/-- **The unique symmetric advertising equilibrium.**
Three firms choose times independently. A firm alone in the morning earns two units, one
alone in the evening earns three, and sharing a slot earns nothing. Each unit represents one
hundred thousand dollars. A common real morning probability $p$ gives a Nash equilibrium
if and only if $p=\sqrt{6}-2$; the remaining probability is assigned to evening.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.8, p. 95, asks for a symmetric mixed equilibrium;
the explicit rate and its uniqueness are proved here, not supplied as a solution. -/
theorem symmetric_iff (p : ℝ) : IsNash p p p ↔ p = √6 - 2 := by
  rw [isNash_iff]
  constructor
  · rintro ⟨_, _, _, h | ⟨hz, ho⟩⟩
    · exact h.1
    · simp only [or_self] at hz ho; linarith
  · rintro rfl; have hr : √(6 : ℝ) - 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨root_inside.1.le, root_inside.2.le⟩
    exact ⟨hr, hr, hr, .inl ⟨rfl, rfl, rfl⟩⟩

/-- **Pure advertising equilibria are exactly the schedules using both slots.**
For three firms playing deterministic Boolean actions, true assigns that firm to morning
and false to evening. A sole advertiser earns two units in the morning or three in the
evening, and a firm sharing its slot earns zero. The schedule is a Nash equilibrium against
all independent mixed deviations exactly when the three Boolean actions are not all equal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 4.8, p. 95, asks for a symmetric mixed equilibrium;
the pure-profile classification is a consequence proved here. -/
theorem pure_iff (a b c : Bool) : IsNash (if a then 1 else 0) (if b then 1 else 0)
    (if c then 1 else 0) ↔ ¬ (a = b ∧ b = c) := by
  have h₀ : (0 : ℝ) ≠ √6 - 2 := root_inside.1.ne
  have h₁ : (1 : ℝ) ≠ √6 - 2 := root_inside.2.ne'
  cases a <;> cases b <;> cases c <;> norm_num [isNash_iff, h₀, h₁]

end MathlibExt.GameTheory.AdvertisingTimes
