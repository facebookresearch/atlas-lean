/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic

/-!
# Boundedness of a real sequence from its extended extremal limits

The terms are embedded in the extended real line before taking their extremal limits.
In particular, no convention for an unbounded supremum in the real line enters the tests.
-/

public section

open Filter Set

namespace Real

/-- **Upper boundedness detected by the extended limit superior.** The range of a real
sequence $(x_n)_{n\ge0}$ has a real upper bound if and only if its limit superior in the
extended real line is strictly less than $+\infty$. This permits a limit superior of
$-\infty$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.18, p. 83, https://www.jirka.org/ra/. The exercise assumes both extremal
limits are finite. This one-sided equivalence is derived here. -/
theorem bddAbove_range_iff_limsup_coe_lt_top (x : ℕ → ℝ) :
    BddAbove (range x) ↔ limsup (fun n ↦ (x n : EReal)) atTop < ⊤ := by
  constructor
  · rintro ⟨C, hC⟩
    have h : limsup (fun n ↦ (x n : EReal)) atTop ≤ (C : EReal) :=
      limsup_le_of_le (by isBoundedDefault) (.of_forall fun n ↦
        EReal.coe_le_coe_iff.mpr (hC (mem_range_self n)))
    exact h.trans_lt (EReal.coe_lt_top C)
  · intro h
    obtain ⟨C, hC, _⟩ := EReal.exists_between_coe_real h
    have hev : ∀ᶠ n in atTop, x n ≤ C := (eventually_lt_of_limsup_lt hC).mono fun n hn ↦
      (EReal.coe_lt_coe_iff.mp hn).le
    exact (isBoundedUnder_of_eventually_le hev).bddAbove_range

/-- **Lower boundedness detected by the extended limit inferior.** The range of a real
sequence $(x_n)_{n\ge0}$ has a real lower bound if and only if its limit inferior in the
extended real line is strictly greater than $-\infty$. This permits a limit inferior of
$+\infty$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.18, p. 83, https://www.jirka.org/ra/. The exercise assumes both extremal
limits are finite. This one-sided equivalence is derived here. -/
theorem bddBelow_range_iff_bot_lt_liminf_coe (x : ℕ → ℝ) :
    BddBelow (range x) ↔ ⊥ < liminf (fun n ↦ (x n : EReal)) atTop := by
  constructor
  · rintro ⟨C, hC⟩
    have h : (C : EReal) ≤ liminf (fun n ↦ (x n : EReal)) atTop :=
      le_liminf_of_le (by isBoundedDefault) (.of_forall fun n ↦
        EReal.coe_le_coe_iff.mpr (hC (mem_range_self n)))
    exact (EReal.bot_lt_coe C).trans_le h
  · intro h
    obtain ⟨C, _, hC⟩ := EReal.exists_between_coe_real h
    have hev : ∀ᶠ n in atTop, C ≤ x n := (eventually_lt_of_lt_liminf hC).mono fun n hn ↦
      (EReal.coe_lt_coe_iff.mp hn).le
    exact (isBoundedUnder_of_eventually_ge hev).bddBelow_range

/-- **Real-valued extremal limits and bounded range.** A real sequence $(x_n)_{n\ge0}$ is
bounded below and above if and only if there are real numbers $a,b$ such that its extended
limit inferior is $a$ and its extended limit superior is $b$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.3, Exercise 2.3.18, p. 83, https://www.jirka.org/ra/. Only the implication from two finite
extremal limits to boundedness is posed there. The iff is derived here using §2.3, Definition
2.3.1 and Proposition 2.3.2, pp. 73–74, for the converse. -/
theorem bounded_range_iff_exists_finite_extremal_limits (x : ℕ → ℝ) :
    BddBelow (range x) ∧ BddAbove (range x) ↔ ∃ a b : ℝ,
      liminf (fun n ↦ (x n : EReal)) atTop = a ∧ limsup (fun n ↦ (x n : EReal)) atTop = b := by
  rw [bddBelow_range_iff_bot_lt_liminf_coe, bddAbove_range_iff_limsup_coe_lt_top]
  let i := liminf (fun n ↦ (x n : EReal)) atTop
  let s := limsup (fun n ↦ (x n : EReal)) atTop
  have his : i ≤ s := liminf_le_limsup
  constructor
  · rintro ⟨hi, hs⟩
    exact ⟨i.toReal, s.toReal, (EReal.coe_toReal (his.trans_lt hs).ne hi.ne').symm,
      (EReal.coe_toReal hs.ne (hi.trans_le his).ne').symm⟩
  · rintro ⟨a, b, ha, hb⟩
    rw [ha, hb]
    exact ⟨EReal.bot_lt_coe a, EReal.coe_lt_top b⟩

end Real
