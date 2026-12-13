/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A reserve premium hidden from both individual and total claim histograms -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ThreeAccountReserve

/-- **Total unpaid claims when reserves cannot move between accounts.** Each state
lists demands on three accounts, each with its own nonnegative cash holding. A claim
is paid up to the cash in its own account. Add the three unpaid amounts; spare cash
elsewhere cannot offset them. Tolerances and cash are in units of one claim.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns separate
and joint resources. The restricted reserve accounts are specified here. -/
def unpaid (s : ℝ × ℝ × ℝ) (x y z : ℝ) := max 0 (s.1 - x) + max 0 (s.2.1 - y) + max 0 (s.2.2 - z)

/-- **Matched claim histograms can hide a reserve premium that peaks at an interior tolerance.**
In two six-state books every account has three unit claims, and totals are one in
three states and two in the other three. In the first book all three distinct pairs
occur, once each; in the second the first account belongs to every double claim.
Each book's remaining states are single claims chosen to match its marginal counts.
For every tolerance $0≤e≤2$ require the actual unpaid total in every state to be at
most $e$. The least posted reserves are respectively $3(2-e)/2$ and
$2-e+\max(0,1-e)$. Their gap equals $(1-|1-e|)/2$, uniquely maximized at $e=1$.
The comparison is over all real nonnegative account balances before the state is
known and is not a bound on an average loss or on freely transferable cash.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares individual
and joint payments. The hidden reserve difference is established here. -/
theorem premium :
    let A : List (ℝ × ℝ × ℝ) := [(1, 1, 0), (0, 1, 1), (1, 0, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    let B : List (ℝ × ℝ × ℝ) := [(1, 1, 0), (1, 1, 0), (1, 0, 1), (0, 1, 0), (0, 0, 1), (0, 0, 1)]
    let total := fun s : ℝ × ℝ × ℝ => s.1 + s.2.1 + s.2.2
    let same := fun f : (ℝ × ℝ × ℝ) → ℝ => (A.map f).sum=(B.map f).sum
    let budgets := fun (L : List (ℝ × ℝ × ℝ)) e => {b : ℝ | ∃ x y z : ℝ,
      0≤x ∧ 0≤y ∧ 0≤z ∧ (∀ s ∈ L, unpaid s x y z≤e) ∧ x + y + z=b}
    (∀ f : ℝ → ℝ, same (fun s => f s.1) ∧ same (fun s => f s.2.1) ∧
      same (fun s => f s.2.2) ∧ same (fun s => f (total s))) ∧
      ∀ e ∈ Set.Icc (0 : ℝ) 2, let U := 3 * (2 - e) / 2; let V := 2 - e + max 0 (1 - e)
        IsLeast (budgets A e) U ∧ IsLeast (budgets B e) V ∧
          U - V=(1-|1 - e|) / 2 ∧ U - V≤1 / 2 ∧ (U - V=1 / 2 ↔ e=1) := by
  intro A B total same budgets; constructor
  · intro f; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [same, A, B, total] <;> ring
  · intro e h U V; let s := 2 - e; let l := max 0 (1 - e)
    have sn : 0≤s := sub_nonneg.mpr h.2; have sh : s≤2 := by dsimp [s]; linarith only [h.1]
    have ln : 0≤l := le_max_left ..
    have fst : min 1 s + l=s := by
      dsimp [s, l]; simp only [max_def, min_def]
      split_ifs <;> linarith
    have l1 : l≤1 := max_le zero_le_one (by linarith only [h.1])
    have mn : 0≤min 1 s := le_min zero_le_one sn
    have test (x y z : ℝ) (nx : 0≤x) (ny : 0≤y) (nz : 0≤z) :
        let X := max 0 (1 - x); let Y := max 0 (1 - y); let Z := max 0 (1 - z)
        ((∀ p ∈ A, unpaid p x y z≤e) ↔ X + Y≤e ∧ Y + Z≤e ∧ X + Z≤e) ∧
        ((∀ p ∈ B, unpaid p x y z≤e) ↔ X + Y≤e ∧ X + Z≤e) := by
      intro X Y Z
      have eq (t : ℝ) (p : 0≤t) : max 0 (0 - t)=0 := max_eq_left (by linarith)
      have xp : 0≤X := le_max_left ..; have yp : 0≤Y := le_max_left ..
      have zp : 0≤Z := le_max_left ..
      dsimp only [A, B]; simp only [List.forall_mem_cons, unpaid,
        eq x nx, eq y ny, eq z nz, zero_add, add_zero]
      change ((X + Y≤e ∧ Y + Z≤e ∧ X + Z≤e ∧ X≤e ∧ Y≤e ∧ Z≤e ∧ _) ↔ _) ∧
        ((X + Y≤e ∧ X + Y≤e ∧ X + Z≤e ∧ Y≤e ∧ Z≤e ∧ Z≤e ∧ _) ↔ _)
      constructor
      · exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨p, q, r⟩ =>
          ⟨p, q, r, by linarith only [p, yp], by linarith only [p, xp],
            by linarith only [r, xp], by simp⟩⟩
      · exact ⟨fun h => ⟨h.1, h.2.2.1⟩, fun ⟨p, q⟩ =>
          ⟨p, p, q, by linarith only [p, xp], by linarith only [q, xp],
            by linarith only [q, xp], by simp⟩⟩
    have half : 0≤s / 2 := by positivity
    have halfClaim : max 0 (1 - s / 2)=e / 2 := by
      dsimp [s]; rw [max_eq_right (by linarith only [h.1])]; ring
    have C1 : max 0 (1 - min 1 s) + max 0 (1 - l)≤e := by
      rw [max_eq_right (sub_nonneg.mpr (min_le_left ..)), max_eq_right (sub_nonneg.mpr l1)]
      dsimp [s] at fst ⊢; linarith only [fst]
    refine ⟨⟨⟨s / 2, s / 2, s / 2, half, half, half, (test _ _ _ half half half).1.2 ?_,
        by dsimp [s, U]; ring⟩, ?_⟩,
      ⟨⟨min 1 s, l, l, mn, ln, ln, (test _ _ _ mn ln ln).2.2 ⟨C1, C1⟩,
        by change min 1 s + l + l=s + l; rw [fst]⟩, ?_⟩, ?_, ?_, ?_⟩
    · rw [halfClaim]; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro k ⟨x, y, z, nx, ny, nz, safe, rfl⟩
      obtain ⟨p, q, r⟩ := (test x y z nx ny nz).1.1 safe; dsimp [U]
      linarith only [p, q, r, le_max_right 0 (1 - x),
        le_max_right 0 (1 - y), le_max_right 0 (1 - z)]
    · rintro k ⟨x, y, z, nx, ny, nz, safe, rfl⟩
      obtain ⟨p, q⟩ := (test x y z nx ny nz).2.1 safe; dsimp [V]; rw [add_max]
      apply max_le <;> linarith only [p, q, le_max_right 0 (1 - x),
        le_max_right 0 (1 - y), le_max_right 0 (1 - z), le_max_left 0 (1 - x), nz]
    · dsimp [U, V]; rcases le_total e 1 with a|b
      · rw [max_eq_right (sub_nonneg.mpr a), abs_of_nonneg (sub_nonneg.mpr a)]; ring
      · rw [max_eq_left (sub_nonpos.mpr b), abs_of_nonpos (sub_nonpos.mpr b)]; ring
    · dsimp [U, V]; linarith only [le_max_left 0 (1 - e), le_max_right 0 (1 - e)]
    · dsimp [U, V]; constructor
      · intro eq; linarith only [eq, le_max_left 0 (1 - e), le_max_right 0 (1 - e)]
      · rintro rfl; norm_num

end MathlibExt.GameTheory.ThreeAccountReserve
