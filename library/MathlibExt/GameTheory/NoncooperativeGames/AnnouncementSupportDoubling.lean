/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/-! # Which dates can be used in an announcement contest? -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AnnouncementSupportDoubling
open Finset

/-- **Symmetric announcement lottery supported on a specified set of dates.** Number
dates backwards: zero is latest and larger indices are earlier. The earlier of two
announcers wins its date's prize $1/r_i$, splitting equally on a tie. Both players
draw independently from the same lottery. Write $F_i$ for the probability of dates
with index below $i$. At $i$ the entrant beats that mass and ties the next jump, so
its expected receipt is $(F_i+F_{i+1})/(2r_i)$. Every used date must give the common
best receipt and no available date may give more. There is no fee to announce.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, compares mixed
returns. The clock ordering and tie payment are specified here. -/
def supports (n : ℕ) (r : ℕ → ℝ) (S : Finset ℕ) := ∃ (F : ℕ → ℝ) (v : ℝ),
  F 0=0 ∧ F n=1 ∧ ∀ i<n, F i≤F (i + 1) ∧ (F i<F (i + 1) ↔ i ∈ S) ∧
    (F i + F (i + 1)) / (2 * r i)≤v ∧ (i ∈ S → (F i + F (i + 1)) / (2 * r i)=v)

/-- **Every date support is possible exactly when waiting more than doubles each prize.**
For any finite number of dates with strictly positive prizes, every nonempty subset
is the exact support of a symmetric equilibrium if and only if each prize exceeds
twice the prize one date earlier. The inequality is strict: at an exact doubling
the support consisting of just those adjacent dates is impossible. The criterion
covers ties in best responses on unused dates, and makes no claim that asymmetric
equilibria use these same lotteries. With a single date no comparison is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, concerns profitable
deviations. The exact support-realization threshold is derived here. -/
theorem allSupports (n : ℕ) (r : ℕ → ℝ) (positive : ∀ i < n, 0 < r i) :
    (∀ S ⊆ range n, S.Nonempty → supports n r S) ↔ ∀ i, i + 1<n → 2 * r i<r (i + 1) := by
  classical
  constructor
  · intro all i hi; have small : i<n := by omega
    let S := ({i, i + 1} : Finset ℕ)
    have sub : S ⊆ range n := by
      intro j h; rcases mem_insert.mp h with e|e
      · exact e ▸ mem_range.mpr small
      · exact (mem_singleton.mp e) ▸ mem_range.mpr hi
    obtain ⟨F, v, start, _, law⟩ := all S sub (insert_nonempty ..)
    have untouched j (l : j ≤ i) : F j=0 := by
      induction j with
      | zero => exact start
      | succ j ih =>
        have h := law j (by omega); have miss : j ∉ S := by simp [S]; omega
        have same := le_antisymm h.1 (not_lt.mp (fun yes => miss (h.2.1.1 yes)))
        exact same.symm.trans (ih (by omega))
    have l := law i small; have u := law (i + 1) hi
    have il : i ∈ S := by simp [S]
    have iu : i + 1 ∈ S := by simp [S]
    have a := (div_eq_iff (show 0<2 * r i by linarith only [positive i small]).ne').1 (l.2.2.2 il)
    have b := (div_eq_iff
      (show 0<2 * r (i + 1) by linarith only [positive _ hi]).ne').1 (u.2.2.2 iu)
    have first := l.2.1.2 il; rw [untouched _ le_rfl] at a first
    have vp : 0<v := pos_of_mul_pos_left (by linarith only [a, first])
      (by linarith only [positive i small] : 0≤2 * r i)
    by_contra no
    nlinarith only [a, b, u.2.1.2 iu, mul_nonneg vp.le (sub_nonneg.mpr (not_lt.mp no))]
  · intro growth S sub chosen
    let T : ℕ → ℝ := Nat.rec 0 (fun i prev => if i ∈ S then 2 * r i - prev else prev)
    have step i : T (i + 1)=(if i ∈ S then 2 * r i - T i else T i) := rfl
    have state i (hi : i<n) : 0≤T i ∧ T i<r i := by
      induction i with
      | zero => exact ⟨le_rfl, positive _ hi⟩
      | succ i ih =>
        obtain ⟨p, q⟩ := ih (by omega); rw [step]; split <;> constructor <;>
          linarith only [p, q, growth i hi, positive i (by omega)]
    have mono i (hi : i<n) : T i≤T (i + 1) := by
      rw [step]; split <;> linarith only [(state i hi).2]
    have strict i (hi : i ∈ S) : T i<T (i + 1) := by
      rw [step]; simp only [hi,↓reduceIte]; linarith only [(state i (mem_range.mp (sub hi))).2]
    obtain ⟨j, hj⟩ := chosen; have jn := mem_range.mp (sub hj)
    have later k (l : j + 1≤k) (u : k≤n) : T (j + 1)≤T k := by
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le l with e|e
        · rw [e]
        · exact (ih (by omega) (by omega)).trans (mono k (by omega))
    have norm := ((state j jn).1.trans_lt (strict j hj)).trans_le (later n (by omega) le_rfl)
    refine ⟨fun i => T i / T n, 1 / T n, by change 0 / T n=0; simp, div_self norm.ne', ?_⟩
    intro i hi; refine ⟨div_le_div_of_nonneg_right (mono i hi) norm.le, ?_, ?_, ?_⟩
    · rw [div_lt_div_iff_of_pos_right norm]; constructor
      · intro h; by_contra no; rw [step] at h; simp [no] at h
      · exact strict i
    · change (T i / T n + T (i + 1) / T n) / (2 * r i)≤1 / T n
      rw [← add_div, div_div,
        div_le_div_iff₀ (mul_pos norm (by linarith only [positive i hi])) norm]
      rw [step]; split <;> nlinarith only [mul_pos norm (sub_pos.mpr (state i hi).2)]
    · intro mem; change (T i / T n + T (i + 1) / T n) / (2 * r i)=1 / T n
      rw [step]; simp only [mem,↓reduceIte]; field_simp [norm.ne', (positive i hi).ne']; ring


end MathlibExt.GameTheory.AnnouncementSupportDoubling
