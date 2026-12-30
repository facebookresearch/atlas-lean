/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat

/-!
# Draft lookup in a table of horizontal bands

Cumulative volumes, first-band lookup, and rational draft interpolation for a nonempty table
with strictly increasing heights starting at zero and positive band areas. The specification
proves the prefix recurrence, strict monotonicity, range rejection, scan brackets, and endpoints.

Sources: G. Strang and E. Herman, *Calculus Volume 2*, §2.2, “Determining Volumes by Slicing,”
the constant-cross-section cylinder,
https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing;
T. Driscoll and R. Braun, *Fundamentals of Numerical Computation*, §5.2, “Piecewise linear
interpolation,” Eq. (5.2.1), https://fncbook.com/pwlin/.
-/

namespace WantedExt.Physics

/-- Volume below a tabulated height, summing area times thickness over earlier bands. -/
public def horizontalBandVolume {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (k : Fin (n + 1)) : ℚ :=
  ∑ i : Fin n, if i.val < k.val then a i * (h i.succ - h i.castSucc) else 0

/-- The increasing finite scan selects the first band whose upper volume reaches `q`,
or `none` when no band qualifies. -/
public def horizontalBandIndex {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (q : ℚ) : Option (Fin n) :=
  Fin.find? fun i => decide (q ≤ horizontalBandVolume h a i.succ)

/-- Draft for a rational target volume `q`: write `Cᵢ` for the cumulative volume at height
`hᵢ` and `aᵢ` for band `i`'s area. Return `none` if `q < 0` or `q > Cₙ`. Otherwise choose
the least `i < n` with `q ≤ Cᵢ₊₁`; return `none` if there is no such band, and
`some (hᵢ + (q - Cᵢ) / aᵢ)` if there is one, using rational division
(division by zero gives zero). `none` is distinct from the rational height `some 0`. -/
public def horizontalBandDraft {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (q : ℚ) : Option ℚ :=
  if q < 0 ∨ horizontalBandVolume h a (Fin.last n) < q then none
  else (horizontalBandIndex h a q).map fun i =>
    h i.castSucc + (q - horizontalBandVolume h a i.castSucc) / a i

private theorem bandVolume_zero {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ) :
    horizontalBandVolume h a 0 = 0 := by
  simp [horizontalBandVolume]

private theorem bandVolume_succ {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (i : Fin n) :
    horizontalBandVolume h a i.succ =
      horizontalBandVolume h a i.castSucc + a i * (h i.succ - h i.castSucc) := by
  classical
  unfold horizontalBandVolume
  have split (j : Fin n) :
      (if j.val < i.succ.val then a j * (h j.succ - h j.castSucc) else 0) =
        (if j.val < i.castSucc.val then a j * (h j.succ - h j.castSucc) else 0) +
        (if j = i then a i * (h i.succ - h i.castSucc) else 0) := by
    by_cases heq : j = i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun e => heq (Fin.ext e)
      have hlt : j.val < i.succ.val ↔ j.val < i.castSucc.val := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      simp only [ite_eq_right heq, add_zero, hlt]
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp

private theorem bandIndex_some_iff {n : ℕ} (h : Fin (n + 1) → ℚ) (a : Fin n → ℚ)
    (q : ℚ) (i : Fin n) :
    horizontalBandIndex h a q = some i ↔
      q ≤ horizontalBandVolume h a i.succ ∧
        ∀ j : Fin n, j < i → horizontalBandVolume h a j.succ < q := by
  simp [horizontalBandIndex, not_le]

/-- A nonempty table has rational heights `0 = h₀ < ⋯ < hₙ` and positive rational band areas.
All quantities use one consistent system of length, area and volume units; `q` is volume,
not load mass. The prefix volumes start at zero and each increment is area times thickness.
They are strictly increasing and all divisors are nonzero.

The draft lookup rejects exactly the volumes outside `[0, Cₙ]`. For every in-range volume,
the increasing scan finds its first successful band `i : Fin n`. Earlier tests fail,
`Cᵢ ≤ q ≤ Cᵢ₊₁`, and `Cᵢ < q` when `i > 0`. The returned height is
`hᵢ + (q - Cᵢ) / aᵢ`. Zero volume returns `some 0`, full volume returns `some hₙ`, and every
positive shared knot selects the band below it. Empty tables, repeated heights and zero-area
bands are excluded hypotheses.

Sources: G. Strang and E. Herman, *Calculus Volume 2*, §2.2, “Determining Volumes by Slicing,”
the constant-cross-section cylinder,
https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing;
T. Driscoll and R. Braun, *Fundamentals of Numerical Computation*, §5.2, “Piecewise linear
interpolation,” Eq. (5.2.1), https://fncbook.com/pwlin/. Here the interpolation pairs are
(cumulative volume, height); the finite scan and lower-band knot convention specify the segment. -/
public theorem horizontalBandDraft_spec (n : ℕ) (hn : 0 < n)
    (h : Fin (n + 1) → ℚ) (hzero : h 0 = 0) (hh : StrictMono h)
    (a : Fin n → ℚ) (ha : ∀ i, 0 < a i) :
    let C := horizontalBandVolume h a
    let I := horizontalBandIndex h a
    let D := horizontalBandDraft h a
    C 0 = 0 ∧
    (∀ i : Fin n, C i.succ = C i.castSucc + a i * (h i.succ - h i.castSucc)) ∧
    StrictMono C ∧
    (∀ i : Fin n, 0 < h i.succ - h i.castSucc ∧ a i ≠ 0) ∧
    (∀ q : ℚ, D q = none ↔ q < 0 ∨ C (Fin.last n) < q) ∧
    (∀ q : ℚ, 0 ≤ q → q ≤ C (Fin.last n) →
      ∃ i : Fin n, I q = some i ∧
        (∀ j : Fin n, j < i → C j.succ < q) ∧
        C i.castSucc ≤ q ∧ q ≤ C i.succ ∧
        (0 < i.val → C i.castSucc < q) ∧
        D q = some (h i.castSucc + (q - C i.castSucc) / a i)) ∧
    D 0 = some 0 ∧
    D (C (Fin.last n)) = some (h (Fin.last n)) ∧
    (∀ i : Fin n, I (C i.succ) = some i ∧ D (C i.succ) = some (h i.succ)) := by
  intro C I D
  have hz : C 0 = 0 := bandVolume_zero h a
  have hs (i : Fin n) : C i.succ = C i.castSucc + a i * (h i.succ - h i.castSucc) :=
    bandVolume_succ h a i
  have ht (i : Fin n) : 0 < h i.succ - h i.castSucc ∧ a i ≠ 0 :=
    ⟨sub_pos.mpr (hh (Fin.castSucc_lt_succ (i := i))), ne_of_gt (ha i)⟩
  have hm : StrictMono C := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    rw [hs i]
    exact lt_add_of_pos_right _ (mul_pos (ha i) (ht i).1)
  have hnonneg (k : Fin (n + 1)) : 0 ≤ C k :=
    hz ▸ hm.monotone (Fin.zero_le k)
  have hlastPos : 0 < Fin.last n := hn
  obtain ⟨lastBand, hlast⟩ := Fin.exists_succ_eq_of_ne_zero hlastPos.ne'
  have hdraft {q : ℚ} {i : Fin n} (hq : 0 ≤ q) (hmax : q ≤ C (Fin.last n))
      (hi : I q = some i) : D q = some (h i.castSucc + (q - C i.castSucc) / a i) := by
    unfold I at hi
    unfold C at hmax
    simp [D, horizontalBandDraft, hq.not_gt, hmax.not_gt, hi, C]
  have hex (q : ℚ) (hq : 0 ≤ q) (hmax : q ≤ C (Fin.last n)) :
      ∃ i : Fin n, I q = some i ∧
        (∀ j : Fin n, j < i → C j.succ < q) ∧
        C i.castSucc ≤ q ∧ q ≤ C i.succ ∧
        (0 < i.val → C i.castSucc < q) ∧
        D q = some (h i.castSucc + (q - C i.castSucc) / a i) := by
    have hfound : (I q).isSome := by
      apply Fin.isSome_find?_of_eq_true (i := lastBand)
      exact decide_eq_true (by rwa [hlast])
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hfound
    obtain ⟨hu, hearlier⟩ := (bandIndex_some_iff h a q i).mp hi
    have hstrict (hpos : 0 < i.val) : C i.castSucc < q := by
      have hpos' : 0 < i.castSucc := hpos
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hpos'.ne'
      rw [← hj]
      exact hearlier j (Fin.succ_le_castSucc_iff.mp hj.le)
    have hl : C i.castSucc ≤ q := by
      rcases lt_or_eq_of_le (Fin.zero_le i.castSucc) with hpos | hi0
      · exact (hstrict hpos).le
      · rwa [← hi0, hz]
    exact ⟨i, hi, hearlier, hl, hu, hstrict, hdraft hq hmax hi⟩
  have hnone (q : ℚ) : D q = none ↔ q < 0 ∨ C (Fin.last n) < q := by
    by_cases hout : q < 0 ∨ C (Fin.last n) < q
    · unfold C at hout
      simp [D, horizontalBandDraft, C, hout]
    · obtain ⟨hq, hmax⟩ := not_or.mp hout
      obtain ⟨_, _, _, _, _, _, hd⟩ := hex q (not_lt.mp hq) (not_lt.mp hmax)
      simp [hd, hout]
  have hknot (i : Fin n) : I (C i.succ) = some i ∧ D (C i.succ) = some (h i.succ) := by
    have hi : I (C i.succ) = some i :=
      (bandIndex_some_iff h a _ i).mpr ⟨le_rfl, fun _ hj => hm (Fin.succ_lt_succ_iff.mpr hj)⟩
    refine ⟨hi, ?_⟩
    rw [hdraft (hnonneg i.succ) (hm.monotone (Fin.le_last _)) hi, hs i,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (ht i).2, add_sub_cancel]
  have hzeroDraft : D 0 = some 0 := by
    obtain ⟨i, _, _, hl, _, _, hd⟩ := hex 0 le_rfl (hnonneg _)
    have hi0 : i.castSucc = 0 := hm.injective ((le_antisymm hl (hnonneg _)).trans hz.symm)
    simpa [hi0, hz, hzero] using hd
  refine ⟨hz, hs, hm, ht, hnone, hex, hzeroDraft, ?_, hknot⟩
  simpa only [hlast] using (hknot lastBand).2

end WantedExt.Physics
