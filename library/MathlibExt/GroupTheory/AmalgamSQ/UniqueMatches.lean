/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Axes
public import MathlibExt.GroupTheory.AmalgamSQ.PeriodicRuns
public import MathlibExt.GroupTheory.AmalgamSQ.Spacing

/-!
# Unique long matches from consecutive spacings

A long common interval contains two complete runs with both breaks visible.
Each run has a long overlap with a run in the other line, so their lengths
agree. Successive lengths cannot match in reverse order. In forward order
the starting indices identify the translate up to a period.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V}
    {x y : ℤ → V} {L a b c : ℤ} {e f r : Bool}

/-- A periodic line, with the prescribed spacing of maximal rigid runs. -/
structure CodedLine (T : Tree V) (G : Type*) [Group G] [MulAction G V] (L : ℤ) (e : Bool) where
  /-- The exceptional turns are located immediately before the starts. -/
  spacing : Spacing L e
  /-- Parametrized path. -/
  path : ℤ → V
  /-- The parametrization measures distance. -/
  line : Line T path
  /-- The translating element. -/
  gen : G
  /-- One cycle of the spacings shifts the line. -/
  shift : Shifts path gen (spacing.start 64)
  /-- Every interval between exceptional turns is a maximal rigid run. -/
  run : ∀ i, Run G L path (spacing.start i) (spacing.start (i + 1))

namespace CodedLine

private theorem match_run (s : Spacing L e) (t : Spacing L f)
    (hx : ∀ i, Run G L x (s.start i) (s.start (i + 1)))
    (hy : ∀ j, Run G L y (t.start j) (t.start (j + 1)))
    (h : ∀ k, a ≤ k → k ≤ b → x k = y (coord r c k))
    (i : ℤ) (ha : a < s.start i) (hb : s.start (i + 1) ≤ b) :
    ∃ j, e = f ∧ i % 64 = j % 64 ∧
      s.start i = (if r then c - t.start (j + 1) + 1 else t.start j - c) ∧
      s.start (i + 1) = (if r then c - t.start j + 1 else t.start (j + 1) - c) := by
  obtain ⟨j, hj, hj'⟩ := t.locate (coord r c (s.start i + 16 * L))
  have := s.pos
  have := s.bounds i
  have := t.bounds j
  obtain ⟨hp, hq⟩ := (hx i).same_ends ((hy j).reparam r c) h ha hb (by
    cases r <;> simp only [coord, Bool.false_eq_true, ↓reduceIte] at * <;> omega)
  obtain ⟨he, hi⟩ := s.identify t (i := i) (j := j) (by
    rw [hp, hq]
    split <;> omega)
  exact ⟨j, he, hi, hp, hq⟩

/-- For paths with maximal rigid runs of common period `L` at the prescribed
spacings, a match longer than `4800 * L` identifies the code and has forward
orientation. It contains a full run with aligned starts at equal indices modulo 64. -/
theorem phase (s : Spacing L e) (t : Spacing L f)
    (hx : ∀ i, Run G L x (s.start i) (s.start (i + 1)))
    (hy : ∀ j, Run G L y (t.start j) (t.start (j + 1)))
    (h : ∀ k, a ≤ k → k ≤ b → x k = y (coord r c k))
    (hl : 4800 * L < b - a) :
    e = f ∧ r = false ∧ ∃ i j, i % 64 = j % 64 ∧ t.start j = s.start i + c ∧
      a < s.start i ∧ s.start (i + 1) ≤ b := by
  obtain ⟨k, _, hk⟩ := s.locate a
  have := s.pos
  have := s.bounds k
  have := s.bounds (k + 1)
  have := s.bounds (k + 1 + 1)
  obtain ⟨j, he, hi, hu, hv⟩ := match_run s t hx hy h (k + 1) hk (by omega)
  refine ⟨he, ?_⟩
  cases r
  · exact ⟨rfl, k + 1, j, hi, by simp only [Bool.false_eq_true, ↓reduceIte] at hu; omega,
      hk, by omega⟩
  · obtain ⟨j', _, hi', hu', _⟩ := match_run s t hx hy h (k + 1 + 1) (by omega) (by omega)
    simp only [↓reduceIte] at hv hu'
    have := t.strict.injective (show t.start (j' + 1) = t.start j by omega)
    omega

private theorem translate (d : CodedLine T G L e) (g h : G)
    (hm : ∀ k, a ≤ k → k ≤ b → g • d.path k = h • d.path (coord false c k))
    {i j : ℤ} (hi : i % 64 = j % 64) (he : d.spacing.start j = d.spacing.start i + c)
    (ha : a < d.spacing.start i) (hb : d.spacing.start (i + 1) ≤ b) :
    ∃ n : ℤ, g = h * d.gen ^ n := by
  let n := j / 64 - i / 64
  have hc : n * d.spacing.start 64 = c := by
    rw [show j = i + n * 64 by unfold n; omega, d.spacing.shift] at he
    omega
  have := d.spacing.pos
  have := d.spacing.bounds i
  obtain ⟨z, hz, hz', _⟩ := d.run i
  refine ⟨n, hz.rigid (d.spacing.start i) g (h * d.gen ^ n) ?_⟩
  intro k hk hk'
  rw [← hz' k hk (by omega), mul_smul, d.shift.power, hc, hm k (by omega) (by omega)]
  simp [coord, add_comm]

/-- The two codes give a pair of axes whose rotation family has uniformly
bounded overlap. -/
def axes (iso : T.Isometric G) (D : ∀ e, CodedLine T G L e) :
    Axes T G (4800 * L.toNat) where
  iso := iso
  path e := (D e).path
  line e := (D e).line
  gen e := (D e).gen
  period e := (D e).spacing.start 64
  shift e := (D e).shift
  long e := by
    have := (D e).spacing.pos
    have := (D e).spacing.period_lower
    omega
  match_unique := by
    intro e f g h a b r c hl hm
    have := (D e).spacing.pos
    obtain ⟨rfl, rfl, i, j, hi, he, ha, hb⟩ :=
      phase (D e).spacing (D f).spacing (fun i => ((D e).run i).smul g)
        (fun j => ((D f).run j).smul h) hm (by omega)
    obtain ⟨n, rfl⟩ := (D e).translate g h hm hi he ha hb
    constructor
    · ext v
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k + n * (D e).spacing.start 64, by dsimp only; rw [mul_smul, (D e).shift.power]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k - n * (D e).spacing.start 64, by dsimp only; rw [mul_smul, (D e).shift.power,
          sub_add_cancel]⟩
    · have hcomm := zpow_mul_comm (D e).gen n 1
      rw [zpow_one] at hcomm
      rw [mul_inv_rev, ← mul_assoc, mul_assoc h, hcomm, ← mul_assoc,
        mul_inv_cancel_right]

end CodedLine
end MathlibExt.GroupTheory.AmalgamSQ
