/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-! # Exact service lag of an indivisible time share -/

@[expose] public section
namespace MathlibExt.GameTheory.ServiceCalendarLag

/-- **Entitlement error on a service interval, in units of $1/b$ of a day.** For all
integers $a,b$, every $S:\mathbb Z\to\mathbb Z$ and all integers $i,j$, the lag is
$|b\,(S(j)-S(i))-a\,(j-i)|$. Reading, when $0<a<b$: two users share one facility, a calendar
$S$ counts the first user's days relative to date zero (with a signed count for negative
dates), and the first user is entitled to the share $a/b$; the lag is then $b$ times the
absolute difference between the first user's days and its entitlement between dates $i$ and
$j$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 11, p. 193, poses division of a shared
asset. Daily indivisibility and the interval guarantee are imposed here. -/
def lag (a b : ℤ) (S : ℤ → ℤ) (i j : ℤ) := |b * (S j - S i) - a * (j - i)|

/-- **Every optimal calendar rounds cumulative service with one uniquely determined phase.**
Take relatively prime integers $0<a<b$. A calendar starts at zero and adds zero
or one at every integer date, without any cycle assumed. The least possible bound
on all interval errors, in units of $1/b$ day, is $b-1$. All calendars meeting it
are exactly $S(i)=\lfloor(ai+h)/b\rfloor$ with one integer phase $0≤h<b$; this
phase is unique. Every optimum serves $a$ days in every block of $b$, even in a
model allowing unrelated decisions at arbitrarily distant dates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 11, p. 193, motivates sharing a scarce
asset. The sharp lag and recovery of every minimizing calendar are proved here. -/
theorem calendars (a b : ℤ) (positive : 0 < a) (part : a < b) (cop : IsCoprime a b) :
    let live := fun (S : ℤ → ℤ) => S 0=0 ∧ ∀ i, S (i + 1) - S i ∈ Set.Icc (0:ℤ) 1
    let safe := fun S L => live S ∧ ∀ i j, lag a b S i j≤L
    let phase := fun h i : ℤ => (a * i + h) / b
    IsLeast {L | ∃ S, safe S L} (b - 1) ∧ (∀ S, safe S (b - 1) ↔
      ∃! h, h ∈ Set.Ico (0:ℤ) b ∧ S=phase h) ∧
      ∀ S, safe S (b - 1) → ∀ i, S (i + b)=S i + a := by
  intro live safe phase; obtain ⟨u, v, bez⟩ := cop; have bp := positive.trans part
  let D := fun (S : ℤ → ℤ) i => b * S i - a * i
  have form S i j : lag a b S i j=|D S j - D S i| := by dsimp [lag, D]; congr 1; ring
  have floorBounds x : b * (x / b)≤x ∧ x<b * (x / b) + b := by
    have h := (Int.ediv_eq_iff_of_pos bp).1 (rfl : x / b=x / b); simpa only [mul_comm b] using h
  have closed h (ih : h ∈ Set.Ico (0:ℤ) b) : safe (phase h) (b - 1) := by
    constructor
    · constructor
      · dsimp [phase]; simpa using Int.ediv_eq_zero_of_lt ih.1 ih.2
      · intro i; have l := floorBounds (a * i + h); have r := floorBounds (a * (i + 1) + h)
        change 0≤(a * (i + 1) + h) / b - (a * i + h) / b ∧ (a * (i + 1) + h) / b - (a * i + h) / b≤1
        constructor
        · by_contra! bad
          have le : (a * (i + 1) + h) / b + 1≤(a * i + h) / b := by omega
          nlinarith only [l.1, r.2, positive, mul_le_mul_of_nonneg_left le bp.le]
        · by_contra! bad
          have le : (a * i + h) / b + 2≤(a * (i + 1) + h) / b := by omega
          nlinarith only [l.2, r.1, part, mul_le_mul_of_nonneg_left le bp.le]
    · intro i j; rw [form, abs_le]
      have l := floorBounds (a * i + h); have r := floorBounds (a * j + h)
      dsimp [phase, D]; constructor <;> omega
  have minimum S L (h : safe S L) : ∃ t,∀ i, D S t≤D S i := by
    have bound i := (abs_le.mp (show |D S i - D S 0|≤L by rw [← form]; exact h.2 0 i)).1
    obtain ⟨_,⟨t, rfl⟩, lo⟩ := Int.exists_least_of_bdd (P := fun z => ∃ i, D S i=z)
      ⟨D S 0 - L, by rintro _ ⟨i, rfl⟩; linarith only [bound i]⟩ ⟨_, 0, rfl⟩
    exact ⟨t, fun i => lo _ ⟨i, rfl⟩⟩
  have attain S L (h : safe S L) : b - 1≤L := by
    obtain ⟨t, mn⟩ := minimum _ _ h
    let z := S (t + u) - S t + v
    have shift : D S (t + u) - D S t=b * z - 1 := by dsimp [D, z]; nlinarith only [bez]
    have non := sub_nonneg.mpr (mn (t + u)); rw [shift] at non
    have zp : 1≤z := by
      by_contra! bad; have zn : z≤0 := by omega
      nlinarith only [non, mul_nonpos_of_nonneg_of_nonpos bp.le zn]
    have bound := h.2 t (t + u); rw [form, shift, abs_of_nonneg non] at bound
    nlinarith only [bound, mul_le_mul_of_nonneg_left zp bp.le]
  have represents S (h : safe S (b - 1)) : ∃ g, g ∈ Set.Ico (0:ℤ) b ∧ S=phase g := by
    obtain ⟨t, mn⟩ := minimum _ _ h; let g := D S t + b - 1
    have bound i := h.2 t i
    simp only [form, abs_of_nonneg (sub_nonneg.mpr (mn _))] at bound
    have init : D S 0=0 := by dsimp [D]; rw [h.1.1]; ring
    refine ⟨g,⟨by dsimp [g]; linarith only [bound 0, init],
      by dsimp [g]; linarith only [mn 0, init]⟩, ?_⟩
    funext i; symm; apply (Int.ediv_eq_iff_of_pos bp).2
    have w := bound i; have l := mn i; dsimp [D, g] at *
    constructor <;> nlinarith only [w, l]
  have order g j (eq : phase g=phase j) : j≤g := by
    let i := -(u * j)
    have exactJ : a * i + j=(j * v) * b := by dsimp [i]; linear_combination -j * bez
    have ej : phase j i=j * v := Int.ediv_eq_of_eq_mul_left bp.ne' exactJ
    have eg : phase g i=j * v := (congrFun eq i).trans ej
    have low := ((Int.ediv_eq_iff_of_pos bp).1 eg).1; linarith only [low, exactJ]
  refine ⟨⟨⟨_, closed 0 ⟨le_rfl, bp⟩⟩, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨S, h⟩; exact attain _ _ h
  · intro S; constructor
    · intro h; obtain ⟨g, ig, eq⟩ := represents _ h
      refine ⟨g,⟨ig, eq⟩, ?_⟩; rintro j ⟨_, ej⟩
      exact le_antisymm (order g j (eq.symm.trans ej)) (order j g (ej.symm.trans eq))
    · rintro ⟨g,⟨ig, rfl⟩, _⟩; exact closed _ ig
  · intro S h i; obtain ⟨g, _, rfl⟩ := represents _ h; dsimp [phase]
    rw [show a * (i + b) + g=(a * i + g) + a * b by ring, Int.add_mul_ediv_right _ _ bp.ne']

end MathlibExt.GameTheory.ServiceCalendarLag
