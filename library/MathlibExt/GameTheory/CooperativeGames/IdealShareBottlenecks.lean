/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Resource bottlenecks in ideal-proportional bargaining -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.IdealShareBottlenecks
open Finset

/-- **Feasible gains from jointly constrained resources.** Normalize every resource budget
to one. Giving the two parties gains $x,y$ consumes $a_ix+b_iy$ of resource $i$. The
disagreement point is zero. Resource coefficients and gains are nonnegative, and at least
one resource limits each party when it receives gains alone.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Figure 12.3 and the discussion on p. 214, compare
individual ideal gains. The finite resource technology is defined here. -/
def Feasible {I : Type*} (a b : I → ℝ) (x y : ℝ) := 0 ≤ x ∧ 0 ≤ y ∧ ∀ i, a i * x + b i * y ≤ 1

/-- **Ideal shares from the most heavily used normalized resource.** The two individual
ideals $U,V$ are the reciprocals of the largest coefficients on their respective axes.
Let $H$ be the largest row load $a_iU+b_iV$ at the ideal pair. The unique allocation
maximizing the smaller fraction of ideal gain is $(U/H,V/H)$. Its binding resources are
exactly the rows attaining $H$. The common fraction is at least one half, with equality
exactly when some row limits both individual ideals. It reaches one exactly when the
whole ideal pair is feasible. No strict positivity is required on each individual row.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Figure 12.3 and the discussion on p. 214, describe
ideal-proportional bargaining. The row formula, uniqueness and extreme cases are proved here. -/
theorem solution {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℝ)
    (nn : ∀ i, 0 ≤ a i ∧ 0 ≤ b i) (uses : (∃ i, 0 < a i) ∧ ∃ j, 0 < b j) :
    let A := univ.sup' univ_nonempty a; let B := univ.sup' univ_nonempty b
    let U := 1 / A; let V := 1 / B; let load := fun i => a i * U + b i * V
    let H := univ.sup' univ_nonempty load; let f := 1 / H
    IsGreatest {x | Feasible a b x 0} U ∧ IsGreatest {y | Feasible a b 0 y} V ∧
      Feasible a b (f * U) (f * V) ∧ (∀ x y, Feasible a b x y → min (A * x) (B * y) ≤ f ∧
        (min (A * x) (B * y)=f ↔ x=f * U ∧ y=f * V)) ∧
      (∀ i, a i * (f * U) + b i * (f * V)=1 ↔ load i=H) ∧
      f ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ (f=1 / 2 ↔ ∃ i, a i=A ∧ b i=B) ∧ (f=1 ↔ Feasible a b U V) := by
  classical
  intro A B U V load H f
  have ma i : a i ≤ A := le_sup' a (mem_univ i)
  have mb i : b i ≤ B := le_sup' b (mem_univ i)
  obtain ⟨i, _, ai⟩ := exists_mem_eq_sup' univ_nonempty a
  obtain ⟨j, _, bj⟩ := exists_mem_eq_sup' univ_nonempty b
  obtain ⟨⟨r, ar⟩, s, bs⟩ := uses
  have pa := ar.trans_le (ma r); have pb := bs.trans_le (mb s)
  have pu : 0 < U := one_div_pos.mpr pa; have pv : 0 < V := one_div_pos.mpr pb
  have ua : A * U=1 := by dsimp [U]; field_simp
  have vb : B * V=1 := by dsimp [V]; field_simp
  have upper i : a i * U ≤ 1 ∧ b i * V ≤ 1 :=
    ⟨(mul_le_mul_of_nonneg_right (ma i) pu.le).trans_eq ua,
    (mul_le_mul_of_nonneg_right (mb i) pv.le).trans_eq vb⟩
  have mx k : load k ≤ H := le_sup' load (mem_univ k)
  obtain ⟨h, _, eh⟩ := exists_mem_eq_sup' univ_nonempty load
  change H=load h at eh; change A=a i at ai; change B=b j at bj
  have bot : 1 ≤ H := by
    have z := mx i; dsimp [load] at z; rw [← ai, ua] at z
    linarith [mul_nonneg (nn i).2 pv.le]
  have top : H ≤ 2 := by rw [eh]; dsimp [load]; linarith [(upper h).1, (upper h).2]
  have ph : 0 < H := by linarith
  have fh : f * H=1 := by dsimp [f]; field_simp
  have pf : 0 < f := one_div_pos.mpr ph
  have axes x y (ok : Feasible a b x y) : x ≤ U ∧ y ≤ V := by
    have r := ok.2.2 i; have s := ok.2.2 j; rw [← ai] at r; rw [← bj] at s
    constructor
    · apply (mul_le_mul_iff_right₀ pa).mp; linarith [mul_nonneg (nn i).2 ok.2.1]
    · apply (mul_le_mul_iff_right₀ pb).mp; linarith [mul_nonneg (nn j).1 ok.1]
  have row k : a k * (f * U) + b k * (f * V)=f * load k := by dsimp [load]; ring
  have bound k : f * load k ≤ 1 := (mul_le_mul_of_nonneg_left (mx k) pf.le).trans_eq fh
  refine ⟨⟨⟨pu.le, le_rfl, fun k => by simpa using (upper k).1⟩, fun x ok => (axes x 0 ok).1⟩,
    ⟨⟨le_rfl, pv.le, fun k => by simpa using (upper k).2⟩, fun y ok => (axes 0 y ok).2⟩,
    ⟨mul_nonneg pf.le pu.le, mul_nonneg pf.le pv.le, fun k => (row k).trans_le (bound k)⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x y ok; have ax : A * (f * U)=f := by linear_combination f * ua
    have by' : B * (f * V)=f := by linear_combination f * vb
    have bind : a h * (f * U) + b h * (f * V)=1 := (row h).trans (by rw [← eh, fh])
    have weak : min (A * x) (B * y) ≤ f := by
      by_contra! high; obtain ⟨xx, yy⟩ := lt_min_iff.mp high
      have dx : f * U < x := (mul_lt_mul_iff_right₀ pa).mp (ax.trans_lt xx)
      have dy : f * V < y := (mul_lt_mul_iff_right₀ pb).mp (by'.trans_lt yy)
      have nontriv : 0 < a h ∨ 0 < b h := by
        dsimp [load] at eh; by_contra! z
        linarith only [eh, ph, mul_nonpos_of_nonpos_of_nonneg z.1 pu.le,
          mul_nonpos_of_nonpos_of_nonneg z.2 pv.le]
      rcases nontriv with aa|bb
      · nlinarith only [bind, ok.2.2 h, mul_pos aa (sub_pos.mpr dx),
          mul_nonneg (nn h).2 (sub_nonneg.mpr dy.le)]
      · nlinarith only [bind, ok.2.2 h, mul_pos bb (sub_pos.mpr dy),
          mul_nonneg (nn h).1 (sub_nonneg.mpr dx.le)]
    refine ⟨weak,⟨?_, ?_⟩⟩
    · intro eq
      have dx := (mul_le_mul_iff_right₀ pa).mp (ax.trans_le (eq.symm.trans_le (min_le_left ..)))
      have dy := (mul_le_mul_iff_right₀ pb).mp (by'.trans_le (eq.symm.trans_le (min_le_right ..)))
      rcases bot.eq_or_lt with one|large
      · have v : f=1 := by rw [← one] at fh; linarith
        simp only [v, one_mul] at dx dy ⊢
        exact ⟨le_antisymm (axes _ _ ok).1 dx, le_antisymm (axes _ _ ok).2 dy⟩
      · have both : 0 < a h ∧ 0 < b h := by
          dsimp [load] at eh; constructor <;> by_contra! z
          · nlinarith only [eh, large, (upper h).2, mul_nonpos_of_nonpos_of_nonneg z pu.le]
          · nlinarith only [eh, large, (upper h).1, mul_nonpos_of_nonpos_of_nonneg z pv.le]
        constructor <;> apply le_antisymm _ (by assumption) <;> by_contra! high
        · nlinarith only [bind, ok.2.2 h, mul_pos both.1 (sub_pos.mpr high),
            mul_nonneg both.2.le (sub_nonneg.mpr dy)]
        · nlinarith only [bind, ok.2.2 h, mul_pos both.2 (sub_pos.mpr high),
            mul_nonneg both.1.le (sub_nonneg.mpr dx)]
    · rintro ⟨rfl, rfl⟩; rw [ax, by', min_self]
  · intro k; rw [row,← fh]; exact ⟨mul_left_cancel₀ pf.ne', fun e => congrArg (f*·) e⟩
  · constructor
    · dsimp [f]; exact (le_div_iff₀ ph).2 (by linarith)
    · dsimp [f]; exact (div_le_one ph).2 bot
  · constructor
    · intro eq; rw [eq] at fh; dsimp [load] at eh
      refine ⟨h, ?_, ?_⟩
      · apply mul_right_cancel₀ pu.ne'; linarith [(upper h).1, (upper h).2]
      · apply mul_right_cancel₀ pv.ne'; linarith [(upper h).1, (upper h).2]
    · rintro ⟨k, aa, bb⟩; have z := mx k; dsimp [load] at z; rw [aa, bb, ua, vb] at z; nlinarith
  · constructor
    · intro eq; exact ⟨pu.le, pv.le, fun k => by simpa [eq, load] using bound k⟩
    · intro ok; have z := ok.2.2 h; change load h ≤ 1 at z; rw [← eh] at z
      have := le_antisymm z bot; grind

end MathlibExt.GameTheory.IdealShareBottlenecks
