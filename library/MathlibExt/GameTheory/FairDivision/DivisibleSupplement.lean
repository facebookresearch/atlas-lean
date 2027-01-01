/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # One divisible supplement for a two-agent indivisible allocation -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DivisibleSupplement

open Finset

/-- **Envy with one divisible supplement.** Both agents value the indivisible items
identically. Before supplementation, the first agent's bundle is worth $d$ more than the
second's. Split a quantity $h≥0$ of another good: the first receives $t$ and values each
unit at $u>0$, while the second receives $h-t$ and values a unit at $v>0$. Envy tolerance
is the maximum of zero and the two rival-minus-own gaps, in the stated utility units.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, gives a pairwise
additive envy tolerance. The mixed-goods formula is defined here. -/
def envy (d u v h t : ℝ) := max 0 (max (-d + u * (h - 2 * t)) (d + v * (2 * t - h)))

private theorem lower (d u v h t : ℝ) (nu : 0 ≤ u) (nv : 0 ≤ v) (alloc : t ∈ Set.Icc 0 h) :
    max 0 (|d|-max u v * h) ≤ envy d u v h t := by
  dsimp [envy]; apply max_le_max le_rfl
  rcases le_total 0 d with pos|neg
  · rw [abs_of_nonneg pos]; apply le_trans _ (le_max_right ..)
    nlinarith [mul_nonneg nv alloc.1,
      mul_le_mul_of_nonneg_right (le_max_right u v) (alloc.1.trans alloc.2)]
  · rw [abs_of_nonpos neg]; apply le_trans _ (le_max_left ..)
    nlinarith [mul_le_mul_of_nonneg_left alloc.2 nu,
      mul_le_mul_of_nonneg_right (le_max_left u v) (alloc.1.trans alloc.2)]

private theorem orient (d u v h : ℝ) (pos : 0 ≤ d) (nv : 0 < v) (le : u ≤ v) (nh : 0 ≤ h) :
    ∃ t ∈ Set.Icc 0 h, envy d u v h t = max 0 (d - v * h) := by
  by_cases small : v * h ≤ d
  · refine ⟨0,⟨le_rfl, nh⟩, ?_⟩; dsimp [envy]; simp only [mul_zero, sub_zero, zero_sub, mul_neg]
    have e := mul_le_mul_of_nonneg_right le nh; grind
  · let t := (h - d / v) / 2
    have room : d / v ≤ h := (div_le_iff₀ nv).2 (by linarith)
    have bal : v * (h - 2 * t)=d := by dsimp [t]; field_simp; ring
    have nt : 0 ≤ t := by dsimp [t]; linarith
    have z : 0 ≤ h - 2 * t := by dsimp [t]; linarith [div_nonneg pos nv.le]
    refine ⟨t,⟨nt, by linarith⟩, ?_⟩; dsimp [envy]; grind [mul_le_mul_of_nonneg_right le z]

private theorem swap (d u v h t : ℝ) : envy (-d) v u h (h - t) = envy d u v h t := by
  dsimp [envy]; congr 1; rw [max_comm]; congr 1 <;> ring

/-- **Exact best tolerance over whole-item partitions and supplement splits.** In a finite
collection of indivisible items, to which both agents attach the same additive values, write $D$
for the least absolute difference in bundle values over all two-way partitions. If the two agents
value a quantity $h\ge0$ of the divisible supplement at positive rates $u,v$ per unit, the least
nonnegative envy tolerance is $\max(0,D-h\max(u,v))$. It is attained using a minimum-imbalance
partition; an agent with maximal supplement rate can receive a weakly lower-valued bundle. This
existence statement allows the bundles to be oriented between the agents; it need not hold for a
prescribed assignment of the two bundles.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, defines envy tolerance.
The hybrid partition and its attaining orientation are proved here. -/
theorem optimum {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (u v h : ℝ)
    (nu : 0 < u) (nv : 0 < v) (nh : 0 ≤ h) :
    let d := fun S : Finset I => (∑ i ∈ S, w i) - (∑ i ∈ Sᶜ, w i)
    let D := univ.powerset.inf' ⟨∅, by simp⟩ (fun S => |d S|)
    IsLeast {e : ℝ | ∃ S t, t ∈ Set.Icc 0 h ∧ envy (d S) u v h t=e} (max 0 (D - max u v * h)) := by
  intro d D
  obtain ⟨S, _, hit⟩ := exists_mem_eq_inf' (s := univ.powerset) ⟨∅, by simp⟩ (fun S => |d S|)
  change D=|d S| at hit
  have comp (A : Finset I) : d Aᶜ = -d A := by dsimp [d]; rw [compl_compl]; ring
  have nonneg : 0 ≤ D := hit ▸ abs_nonneg _
  obtain ⟨P, eq⟩ : ∃ P, d P=D := by
    rcases le_total 0 (d S) with pos|neg
    · exact ⟨S, by rw [hit, abs_of_nonneg pos]⟩
    · exact ⟨Sᶜ, by rw [comp, hit, abs_of_nonpos neg]⟩
  constructor
  · rcases le_total u v with le|le
    · obtain ⟨t, ok, e⟩ := orient D u v h nonneg nv le nh
      exact ⟨P, t, ok, by rw [eq, e, max_eq_right le]⟩
    · obtain ⟨t, ok, e⟩ := orient D v u h nonneg nu le nh
      refine ⟨Pᶜ, h - t,⟨sub_nonneg.mpr ok.2, sub_le_self _ ok.1⟩, ?_⟩
      rw [comp, eq, swap, e, max_eq_left le]
  · rintro _ ⟨A, t, ok, rfl⟩
    have le : D ≤ |d A| := inf'_le (fun S => |d S|) (mem_powerset.mpr (subset_univ A))
    exact (max_le_max le_rfl (sub_le_sub_right le _)).trans (lower _ _ _ _ _ nu.le nv.le ok)

/-- **Minimum volume for zero envy.** For the same two-agent problem, supplement volumes
permitting envy-free division form the closed ray starting at the best indivisible imbalance
divided by the larger marginal value. In particular equal divisibility of the original pile
is not necessary, and no positive supplement is needed when the imbalance is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.6, p. 195, includes zero envy.
The sharp supplement volume is proved here. -/
theorem threshold {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (u v h : ℝ)
    (nu : 0 < u) (nv : 0 < v) (nh : 0 ≤ h) :
    let d := fun S : Finset I => (∑ i ∈ S, w i) - (∑ i ∈ Sᶜ, w i)
    let D := univ.powerset.inf' ⟨∅, by simp⟩ (fun S => |d S|)
    (∃ S t, t ∈ Set.Icc 0 h ∧ envy (d S) u v h t=0) ↔ D / max u v ≤ h := by
  intro d D; have best := optimum w u v h nu nv nh
  rw [div_le_iff₀ (lt_of_lt_of_le nu (le_max_left ..))]; constructor
  · rintro ⟨S, t, a, z⟩; have e := best.2 ⟨S, t, a, z⟩
    change max 0 (D - max u v * h) ≤ 0 at e; grind
  · intro cap; have e : max 0 (D - max u v * h)=0 := max_eq_left (by linarith)
    obtain ⟨S, t, a, z⟩ := best.1; exact ⟨S, t, a, z.trans e⟩

end MathlibExt.GameTheory.DivisibleSupplement
