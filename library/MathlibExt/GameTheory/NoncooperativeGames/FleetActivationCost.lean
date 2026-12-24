/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # When it pays to coordinate part of a road network -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FleetActivationCost

/-- **Net travel saving after part of the traffic joins a fleet.** There is a unit
mass of travelers. The bypass takes time $b$ and the short road takes time equal
to its total load. Recruit mass $m$ at cost $h$ per member. Outside travelers
use the road up to load $u=\min(b,1-m)$; the route planner puts $(b-u)/2$ of the
fleet on it, minimizing fleet travel time against the outside load. Count all
travel time, including that of outsiders, against the original bypass-time benchmark.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, describes payoff
comparisons with alternative actions. The two routing populations are specified here. -/
def saving (b h m : ℝ) :=
  let u := min b (1 - m); let load := u + (b - u) / 2
  b - (load ^ 2 + (1 - load) * b) - h * m

/-- **The best size of a traffic-planning fleet jumps when coordination becomes worthwhile.**
Assume $0<b<1$ and a strictly positive per-member cost $h$. Any fleet size in the
closed unit interval is allowed. The stated routing is individually optimal for
outside drivers and uniquely minimizes fleet travel time against their flow. If
$h≥b/2$, no recruitment is best. Below that cost there are only two contenders:
no fleet and a fleet of mass $1-2h$. The latter wins strictly when $b²>4h(1-h)$,
the former wins strictly for the reverse inequality, and both win at equality.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, specifies
unilateral payoff comparisons. The fleet choice and activation threshold are derived here. -/
theorem recruit (b h : ℝ) (time : b ∈ Set.Ioo 0 1) (fee : 0 < h) :
    let best := fun m : ℝ => m ∈ Set.Icc 0 1 ∧
      ∀ n ∈ Set.Icc (0 : ℝ) 1, saving b h n≤saving b h m
    (∀ m ∈ Set.Icc (0 : ℝ) 1, let u := min b (1 - m); let x := (b - u) / 2
      x ∈ Set.Icc 0 m ∧ u + x≤b ∧ (u<1 - m → u + x=b) ∧
        ∀ y ∈ Set.Icc (0 : ℝ) m, let cost := fun z => z * (u + z) + (m - z) * b
          cost x≤cost y ∧ (cost y=cost x ↔ y=x)) ∧
      ∀ m, best m ↔ (m=0 ∧ (b≤2 * h ∨ b ^ 2≤4 * h * (1 - h))) ∨
        (m=1 - 2 * h ∧ 2 * h<b ∧ 4 * h * (1 - h)≤b ^ 2) := by
  intro best; have bp := time.1; have top := time.2
  constructor
  · intro m hm u x; have small : u≤b := min_le_left ..
    have size : x≤m := by
      dsimp [x, u]; rcases le_total b (1 - m) with l|r
      · rw [min_eq_left l]; linarith [hm.1]
      · rw [min_eq_right r]; linarith [hm.1]
    refine ⟨⟨by dsimp [x]; linarith, size⟩, by dsimp [x]; linarith, ?_, ?_⟩
    · intro below; have eq : u=b := by
        dsimp [u] at below ⊢; apply min_eq_left; by_contra! no
        rw [min_eq_right no.le] at below; exact lt_irrefl _ below
      dsimp [x]; rw [eq]; ring
    · intro y _ cost; have gap : cost y - cost x=(y - x) ^ 2 := by dsimp [cost, x]; ring
      refine ⟨by nlinarith only [gap, sq_nonneg (y - x)], ?_, ?_⟩
      · intro tie; by_contra ne; nlinarith only [gap, tie, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · rintro rfl; rfl
  · let M := 1 - 2 * h; let G := b ^ 2 / 4 - h * (1 - h)
    have off n (weak : n≤1 - b) : saving b h n= -h * n := by
      dsimp [saving]; rw [min_eq_left (by linarith)]; ring
    have on n (active : 1 - b≤n) : saving b h n=G - (n - M) ^ 2 / 4 := by
      dsimp [saving, G, M]; rw [min_eq_right (by linarith)]; ring
    have zero : saving b h 0=0 := by rw [off _ (by linarith)]; ring
    have large n (pos : 0<n) (expensive : b≤2 * h) : saving b h n<0 := by
      rcases le_total n (1 - b) with l|r
      · rw [off _ l]; nlinarith only [mul_pos fee pos]
      · rw [on _ r]; have boundary := on (1 - b) le_rfl
        rw [off _ le_rfl] at boundary
        have square : (1 - b - M) ^ 2≤(n - M) ^ 2 := by
          dsimp [M]; nlinarith only [mul_nonneg (sub_nonneg.mpr r)
            (show 0≤n + (1 - b) - 2 * (1 - 2 * h) by linarith)]
        nlinarith only [square, boundary, mul_pos fee (sub_pos.mpr top)]
    intro m; by_cases big : b≤2 * h
    · constructor
      · rintro ⟨hm, opt⟩; have nonneg := opt 0 ⟨le_rfl, by norm_num⟩; rw [zero] at nonneg
        left; refine ⟨?_, Or.inl big⟩; by_contra ne
        exact (large m (lt_of_le_of_ne hm.1 (Ne.symm ne)) big).not_ge nonneg
      · rintro (⟨rfl, _⟩|⟨_, bad, _⟩)
        · refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩; intro n hn; rcases eq_or_lt_of_le hn.1 with eq|lt
          · rw [← eq]
          · rw [zero]; exact (large _ lt big).le
        · exact False.elim (bad.not_ge big)
    · have low := lt_of_not_ge big
      have member : M ∈ Set.Icc 0 1 := ⟨by dsimp [M]; linarith, by dsimp [M]; linarith⟩
      have atM : saving b h M=G := by rw [on _ (by dsimp [M]; linarith)]; ring
      have dominated n (hn : n ∈ Set.Icc 0 1) :
          (n=0 ∨ saving b h n<0) ∨ (n=M ∨ saving b h n<G) := by
        rcases le_total n (1 - b) with l|r
        · left; by_cases eq : n=0
          · exact Or.inl eq
          · rw [off _ l]; apply Or.inr
            nlinarith only [mul_pos fee (lt_of_le_of_ne hn.1 (Ne.symm eq))]
        · right; by_cases eq : n=M
          · exact Or.inl eq
          · rw [on _ r]; exact Or.inr (by nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr eq)])
      constructor
      · rintro ⟨hm, opt⟩; have n := opt 0 ⟨le_rfl, by norm_num⟩; rw [zero] at n
        have g := opt _ member; rw [atM] at g
        rcases dominated m hm with (eq|bad)|(eq|bad)
        · subst m; rw [zero] at g; exact Or.inl ⟨rfl, Or.inr (by dsimp [G] at g; linarith)⟩
        · exact False.elim (bad.not_ge n)
        · rw [eq, atM] at n; exact Or.inr ⟨eq, low, by dsimp [G] at n; linarith⟩
        · exact False.elim (bad.not_ge g)
      · rintro (⟨rfl, hg⟩|⟨eq, _, hg⟩)
        · have bound : G≤0 := by dsimp [G]; rcases hg with bad|ok <;> linarith
          refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩; intro n hn; rw [zero]
          rcases dominated n hn with (eq|bad)|(eq|bad)
          · rw [eq, zero]
          · exact bad.le
          · rw [eq, atM]; exact bound
          · exact bad.le.trans bound
        · change m=M at eq; rw [eq]; refine ⟨member, ?_⟩; intro n hn; rw [atM]
          have bound : 0≤G := by dsimp [G]; linarith
          rcases dominated n hn with (eq|bad)|(eq|bad)
          · rw [eq, zero]; exact bound
          · exact bad.le.trans bound
          · rw [eq, atM]
          · exact bad.le

end MathlibExt.GameTheory.FleetActivationCost
