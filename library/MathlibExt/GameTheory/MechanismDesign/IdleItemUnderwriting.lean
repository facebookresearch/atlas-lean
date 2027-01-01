/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Item-price support with an underwriter for the leftover item -/

@[expose] public section
namespace MathlibExt.GameTheory.IdleItemUnderwriting

/-- **Supporting item prices for three complementary pairs.** The bidders value pairs
$XY,XZ,YZ$ at $A,B,C$ respectively. Each bidder values every superset of their
pair at exactly the pair value and every other bundle at zero. Prices $x,y,z$
are nonnegative. The first bidder buys
$XY$ and the others buy nothing; weak demand inequalities allow ties. A sponsor pays
$z$ for the otherwise unsold $Z$, so no seller must withhold a positive-price item.
Nonnegative prices ensure that free disposal and supersets create no extra constraint.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.2, p. 297, compares simultaneous
item auctions. The complementary demands and outside underwriting are defined here. -/
def support (A B C x y z : ℝ) :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y ≤ A ∧ B ≤ x + z ∧ C ≤ y + z

/-- **The minimum sponsorship bill equals the fractional welfare gap.** Assume
$0≤B,C≤A$, so allocating the first pair is efficient among integral sales. The sponsor
can buy the spare item at price $z$ exactly for $z≥\max(0,(B+C-A)/2)$. Spending less
fails whatever prices the first buyer is charged. The largest fractional surplus, with
nonnegative service levels and aggregate use of each item at most one, is $A$ plus this
minimum bill. If $B+C>A$ then all three service levels must be one half at every
fractional optimum when $A>B$ and $A>C$; clearing without outside money is impossible.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.2, p. 297, poses a question about
simultaneous item sales. The funding minimum and fractional benchmark are proved here. -/
theorem underwriting (A B C : ℝ) (b : B ∈ Set.Icc 0 A) (c : C ∈ Set.Icc 0 A) :
    let Z := max 0 ((B + C - A) / 2)
    let feasible := fun u v w : ℝ => 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v ≤ 1 ∧ u + w ≤ 1 ∧ v + w ≤ 1
    (∀ z, (∃ x y, support A B C x y z) ↔ Z ≤ z) ∧
      IsGreatest {s | ∃ u v w, feasible u v w ∧ s=A * u + B * v + C * w} (A + Z) ∧
      (A<B + C → B<A → C<A → ∀ u v w, feasible u v w →
        (A * u + B * v + C * w=A + Z ↔ u=1 / 2 ∧ v=1 / 2 ∧ w=1 / 2)) := by
  intro Z feasible
  have z0 : 0 ≤ Z := le_max_left ..
  have az : 0 ≤ A := b.1.trans b.2
  have prices z (h : Z ≤ z) : support A B C (max 0 (B - z)) (max 0 (C - z)) z := by
    have zh := (le_max_right 0 ((B + C - A) / 2)).trans h
    have pos := z0.trans h
    refine ⟨le_max_left .., le_max_left .., pos, ?_, ?_, ?_⟩
    · rcases le_total 0 (B - z) with hb|hb <;> rcases le_total 0 (C - z) with hc|hc <;>
        simp only [max_eq_right, max_eq_left, *] <;> linarith only [hb, hc, b.2, c.2, zh, pos, az]
    · linarith only [le_max_right 0 (B - z)]
    · linarith only [le_max_right 0 (C - z)]
  have cap u v w (h : feasible u v w) : A * u + B * v + C * w ≤ A + Z := by
    obtain ⟨hu, hv, hw, uv, uw, vw⟩ := h
    rcases le_total (B + C) A with small|large
    · have zz : Z=0 := max_eq_left (by linarith)
      rw [zz]
      nlinarith only [mul_nonneg (sub_nonneg.mpr small) (by linarith only [uv, hv] : 0≤1 - u),
        mul_nonneg b.1 (by linarith only [uv] : 0≤1 - u - v),
        mul_nonneg c.1 (by linarith only [uw] : 0≤1 - u - w)]
    · have zz : Z=(B + C - A) / 2 := max_eq_right (by linarith)
      rw [zz]
      nlinarith only [mul_nonneg (show 0≤A + B - C by linarith [c.2, b.1]) (sub_nonneg.mpr uv),
        mul_nonneg (show 0≤A + C - B by linarith [b.2, c.1]) (sub_nonneg.mpr uw),
        mul_nonneg (show 0≤B + C - A by linarith) (sub_nonneg.mpr vw)]
  refine ⟨?_,⟨?_, ?_⟩, ?_⟩
  · intro z; constructor
    · rintro ⟨x, y, _, _, pos, xy, xz, yz⟩; exact max_le pos (by linarith only [xy, xz, yz])
    · intro h; exact ⟨_, _, prices _ h⟩
  · rcases le_total (B + C) A with h | h
    · refine ⟨1, 0, 0, by norm_num [feasible], ?_⟩
      rw [show Z=0 from max_eq_left (by linarith)]; ring
    · refine ⟨1 / 2, 1 / 2, 1 / 2, by norm_num [feasible], ?_⟩
      rw [show Z=(B + C - A) / 2 from max_eq_right (by linarith)]; ring
  · rintro _ ⟨u, v, w, h, rfl⟩; exact cap _ _ _ h
  · intro gap ba ca u v w h; obtain ⟨_, _, _, uv, uw, vw⟩ := h
    rw [show Z=(B + C - A) / 2 from max_eq_right (by linarith)]; constructor
    · intro eq
      have a1 := sub_nonneg.mpr uv; have a2 := sub_nonneg.mpr uw; have a3 := sub_nonneg.mpr vw
      have p1 : 0<A + B - C := by linarith [b.1]
      have p2 : 0<A + C - B := by linarith [c.1]
      have p3 : 0<B + C - A := by linarith
      have z : (A + B - C) * (1 - (u + v)) + (A + C - B) * (1 - (u + w))+
          (B + C - A) * (1 - (v + w))=0 := by
        linarith only [eq]
      have z1 : u + v=1 := by
        by_contra ne; nlinarith only [z, mul_nonneg p2.le a2, mul_nonneg p3.le a3,
          mul_pos p1 (sub_pos.mpr (lt_of_le_of_ne uv ne))]
      have z2 : u + w=1 := by
        by_contra ne; nlinarith only [z, mul_nonneg p1.le a1, mul_nonneg p3.le a3,
          mul_pos p2 (sub_pos.mpr (lt_of_le_of_ne uw ne))]
      have z3 : v + w=1 := by
        by_contra ne; nlinarith only [z, mul_nonneg p1.le a1, mul_nonneg p2.le a2,
          mul_pos p3 (sub_pos.mpr (lt_of_le_of_ne vw ne))]
      exact ⟨by linarith only [z1, z2, z3], by linarith only [z1, z2, z3],
        by linarith only [z1, z2, z3]⟩
    · rintro ⟨rfl, rfl, rfl⟩; ring

end MathlibExt.GameTheory.IdleItemUnderwriting
