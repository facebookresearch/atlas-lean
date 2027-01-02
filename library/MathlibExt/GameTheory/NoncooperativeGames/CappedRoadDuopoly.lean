/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Relaxing a toll ceiling can worsen congestion on competing roads -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CappedRoadDuopoly

/-- **Traffic using the first of two tolled parallel routes.** Assume $0<b<a$. One unit of
travelers chooses routes of least delay plus toll. At load $x$ on the first, slower road the
delays are $ax$ and $b(1-x)$. For first and second tolls $p,q$, equalizing generalized costs
gives the displayed flow, clipped so unused routes carry no traffic. Exchanging the roads, that
is $a$ with $b$ and $p$ with $q$, gives the traffic on the other one. Each operator earns its
own toll times its traffic. Tolls are transfers and are not counted as physical travel time.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 8.1.3, p. 152, compares used
route costs. The competing operators and common toll ceiling are defined here. -/
def load (a b p q : ℝ) := max 0 (min (a + b) (b + q - p)) / (a + b)

/-- **A looser common price cap can transfer traffic to the slower road.** Suppose
$0<b<a$ and $b<K<(2a+b)/3$. At the unique pure equilibrium the operator of the lower
slope road charges the full ceiling $K$; the higher slope road charges $(b+K)/2$.
As the ceiling rises through this regime the higher slope road attracts *more* traffic.
Physical delay exceeds its untolled value by $(K-b)^2/(4(a+b))$ and strictly increases.
Prices may deviate anywhere in $[0,K]$, even to levels where a route receives no traffic.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 8.1.3, p. 152, describes equilibrium
flow. The partially binding cap and its congestion cost are proved here. -/
theorem delay (a b : ℝ) (pos : 0 < b) (slow : b < a) :
    let R := fun u v p q => p * load u v p q
    let best := fun K u v p q => p ∈ Set.Icc (0 : ℝ) K ∧
      ∀ z ∈ Set.Icc (0 : ℝ) K, R u v z q ≤ R u v p q
    let eq := fun K p q => best K a b p q ∧ best K b a q p
    let L := fun K => load a b ((b + K) / 2) K
    let T := fun K => a * (L K) ^ 2 + b * (1 - L K) ^ 2
    let band := Set.Ioo b ((2 * a + b) / 3)
    (∀ K ∈ band,∀ p q, eq K p q ↔ p=(b + K) / 2 ∧ q=K) ∧
      (∀ K ∈ band, T K - a * b / (a + b)=(K - b) ^ 2 / (4 * (a + b))) ∧
      ∀ K ∈ band,∀ H ∈ band, K<H → L K<L H ∧ T K<T H := by
  intro R best eq L T band
  have ap := pos.trans slow; have sp : 0<a + b := add_pos ap pos
  have reply K u v q (kp : 0<K) (up : 0<u) (vp : 0<v) (sum : u + v=a + b) (ka : K<a)
      (uA : v≤a) (hq : q ∈ Set.Icc (0 : ℝ) K) p :
      best K u v p q ↔ p=min K ((v + q) / 2) := by
    let z := min K ((v + q) / 2); have zp : 0<z := lt_min kp (by linarith only [vp, hq.1])
    have box : z ∈ Set.Icc (0 : ℝ) K := ⟨zp.le, min_le_left ..⟩
    have half : z≤(v + q) / 2 := min_le_right ..
    have unc : v + q - z≤u + v := by
      dsimp [z]; rcases le_total K ((v + q) / 2) with l|l
      · rw [min_eq_left l]; linarith only [hq.2, up]
      · rw [min_eq_right l]; linarith only [hq.2, ka, uA, sum, pos]
    have rz : R u v z q=z * ((v + q - z) / (u + v)) := by
      dsimp [R, load]; rw [min_eq_right unc, max_eq_right (by linarith only [half, zp])]
    have win x (hx : x ∈ Set.Icc (0 : ℝ) K) (ne : x≠z) : R u v x q < R u v z q := by
      rw [rz]; dsimp [R, load]; by_cases none : v + q - x≤0
      · rw [max_eq_left ((min_le_right ..).trans none), zero_div, mul_zero]
        exact mul_pos zp (div_pos (by linarith only [half, zp]) (add_pos up vp))
      · have inc := lt_of_not_ge none
        have hmin : 0≤min (u + v) (v + q - x) := le_min (add_pos up vp).le inc.le
        rw [max_eq_right hmin]; apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (min_le_right ..) (add_pos up vp).le) hx.1)
        rw [← mul_div_assoc,← mul_div_assoc, div_lt_div_iff_of_pos_right (add_pos up vp)]
        rcases lt_or_gt_of_ne ne with l|l
        · nlinarith only [mul_pos (sub_pos.mpr l) (show 0<v + q - x - z by linarith only [half, l])]
        · have zz : z=(v + q) / 2 := by dsimp [z] at l ⊢; grind [hx.2]
          nlinarith only [mul_pos (sub_pos.mpr l) (show 0<x + z - (v + q) by linarith only [l, zz])]
    constructor
    · intro h; by_contra ne; exact (win _ h.1 ne).not_ge (h.2 _ box)
    · intro e; change p=z at e; subst p; exact ⟨box, fun y hy =>
        (eq_or_ne y z).elim (fun e => e ▸ le_rfl) (fun ne => (win _ hy ne).le)⟩
  have rule K (bk : K ∈ band) p q : eq K p q ↔ p=(b + K) / 2 ∧ q=K := by
    have kp := pos.trans bk.1; have ka : K<a := by linarith only [bk.2, slow]
    constructor
    · rintro ⟨x, y⟩; have f := (reply _ _ _ _ kp ap pos rfl ka slow.le y.1 _).1 x
      have g := (reply _ _ _ _ kp pos ap (add_comm ..) ka le_rfl x.1 _).1 y
      simp only [min_def] at f g; split_ifs at f g <;> grind [bk.1, bk.2]
    · rintro ⟨ep, eq'⟩; subst p; subst q
      have box : (b + K) / 2 ∈ Set.Icc (0 : ℝ) K := ⟨by linarith, by linarith only [bk.1]⟩
      constructor
      · rw [reply _ _ _ _ kp ap pos rfl ka slow.le ⟨kp.le, le_rfl⟩, min_eq_right box.2]
      · rw [reply _ _ _ _ kp pos ap (add_comm ..) ka le_rfl box,
          min_eq_left (by linarith only [bk.2])]
  have flow K (bk : K ∈ band) : L K=(b + K) / (2 * (a + b)) := by
    dsimp [L, load]; rw [min_eq_right (by linarith only [bk.2, slow, pos]),
      max_eq_right (by linarith only [bk.1, pos])]; field_simp; ring
  have cost K (bk : K ∈ band) : T K - a * b / (a + b)=(K - b) ^ 2 / (4 * (a + b)) := by
    dsimp only [T]; rw [flow _ bk]; field_simp; ring
  refine ⟨rule, cost, ?_⟩; intro K bk H bh rise; constructor
  · rw [flow _ bk, flow _ bh]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · have a1 := cost K bk; have a2 := cost H bh
    have d := mul_pos (sub_pos.mpr rise) (show 0<H + K - 2 * b by linarith only [bk.1, bh.1])
    have cross := div_lt_div_of_pos_right (show (K - b) ^ 2<(H - b) ^ 2 by linarith only [d])
      (show 0<4 * (a + b) by positivity)
    linarith only [a1, a2, cross]

end MathlibExt.GameTheory.CappedRoadDuopoly
