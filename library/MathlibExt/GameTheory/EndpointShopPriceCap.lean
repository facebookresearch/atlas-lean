/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Posted prices at the two ends of a uniform shopping street -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EndpointShopPriceCap

/-- **Markup revenue with endpoint competition.** Buyers of unit total mass are uniform
along a unit street. Each buys from the cheaper delivered offer, paying transport cost
$t$ per unit distance. With equal production cost, own markup $x$ and rival markup $r$,
the indifferent location is $(t+r-x)/(2t)$ measured from the shop. Clip this share to the
street before multiplying by the markup. A tie at one point has zero mass.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.12, p. 51, places restaurants on a
road. The fixed-endpoint continuous demand and markup revenue are defined here. -/
def revenue (t r x : ℝ) := x * (max 0 (min (2 * t) (t + r - x))) / (2 * t)

private theorem response (t r U : ℝ) (pt : 0 < t) (hr : r ∈ Set.Icc 0 U) :
    let L := r - t; let R := r + t; let m := R / 2; let c := max L (min U m)
    c ∈ Set.Icc 0 U ∧ ∀ x ∈ Set.Icc 0 U, revenue t r x ≤ revenue t r c ∧
      (revenue t r x=revenue t r c ↔ x=c) := by
  intro L R m c; obtain ⟨rn, ru⟩ := hr
  have lr : L < R := by dsimp [L, R]; linarith
  have lu : L ≤ U := by dsimp [L]; linarith
  have mr : m < R := by dsimp [m, R]; linarith
  have mn : 0 ≤ m := by dsimp [m, R]; linarith
  have cc : c ∈ Set.Icc 0 U := ⟨(le_min (rn.trans ru) mn).trans (le_max_right ..),
    max_le lu (min_le_left ..)⟩
  have cr : c < R := max_lt lr ((min_le_right ..).trans_lt mr)
  have lc : L ≤ c := le_max_left ..
  let q := fun x : ℝ => x * (R - x)
  have inside x (lx : L ≤ x) (xr : x ≤ R) : revenue t r x * (2 * t)=q x := by
    dsimp [revenue, q]
    rw [div_mul_cancel₀ _ (by positivity), min_eq_right (by dsimp [L] at lx; linarith),
      max_eq_right (by dsimp [R] at xr; linarith)]; dsimp [R]; ring
  have best x (lx : L ≤ x) (xu : x ≤ U) (different : x ≠ c) : q x < q c := by
    have e : q c - q x=(c - x) * (2 * m - c - x) := by dsimp [q, m]; ring
    rcases lt_or_gt_of_ne different with lt|gt
    · have h : c ≤ m := by dsimp [c] at lt ⊢; grind
      nlinarith only [e, mul_pos (sub_pos.mpr lt) (by linarith : 0 < 2 * m - c - x)]
    · have h : m ≤ c := by dsimp [c] at *; grind
      nlinarith only [e, mul_pos_of_neg_of_neg (sub_neg.mpr gt) (by linarith : 2 * m - c - x < 0)]
  refine ⟨cc, ?_⟩; intro x legal; by_cases same : x=c
  · rw [same]; simp
  obtain ⟨xn, xu⟩ := legal
  have d := inside c lc cr.le
  have strict : revenue t r x < revenue t r c := by
    rcases lt_or_ge x L with low|above
    · have atL := inside L le_rfl lr.le
      have val : revenue t r x * (2 * t)=x * (2 * t) := by
        dsimp [revenue]
        rw [div_mul_cancel₀ _ (by positivity), min_eq_left (by dsimp [L] at low; linarith),
          max_eq_right (by positivity)]
      have ge : q L ≤ q c := by
        rcases eq_or_ne L c with e|e
        · rw [e]
        · exact (best L le_rfl lu e).le
      have prod : x * (2 * t) < L * (2 * t) := mul_lt_mul_of_pos_right low (by positivity)
      have e : q L=L * (2 * t) := by dsimp [q, L, R]; ring
      exact (mul_lt_mul_iff_left₀ (show 0 < 2 * t by positivity)).mp (by linarith)
    · rcases le_or_gt x R with xr|large
      · have v := inside x above xr
        exact (mul_lt_mul_iff_left₀ (show 0 < 2 * t by positivity)).mp
          (by linarith [best x above xu same])
      · have rx : revenue t r x=0 := by
          dsimp [revenue]
          rw [max_eq_left ((min_le_right ..).trans (by dsimp [R] at large; linarith))]; ring
        have pu : 0 < U := by dsimp [R] at large; linarith
        have pm : 0 < m := by dsimp [m, R]; linarith
        have pos : 0 < c := (lt_min pu pm).trans_le (le_max_right ..)
        have h : 0 < q c := mul_pos pos (sub_pos.mpr cr); rw [rx]
        exact pos_of_mul_pos_left
          (by linarith only [d, h] : 0 < revenue t r c * (2 * t)) (by positivity)
  exact ⟨strict.le, by grind⟩

/-- **Unique capped equilibrium and best-response markup.** Assume a positive transport cost
$t>0$ and a nonnegative cap $U$. Both shops choose markups in $[0,U]$ above a common
marginal cost. For each rival markup $r$ in that interval, the unique revenue-maximising
markup is $\max(r-t,\min(U,(r+t)/2))$. When this maximum is $r-t$, the shop serves the
whole street up to a set of mass zero. The unique pair of mutual best responses is
$(\min(U,t),\min(U,t))$.
This includes $U=0$ and $U=t$. Rival markups may be arbitrarily large as $U$ varies,
but never exceed the cap in a fixed game.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 2.12, p. 51, gives a location contest.
The price responses and equilibrium with fixed locations and capped prices are proved here. -/
theorem equilibrium (t U : ℝ) (travel : 0 < t) (cap : 0 ≤ U) :
    let B := fun r => max (r - t) (min U ((r + t) / 2))
    let best := fun r x => x ∈ Set.Icc 0 U ∧ ∀ y ∈ Set.Icc 0 U, revenue t r y ≤ revenue t r x
    (∀ r ∈ Set.Icc 0 U, ∀ x, best r x ↔ x=B r) ∧
      (∀ x y, best y x ∧ best x y ↔ x=min U t ∧ y=min U t) := by
  intro B best
  have opt r (h : r ∈ Set.Icc 0 U) x : best r x ↔ x=B r := by
    obtain ⟨cc, all⟩ := response t r U travel h; constructor
    · rintro ⟨fx, ok⟩; exact (all x fx).2.mp (le_antisymm (all x fx).1 (ok _ cc))
    · rintro rfl; exact ⟨cc, fun y fy => (all y fy).1⟩
  have mono : Monotone B := by
    intro x y xy; exact max_le_max (by linarith) (min_le_min_left _ (by linarith))
  have fixed x (h : x ∈ Set.Icc 0 U) : x=B x ↔ x=min U t := by
    dsimp [B]; obtain ⟨lo, hi⟩ := h; simp only [max_def, min_def]; split_ifs <;> grind
  refine ⟨opt, ?_⟩; intro x y; constructor
  · rintro ⟨hx, hy⟩; have a := (opt y hy.1 x).1 hx; have b := (opt x hx.1 y).1 hy
    have e : x=y := by
      rcases lt_trichotomy x y with z|z|z
      · linarith [mono z.le]
      · exact z
      · linarith [mono z.le]
    rw [← e] at a ⊢; have z := (fixed x hx.1).1 a; exact ⟨z, z⟩
  · rintro ⟨rfl, rfl⟩; have z : min U t ∈ Set.Icc 0 U := ⟨le_min cap travel.le, min_le_left ..⟩
    have b := (opt _ z _).2 ((fixed _ z).2 rfl); exact ⟨b, b⟩

end MathlibExt.GameTheory.EndpointShopPriceCap
