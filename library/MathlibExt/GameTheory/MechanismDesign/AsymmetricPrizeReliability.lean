/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Reliability versus aggregate effort under a shared success prize -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AsymmetricPrizeReliability

/-- **Net return to a contributor choosing its probability of success.** Either success
delivers the project. A sole successful contributor collects one, and on simultaneous
success the two agents divide that same prize in shares $s$ and $1-s$. The successes
are independent at the selected probabilities. Effort $x∈[0,1]$ costs $cx^2/2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, concerns joint work
where either participant can deliver the benefit. The success prize is defined here. -/
def net (c s x y : ℝ) := x * ((1 - y) + s * y) - c * x ^ 2 / 2

/-- **The equal prize split uniquely maximizes effort but can strictly reduce reliability.**
Assume $1<c<3/2$. For each division of the joint prize the simultaneous effort choices
have a unique equilibrium. Equal division uniquely maximizes the sum of the two success
probabilities. The chance of at least one success instead attains its maximum exactly
at the two distinct shares $1/2±\sqrt{1/4-(c-1)^2}$. At both, less total effort buys
higher reliability than at equality, even though neither contributor has a cost advantage.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.2, p. 94, discusses a joint task.
The conflict between the two design objectives is proved here. -/
theorem design (c : ℝ) (cost : c ∈ Set.Ioo 1 (3 / 2)) :
    let I := Set.Icc (0 : ℝ) 1; let L := fun s : ℝ => s * (1 - s)
    let X := fun s : ℝ => (c - 1 + s) / (c ^ 2 - L s); let Y := fun s => X (1 - s)
    let E := fun s => X s + Y s; let R := fun s => E s - X s * Y s
    let best := fun s x y => x ∈ I ∧ ∀ z ∈ I, net c s z y≤net c s x y
    let h := Real.sqrt (1 / 4 - (c - 1) ^ 2); let a := 1 / 2 - h; let b := 1 / 2 + h
    (∀ s ∈ I,∀ x y, (best s x y ∧ best (1 - s) y x) ↔ x=X s ∧ y=Y s) ∧
      a ∈ I ∧ b ∈ I ∧ a<1 / 2 ∧ 1 / 2<b ∧
      ∀ s ∈ I, (E s≤E (1 / 2) ∧ (E s=E (1 / 2) ↔ s=1 / 2)) ∧
        R s≤c / (2 * c - 1) ∧ (R s=c / (2 * c - 1) ↔ s=a ∨ s=b) := by
  intro I L X Y E R best h a b
  have cp : 0<c := by linarith only [cost.1]
  have top : 0<2 * c - 1 := by linarith only [cost.1]
  have facts s (ss : s ∈ I) : 0≤L s ∧ L s≤1 / 4 := by
    dsimp [L]
    exact ⟨mul_nonneg ss.1 (sub_nonneg.mpr ss.2), by nlinarith only [sq_nonneg (s - 1 / 2)]⟩
  have den s (ss : s ∈ I) : 0<c ^ 2 - L s := by
    nlinarith only [(facts _ ss).2, mul_pos (sub_pos.mpr cost.1) (show 0<c + 1 by positivity)]
  have comp s (ss : s ∈ I) : 1 - s ∈ I := ⟨by linarith only [ss.2], by linarith only [ss.1]⟩
  have sy s : L (1 - s)=L s := by dsimp [L]; ring
  have formulas s (ss : s ∈ I) : c * X s + (1 - s) * Y s=1 ∧ c * Y s + s * X s=1 := by
    dsimp only [Y, X]; rw [sy]; have nz := (den _ ss).ne'; dsimp [L] at nz ⊢
    constructor <;> field_simp <;> ring
  have xi s (ss : s ∈ I) : X s ∈ I := by
    refine ⟨div_nonneg (by linarith only [cost.1, ss.1]) (den _ ss).le,
      (div_le_one (den _ ss)).2 ?_⟩
    dsimp [L]; nlinarith only [sq_nonneg (s - 1), mul_nonneg cp.le (sub_nonneg.mpr cost.1.le)]
  have br s y (ss : s ∈ I) (yy : y ∈ I) x : best s x y ↔ c * x + (1 - s) * y=1 := by
    let z := (1 - (1 - s) * y) / c; have id : z * c=1 - (1 - s) * y := div_mul_cancel₀ _ cp.ne'
    have nn := mul_nonneg (comp s ss).1 yy.1
    have upper : (1 - s) * y≤1 := by
      linarith only [mul_le_mul_of_nonneg_right (comp s ss).2 yy.1, yy.2]
    have zz : z ∈ I := ⟨div_nonneg (by linarith only [upper]) cp.le,
      (div_le_one cp).2 (by linarith only [cost.1, nn])⟩
    have gap t : net c s z y - net c s t y=c * (t - z) ^ 2 / 2 := by
      dsimp [net]; linear_combination (t - z) * id
    constructor
    · intro w; have eq : x=z := by
        by_contra ne
        nlinarith only [w.2 _ zz, gap x, mul_pos cp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      rw [eq]; linarith only [id]
    · intro e; have eq : x=z := by apply mul_right_cancel₀ cp.ne'; linarith only [id, e]
      subst x; exact ⟨zz, fun t _ => by
        nlinarith only [gap t, mul_nonneg cp.le (sq_nonneg (t - z))]⟩
  have rad : 0<1 / 4 - (c - 1) ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr cost.2) (show 0<c - 1 / 2 by linarith only [cost.1])]
  have hh : h ^ 2=1 / 4 - (c - 1) ^ 2 := Real.sq_sqrt rad.le
  have hp : 0<h := Real.sqrt_pos.mpr rad
  have lim : h<1 / 2 := by
    nlinarith only [hh, hp, sq_pos_of_ne_zero (sub_ne_zero.mpr cost.1.ne'), sq_nonneg (h - 1 / 2)]
  refine ⟨?_,⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩,
    ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩,
    by dsimp [a]; linarith, by dsimp [b]; linarith, ?_⟩
  · intro s ss x y; obtain ⟨A, B⟩ := formulas s ss; constructor
    · rintro ⟨u, v⟩; have p := (br s y ss v.1 x).1 u; have q := (br (1 - s) x (comp _ ss) u.1 y).1 v
      have nz := (den _ ss).ne'; dsimp [L] at nz
      constructor <;> apply mul_right_cancel₀ nz
      · linear_combination c * p - (1 - s) * q - c * A + (1 - s) * B
      · linear_combination c * q - s * p - c * B + s * A
    · rintro ⟨rfl, rfl⟩; exact ⟨(br s _ ss (xi _ (comp _ ss)) _).2 A,
        (br _ _ (comp _ ss) (xi _ ss) _).2 (by linarith only [B])⟩
  · intro s ss; have ds := den s ss
    have output u (ui : u ∈ I) : E u=(2 * c - 1) / (c ^ 2 - L u) := by
      dsimp only [E, X, Y]; rw [sy,← add_div]; congr 1; ring
    have half : (1 / 2 : ℝ) ∈ I := by constructor <;> norm_num
    have eg := output s ss; have eh := output _ half
    have effort : E s≤E (1 / 2) ∧ (E s=E (1 / 2) ↔ s=1 / 2) := by
      rw [eg, eh]; have dh := den _ half
      rw [div_le_div_iff₀ ds dh, div_eq_div_iff ds.ne' dh.ne', mul_le_mul_iff_right₀ top,
        mul_right_inj' top.ne']; dsimp [L]; constructor
      · nlinarith only [sq_nonneg (s - 1 / 2)]
      · constructor
        · intro e; by_contra ne; nlinarith only [e, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
        · rintro rfl; rfl
    have diff : (c / (2 * c - 1) - R s) * ((2 * c - 1) * (c ^ 2 - L s) ^ 2)=
        c * (L s - (c - 1) ^ 2) ^ 2 := by
      rw [sub_mul,← mul_assoc, div_mul_cancel₀ _ top.ne']
      dsimp only [R, Y, X]; rw [eg, sy]; dsimp [L] at ds ⊢; field_simp; ring
    have weight := mul_pos top (sq_pos_of_pos ds)
    have equal : R s=c / (2 * c - 1) ↔ L s=(c - 1) ^ 2 := by
      constructor
      · intro e; rw [e, sub_self, zero_mul] at diff; by_contra ne
        nlinarith only [diff, mul_pos cp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · intro e; have z : L s - (c - 1) ^ 2=0 := sub_eq_zero.mpr e
        rw [z, zero_pow (by decide), mul_zero] at diff
        exact (sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right weight.ne')).symm
    refine ⟨effort, ?_, ?_⟩
    · apply le_of_sub_nonneg
      apply nonneg_of_mul_nonneg_left (b := (2 * c - 1) * (c ^ 2 - L s) ^ 2) _ weight
      rw [diff]; positivity
    · rw [equal]; dsimp [L, a, b]; constructor
      · intro e; have z : (s - (1 / 2 - h)) * (s - (1 / 2 + h))=0 := by linarith only [e, hh]
        rcases mul_eq_zero.mp z with l|l
        · exact Or.inl (sub_eq_zero.mp l)
        · exact Or.inr (sub_eq_zero.mp l)
      · rintro (rfl|rfl) <;> linarith only [hh]

end MathlibExt.GameTheory.AsymmetricPrizeReliability
