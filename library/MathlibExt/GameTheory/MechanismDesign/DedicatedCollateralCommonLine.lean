/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A transferable collateral line behind two dedicated deposits -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DedicatedCollateralCommonLine

/-- **Call on a common credit line after using two dedicated deposits.** In a public
state the accounts need $a,b$ respectively. Deposit $x$ is available only to the
first account and $y$ only to the second. The common line can meet both remaining
shortfalls after the state is known. Unused dedicated collateral cannot be moved.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
choices. The collateral and call rules are specified here. -/
def call (a b x y : ℝ) := max 0 (a - x) + max 0 (b - y)

/-- **The gap between separate peaks and the joint peak prices transferable collateral.**
Take nonnegative state calls with attained largest amounts $A,B$ and attained
largest total $C$. Each unit of dedicated collateral costs one; each unit of line
capacity costs $w>0$. Write $D=A+B-C$. At $1<w<2$ the unique cheapest arrangement
posts $A-D,B-D$ and buys exactly $D$ of line. Below one the whole joint peak is
financed by the line, and above two only dedicated deposits are used. At one every
feasible arrangement with total face value $C$ is cheapest; at two both individual
peak constraints must bind. These statements include coincident peaks and zero calls.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the choice
comparison. The financing regimes and their equality cases are derived here. -/
theorem finance {I : Type*} (a b : I → ℝ) (i j k : I) (w : ℝ) (price : 0 < w)
    (nn : ∀ z, 0 ≤ a z ∧ 0 ≤ b z) (ma : ∀ z, a z ≤ a i) (mb : ∀ z, b z ≤ b j)
    (mc : ∀ z, a z + b z ≤ a k + b k) :
    let A := a i; let B := b j; let C := a k + b k; let D := A + B - C
    let good := fun x y h => 0≤x ∧ 0≤y ∧ 0≤h ∧ ∀ z, call (a z) (b z) x y≤h
    let bill := fun x y h : ℝ => x + y + w * h
    let least := if w≤1 then w * C else if w≤2 then C + (w - 1) * D else A + B
    IsLeast {v | ∃ x y h, good x y h ∧ v=bill x y h} least ∧
      ∀ x y h, good x y h → (bill x y h=least ↔
        (w≤1 ∧ x + y + h=C ∧ (w=1 ∨ x + y=0)) ∨
        (1<w ∧ w<2 ∧ x=A - D ∧ y=B - D ∧ h=D) ∨
        (2≤w ∧ x + h=A ∧ y + h=B ∧ (w=2 ∨ h=0))) := by
  intro A B C D good bill least
  have an := (nn i).1; have bn := (nn j).2
  have la : A≤C := by dsimp [A, C]; linarith only [mc i, (nn i).2]
  have lb : B≤C := by dsimp [B, C]; linarith only [mc j, (nn j).1]
  have dn : 0≤D := by dsimp [D, A, B, C]; linarith only [ma k, mb k]
  have dd : D=A + B - C := rfl
  have cert x y h : good x y h ↔ 0≤x ∧ 0≤y ∧ 0≤h ∧ A≤x + h ∧ B≤y + h ∧ C≤x + y + h := by
    constructor
    · rintro ⟨xn, yn, hn, safe⟩; have one := safe i; have two := safe j; have three := safe k
      dsimp [call, A, B, C] at one two three ⊢
      exact ⟨xn, yn, hn,
        by linarith only [one, le_max_right (0 : ℝ) (a i - x), le_max_left (0 : ℝ) (b i - y)],
        by linarith only [two, le_max_left (0 : ℝ) (a j - x), le_max_right (0 : ℝ) (b j - y)],
        by linarith only [three, le_max_right (0 : ℝ) (a k - x), le_max_right (0 : ℝ) (b k - y)]⟩
    · rintro ⟨xn, yn, hn, f, g, s⟩; refine ⟨xn, yn, hn, ?_⟩; intro z
      dsimp [A, B, C] at f g s; simp only [call, max_def]; split_ifs <;> linarith [ma z, mb z, mc z]
  have feasible : ∃ x y h, good x y h ∧ least=bill x y h := by
    dsimp only [least, bill]; split_ifs with low mid
    · refine ⟨0, 0, C, (cert ..).2
        ⟨le_rfl, le_rfl, by linarith [an], by linarith, by linarith, by linarith⟩, by ring⟩
    · refine ⟨A - D, B - D, D, (cert ..).2
        ⟨by linarith, by linarith, dn, by linarith, by linarith, by linarith⟩, ?_⟩
      dsimp [D]; ring
    · exact ⟨A, B, 0, (cert ..).2 ⟨an, bn, le_rfl, by linarith, by linarith, by linarith⟩, by ring⟩
  have compare x y h (ok : good x y h) : least≤bill x y h ∧ (bill x y h=least ↔
      (w≤1 ∧ x + y + h=C ∧ (w=1 ∨ x + y=0)) ∨ (1<w ∧ w<2 ∧ x=A - D ∧ y=B - D ∧ h=D) ∨
      (2≤w ∧ x + h=A ∧ y + h=B ∧ (w=2 ∨ h=0))) := by
    obtain ⟨xn, yn, hn, f, g, s⟩ := (cert ..).1 ok
    let u := x + h - A; let v := y + h - B; let t := x + y + h - C
    have un : 0≤u := by dsimp [u]; linarith only [f]
    have vn : 0≤v := by dsimp [v]; linarith only [g]
    have tn : 0≤t := by dsimp [t]; linarith only [s]
    by_cases low : w≤1
    · have l : bill x y h - least=(1 - w) * (x + y) + w * t := by
        dsimp [bill, least, t]; rw [ite_eq_left low]; ring
      have a₁ := mul_nonneg (sub_nonneg.mpr low) (add_nonneg xn yn)
      have a₂ := mul_nonneg price.le tn
      refine ⟨by linarith only [l, a₁, a₂], ?_, ?_⟩
      · intro e; have et : t=0 := by
          by_contra ne
          nlinarith only [l, a₁, e, mul_pos price (lt_of_le_of_ne tn (Ne.symm ne))]
        have ea : (1 - w) * (x + y)=0 := by linarith only [l, e, congrArg (w*·) et]
        refine Or.inl ⟨low, by dsimp [t] at et; linarith only [et], ?_⟩
        rcases mul_eq_zero.mp ea with h | h
        · exact Or.inl (by linarith only [h])
        · exact Or.inr h
      · rintro (⟨_, e, z⟩|⟨h, _⟩|⟨h, _⟩)
        · have et : t=0 := by dsimp [t]; linarith only [e]
          rw [et, mul_zero, add_zero] at l; rcases z with a|a <;> rw [a] at l <;> linarith
        · linarith
        · linarith
    · by_cases top : 2≤w
      · have bill' : least=A + B := by
          dsimp [least]; rw [ite_eq_right low]; split_ifs with high
          · have eq : w=2 := le_antisymm high top; rw [eq]; dsimp [D]; ring
          · rfl
        have l : bill x y h - least=u + v + (w - 2) * h := by rw [bill']; dsimp [bill, u, v]; ring
        have nn := mul_nonneg (sub_nonneg.mpr top) hn
        refine ⟨by linarith only [l, un, vn, nn], ?_, ?_⟩
        · intro eq; have eu : u=0 := by linarith only [l, eq, un, vn, nn]
          have ev : v=0 := by linarith only [l, eq, un, vn, nn]
          have last : (w - 2) * h=0 := by linarith only [l, eq, eu, ev]
          refine Or.inr (Or.inr ⟨top, by dsimp [u] at eu; linarith,
            by dsimp [v] at ev; linarith, ?_⟩)
          exact (mul_eq_zero.mp last).imp (fun z => by linarith only [z]) id
        · rintro (⟨z, _⟩|⟨_, z, _⟩|⟨_, eu, ev, rest⟩)
          · linarith
          · linarith
          · have eu0 : u=0 := by dsimp [u]; linarith only [eu]
            have ev0 : v=0 := by dsimp [v]; linarith only [ev]
            have ez : (w - 2) * h=0 := by rcases rest with z|z <;> rw [z] <;> ring
            rw [eu0, ev0, ez] at l; linarith only [l]
      · have hi := lt_of_not_ge low; have lo := lt_of_not_ge top
        have l : bill x y h - least=(w - 1) * (u + v) + (2 - w) * t := by
          dsimp [bill, least, u, v, t, D]; rw [ite_eq_right low, ite_eq_left lo.le]; ring
        have a₁ := mul_nonneg (sub_nonneg.mpr hi.le) (add_nonneg un vn)
        have a₂ := mul_nonneg (sub_nonneg.mpr lo.le) tn
        refine ⟨by linarith only [l, a₁, a₂], ?_, ?_⟩
        · intro eq; have zero : u + v=0 := by
            by_contra ne
            nlinarith only [eq, l, a₂, mul_pos (sub_pos.mpr hi)
              (lt_of_le_of_ne (add_nonneg un vn) (Ne.symm ne))]
          have tz : t=0 := by
            by_contra ne
            nlinarith only [eq, l, a₁, mul_pos (sub_pos.mpr lo)
              (lt_of_le_of_ne tn (Ne.symm ne))]
          dsimp [u, v, t] at zero un vn tz
          exact Or.inr (Or.inl ⟨hi, lo, by linarith, by linarith, by linarith⟩)
        · rintro (⟨z, _⟩|⟨_, _, ex, ey, eh⟩|⟨z, _⟩)
          · linarith
          · rw [ex, ey, eh]; dsimp [bill, least, D]; rw [ite_eq_right low, ite_eq_left lo.le]; ring
          · linarith
  exact ⟨⟨feasible, fun _ ⟨x, y, h, e, eq⟩ => eq ▸ (compare _ _ _ e).1⟩,
    fun x y h e => (compare x y h e).2⟩

end MathlibExt.GameTheory.DedicatedCollateralCommonLine
