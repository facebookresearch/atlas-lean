/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Paying solo entrants and full teams -/

@[expose] public section
namespace MathlibExt.GameTheory.SoloTeamEntryDesign

/-- **Net gain from entering against two independent rivals.** Staying out pays
zero and entering costs one. A lone entrant is paid $A$, each member of a full
three-person team is paid $B$, and two entrants receive nothing. If the other two
enter independently with probabilities $x,y$, only double absence and double
presence generate prize income. Prizes are per entrant, not split from a fixed purse.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, compares mixed
choices. The incomplete-team and solo rewards are specified here. -/
def gain (A B x y : ℝ) := A * (1 - x) * (1 - y) + B * x * y - 1

/-- **Two interior entry targets identify the prizes and rule out asymmetric full mixing.**
Prescribe $0<l<h<1$ for three independent entrants. There is exactly one pair of
real prizes for which both common entry probabilities make participating and staying
out equally attractive. Writing $d=l+h-2lh$, the solo prize is $(l+h)/d$ and the
full-team prize per entrant is $(2-l-h)/d$; both exceed the unit entry cost. With
these prizes every fully mixed equilibrium has all three entry probabilities equal,
either all $l$ or all $h$. A pure profile is an equilibrium exactly when one or three
enter: the entrants must not gain from leaving and the others must not gain from
joining. Partially mixed profiles are not classified.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, concerns mutual
best responses. Identification and exclusion of other full-support profiles are derived here. -/
theorem prizes (l h : ℝ) (inside : 0 < l ∧ l < h ∧ h < 1) :
    let d := l + h - 2 * l * h; let A := (l + h) / d; let B := (2 - l - h) / d
    (∀ a b : ℝ, gain a b l l=0 ∧ gain a b h h=0 ↔ a=A ∧ b=B) ∧ 1<A ∧ 1<B ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,∀ y ∈ Set.Ioo (0 : ℝ) 1,∀ z ∈ Set.Ioo (0 : ℝ) 1,
        (gain A B y z=0 ∧ gain A B x z=0 ∧ gain A B x y=0 ↔
          (x=l ∧ y=l ∧ z=l) ∨ (x=h ∧ y=h ∧ z=h))) ∧
      ∀ k : ℕ, k≤3 → let pay := fun j : ℕ => (if j=1 then A else if j=3 then B else 0) - 1
        ((0<k → 0≤pay k) ∧ (k<3 → pay (k + 1)≤0) ↔ k=1 ∨ k=3) := by
  intro d A B
  have lp := inside.1; have hp := lp.trans inside.2.1; have ln := inside.2.1.trans inside.2.2
  have dp : 0<d := by
    have u := mul_pos lp (sub_pos.mpr inside.2.2); have v := mul_pos hp (sub_pos.mpr ln)
    dsimp [d]; nlinarith only [u, v]
  have Ad : A * d=l + h := div_mul_cancel₀ _ dp.ne'
  have Bd : B * d=2 - l - h := div_mul_cancel₀ _ dp.ne'
  have W x y : gain A B x y * d=(l + h) * (1 - x - y) + 2 * x * y - d := by
    dsimp [gain]; linear_combination (1 - x) * (1 - y) * Ad + x * y * Bd
  have diag x : gain A B x x * d=2 * (x - l) * (x - h) := by rw [W]; dsimp [d]; ring
  have root x : gain A B x x=0 ↔ x=l ∨ x=h := by
    have eq := diag x; constructor
    · intro z; rw [z, zero_mul] at eq; rcases mul_eq_zero.mp eq.symm with v|v
      · left; rcases mul_eq_zero.mp v with e|e <;> linarith
      · right; linarith
    · rintro (rfl|rfl) <;> apply (mul_eq_zero.mp _).resolve_right dp.ne' <;> nlinarith only [eq]
  have ax : 1<A := (lt_div_iff₀ dp).2 (by dsimp [d]; nlinarith only [mul_pos lp hp])
  have bx : 1<B := (lt_div_iff₀ dp).2 (by
    dsimp [d]; nlinarith only [mul_pos (sub_pos.mpr ln) (sub_pos.mpr inside.2.2)])
  refine ⟨?_, ax, bx, ?_, ?_⟩
  · intro a b; constructor
    · rintro ⟨gl, gh⟩; dsimp [gain] at gl gh
      have slope : (h - l) * ((a + b) * (h + l) - 2 * a)=0 := by nlinarith only [gl, gh]
      have s := (mul_eq_zero.mp slope).resolve_left (sub_ne_zero.mpr inside.2.1.ne')
      have eq : (a + b) * d=2 := by dsimp [d]; linear_combination (1 - 2 * l) * s + 2 * gl
      constructor <;> apply (mul_left_inj' dp.ne').mp
      · rw [Ad]; linear_combination (l + h) / 2 * eq - d / 2 * s
      · rw [Bd]; linear_combination (1 - (l + h) / 2) * eq + d / 2 * s
    · rintro ⟨rfl, rfl⟩; exact ⟨(root l).2 (Or.inl rfl), (root h).2 (Or.inr rfl)⟩
  · intro x _ y _ z _; constructor
    · rintro ⟨u, v, w⟩
      have pair i j k (a : gain A B i k=0) (b : gain A B j k=0) : i=j := by
        have i0 := W i k; have j0 := W j k; rw [a, zero_mul] at i0; rw [b, zero_mul] at j0
        have mul : (i - j) * (2 * k - (l + h))=0 := by nlinarith only [i0, j0]
        rcases mul_eq_zero.mp mul with eq|eq
        · exact sub_eq_zero.mp eq
        · exfalso; have atMid : (h - l) ^ 2=0 := by
            dsimp [d] at i0; linear_combination (2 * i - l - h) * eq + 2 * i0
          nlinarith only [atMid, sq_pos_of_pos (sub_pos.mpr inside.2.1)]
      have xy := pair _ _ _ v u; subst y
      have swap : gain A B z x=0 := by simpa [gain, mul_comm, mul_left_comm, mul_assoc] using v
      have zx := pair _ _ _ swap w; subst z
      rcases (root x).1 w with e|e <;> simp [e]
    · rintro (⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩) <;> simp [root]
  · intro k hk p; interval_cases k <;> simp [p] <;> linarith

end MathlibExt.GameTheory.SoloTeamEntryDesign
