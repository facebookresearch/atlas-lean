/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Information rents from two short attendance polls -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DoubleRosterPolling

/-- **Expected pairing receipts for a policy on two roster polls.** Each desk
has two named attendees. On the left, sole attendance by name one or two has
probability $A,a$; the right probabilities are $B,b$. The desks are independent;
within a desk arbitrary dependence is allowed. When both desks send a singleton,
straight pairing pays a unit for equal names and crossed pairing for unequal names.
True means choose straight. On all other headcounts the two pairings give the same
receipt, whose unconditional contribution is $K$. On a singleton desk polling one
name identifies the name present; off that event its answer cannot affect the bill.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies independent
randomization. The roster payments and available policies are specified here. -/
def receipts (K A a B b : ℝ) (f : Bool → Bool → Bool) := K+
  (if f true true then A * B else 0) + (if f true false then 0 else A * b)+
    (if f false true then 0 else a * B) + (if f false false then a * b else 0)

/-- **The second roster poll gains a premium exactly when all singleton types occur.**
Order the two singleton masses at each desk, $0≤a≤A$ and $0≤b≤B$, with each
pair summing to at most one. Over all pairing rules with neither poll, either
single poll or both, find the four best receipts. Their cross difference is
$2ab$: this can be positive when each individual poll is useless. The left poll
has at least the right poll's standalone value exactly when $aB≥Ab$. When both
desks have equal singleton masses internally, buying both at an identical positive
price is strictly better than buying neither or just one exactly below $ab$ per poll.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the independent
draw convention. The four information values and purchase threshold are derived here. -/
theorem information (K A a B b : ℝ) (left : a ∈ Set.Icc 0 A) (right : b ∈ Set.Icc 0 B)
    (leftMass : A + a ≤ 1) (rightMass : B + b ≤ 1) :
    let u := receipts K A a B b; let V := K + A * B + a * b; let L := K + (A + a) * B
    let R := K + A * (B + b); let F := K + (A + a) * (B + b)
    IsGreatest {x | ∃ s, x=u (fun _ _ => s)} V ∧
      IsGreatest {x | ∃ f : Bool → Bool, x=u (fun i _ => f i)} L ∧
      IsGreatest {x | ∃ f : Bool → Bool, x=u (fun _ j => f j)} R ∧
      IsGreatest (Set.range u) F ∧ F - L - R + V=2 * a * b ∧
      ((0<F - L - R + V) ↔ 0<a ∧ 0<b) ∧ (R - V≤L - V ↔ A * b≤a * B) ∧
      0≤F - K ∧ F - K≤1 ∧ (A=a → B=b → ∀ c>0,
        (V<F - 2 * c ∧ L - c<F - 2 * c ∧ R - c<F - 2 * c) ↔ c<a * b) := by
  intro u V L R F
  have hA := left.1.trans left.2; have hB := right.1.trans right.2
  have aB := mul_le_mul_of_nonneg_left right.2 left.1
  have Ab := mul_le_mul_of_nonneg_right left.2 right.1
  have AB := mul_le_mul_of_nonneg_left right.2 hA
  have BA := mul_le_mul_of_nonneg_right left.2 hB
  have ab := mul_nonneg left.1 right.1; have all := mul_nonneg hA hB
  have aB' := mul_nonneg left.1 hB; have Ab' := mul_nonneg hA right.1
  have order := mul_nonneg (sub_nonneg.mpr left.2) (sub_nonneg.mpr right.2)
  have cross : F - L - R + V=2 * a * b := by dsimp [F, L, R, V]; ring
  refine ⟨⟨⟨true, by dsimp [u, receipts, V]; ring⟩, ?_⟩,⟨⟨fun i => i, ?_⟩, ?_⟩,
    ⟨⟨fun j => j, ?_⟩, ?_⟩,⟨⟨fun i j => decide (i=j), ?_⟩, ?_⟩, cross, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩; cases s <;> dsimp [u, receipts, V] <;> nlinarith only [order]
  · dsimp [u, receipts, L]; ring
  · rintro _ ⟨f, rfl⟩; by_cases e : f true=true <;> by_cases g : f false=true <;>
      simp [u, receipts, L, e, g] <;> nlinarith only [AB, aB]
  · dsimp [u, receipts, R]; ring
  · rintro _ ⟨f, rfl⟩; by_cases e : f true=true <;> by_cases g : f false=true <;>
      simp [u, receipts, R, e, g] <;> nlinarith only [Ab, BA]
  · dsimp [u, receipts, F]; ring
  · rintro _ ⟨f, rfl⟩; dsimp [u, receipts, F]; split_ifs <;> nlinarith only [all, ab, aB', Ab']
  · rw [cross]; constructor
    · intro h; constructor
      · by_contra! z; nlinarith only [h, mul_nonpos_of_nonpos_of_nonneg z right.1]
      · by_contra! z; nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos left.1 z]
    · rintro ⟨x, y⟩; positivity
  · dsimp [L, R, V]; constructor <;> intro h <;> nlinarith only [h]
  · dsimp [F]; nlinarith only [all, ab, aB', Ab']
  · dsimp [F]; have h := mul_le_mul leftMass rightMass (add_nonneg hB right.1) zero_le_one
    linarith only [h]
  · rintro rfl rfl c pos; dsimp [V, F, L, R]; constructor
    · rintro ⟨h, _, _⟩; nlinarith only [h]
    · intro low; refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [low, pos]

end MathlibExt.GameTheory.DoubleRosterPolling
