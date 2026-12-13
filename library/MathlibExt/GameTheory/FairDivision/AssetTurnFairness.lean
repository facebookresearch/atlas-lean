/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The sharp disparity forced by uninterrupted turns with an indivisible asset -/

@[expose] public section
namespace MathlibExt.GameTheory.AssetTurnFairness

/-- **Discounted continuation disparity after a block of identical assignments.**
Each date gives the entire use of an asset to one of two people. Encode the advantage
in use by plus one for the first and minus one for the second. With discount $0<d<1$,
the current use has weight $1-d$. The function prepends $k$ turns of the indicated
owner to a known signed continuation disparity $z$. At zero turns it leaves $z$ alone.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.1, p. 130, concerns repeated
actions. The deterministic assignment and discounted fairness measure are defined here. -/
def block (d : ℝ) (b : Bool) (z : ℝ) : ℕ → ℝ
  | 0 => z
  | j + 1 => (if b then 1 - d else -(1 - d)) + d * block d b z j

/-- **The length of a protected run prices the best possible continuation fairness.**
If at least $k>0$ consecutive uses must go to one person, no schedule keeps the absolute
discounted disparity at every date below $(1-d^k)/(1+d^k)$. This bound is attainable
for both people in turn: alternate blocks of length $k$. The cycle certificate gives
every within-block continuation with $j$ turns remaining; at $j=0$ the opposite full
block begins. At the start of each full block the bound is attained with opposite signs.
The lower bound holds for arbitrary past and future assignments, not just periodic ones.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.1, p. 130, describes repeated
play. The run-length obstruction and the fair block schedule are proved here. -/
theorem turns (d : ℝ) (disc : d ∈ Set.Ioo 0 1) (k : ℕ) (run : 0 < k) :
    let M := (1 - d ^ k) / (1 + d ^ k)
    0<M ∧ (∀ (use : ℕ → Bool) (v : ℕ → ℝ) e n b,
      (∀ t, v t=(if use t then 1 - d else -(1 - d)) + d * v (t + 1)) → (∀ t,|v t|≤e) →
      (∀ i<k, use (n + i)=b) → M≤e) ∧
      ∃ v : Bool → ℕ → ℝ, (∀ b, v b 0=v (!b) k) ∧
        (∀ b j, j<k → v b (j + 1)=(if b then 1 - d else -(1 - d)) + d * v b j) ∧
        (∀ b j, j≤k → |v b j|≤M) ∧ v true k=M ∧ v false k= -M := by
  intro M
  have dp := disc.1; have pw := pow_pos dp k
  have below := pow_lt_one₀ dp.le disc.2 run.ne'
  have den : 0<1 + d ^ k := by positivity
  have mp : 0<M := div_pos (sub_pos.mpr below) den
  have id : M * (1 + d ^ k)=1 - d ^ k := div_mul_cancel₀ _ den.ne'
  have form b z j : block d b z j=(if b then 1 - d ^ j else -(1 - d ^ j)) + d ^ j * z := by
    induction j with
    | zero => cases b <;> simp [block]
    | succ j ih => rw [block, ih, pow_succ]; cases b <;> simp only [Bool.false_eq_true, ite_false,
        ite_true] <;> ring
  refine ⟨mp, ?_, ?_⟩
  · intro use v e n b recurs bound streak
    have unroll j t (h : ∀ i<j, use (t + i)=b) : v t=block d b (v (t + j)) j := by
      induction j generalizing t with
      | zero => simp [block]
      | succ j ih =>
        have first := h 0 (by omega); rw [Nat.add_zero] at first
        have tail := ih (t + 1) (fun i hi => by
          rw [show t + 1 + i=t + (i + 1) by omega]; exact h _ (by omega))
        rw [block, recurs t, first, tail, show t + 1 + j=t + (j + 1) by omega]
    have g := unroll k n streak; rw [form] at g
    have u := abs_le.mp (bound n); have v' := abs_le.mp (bound (n + k))
    apply le_of_mul_le_mul_right (a := 1 + d ^ k) _ den
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at g <;>
      nlinarith only [id, g, u.1, u.2, mul_le_mul_of_nonneg_left v'.1 pw.le,
        mul_le_mul_of_nonneg_left v'.2 pw.le]
  · let v := fun (b : Bool) (j : ℕ) => block d b (if b then -M else M) j
    have full : v true k=M ∧ v false k= -M := by
      dsimp only [v]; rw [form, form]; norm_num; constructor <;> linarith only [id]
    refine ⟨v, ?_, fun b j _ => rfl, ?_, full⟩
    · intro b; cases b <;> simp [v, block] at full ⊢ <;> grind
    · intro b j le; have hi := pow_le_one₀ dp.le disc.2.le (n := j)
      have lo := pow_le_pow_of_le_one dp.le disc.2.le le
      have factor : 0≤1 + M := by linarith only [mp]
      dsimp only [v]; rw [form]; cases b <;> apply abs_le.mpr <;>
        simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        constructor <;> nlinarith only [id, mul_le_mul_of_nonneg_left hi factor,
          mul_le_mul_of_nonneg_left lo factor]

end MathlibExt.GameTheory.AssetTurnFairness
