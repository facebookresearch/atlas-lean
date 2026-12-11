/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Ordering high and low rewards inside a discounted period -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PeriodicDiscountOrder

/-- **Discounted reward in one pass through a binary word.** Entries are read in order.
A high entry pays one and a low entry zero. With discount $0≤d<1$, multiply each successive
reward by one more power of $d$; the empty word has value zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, evaluates repeated play using a
discount factor. The binary period and one-pass notation are defined here. -/
def block (d : ℝ) : List Bool → ℝ
  | [] => 0
  | x::w => (if x then 1 else 0) + d * block d w

private theorem join (d : ℝ) (a b : List Bool) :
    block d (a++b) = block d a + d ^ a.length * block d b := by
  induction a with
  | nil => simp [block]
  | cons i a ih => simp only [List.cons_append, block, ih, List.length_cons, pow_succ]; ring

private theorem trues (d : ℝ) (k : ℕ) : (1 - d) * block d (List.replicate k true) = 1 - d ^ k := by
  induction k with
  | zero => simp [block]
  | succ k ih => rw [List.replicate_succ, block, pow_succ]; dsimp; linear_combination d * ih

/-- **All arrangements lie between the late and early blocks.** Fix $0≤d<1$ and any finite
binary reward word. If it has $k$ ones and $m$ zeros, its one-pass value after multiplying by
$1-d$ is between $d^m(1-d^k)$ and $1-d^k$. On words of the given composition both endpoints
are realized by putting all the zeros first or all the ones first, respectively. This holds
also for periods using only one reward level.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, introduces discounted repeated
play. These sharp ordering bounds for binary periods are proved here. -/
theorem ordering (d : ℝ) (hd : 0 ≤ d) (h1 : d < 1) (w : List Bool) :
    let k := w.count true; let m := w.count false
    (1 - d) * block d w ∈ Set.Icc (d ^ m * (1 - d ^ k)) (1 - d ^ k) ∧
      (1 - d) * block d (List.replicate m false++List.replicate k true) = d ^ m * (1 - d ^ k) ∧
      (1 - d) * block d (List.replicate k true++List.replicate m false) = 1 - d ^ k := by
  intro k m
  have lowerUpper (v : List Bool) : (1 - d) * block d v ∈ Set.Icc
      (d ^ (v.count false) * (1 - d ^ (v.count true))) (1 - d ^ (v.count true)) := by
    induction v with
    | nil => simp [block]
    | cons x v ih =>
      have a := mul_le_mul_of_nonneg_left ih.1 hd; have b := mul_le_mul_of_nonneg_left ih.2 hd
      cases x
      · simp only [List.count_cons_self, ne_eq, Bool.false_eq_true, not_false_eq_true,
          List.count_cons_of_ne, Set.mem_Icc]
        have pos : 0 ≤ (1 - d) * (1 - d ^ (v.count true)) :=
          mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr (pow_le_one₀ hd h1.le))
        constructor <;> simp [block, pow_succ] <;> nlinarith
      · simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, List.count_cons_of_ne,
          List.count_cons_self, Set.mem_Icc]
        have pos : 0 ≤ (1 - d) * (1 - d ^ (v.count false)) :=
          mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr (pow_le_one₀ hd h1.le))
        constructor <;> simp [block, pow_succ] <;> nlinarith
  have zs (j : ℕ) : block d (List.replicate j false)=0 := by
    induction j with | zero => rfl | succ j ih => simp [List.replicate_succ, block, ih]
  refine ⟨lowerUpper w, ?_, ?_⟩
  · rw [join, zs, List.length_replicate, zero_add,← trues d k]; ring
  · rw [join, zs, mul_zero, add_zero, trues]

/-- **Range of normalized discounted values for a recurring period.** Let $w$ be nonempty
with $k$ ones and $m$ zeros. Its normalized continuation value is the unique solution of
$V=(1-d)B+d^{|w|}V$, where $B$ is the one-pass value and $0≤d<1$. Over permutations of
this period the gap between the extremal normalized values is exactly
$(1-d^m)(1-d^k)/(1-d^{|w|})$. In particular using the same average payoff does not in
general imply the same discounted value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, uses discounted rewards. The
period recursion and the exact attainable gap for a fixed composition are proved here. -/
theorem recurring (d : ℝ) (hd : 0 ≤ d) (h1 : d < 1) (w : List Bool) (ne : w ≠ []) :
    let k := w.count true; let m := w.count false; let D := 1 - d ^ w.length
    let V := fun v => (1 - d) * block d v / D
    (∀ z : ℝ, z=(1 - d) * block d w + d ^ w.length * z ↔ z=V w) ∧
      V w ∈ Set.Icc (d ^ m * (1 - d ^ k) / D) ((1 - d ^ k) / D) ∧
      V (List.replicate k true++List.replicate m false)-
          V (List.replicate m false++List.replicate k true) =
        (1 - d ^ m) * (1 - d ^ k) / D := by
  intro k m D V; have pos : 0 < D := sub_pos.mpr (pow_lt_one₀ hd h1 (by simpa using ne))
  obtain ⟨b, l, u⟩ := ordering d hd h1 w
  refine ⟨?_,⟨(div_le_div_iff_of_pos_right pos).2 b.1, (div_le_div_iff_of_pos_right pos).2 b.2⟩, ?_⟩
  · intro z; change _ ↔ z = _ / D; rw [eq_div_iff pos.ne']
    dsimp [D]; constructor <;> intro h <;> linarith
  · dsimp only [V]; rw [u, l,← sub_div]; ring

end MathlibExt.GameTheory.PeriodicDiscountOrder
