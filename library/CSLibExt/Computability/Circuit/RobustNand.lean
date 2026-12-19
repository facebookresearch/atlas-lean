/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import CSLibExt.Crypto.Protocols.ProjectiveGarbling
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith

/-!
**Robust real gates for Boolean NAND circuits.** Each gate receives two perturbed bit values.
The sum separates the three cases with a zero bit from the case with two ones. An affine
change of scale turns this gap into two disjoint tails of an activation function. In a circuit,
accuracy to one tenth is preserved on every wire, not just at the last gate.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The asymmetric tolerance bounds and their
preservation along NAND circuits are proved here.
-/

@[expose] public section

namespace Cslib.Circuits.RobustNand

/-- **Asymmetric NAND accuracy.** For each choice of two reference bits, readings at distances
at most $1/3$ on the left and $1/10$ on the right must give a result within $1/10$ of the
negated conjunction. False is represented by zero and true by one.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The asymmetric input and output tolerances
are defined here. -/
def Approximates (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ (a b : Bool) (x y : ℝ), |x - a.toNat| ≤ 1 / 3 → |y - b.toNat| ≤ 1 / 10 →
    |f x y - (!(a && b)).toNat| ≤ 1 / 10

private theorem rounded_bit_close {x r : ℝ} (hr : r < 1 / 2)
    (hx : min |x| |1 - x| ≤ r) : |x - (decide (round x = 1)).toNat| ≤ r := by
  rcases min_le_iff.mp hx with h | h
  · have bounds := abs_le.mp h
    have hz : round x = 0 := round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    simpa [hz] using h
  · have bounds := abs_le.mp h
    have ho : round x = 1 := round_eq_iff.mpr (by
      simp only [Int.cast_one, Set.mem_Ico]; constructor <;> linarith)
    simpa [ho, abs_sub_comm] using h

/-- **NAND after rounding.** Suppose a real gate satisfies the asymmetric accuracy condition.
If the smaller distance to zero or one is at most a third for $x$ and a tenth for $y$, the
output differs by at most a tenth from NAND on their nearest bits. Each bit is read by testing
whether its rounded integer equals one.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The guarantee after rounding noisy inputs is
proved here. -/
theorem Approximates.of_min_le {f : ℝ → ℝ → ℝ} (hf : Approximates f) {x y : ℝ}
    (hx : min |x| |1 - x| ≤ 1 / 3) (hy : min |y| |1 - y| ≤ 1 / 10) :
    |f x y - (!(decide (round x = 1) && decide (round y = 1))).toNat| ≤ 1 / 10 :=
  hf _ _ x y (rounded_bit_close (by norm_num) hx) (rounded_bit_close (by norm_num) hy)

-- The mixed-bit sums reach at most 43/30; the two-one sums start at 47/30.
private theorem gap (a b : Bool) {x y : ℝ} (hx : |x - a.toNat| ≤ 1 / 3)
    (hy : |y - b.toNat| ≤ 1 / 10) :
    if a && b then 15 * (3 / 2 - x - y) ≤ -1 else 1 ≤ 15 * (3 / 2 - x - y) := by
  cases a <;> cases b <;> simp [abs_le] at * <;> linarith

/-- **Exact NAND from a clipped rectifier.** Apply $t\mapsto\min(1,\max(0,t))$ to the affine
score $15(x+y-3/2)$ and subtract the result from one. Whenever the left and right readings
differ from their reference bits by at most $1/3$ and $1/10$ respectively, this returns their
NAND exactly.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Exact realization by the stated affine and
clipping operations is proved here. -/
theorem clipped_eq (a b : Bool) {x y : ℝ} (hx : |x - a.toNat| ≤ 1 / 3)
    (hy : |y - b.toNat| ≤ 1 / 10) :
    1 - min 1 (max 0 (15 * (x + y - 3 / 2))) = ((!(a && b)).toNat : ℝ) := by
  have hm := gap a b hx hy
  cases h : a && b
  · have hm : 1 ≤ 15 * (3 / 2 - x - y) := by simpa [h] using hm
    simp only [Bool.not_false, Bool.toNat_true, Nat.cast_one]
    rw [max_eq_left (by linarith : 15 * (x + y - 3 / 2) ≤ 0)]
    norm_num
  · have hm : 15 * (3 / 2 - x - y) ≤ -1 := by simpa [h] using hm
    have hp : 1 ≤ 15 * (x + y - 3 / 2) := by linarith
    simp only [Bool.not_true, Bool.toNat_false, Nat.cast_zero]
    rw [min_eq_left (hp.trans (le_max_right _ _)), sub_self]

/-- **Robust clipped NAND gate.** The binary affine input $15(x+y-3/2)$, followed by clipping
to $[0,1]$ and the affine output $z\mapsto1-z$, meets the NAND tolerances: one third and
one tenth at the two inputs, one tenth at the output.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The clipped gate's error bound is proved
here. -/
theorem approximates_clipped :
    Approximates (fun x y => 1 - min 1 (max 0 (15 * (x + y - 3 / 2)))) := by
  intro a b x y hx hy
  dsimp only
  rw [clipped_eq a b hx hy]
  norm_num

/-- **Robust sigmoid NAND gate.** Apply the logistic sigmoid to $120(3/2-x-y)$ with no
further change of scale. Input errors up to $1/3$ and $1/10$, in that order, give a NAND
output error of at most $1/10$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The logistic gate's stated error bound at
scale $120$ is proved here. -/
theorem approximates_sigmoid : Approximates (fun x y => Real.sigmoid (120 * (3 / 2 - x - y))) := by
  have low : Real.sigmoid (-8) ≤ 1 / 10 := by
    rw [Real.sigmoid_def, neg_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp 8]
  intro a b x y hx hy
  have hm := gap a b hx hy
  cases h : a && b
  · have hm : 1 ≤ 15 * (3 / 2 - x - y) := by simpa [h] using hm
    have high := Real.sigmoid_le (by linarith : 8 ≤ 120 * (3 / 2 - x - y))
    rw [Real.sigmoid_neg] at low
    simp only [Bool.not_false, Bool.toNat_true, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith, by linarith [Real.sigmoid_le_one (120 * (3 / 2 - x - y))]⟩
  · have hm : 15 * (3 / 2 - x - y) ≤ -1 := by simpa [h] using hm
    simp only [Bool.not_true, Bool.toNat_false, Nat.cast_zero, sub_zero,
      abs_of_nonneg (Real.sigmoid_nonneg _)]
    exact (Real.sigmoid_le (by linarith : 120 * (3 / 2 - x - y) ≤ -8)).trans low

/-- **Robust hyperbolic-tangent NAND gate.** Use the affine score $60(3/2-x-y)$, then the
hyperbolic tangent, then $z\mapsto(z+1)/2$. A left input within $1/3$ of its bit and a right
input within $1/10$ of its bit give error at most $1/10$ from their NAND.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The hyperbolic-tangent gate's stated error
bound at scale $60$ is proved here. -/
theorem approximates_tanh :
    Approximates (fun x y => (Real.tanh (60 * (3 / 2 - x - y)) + 1) / 2) := by
  have convertGate (z : ℝ) : (Real.tanh z + 1) / 2 = Real.sigmoid (z + z) := by
    rw [Real.tanh_eq, Real.sigmoid_def, neg_add, Real.exp_add, Real.exp_neg]
    have hz := Real.exp_pos z
    field_simp
    ring
  intro a b x y hx hy
  dsimp only
  rw [convertGate, show 60 * (3 / 2 - x - y) + 60 * (3 / 2 - x - y) =
    120 * (3 / 2 - x - y) by ring]
  exact approximates_sigmoid a b x y hx hy

/-- **Labels for two-input gates.** This is `Cslib.Crypto.ProjectiveGarbling.binaryBasis` under a
local name: each label is an operation symbol with arity two. Labels distinguish the real gate
choices without changing the Boolean wiring.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The labelled two-input gate signature is
defined here. -/
abbrev signature (ι : Type*) : Signature := Cslib.Crypto.ProjectiveGarbling.binaryBasis ι

/-- **Evaluation of a labeled binary gate.** The operation assigned to a label takes the values
on pins zero and one, in that order, in an arbitrary carrier.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The ordered-pin interpretation is defined
here. -/
def interpretation {ι α : Type*} (f : ι → α → α → α) : Interpretation (signature ι) α :=
  fun i v => f i (v 0) (v 1)

/-- **Boolean meaning of gate labels.** Every label denotes NAND on the two incoming truth values.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The common Boolean interpretation of the
gate labels is defined here. -/
abbrev boolNand {ι : Type*} : Interpretation (signature ι) Bool :=
  interpretation fun _ a b => !(a && b)

variable {ι : Type*} {n m k : ℕ} {f : ι → ℝ → ℝ → ℝ}

/-- **Uniform accuracy on intermediate wires.** In any straight-line program of binary gates,
interpret every label as Boolean NAND and give it a real implementation satisfying the
asymmetric NAND condition. If each real input starts within $1/10$ of the corresponding bit,
then every input wire and every computed wire has real error at most $1/10$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The uniform wire-error invariant is proved
here. -/
theorem trace_close (p : Program (signature ι) n k) (hf : ∀ i, Approximates (f i))
    (b : Fin n → Bool) (x : Fin n → ℝ) (hx : ∀ i, |x i - (b i).toNat| ≤ 1 / 10)
    (w : Wire n k) : |p.trace (interpretation f) x w - (p.trace boolNand b w).toNat| ≤ 1 / 10 := by
  induction p with
  | empty =>
    cases w with
    | input i => exact hx i
    | gate j => exact Fin.elim0 j
  | gate p line ih =>
    induction w using Wire.lastCases with
    | castSucc w => simpa only [Program.trace_gate_castSucc] using ih w
    | last =>
      simp only [Program.trace_gateWire, Program.gateFunction_gate_last]
      exact hf line.op _ _ _ _ ((ih (line.wires 0)).trans (by norm_num)) (ih (line.wires 1))

/-- **Output accuracy independent of circuit depth.** Run a binary straight-line circuit first
with NAND on bits and then with a robust real gate for each label, using the exact real encodings
of the same input bits. Every designated output differs from its Boolean value by at most $1/10$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The depth-independent error bound on all
designated outputs is proved here. -/
theorem eval_close (c : Circuit (signature ι) n m) (hf : ∀ i, Approximates (f i))
    (b : Fin n → Bool) (j : Fin m) :
    |c.eval (interpretation f) (fun i => (b i).toNat) j - (c.eval boolNand b j).toNat| ≤ 1 / 10 :=
  trace_close c.program hf b _ (by intro i; simp) (c.outputs j)

/-- **One-third simulation bound.** For any binary NAND circuit computing a bit-valued function
at its sole output, evaluating the same circuit with a robust real gate at each label and exact
bit inputs produces a value within $1/3$ of that function on those inputs.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The one-third bound for simulation on exact
bit inputs is proved here. -/
theorem computes_close (c : Circuit (signature ι) n 1) (hf : ∀ i, Approximates (f i))
    {g : (Fin n → Bool) → Bool} (hc : c.Computes boolNand (single g)) (b : Fin n → Bool) :
    |c.eval (interpretation f) (fun i => (b i).toNat) 0 - (g b).toNat| ≤ 1 / 3 := by
  simpa only [hc b, single_apply] using
    (eval_close c hf b 0).trans (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)

end Cslib.Circuits.RobustNand
