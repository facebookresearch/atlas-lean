/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Quantum.BernsteinVazirani

/-! # Compute, sign and uncompute the flag in a Grover step -/

@[expose] public section

namespace Cslib.CleanFlag

open Matrix Finset Cslib.BernsteinVazirani

variable {α : Type*} {n : ℕ}
local notation "Bits" => Fin n → ZMod 2

/-- **The three operations implementing a clean-flag phase mark.**
For a Boolean predicate $f$ on basis indices, query it into a flag by XOR, change the sign on
flag one, then apply the same XOR query again. This acts on complex amplitudes of the full
index-and-flag register, not on the index alone. XOR is its own inverse, so the action of the
query on amplitudes is substitution by its action on indices.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.5, p. 418 and Figure 20.3, p. 420, steps 1.1–1.3. The
source uses a unique marked index and a zero flag. Here predicates and amplitudes are arbitrary. -/
def mark (f : α → Bool) (v : α × Bool → ℂ) : α × Bool → ℂ :=
  let query (w : α × Bool → ℂ) := fun p : α × Bool => w (p.1, xor p.2 (f p.1))
  query (fun p => if p.2 then -query v p else query v p)

/-- **The flag returns without losing the conditional phase.**
For each data index $x$ and flag bit $b$, the output at $(x,b)$ equals its original amplitude
with a minus sign exactly when the XOR of $b$ and $f(x)$ is one. In particular an initially
zero flag returns to zero and negates precisely the marked amplitudes. The formula also covers
states entangled with the flag without treating them as clean.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.5, p. 418 and Figure 20.3, p. 420, gives the three intermediate
operations on a clean flag. This coordinate identity includes the action on the other flag slice. -/
theorem mark_apply (f : α → Bool) (v : α × Bool → ℂ) (x : α) (b : Bool) :
    mark f v (x,b) = if xor b (f x) then -v (x,b) else v (x,b) := by
  cases b <;> cases h : f x <;> simp [mark,h]

/-- **One displayed Grover round with a reusable flag.**
On an $n$-bit data register and one flag bit, perform the predicate mark, a normalized data
Hadamard transform, the three-operation mark for the all-zero data string, and a second data
Hadamard transform. Both transforms leave the flag wire alone. The two mark sequences use the
same flag. There is no extra global minus sign inserted into this circuit.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.5, pp. 418–420, Figure 20.3, steps 1.1–2.3. Here the
known test for the zero string is distinguished from the unknown marking predicate, and
the normalized Hadamards act separately on the two flag slices. -/
noncomputable def round (f : Bits → Bool) (v : Bits × Bool → ℂ) : Bits × Bool → ℂ :=
  let H (w : Bits × Bool → ℂ) := fun p : Bits × Bool => (hadamard n *ᵥ fun z => w (z,p.2)) p.1
  H (mark (fun z => decide (z = 0)) (H (mark f v)))

private theorem sandwich (v : Bits → ℂ) (x : Bits) :
    (hadamard n *ᵥ (fun z => if z = 0 then -(hadamard n *ᵥ v) z else (hadamard n *ᵥ v) z)) x =
      v x - 2 * (∑ z, v z) / (2 : ℂ)^n := by
  let u := hadamard n *ᵥ v
  have hflag : (fun z => if z = 0 then -u z else u z) = u - Pi.single 0 (2 * u 0) := by
    funext z
    by_cases hz : z = 0 <;> simp [hz]
    ring
  change (hadamard n *ᵥ (fun z => if z = 0 then -u z else u z)) x = _
  rw [hflag, mulVec_sub, mulVec_single]
  have hu : hadamard n *ᵥ u = v := by
    rw [show u = hadamard n *ᵥ v from rfl, mulVec_mulVec, hadamard_mul_self, one_mulVec]
  rw [hu]
  have hcoord : u 0 = hadamardScale n * ∑ z, v z := by
    simp [u, mulVec_apply_eq_sum, hadamard_apply, bitDot_zero_left, signOfBit_zero, mul_sum]
  change v x - hadamard n x 0 * (2 * u 0) = _
  rw [hcoord, hadamard_apply, bitDot_zero_right, signOfBit_zero, mul_one]
  have hscale := hadamardScale_mul_self n
  rw [div_eq_mul_inv, ← hscale]
  ring

private def clean (v : Bits → ℂ) (p : Bits × Bool) : ℂ := if p.2 then 0 else v p.1

/-- **Exact signed output of the two clean-flag mark sequences.**
Let the flag start at zero with arbitrary complex data amplitudes $v$ on $n$ bits. Put
$w_x=-v_x$ for a marked string and $w_x=v_x$ otherwise. At the end of one round the flag-one
slice vanishes, while the flag-zero amplitude at $x$ is $w_x-2\sum_z w_z/2^n$. Thus the
literal gate table produces the negative of inversion about the mean after marking. This is
one common sign for the whole state, not a sign chosen separately at each output.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
web draft of 8 January 2007, §20.5, Figure 20.3, p. 420 and construction on p. 418. The table
flips the phase of the zero basis vector between Hadamards. Here its global sign is retained,
with arbitrary amplitudes and marked set; no iteration bound or search algorithm is asserted. -/
theorem clean_round (f : Bits → Bool) (v : Bits → ℂ) (x : Bits) (b : Bool) :
    let w (z : Bits) := if f z then -v z else v z
    round f (fun p => if p.2 then 0 else v p.1) (x,b) =
      if b then 0 else w x - 2 * (∑ z, w z) / (2 : ℂ)^n := by
  let w (z : Bits) := if f z then -v z else v z
  have first : mark f (clean v) = clean w := by
    funext ⟨z,c⟩; rw [mark_apply]; cases c <;> cases hf : f z <;> simp [clean,w,hf]
  let H (u : Bits × Bool → ℂ) := fun p : Bits × Bool => (hadamard n *ᵥ fun z => u (z,p.2)) p.1
  have hh (u : Bits → ℂ) : H (clean u) = clean (hadamard n *ᵥ u) := by
    funext ⟨z,c⟩; cases c <;> simp [H,clean,mulVec_apply_eq_sum]
  let u := hadamard n *ᵥ w
  let zz (z : Bits) := if z = 0 then -u z else u z
  have hz : mark (fun z : Bits => decide (z = 0)) (clean u) = clean zz := by
    funext ⟨z,c⟩; rw [mark_apply]; cases c <;> by_cases he : z = 0 <;> simp [clean,zz,he]
  change H (mark _ (H (mark f (clean v)))) (x,b) = _
  rw [first, hh, hz, hh]
  cases b
  · exact sandwich w x
  · rfl

end Cslib.CleanFlag
