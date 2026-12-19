/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.BoundedDistanceBSC
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic

/-!
# Exact block error of binary perfect single-error codes

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS describes perfect packing, identifies the (7,4,3) binary Hamming code as perfect, and
defines the independent bit-flip channel. Combining those ingredients to obtain the exact
block-error law and its quadratic coefficient is done here. -/

@[expose] public section

namespace Cslib.CodingTheory.PerfectCodeBlockError

open Finset Filter Topology MeasureTheory ProbabilityTheory BoundedDistanceBSC

variable {n : ℕ}

/-- **Radius-one perfectness.** A finite binary length-$n$ code is perfect at radius one when
each possible received word is at Hamming distance at most one from exactly one codeword.
Disjointness alone does not require every received word to be covered.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS characterizes perfect codes by their packing balls covering the ambient space. This
predicate specializes the partition to radius one. -/
def PerfectOne (C : Finset (Fin n → ZMod 2)) : Prop :=
  ∀ y : Fin n → ZMod 2, ∃! c, c ∈ C ∧ hammingDist y c ≤ 1

/-- **Unique radius-one decoder.** For a finite binary code of length $n$ whose closed
radius-one balls partition the word space, search the code for the unique member within one
bit change of the received word. This decoder has neither a tie case nor a failure output.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS gives the perfect-packing characterization. The unique-cover decoder used here is defined
from that partition, without claiming its computation time. -/
def decode (C : Finset (Fin n → ZMod 2)) (hC : PerfectOne C) (y : Fin n → ZMod 2) :
    Fin n → ZMod 2 := C.choose (fun c ↦ hammingDist y c ≤ 1) (hC y)

/-- **Exactly which errors are corrected.** For any member $c$ of a perfect binary radius-one
code and any additive error word $z$ of the same length, decoding $c+z$ returns $c$ if and
only if $z$ has weight zero or one. With two or more flips the output is another codeword.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS gives the perfect packing. The equivalence between decoder success and weight at most one
for every transmitted word and flip mask is proved here. -/
theorem decode_eq_iff (C : Finset (Fin n → ZMod 2)) (hC : PerfectOne C) {c : Fin n → ZMod 2}
    (hc : c ∈ C) (z : Fin n → ZMod 2) : decode C hC (c + z) = c ↔ hammingNorm z ≤ 1 := by
  change C.choose _ _ = c ↔ _
  rw [choose_eq_iff, and_iff_right hc, hammingDist_comm, hammingDist_eq_hammingNorm]
  simp

/-- **Block error for a fixed transmitted word.** At length $n$, independently flip each bit
with probability $p\in[0,1]$. For a deterministic word decoder $D$ and a transmitted binary
word $c$, this is the probability that the whole output word differs from $c$. It is not the
expected fraction of incorrect output bits.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS defines the memoryless binary channel with per-bit crossover probability. The finite event
measuring that the entire decoded word differs is defined here. -/
noncomputable def blockError (D : (Fin n → ZMod 2) → Fin n → ZMod 2) (c : Fin n → ZMod 2)
    (p : unitInterval) : ℝ := (bscMeasure n p p.2.1 p.2.2).real {z | D (c + z) ≠ c}

private theorem error_tail (C : Finset (Fin n → ZMod 2)) (hC : PerfectOne C) {c : Fin n → ZMod 2}
    (hc : c ∈ C) (p : unitInterval) : blockError (decode C hC) c p = binomTail n 2 p := by
  have he : {z | decode C hC (c + z) ≠ c} = {z | 2 ≤ hammingNorm z} := by
    ext z
    change ¬decode C hC (c + z) = c ↔ _
    rw [decode_eq_iff C hC hc]; exact Nat.not_le
  rw [blockError, he, bsc_real_weight_ge_eq_binomTail]

/-- **Exact block error of a perfect single-error code.** Fix any codeword in a binary
radius-one perfect code of length $n$. At independent crossover probability $0\le p\le1$,
its block error is $1-(1-p)^n-np(1-p)^{n-1}$. The two subtracted probabilities are the
zero- and one-flip cases. The natural exponent $n-1$ is truncated at zero, harmless at $n=0$
because the entire one-flip term then vanishes.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS gives the perfect packing and the independent bit-flip law separately. Here they are
combined to prove the exact zero-or-one-flip success probability at arbitrary block length. -/
theorem blockError_eq (C : Finset (Fin n → ZMod 2)) (hC : PerfectOne C) {c : Fin n → ZMod 2}
    (hc : c ∈ C) (p : unitInterval) : blockError (decode C hC) c p =
      1 - (1 - (p : ℝ)) ^ n - n * p * (1 - (p : ℝ)) ^ (n - 1) := by
  rw [error_tail C hC hc]
  cases n with
  | zero => simp [binomTail_of_lt (by decide : 0 < 2)]
  | succ k =>
    have h₀ := binomTail_eq_mass_add_of_le (Nat.zero_le (k+1)) (p : ℝ)
    have h₁ := binomTail_eq_mass_add_of_le (Nat.succ_le_succ (Nat.zero_le k)) (p : ℝ)
    rw [binomTail_zero] at h₀
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero] at h₀
    simp only [Nat.choose_one_right, pow_one] at h₁
    change binomTail (k + 1) 1 p = ((k + 1 : ℕ) : ℝ) * p * (1 - (p : ℝ)) ^ k +
      binomTail (k + 1) 2 p at h₁
    change 1 = (1 - (p : ℝ)) ^ (k + 1) + binomTail (k + 1) 1 p at h₀
    rw [h₁] at h₀
    simp only [Nat.add_sub_cancel]; linarith only [h₀]

/-- **The quadratic coefficient is the number of pairs of positions.** For a fixed length
$n\ge2$ and any fixed transmitted member of a binary radius-one perfect code, divide the
actual block error probability by $p^2$. As the independent crossover probability approaches
zero through positive values in $[0,1]$, the quotient tends to $\binom n2$. No blocklength
limit or averaging over codewords is taken.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS supplies the packing and independent-noise model. The limit of block-error probability
divided by the square of the crossover probability, including its exact coefficient, is proved
here. -/
theorem tendsto_blockError_div_sq (hn : 2 ≤ n) (C : Finset (Fin n → ZMod 2))
    (hC : PerfectOne C) {c : Fin n → ZMod 2} (hc : c ∈ C) :
    Tendsto (fun p : unitInterval ↦ blockError (decode C hC) c p / (p : ℝ) ^ 2)
      (𝓝[>] 0) (𝓝 (n.choose 2 : ℝ)) := by
  let P (p : ℝ) := ∑ j ∈ Icc 2 n, (n.choose j : ℝ) * p ^ (j - 2) * (1 - p) ^ (n - j)
  have hsplit (p : ℝ) : binomTail n 2 p = p ^ 2 * P p := by
    rw [binomTail]; dsimp [P]; rw [mul_sum]
    apply sum_congr rfl; intro j hj
    have hpow : p ^ j = p ^ (j - 2) * p ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel (mem_Icc.mp hj).1]
    rw [hpow]; ring
  have hzero : P 0 = (n.choose 2 : ℝ) := by
    dsimp [P]
    rw [sum_eq_single_of_mem 2 (mem_Icc.mpr ⟨le_rfl, hn⟩)]
    · simp
    · intro j hj hne
      have hj' : j - 2 ≠ 0 := by have := (mem_Icc.mp hj).1; omega
      simp [hj']
  have hcont : Continuous (fun p : unitInterval ↦ P p) := by dsimp [P]; fun_prop
  have lim : Tendsto (fun p : unitInterval ↦ P p) (𝓝[>] 0) (𝓝 (P 0)) :=
    (hcont.continuousAt (x := (0 : unitInterval))).tendsto.mono_left nhdsWithin_le_nhds
  rw [hzero] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : unitInterval))] with p hp
  have hp' : 0 < (p : ℝ) := hp
  rw [error_tail C hC hc, hsplit]; field_simp

private noncomputable def hammingWords : Finset (Fin 7 → ZMod 2) := by
  classical exact (Hamming74.code : Set (Fin 7 → ZMod 2)).toFinset

private theorem wordsPerfect : PerfectOne hammingWords := by
  intro y; simpa [hammingWords] using Hamming74.existsUnique_hammingDist_le_one y

private theorem concreteDecoder : decode hammingWords wordsPerfect = Hamming74.decode := by
  funext y; apply (choose_eq_iff ..).2
  exact ⟨by simpa [hammingWords] using Hamming74.decode_mem_code y,
    Hamming74.hammingDist_decode_le_one y⟩

/-- **Hamming (7,4) block error and its coefficient $21$.** For each four-bit message, transmit
its length-seven encoding over the iid BSC and apply the Hamming syndrome decoder. Its word
error is exactly $1-(1-p)^7-7p(1-p)^6$ for every $p\in[0,1]$; the ratio to $p^2$ tends to
$21$ as $p\downarrow0$. This is a block error statement, not a bit error rate.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS identifies the binary (7,4,3) code as perfect and defines the independent crossover channel.
The seven-bit error polynomial, its coefficient 21 and the link to the concrete decoder are
proved here. -/
theorem hamming74_block_error (m : Fin 4 → ZMod 2) :
    (∀ p : unitInterval, blockError Hamming74.decode (Hamming74.encode m) p =
      1 - (1 - (p : ℝ)) ^ 7 - 7 * p * (1 - (p : ℝ)) ^ 6) ∧
    Tendsto (fun p : unitInterval ↦
      blockError Hamming74.decode (Hamming74.encode m) p / (p : ℝ) ^ 2) (𝓝[>] 0) (𝓝 21) := by
  have hm : Hamming74.encode m ∈ hammingWords := by
    simpa [hammingWords] using Hamming74.encode_mem_code m
  rw [← concreteDecoder]
  exact ⟨fun p ↦ by simpa using blockError_eq hammingWords wordsPerfect hm p,
    by simpa [Nat.choose] using tendsto_blockError_div_sq (by decide) hammingWords wordsPerfect hm⟩

end Cslib.CodingTheory.PerfectCodeBlockError
