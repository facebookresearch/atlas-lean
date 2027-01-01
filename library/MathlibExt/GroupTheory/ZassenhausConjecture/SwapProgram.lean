/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ZassenhausConjecture.TransportTest

/-!
# Replay of finite interchange programs

Each row records a word in the three multiplier generators and its coordinate values in both
directions. The checks recover the word's actual group action before using a row. Keeping the
small coordinate values in the row permits replay without expanding prior group-ring products.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ZassenhausConjecture

open MonoidAlgebra

private theorem bin_eq {M : Type*} [Monoid M] (x : M) (k : ℕ) : npowBinRec k x = x ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

/-- **Multiplier word.** The exponents $(a,b,c)$ give the complement element
$(\alpha^3)^a(\beta^3)^b(\alpha\beta)^c$. Binary powering computes its two coordinates.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§1, multiplier generators)][eisele-margolis2018zassenhaus]. -/
def multiplierWord (a b c : ℕ) : multiplierComplement :=
  ⟨npowBinRec a (alpha ^ 3) * npowBinRec b (beta ^ 3) * npowBinRec c (alpha * beta), by
    simp only [bin_eq]
    apply Subgroup.mul_mem
    · apply Subgroup.mul_mem
      · exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _
      · exact Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr (Set.mem_insert _ _))) _
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inr (Or.inr rfl))) _⟩

/-- **Slot decoding.** Within a plane $0$ denotes the trivial block, $1$ the vertical line, and
$s+2$ the finite slope $s$. The canonical joint labels are $0,\dots,188$: the pair $(i,j)$ has
label $21i+j$ for $0\le i<9$ and $0\le j<21$. Larger labels are still decoded and can name the
same slot as a canonical label.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§7, line directions; slot coordinates here)][eisele-margolis2018zassenhaus]. -/
def slot (v : ℕ) : PlaneBlockIndex :=
  let decode (p : ℕ) (n : ℕ) : Option (Option (ZMod p)) := match n with
    | 0 => none
    | 1 => some none
    | k + 2 => some (some (k : ZMod p))
  (decode 7 (v / 21), decode 19 (v % 21))

/-- **Signed interchange instruction.** The data are two slot numbers, three exponents for the
multiplier word, and the coordinate pairs $v$ and $v^{-1}$ for its action.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; elementary instructions here)][eisele-margolis2018zassenhaus]. -/
structure SwapRow where
  /-- **Source slot.** The number $21i+j$ of the slot from which the multiplier acts.

  Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
  (§1, multiplier action; interchange data here)][eisele-margolis2018zassenhaus]. -/
  src : ℕ
  /-- **Target slot.** The number $21i+j$ of the slot to which the multiplier acts.

  Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
  (§1, multiplier action; interchange data here)][eisele-margolis2018zassenhaus]. -/
  dst : ℕ
  /-- **First exponent.** The exponent of the generator $\alpha^3$.

  Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
  (§1, multiplier action; interchange data here)][eisele-margolis2018zassenhaus]. -/
  a : ℕ
  /-- **Second exponent.** The exponent of the generator $\beta^3$.

  Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
  (§1, multiplier action; interchange data here)][eisele-margolis2018zassenhaus]. -/
  b : ℕ
  /-- **Joint exponent.** The exponent of the generator $\alpha\beta$.

  Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
  (§1, multiplier action; interchange data here)][eisele-margolis2018zassenhaus]. -/
  c : ℕ
  /-- **Forward multiplier.** The value $v$ of the multiplier word in both coordinate rings.

  Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
  (§1, multiplier action; interchange data here)][eisele-margolis2018zassenhaus]. -/
  forward : CoordinateRing
  /-- **Inverse multiplier.** The value $v^{-1}$ in both coordinate rings.

  Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
  (§1, multiplier action; interchange data here)][eisele-margolis2018zassenhaus]. -/
  backward : CoordinateRing

/-- **Instruction check.** Require distinct actual slots, the two advertised multipliers to
be the values of the word and its inverse, and the forward multiplier to carry the two source
plane directions to the target directions in $G$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; elementary check here)][eisele-margolis2018zassenhaus]. -/
def SwapRow.valid (r : SwapRow) : Bool :=
  let m := multiplierWord r.a r.b r.c
  decide (slot r.src ≠ slot r.dst ∧ m.val.val = r.forward ∧ m.val.inv = r.backward) &&
    blockOK r.forward (slot r.src) (slot r.dst)

/-- **Apply an instruction.** For a valid row the decoded slots are distinct and the recorded
multipliers are $v$ and $v^{-1}$. The target receives $v$ times the old source, the source receives
$v^{-1}$ times the old target, and all other entries are unchanged. If the decoded slots coincide,
the source rule takes precedence.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; elementary check here)][eisele-margolis2018zassenhaus]. -/
def SwapRow.advance (r : SwapRow) (n : PlaneBlockIndex → Multiplicative CoordinateRing)
    (k : PlaneBlockIndex) : Multiplicative CoordinateRing :=
  if k = slot r.src then Multiplicative.ofAdd (r.backward * (n (slot r.dst)).toAdd)
  else if k = slot r.dst then Multiplicative.ofAdd (r.forward * (n (slot r.src)).toAdd) else n k

private theorem advance_sound {r : SwapRow} (hr : r.valid)
    (n : PlaneBlockIndex → Multiplicative CoordinateRing) :
    ∃ w ∈ polynomialEndpoints ExampleGroup,
      (w : MonoidAlgebra ℚ ExampleGroup) * blockTranslation n =
      blockTranslation (r.advance n) * w := by
  obtain ⟨h, htest⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨hij, h₁, h₂⟩ := of_decide_eq_true h
  let m := multiplierWord r.a r.b r.c
  have he : swapOffsets (slot r.src) (slot r.dst) m n = r.advance n := by
    funext k
    unfold swapOffsets SwapRow.advance
    split
    · apply Multiplicative.toAdd.injective
      exact congrArg (fun v : CoordinateRing ↦ v * (n (slot r.dst)).toAdd) h₂
    split
    · apply Multiplicative.toAdd.injective
      exact congrArg (fun v : CoordinateRing ↦ v * (n (slot r.src)).toAdd) h₁
    · rfl
  rw [← he]
  exact interchange_step hij m (blockOK_sound m (h₁ ▸ htest)) n

/-- **Composition of checked interchanges.** For any list of valid rows, the element given by
the final assignment intertwines with the initial one by a single polynomial endpoint unit $w$.

Source: [F. Eisele and L. Margolis, *A counterexample to the first Zassenhaus conjecture*
(§6, local-to-global problem; elementary composition here)][eisele-margolis2018zassenhaus]. -/
theorem replay_sound (rows : List SwapRow) (hv : rows.all SwapRow.valid)
    (n : PlaneBlockIndex → Multiplicative CoordinateRing) :
    ∃ w ∈ polynomialEndpoints ExampleGroup,
      (w : MonoidAlgebra ℚ ExampleGroup) * blockTranslation n =
        blockTranslation (rows.foldl (fun s r ↦ r.advance s) n) * w := by
  induction rows generalizing n with
  | nil => exact ⟨1, (polynomialEndpoints _).one_mem, by simp⟩
  | cons r rest ih =>
    obtain ⟨hrow, hrest⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨v, hvm, hvi⟩ := advance_sound hrow n
    obtain ⟨u, hum, hui⟩ := ih hrest (r.advance n)
    refine ⟨u * v, (polynomialEndpoints _).mul_mem hum hvm, ?_⟩
    simp only [Units.val_mul, List.foldl_cons]
    rw [mul_assoc, hvi, ← mul_assoc, hui, mul_assoc]

end MathlibExt.GroupTheory.ZassenhausConjecture
