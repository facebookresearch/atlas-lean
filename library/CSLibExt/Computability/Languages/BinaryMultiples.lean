/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import MathlibExt.Data.Nat.BitEncodingLaws
public import Mathlib.SetTheory.Cardinal.Finite
import CSLibExt.Computability.Languages.Congruences.Minimality
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Optimal binary divisibility automata

Appending a bit doubles the prefix value and adds the bit. The remainder of that value
therefore suffices as a state. For odd moduli the remainders are also necessary: at any
width large enough to encode every residue, a single continuation can select one residue
and reject all the others.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.8.2,
printed p. 14 (PDF p. 49), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source treats modulus five; the odd-modulus result here generalizes it.
-/

@[expose] public section

/-- **Divisibility of a binary value.** Read `false` as zero and `true` as one, most
significant bit first. A word belongs when its value is a multiple of `m`. Zero padding
on the left is allowed, and the empty word has value zero.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.1, p. 1,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source recognizes big-endian multiples of five. The language for general $m$ is defined here
with zero padding and empty word valued at zero. -/
def Language.binaryMultiples (m : ℕ) : Language Bool := {w | m ∣ Nat.ofBitsBE w}

namespace DFA

/-- **Remainder tracker for big-endian bits.** Its initial state and sole accepting state
are zero in `ZMod m`. A transition doubles the old residue and adds the incoming bit.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.1, p. 1,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source gives the one-bit remainder update at modulus five. The machine on residues for a
general modulus is defined here. -/
def binaryRemainder (m : ℕ) : DFA Bool (ZMod m) where
  start := 0
  step r b := r * 2 + b.toNat
  accept := {0}

/-- **Effect of an entire binary block.** Reading `w` from residue `r` shifts `r` by the width
of `w` and adds its unsigned big-endian value, with both operations taken modulo `m`.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.1, p. 1,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source gives the one-bit update modulo five. The arbitrary-modulus formula for an entire
block and arbitrary starting residue is proved here. -/
theorem binaryRemainder_evalFrom (m : ℕ) (r : ZMod m) (w : List Bool) :
    (binaryRemainder m).evalFrom r w = r * 2 ^ w.length + Nat.ofBitsBE w := by
  induction w generalizing r with
  | nil => simp [show Nat.ofBitsBE [] = 0 from rfl]
  | cons b w ih =>
    rw [evalFrom_cons, ih, Nat.ofBitsBE_cons, List.length_cons, pow_succ]
    simp only [binaryRemainder, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- **Correctness of the residue test.** Starting at zero, the remainder tracker accepts
precisely the big-endian words of value divisible by `m`, with leading zeros permitted
and the empty input denoting zero.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.1, p. 1,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source recognizes multiples of five starting with remainder zero. The general modulus and the
stated empty-word convention are treated here. -/
theorem accepts_binaryRemainder (m : ℕ) :
    (binaryRemainder m).accepts = Language.binaryMultiples m := by
  ext w
  change (binaryRemainder m).evalFrom 0 w = 0 ↔ m ∣ Nat.ofBitsBE w
  rw [binaryRemainder_evalFrom, zero_mul, zero_add, ZMod.natCast_eq_zero_iff]

/-- **Reachability at a common width.** For `m ≠ 0` and `m ≤ 2 ^ t`, writing any residue `r`
in `t` bits takes the tracker from zero to `r`.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.8.2, p. 14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source gives five example prefixes distinguished at modulus five. Reachability of every
residue at a common width for any nonzero modulus is proved here. -/
theorem binaryRemainder_eval_toBitsBE {m t : ℕ} [NeZero m] (ht : m ≤ 2 ^ t) (r : ZMod m) :
    (binaryRemainder m).eval (ZMod.toBitsBE t r) = r := by
  change (binaryRemainder m).evalFrom 0 _ = _
  rw [binaryRemainder_evalFrom, zero_mul, zero_add, ZMod.ofBitsBE_toBitsBE ht]

/-- **A suffix selecting one residue.** Suppose `m` is odd and `m ≤ 2 ^ t`. Encode the additive
inverse of `r * 2 ^ t` modulo `m` in exactly `t` bits. Starting from `s`, the tracker accepts
this suffix exactly when `s = r`.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.8.2, p. 14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source uses pairwise distinguishing suffixes modulo five. A common-width suffix selecting one
specified residue against all others for odd $m$ is proved here. -/
theorem binaryRemainder_selects_iff {m t : ℕ} (hm : Odd m) (ht : m ≤ 2 ^ t) (r s : ZMod m) :
    ZMod.toBitsBE t (-(r * 2 ^ t)) ∈ (binaryRemainder m).acceptsFrom s ↔ s = r := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  have hu : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).2 hm.coprime_two_left
  change (binaryRemainder m).evalFrom s _ = 0 ↔ _
  rw [binaryRemainder_evalFrom, ZMod.length_toBitsBE, ZMod.ofBitsBE_toBitsBE ht, add_neg_eq_zero]
  exact (hu.pow t).mul_left_inj

/-- **State bound for odd divisors.** If a finite-state DFA recognizes divisibility by odd `m`
on big-endian bit words, allowing leading zeros and assigning zero to the empty word, its
state type has cardinality at least `m`.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.8.2,
printed p. 14 (PDF p. 49), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The lower bound for all odd moduli extends the source's result for five. -/
theorem le_card_of_accepts_binaryMultiples {m : ℕ} (hm : Odd m) {σ : Type*} [Finite σ]
    (M : DFA Bool σ) (hM : M.accepts = Language.binaryMultiples m) : m ≤ Nat.card σ := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  let t := m.size
  have ht : m ≤ 2 ^ t := (Nat.lt_size_self m).le
  rw [← Nat.card_zmod m]
  apply Nat.card_le_card_of_injective (fun r : ZMod m ↦ M.eval (ZMod.toBitsBE t r))
  intro r s hrs
  by_contra hne
  apply Cslib.Language.eval_ne_of_distinguishable M hM _ hrs
  let z := ZMod.toBitsBE t (-(r * 2 ^ t))
  have hcont (q : ZMod m) : ZMod.toBitsBE t q ++ z ∈ Language.binaryMultiples m ↔ q = r := by
    change z ∈ (Language.binaryMultiples m).leftQuotient _ ↔ _
    rw [← accepts_binaryRemainder, Language.leftQuotient_accepts_apply,
      binaryRemainder_eval_toBitsBE ht]
    exact binaryRemainder_selects_iff hm ht r q
  exact ⟨z, fun h ↦ hne ((hcont s).1 (h.mp ((hcont r).2 rfl))).symm⟩

end DFA

namespace Language

/-- **Optimal state count for odd divisibility.** For odd `m`, the least `n` admitting a DFA
on `Fin n` recognizing the binary multiples of `m` is `m`. Digits are most significant first;
leading zeros are allowed, and the empty input represents zero. This includes `m = 1`.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.8.2,
printed p. 14 (PDF p. 49), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The source gives the special case `m = 5`; the odd-modulus formula is a generalization. -/
theorem isLeast_binaryMultiples_stateCount {m : ℕ} (hm : Odd m) :
    IsLeast {n : ℕ | ∃ M : DFA Bool (Fin n), M.accepts = binaryMultiples m} m := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  let e := (ZMod.finEquiv m).symm.toEquiv
  refine ⟨⟨DFA.reindex e (DFA.binaryRemainder m), ?_⟩, ?_⟩
  · rw [DFA.accepts_reindex, DFA.accepts_binaryRemainder]
  · rintro n ⟨M, hM⟩
    simpa only [Nat.card_fin] using M.le_card_of_accepts_binaryMultiples hm hM

/-- **Five states are necessary and sufficient at modulus five.** Among DFAs on `Fin n`
recognizing the big-endian words of value divisible by five, the smallest state count is five.
Leading zeros are allowed and the empty word denotes zero.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, §3.8.2,
printed p. 14 (PDF p. 49), <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
theorem isLeast_binaryMultiples_five_stateCount :
    IsLeast {n : ℕ | ∃ M : DFA Bool (Fin n), M.accepts = binaryMultiples 5} 5 :=
  isLeast_binaryMultiples_stateCount (by decide)

end Language
