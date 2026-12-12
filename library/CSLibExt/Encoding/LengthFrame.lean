/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Encoding.ExpGolomb
public import MathlibExt.InformationTheory.PrefixFree

/-!
# Compact length headers for binary representations

**Framing by bit count.** A self-delimiting count separates the header from the payload. Once
the count is known, the payload has a prescribed width, even if the original code allowed one
payload to extend another. We use a shifted gamma code for the count, then improve it by using
that same code only for the width of the count. This second construction is the delta code for
$k+1$, where $k$ is the payload length.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 2.10(a–c), printed pp. 117–118, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(length-based transformation and overhead targets; the rounding and specific headers are ours).
-/

@[expose] public section

namespace Cslib.Encoding

open MathlibExt.InformationTheory (IsPrefixFree)
open ExpGolomb (encodeUnsigned decodeUnsigned decodeUnsigned_encodeUnsigned)

variable {α : Type*}

/-- **Length-framed representation.** Given a header function $G$ and a payload function $F$, the
framed representation of an object $a$ is $G(k)$ followed immediately by $F(a)$, where $k$ is the
number of bits of $F(a)$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 2.10(a), printed pp. 117–118, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(the length-header construction). -/
def lengthFrame (G : ℕ → List Bool) (F : α → List Bool) (a : α) : List Bool :=
  G (F a).length ++ F a

/-- **Prefix separation after framing.** If $F$ distinguishes objects and $G$ is a prefix-free
representation of natural numbers, the framed code is prefix-free, hence also injective.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 2.10(a), printed pp. 117–118, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(preservation of distinguishability and exclusion of proper prefixes). -/
theorem isPrefixFree_lengthFrame {G : ℕ → List Bool} {F : α → List Bool}
    (hG : IsPrefixFree G) (hF : Function.Injective F) : IsPrefixFree (lengthFrame G F) := by
  intro a b hne hp
  change G (F a).length ++ F a <+: G (F b).length ++ F b at hp
  have cmp := List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hp)
    (List.prefix_append (G (F b).length) (F b))
  have len : (F a).length = (F b).length := cmp.elim hG.eq_of_isPrefix
    (fun h => (hG.eq_of_isPrefix h).symm)
  rw [len] at hp
  exact hne (hF (((List.prefix_append_right_inj _).mp hp).eq_of_length len))

private theorem gamma_prefixFree : IsPrefixFree encodeUnsigned := by
  rintro a b hne ⟨rest, eqn⟩
  have ha := decodeUnsigned_encodeUnsigned a rest
  have hb := decodeUnsigned_encodeUnsigned b []
  rw [List.append_nil] at hb
  rw [eqn, hb] at ha
  exact hne (congrArg Prod.fst (Option.some.inj ha)).symm

private theorem gamma_length (k : ℕ) :
    (encodeUnsigned k).length = 2 * (k + 1).log2 + 1 := by
  simp only [ExpGolomb.encodeUnsigned_eq_spec, List.length_append, List.length_replicate,
    Nat.length_toBitsBE]
  omega

/-- **Single logarithmic header.** Framing an injective payload with the unsigned Exp-Golomb
code gives a prefix-free representation. A payload of $k$ bits then occupies exactly
$k+2\lfloor\log_2(k+1)\rfloor+1$ bits with its header.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 2.10(b), printed p. 118, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(logarithmic overhead; the exact count is for this choice of header). -/
theorem expGolomb_lengthFrame {F : α → List Bool} (hF : Function.Injective F) :
    IsPrefixFree (lengthFrame encodeUnsigned F) ∧ ∀ a, (lengthFrame encodeUnsigned F a).length =
      (F a).length + 2 * ((F a).length + 1).log2 + 1 := by
  refine ⟨isPrefixFree_lengthFrame gamma_prefixFree hF, fun a => ?_⟩
  simp only [lengthFrame, List.length_append, gamma_length]
  omega

/-- **Width-coded length header.** For a natural number $k$, let $w=\lfloor\log_2(k+1)\rfloor$.
Encode $w$ with the unsigned Exp-Golomb code and follow it with the $w$ binary digits remaining
after the leading one of $k+1$ is removed. For $k=0$ the latter field is empty.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 2.10(c), printed p. 118, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(recursive length-coding idea; this is a shifted delta-code implementation). -/
def compactLengthHeader (k : ℕ) : List Bool :=
  let w := (k + 1).log2
  encodeUnsigned w ++ Nat.toBitsBE w (k + 1 - 2 ^ w)

/-- **Unambiguous width-coded lengths.** The compact header is itself a prefix-free encoding
of all natural numbers, including $0$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 2.10(c), printed p. 118, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(the shorter-header goal; this property verifies the chosen construction). -/
theorem isPrefixFree_compactLengthHeader : IsPrefixFree compactLengthHeader := by
  let tailBits (k : ℕ) := Nat.toBitsBE (k + 1).log2 (k + 1 - 2 ^ (k + 1).log2)
  have restore (k : ℕ) : 2 ^ (tailBits k).length + Nat.ofBitsBE (tailBits k) = k + 1 := by
    let w := (k + 1).log2
    have lo : 2 ^ w ≤ k + 1 := Nat.log2_self_le (Nat.succ_ne_zero _)
    have hi : k + 1 < 2 ^ (w + 1) := Nat.lt_log2_self
    rw [pow_succ] at hi
    change 2 ^ (Nat.toBitsBE w (k + 1 - 2 ^ w)).length +
      Nat.ofBitsBE (Nat.toBitsBE w (k + 1 - 2 ^ w)) = k + 1
    rw [Nat.length_toBitsBE, Nat.ofBitsBE_toBitsBE_of_lt (by omega)]
    omega
  have inj : Function.Injective tailBits := by
    intro a b h
    have ha := restore a
    rw [h, restore b] at ha
    omega
  have heq : lengthFrame encodeUnsigned tailBits = compactLengthHeader := by
    funext k
    simp [lengthFrame, tailBits, compactLengthHeader]
  exact heq ▸ isPrefixFree_lengthFrame gamma_prefixFree inj

/-- **Iterated logarithmic header cost.** The compact framing of any injective binary payload
is prefix-free. If the payload has $k$ bits and $w=\lfloor\log_2(k+1)\rfloor$, the framed
length is exactly $k+w+2\lfloor\log_2(w+1)\rfloor+1$. In particular the empty payload takes
one bit.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 2.10(c), printed p. 118, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>
(the refined overhead target; the exact integer length includes the zero-length case). -/
theorem compact_lengthFrame {F : α → List Bool} (hF : Function.Injective F) :
    IsPrefixFree (lengthFrame compactLengthHeader F) ∧ ∀ a,
      let k := (F a).length
      let w := (k + 1).log2
      (lengthFrame compactLengthHeader F a).length = k + w + 2 * (w + 1).log2 + 1 := by
  refine ⟨isPrefixFree_lengthFrame isPrefixFree_compactLengthHeader hF, fun a => ?_⟩
  simp only [lengthFrame, compactLengthHeader, List.length_append, Nat.length_toBitsBE,
    gamma_length]
  omega

end Cslib.Encoding
