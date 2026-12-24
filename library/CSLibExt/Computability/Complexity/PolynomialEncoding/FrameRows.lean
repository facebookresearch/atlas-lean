/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

/-!
# Rows of frames: two-entry rows, distinct entries and covering lists

Checks on the self-delimiting frames of bit strings that several NP-membership proofs share. A
raw list is a bit string that decodes to a list under the canonical bitstring encoding: the
concatenation of the self-delimiting forms (frames) of the codes of its entries.

* **Two-entry rows.** `twoEntriesRaw p q g` tests that the raw list `g` has exactly two frames,
  with the binary values of `p` and `q`; on a decoded list of numbers it is
  `decide (l = [val p, val q])` (`twoEntriesRaw_eq`), and it is polynomial-time
  (`isPolyTime_twoEntriesRaw`). Rows of two entries let the frame-multiplicity check of
  `Cslib.Complexity.PolynomialEncoding.FrameCount` find repeated pairs.
* **Distinct entries.** On the canonical encoding of any list, the frame-multiplicity check with
  bound `2` decides that the list has no repeated entry (`countCheck_bitEncode`).
* **Covering lists.** A list of distinct numbers below `M` with at least `M` entries contains every
  number below `M` (`mem_of_nodup_of_lt_of_length_le`).
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FrameRows

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameCount
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Two-entry rows -/

-- The frame of a raw list of numbers at a binary index, `0` past its end.
private theorem decodeNat_frameAt_getD {X : List Bool} {xs : List ℕ}
    (hX : bitDecode (α := List ℕ) X = some xs) (j : List Bool) :
    decodeNat (frameAt j X) = xs.getD (decodeNat j) 0 := by
  by_cases h : decodeNat j < xs.length
  · rw [List.getD_eq_getElem _ _ h]
    exact Option.some.inj (frameAt_decode hX h)
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]
    obtain ⟨bs, hbs, hm⟩ := Option.mem_bind_iff.mp hX
    rw [Option.mem_def] at hbs hm
    have hlen := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hm
    have hf : frameAt j X = [] := by
      simp only [frameAt, hbs]
      exact List.getD_eq_default _ _ (by omega)
    rw [hf]
    rfl

/-- **The two-entry row test.** Write $\mathrm{val}(p)$ for the natural number that the binary
decoding of natural numbers assigns to a bit string $p$, canonical or not. For bit strings $p$, $q$
and $g$, the test is $\mathrm{true}$ when $g$ has exactly two self-delimiting frames, the first
of value $\mathrm{val}(p)$ and the second of value $\mathrm{val}(q)$. By `twoEntriesRaw_eq`, on a
bit string $g$ that decodes to a list $l$ of natural numbers it decides
$l = (\mathrm{val}(p), \mathrm{val}(q))$.

Source: derived here. -/
def twoEntriesRaw (p q g : List Bool) : Bool :=
  frameCountEq [false, true] g && decide (decodeNat (frameAt [] g) = decodeNat p) &&
    decide (decodeNat (frameAt [true] g) = decodeNat q)

/-- **The two-entry row test on a decoded list.** Write $\mathrm{val}(p)$ for the natural number
that the binary decoding of natural numbers assigns to a bit string $p$, canonical or not. If a bit
string $g$ decodes to the list $l$ of natural numbers, then the two-entry row test of
`twoEntriesRaw` on $p$, $q$ and $g$ is $\mathrm{true}$ exactly when
$l = (\mathrm{val}(p), \mathrm{val}(q))$.

Source: derived here. -/
theorem twoEntriesRaw_eq {p q g : List Bool} {l : List ℕ} (hg : bitDecode g = some l) :
    twoEntriesRaw p q g = decide (l = [decodeNat p, decodeNat q]) := by
  have h₀ : decodeNat [] = 0 := rfl
  have h₁ : decodeNat [true] = 1 := rfl
  have h₂ : decodeNat [false, true] = 2 := rfl
  rw [twoEntriesRaw, frameCountEq_decode hg, decodeNat_frameAt_getD hg,
    decodeNat_frameAt_getD hg, h₀, h₁, h₂]
  match l with
  | [] => simp
  | [x] => simp
  | [x, y] => simp
  | x :: y :: z :: l => simp

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine) in
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst) in
/-- **The two-entry row test is polynomial-time.** Let $T(p, q, g)$ be the two-entry row test of
`twoEntriesRaw`. If $f_p$, $f_q$ and $f_g$ are polynomial-time computable maps from bit strings to
bit strings, then so is the map $z \mapsto T(f_p(z), f_q(z), f_g(z))$. Polynomial-time
computability refers to the canonical bitstring encodings of bit strings and Booleans.

Source: derived here. -/
theorem isPolyTime_twoEntriesRaw {p q g : List Bool → List Bool} (hp : IsPolyTime p)
    (hq : IsPolyTime q) (hg : IsPolyTime g) :
    IsPolyTime fun s => twoEntriesRaw (p s) (q s) (g s) :=
  combine Bool.and (combine Bool.and (polyFrameCountEq (polyConst [false, true]) hg)
    (polyNatEq (polyFrameAt (polyConst []) hg) hp))
    (polyNatEq (polyFrameAt (polyConst [true]) hg) hq)

/-! ### Distinct entries and covering lists -/

/-- **Distinct entries of an encoded list.** Let $\alpha$ be a type with a canonical bitstring
encoding and decidable equality, and let $\chi_{\mathrm{false}}(x, u)$ be the block-multiplicity
check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`, which is $\mathrm{true}$ on a
concatenation of self-delimiting frames when each of them occurs fewer than $|u|$ times. For every
list $l$ of elements of $\alpha$, $\chi_{\mathrm{false}}$ on the canonical encoding of $l$ with
$u = (\mathrm{true}, \mathrm{true})$ is $\mathrm{true}$ exactly when the entries of $l$ are pairwise
distinct.

Source: derived here. -/
theorem countCheck_bitEncode {α : Type} [BitstringEncoding α] [DecidableEq α] (l : List α) :
    countCheck false (bitEncode l) [true, true] = decide l.Nodup := by
  have he : bitEncode l = ((l.map (bitEncode (α := α))).map delimit).flatten := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change delimit (bitEncode a) ++ bitEncode l = _
      rw [ih]
      rfl
  have hinj : Function.Injective (bitEncode (α := α)) := Computability.Encoding.encode_injective _
  rw [he, countCheck, undelimitBlocks_flatten_delimit]
  simp only
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj, List.nodup_iff_count_le_one,
    List.all_eq_true]
  simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ l.map bitEncode
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    omega

/-- **A covering list.** Let $M$ be a natural number and let $l$ be a list of pairwise distinct
natural numbers, each below $M$, with at least $M$ entries. Then every natural number below $M$ is
an entry of $l$.

Source: derived here. -/
theorem mem_of_nodup_of_lt_of_length_le {M : ℕ} {l : List ℕ} (hnd : l.Nodup)
    (hl : ∀ a ∈ l, a < M) (hlen : M ≤ l.length) {k : ℕ} (hk : k < M) : k ∈ l := by
  by_contra hkl
  have hsub : l.Subperm ((List.range M).erase k) := hnd.subperm fun a ha =>
    (List.mem_erase_of_ne (by rintro rfl; exact hkl ha)).2 (List.mem_range.2 (hl a ha))
  have h := hsub.length_le
  rw [List.length_erase_of_mem (List.mem_range.2 hk), List.length_range] at h
  omega

end Cslib.Complexity.PolynomialEncoding.FrameRows
