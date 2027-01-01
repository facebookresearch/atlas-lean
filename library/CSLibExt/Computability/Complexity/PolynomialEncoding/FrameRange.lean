/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts

/-!
# Framed list splicing and key-range checks

Generic polynomial-time helpers over canonical framed bit strings, extending
`Cslib.Complexity.PolynomialEncoding.FrameLoop`:

* `bitDecode_append_and_afterFrame`: concatenating two decoded framed lists decodes as their
  append, and dropping the first frame of the left list before concatenating decodes as the append
  of its tail with the right list.
* `rangeKeyCheck`, `rangeKeyCheck_eq`, `polyRangeKeyCheck`: checking in polynomial time that a
  framed list of keyed records has length `n > 0` and carries keys `0, 1, …, n - 1` in strictly
  increasing order, without iterating up to a binary natural number.

These helpers generalise private code of
`CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteMemNP`: its `splice`, its `ordered`
key-range check with `ordered_eq`, and the polynomial-time bound of that check.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FrameRange

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-- **Splicing two decoded framed lists.** Let $\alpha$ be a type with a canonical bitstring
encoding, and give lists over $\alpha$ their canonical framed encoding, where a list
$(a_1, \dots, a_k)$ is encoded as $\delta(p_1) \cdots \delta(p_k)$ with each $p_i$ decoding as
$a_i$. Write $\mathrm{after}(x)$ for the bit string remaining after the first self-delimiting frame
of $x$ (empty when $x$ has no complete first frame). If a bit string $x$ decodes as a list $xs$
over $\alpha$ and a bit string $y$ decodes as a list $ys$ over $\alpha$, then the concatenation
$xy$ decodes as $xs \mathbin{+\!\!+} ys$, and $\mathrm{after}(x) y$ decodes as
$\mathrm{tail}(xs) \mathbin{+\!\!+} ys$, where $\mathrm{tail}([] ) = []$.

Source: generalised from private code of
`CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteMemNP`. -/
theorem bitDecode_append_and_afterFrame {α : Type} [BitstringEncoding α]
    {x y : List Bool} {xs ys : List α}
    (hx : bitDecode x = some xs) (hy : bitDecode y = some ys) :
    bitDecode (x ++ y) = some (xs ++ ys) ∧
      bitDecode (afterFrame x ++ y) = some (xs.tail ++ ys) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hb]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hx hb hm
  induction hf with
  | nil => simpa using hy
  | cons h _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, afterFrame_delimit,
      decode_list_delimit, h, Option.bind_some, List.tail_cons, List.cons_append]
    simp [ih.1]

/-- **Checking the length of a framed list and its keys against a sentinel key.**
Write $uv$ for the concatenation of bit strings $u$ and $v$, $\delta(p)$ for the self-delimiting
form of $p$, $\mathrm{first}(p)$ for the payload of the first self-delimiting frame of $p$,
$\mathrm{after}(p)$ for the suffix after that frame, and $\mathrm{val}(p)$ for the binary natural
number decoded from $p$. Given bit strings $N$, $V$, and a sentinel payload $s$,
$\mathrm{rangeKeyCheck}(N, V, s)$ tests that $V$ has $\mathrm{val}(N)$ frames
(`frameCountEq N V`) and that comparing $V$ in lockstep (`all2`) against
$\mathrm{after}(V)\delta(s)$ satisfies
$\mathrm{val}(\mathrm{first}(a)) < \mathrm{val}(\mathrm{first}(b))$ at every position. So the
keys $\mathrm{val}(\mathrm{first}(v))$ of the frames $v$ of $V$ increase strictly and lie below
the sentinel key $\mathrm{val}(\mathrm{first}(s))$; the check does not compare them with
$\mathrm{val}(N)$. When $s$ decodes to a sentinel whose key is $\mathrm{val}(N)$, the check holds
exactly when $\mathrm{val}(N) > 0$ and the keys are $0, 1, \dots, \mathrm{val}(N) - 1$
(`rangeKeyCheck_eq`).

Source: generalised from private code of
`CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteMemNP`. -/
def rangeKeyCheck (N V sentinel : List Bool) : Bool :=
  frameCountEq N V &&
    all2 (fun _ a b => decide (decodeNat (firstFrame a) < decodeNat (firstFrame b))) [] V
      (afterFrame V ++ delimit sentinel)

/-- **Characterization of the framed key-range check.** Let $\alpha$ be a type with a canonical
bitstring encoding and $k : \alpha \to \mathbb{N}$ a key function such that
$\mathrm{val}(\mathrm{first}(p)) = k(a)$ whenever a bit string $p$ decodes as $a \in \alpha$.
Suppose a bit string $N$ decodes as $n \in \mathbb{N}$, a bit string $V$ decodes as a list $vs$
over $\alpha$, and a bit string $s$ decodes as a sentinel $t \in \alpha$ with $k(t) = n$. Then
$\mathrm{rangeKeyCheck}(N, V, s) = \mathrm{true}$ if and only if $n > 0$ and the mapped key list
$vs.\mathrm{map}\; k$ equals $(0, 1, \dots, n - 1)$. In particular, the check returns
$\mathrm{false}$ when $n = 0$.

Source: generalised from private code of
`CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteMemNP`. -/
theorem rangeKeyCheck_eq {α : Type} [BitstringEncoding α] {key : α → ℕ}
    (hkey : ∀ {p : List Bool} {a : α}, bitDecode p = some a → decodeNat (firstFrame p) = key a)
    {N V sentinel : List Bool} {n : ℕ} {vs : List α} {term : α}
    (hn : bitDecode N = some n) (hv : bitDecode V = some vs)
    (ht : bitDecode sentinel = some term) (htk : key term = n) :
    rangeKeyCheck N V sentinel = (decide (0 < n) && decide (vs.map key = List.range n)) := by
  have hs : bitDecode (α := List α) (delimit sentinel) = some [term] := by
    rw [← List.append_nil (delimit sentinel), decode_list_delimit, ht]
    rfl
  unfold rangeKeyCheck
  rw [frameCountEq_decode hv, Option.some.inj hn,
    all2_decode (Q := fun a b => decide (key a < key b)) hv
      (bitDecode_append_and_afterFrame hv hs).2
      (fun _ _ _ _ ha hb => by simp only [hkey ha, hkey hb]),
    Bool.eq_iff_iff]
  cases vs with
  | nil => simp; omega
  | cons a as' =>
    let keys := (a :: as').map key
    have chain : (keys ++ [n]).IsChain (· < ·) ↔
        ((a :: as').zip (as' ++ [term])).all (fun p => decide (key p.1 < key p.2)) = true := by
      have hm : ((a :: as') ++ [term]).map key = keys ++ [n] := by simp [keys, htk]
      rw [← hm, List.isChain_map, List.isChain_cons_append_singleton_iff_forall₂,
        List.forall₂_iff_zip]
      simp
    simp only [List.tail_cons, Bool.and_eq_true, decide_eq_true_eq, ← chain]
    have hl : keys.length = (a :: as').length := List.length_map key
    constructor
    · rintro ⟨hlen, -, hchain⟩
      obtain ⟨hp, -, hb⟩ := List.pairwise_append.mp (List.isChain_iff_pairwise.mp hchain)
      have heq : keys.toFinset = Finset.range n := by
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          exact Finset.mem_range.mpr (hb u (List.mem_toFinset.mp hu) n (by simp))
        · rw [List.toFinset_card_of_nodup (hp.imp ne_of_lt), Finset.card_range, hl, hlen]
      refine ⟨by simp at hlen; omega, hp.eq_of_mem_iff List.pairwise_lt_range ?_⟩
      intro u
      rw [← List.mem_toFinset, heq, Finset.mem_range, List.mem_range]
    · rintro ⟨-, hkeys⟩
      change keys = List.range n at hkeys
      refine ⟨by rw [← hl, hkeys, List.length_range], by simp, ?_⟩
      rw [hkeys, ← List.range_succ]
      exact List.pairwise_lt_range.isChain

/-- **The framed key-range check is polynomial-time.** If $N$, $V$, and $s$ are polynomial-time
computable maps from bit strings to bit strings, then the map
$x \mapsto \mathrm{rangeKeyCheck}(N(x), V(x), s(x))$ is polynomial-time computable with respect to
the canonical bitstring encodings of bit strings and Booleans.

Source: generalised from private code of
`CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteMemNP`. -/
theorem polyRangeKeyCheck {N V sentinel : List Bool → List Bool}
    (hN : IsPolyTime N) (hV : IsPolyTime V) (hs : IsPolyTime sentinel) :
    IsPolyTime fun s => rangeKeyCheck (N s) (V s) (sentinel s) := by
  refine combine Bool.and (polyFrameCountEq hN hV)
    (polyAll2 ?_ (polyConst []) hV (polyAppend (hV.comp polyAfterFrame) (hs.comp polyDelimit)))
  exact polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
end Cslib.Complexity.PolynomialEncoding.FrameRange
