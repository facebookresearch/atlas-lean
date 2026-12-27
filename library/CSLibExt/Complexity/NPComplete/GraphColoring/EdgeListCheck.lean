/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck

/-!
# Checking edge lists with the GRAPH COLORING verifier

Many decision problems on graphs encode an instance with the vertex count `n` and the edge list
`E` in its first two fields, and ask, as GRAPH COLORING does, that `E` has no repeated edge in
either orientation, no loop and no endpoint outside `{0, …, n - 1}`
(`MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed`). A proof that such a problem
belongs to NP can leave that check to the sparse GRAPH COLORING verifier
`GraphColoring.Verification.gcCheck`: every graph on `n` vertices is `n`-colorable, so GRAPH
COLORING accepts the instance `(n, E, n)` exactly when the edge list is well formed.

* `oneColorPerVertex`: the raw map that sends an encoded instance whose first two fields are `n`
  and `E` to the encoded GRAPH COLORING instance `(n, E, n)` (`bitDecode_oneColorPerVertex`). It
  is polynomial-time (`isPolyTime_oneColorPerVertex`), at most two bits longer than twice its
  input (`length_oneColorPerVertex_le`), and at most twice as long as an input that decodes
  (`length_oneColorPerVertex_le_of_decode`).
* `graphColoringDec_iff_wellFormed`: GRAPH COLORING accepts an instance with at least as many
  colors as vertices exactly when the instance is well formed.
* `wellFormed_of_gcCheck`: a certificate that passes `gcCheck` shows that the instance is well
  formed.
* `joinsRaw`, `anyF_joinsRaw` and `isPolyTime_joinsRaw`: whether some edge of an encoded edge list
  joins two vertices given as binary payloads, read with the loop
  `Cslib.Complexity.PolynomialEncoding.FrameLoop.anyF`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoring.EdgeListCheck

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The GRAPH COLORING instance with one color per vertex -/

/-- **The GRAPH COLORING instance with one color per vertex.** Write $uv$ for the concatenation of
bit strings $u$ and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n,
\mathrm{false})$ for the self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit
string $s$, let $\mathrm{first}(s)$ be the payload of the first self-delimiting frame of $s$ and
$\mathrm{after}(s)$ the bit string after that frame: $\mathrm{first}(\delta(p) r) = p$ and
$\mathrm{after}(\delta(p) r) = r$ for all bit strings $p$ and $r$, and when $s$ has no complete
first frame, that is, when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. For a
bit string $x$, let $p = \mathrm{first}(x)$ and $q = \mathrm{first}(\mathrm{after}(x))$. Then
$\mathrm{oneColorPerVertex}(x)$ is the bit string $\delta(p) \delta(q) p$: the frames of $p$ and
$q$, followed by $p$ again.

Source: derived here. -/
def oneColorPerVertex (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

/-- **The instance with one color per vertex decodes as $(n, E, n)$.** Let $\beta$ be a type with a
canonical bitstring encoding. Write $uv$ for the concatenation of bit strings $u$ and $v$, and
$\delta(p)$ for the self-delimiting form $(\mathrm{true}, p_1, \dots, \mathrm{true}, p_n,
\mathrm{false})$ of a bit string $p = (p_1, \dots, p_n)$, so that the canonical encoding of a
triple $(a, b, c)$ is $\delta(e(a)) \delta(e(b)) e(c)$, where $e$ denotes the canonical encodings
of the components. For a bit string $x$, let $\mathrm{oneColorPerVertex}(x) = \delta(p) \delta(q)
p$, where $p$ is the payload of the first self-delimiting frame of $x$ and $q$ that of the frame
after it. If $x$ decodes as a triple $(n, E, b)$ of a natural number $n$, a list $E$ of pairs of
natural numbers and an element $b$ of $\beta$, then $\mathrm{oneColorPerVertex}(x)$ decodes as the
GRAPH COLORING instance $(n, E, n)$.

Source: derived here. -/
theorem bitDecode_oneColorPerVertex {β : Type} [BitstringEncoding β] {x : List Bool} {n : ℕ}
    {E : List (ℕ × ℕ)} {b : β} (hx : bitDecode (α := ℕ × List (ℕ × ℕ) × β) x = some (n, E, b)) :
    bitDecode (α := GraphColoringInstance) (oneColorPerVertex x) = some (n, E, n) := by
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨q, t, rfl, hq, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  simp only [oneColorPerVertex, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hp, hq, Option.map_some]

-- The instance with one color per vertex is at most two bits longer than twice its input. Public,
-- without a page, for the certificate bounds of membership proofs. The proof follows the private
-- `length_stepC` of `PolynomialEncoding/FrameLoop.lean`.
theorem length_oneColorPerVertex_le (x : List Bool) :
    (oneColorPerVertex x).length ≤ 2 * x.length + 2 := by
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  simp only [oneColorPerVertex, List.length_append, length_delimit]
  omega

-- On an encoded instance whose first two fields decode, the instance with one color per vertex is
-- at most twice as long as its input. Public, without a page, for the certificate bounds of
-- membership proofs.
theorem length_oneColorPerVertex_le_of_decode {β : Type} [BitstringEncoding β] {x : List Bool}
    {n : ℕ} {E : List (ℕ × ℕ)} {b : β}
    (hx : bitDecode (α := ℕ × List (ℕ × ℕ) × β) x = some (n, E, b)) :
    (oneColorPerVertex x).length ≤ 2 * x.length := by
  obtain ⟨p, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨q, t, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  simp only [oneColorPerVertex, firstFrame_delimit, afterFrame_delimit, List.length_append,
    length_delimit]
  omega

-- The instance with one color per vertex is polynomial-time. Public, without a page.
theorem isPolyTime_oneColorPerVertex : IsPolyTime oneColorPerVertex :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

/-! ### Well-formedness through GRAPH COLORING -/

/-- **GRAPH COLORING with at least as many colors as vertices.** Let $y$ be a bit string that
decodes, under the canonical bitstring encoding, as a GRAPH COLORING instance $(n, E, K)$: a
natural number $n$, a list $E$ of pairs of natural numbers and a natural number $K$ of colors, with
$n \le K$. Then GRAPH COLORING accepts $y$ exactly when $(n, E, K)$ is well formed, that is, when
$E$ has no repeated entries and every pair $(u, v)$ in $E$ satisfies $u < n$, $v < n$, $u \ne v$
and $(v, u) \notin E$.

Source: derived here. -/
theorem graphColoringDec_iff_wellFormed {y : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hy : bitDecode (α := GraphColoringInstance) y = some (n, E, K)) (hK : n ≤ K) :
    graphColoringDec y = true ↔ WellFormed (n, E, K) := by
  classical
  unfold graphColoringDec
  rw [hy]
  simp only [decide_eq_true_eq]
  refine ⟨And.left, fun hw => ⟨hw, ?_⟩⟩
  unfold GraphColoringFeasible
  have h := (Graph (n, E, K)).colorable_of_fintype
  rw [Fintype.card_fin] at h
  exact h.mono hK

/-- **A passing GRAPH COLORING certificate shows a well-formed instance.** Let $y$ and $w$ be bit
strings such that $y$ decodes, under the canonical bitstring encoding, as a GRAPH COLORING
instance $(n, E, K)$, and such that the certificate check of the sparse GRAPH COLORING verifier
accepts $(y, w)$: $w$ decodes as a list of pairs of colors, one pair $(a, b)$ for each edge
$(u, v)$ of $E$, with $u$ and $v$ distinct and below $n$, $a$ and $b$ distinct and below $K$, $n =
0$ or $K \ne 0$, and with any two edges at different positions of $E$ neither equal nor reversed
and giving equal endpoints equal colors. Then $(n, E, K)$ is well formed: $E$ has no repeated
entries and every pair $(u, v)$ in $E$ satisfies $u < n$, $v < n$, $u \ne v$ and
$(v, u) \notin E$.

Source: derived here. -/
theorem wellFormed_of_gcCheck {y w : List Bool} {i : GraphColoringInstance}
    (hy : bitDecode y = some i) (h : Verification.gcCheck y w = true) : WellFormed i := by
  obtain ⟨n, E, K⟩ := i
  unfold Verification.gcCheck at h
  rw [hy] at h
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none =>
    rw [hw] at h
    exact absurd h (by simp)
  | some cs =>
    rw [hw] at h
    exact (Verification.sound h).1

/-! ### Edges joining two vertices -/

/-- **An encoded edge joining two vertices.** Write $\delta(p)$ for the self-delimiting form
$(\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ of a bit string
$p = (p_1, \dots, p_n)$. For a bit string $s$, let $\mathrm{first}(s)$ be the payload of the first
self-delimiting frame of $s$ and $\mathrm{after}(s)$ the bit string after that frame:
$\mathrm{first}(\delta(p) r) = p$ and $\mathrm{after}(\delta(p) r) = r$ for all bit strings $p$
and $r$, and when $s$ has no complete first frame, that is, when $s$ is
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. Write
$\mathrm{val}(p)$ for the natural number that the binary decoding of natural numbers assigns to a
bit string $p$, canonical or not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the
empty bit string has value $0$, and $p = (p_0, \dots, p_m)$ has value
$\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and $\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. For
bit strings $c$ and $e$, let $a = \mathrm{val}(\mathrm{first}(c))$,
$b = \mathrm{val}(\mathrm{after}(c))$, $u = \mathrm{val}(\mathrm{first}(e))$ and
$v = \mathrm{val}(\mathrm{after}(e))$. Then $\mathrm{joinsRaw}(c, e)$ is $\mathrm{true}$ exactly
when $(u, v) = (a, b)$ or $(u, v) = (b, a)$, and $\mathrm{false}$ otherwise.

Source: derived here. -/
def joinsRaw (c e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

/-- **Some edge of an encoded edge list joins two vertices.** Write $uv$ for the concatenation of
bit strings $u$ and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n,
\mathrm{false})$ for the self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. For a bit
string $s$, let $\mathrm{first}(s)$ be the payload of the first self-delimiting frame of $s$ and
$\mathrm{after}(s)$ the bit string after that frame: $\mathrm{first}(\delta(p) r) = p$ and
$\mathrm{after}(\delta(p) r) = r$ for all bit strings $p$ and $r$, and when $s$ has no complete
first frame, that is, when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. Write
$\mathrm{val}(p)$ for the natural number that the binary decoding of natural numbers assigns to a
bit string $p$, canonical or not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the
empty bit string has value $0$, and $p = (p_0, \dots, p_m)$ has value
$\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and $\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. For
bit strings $a$, $b$ and $x$, let $\mathrm{joins}(a, b, x)$ be $\mathrm{true}$ exactly when
$x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 0$ and bit strings $x_1, \dots, x_k$, one
of which, $e = x_i$, has
$(\mathrm{val}(\mathrm{first}(e)), \mathrm{val}(\mathrm{after}(e)))$ equal to
$(\mathrm{val}(a), \mathrm{val}(b))$ or to $(\mathrm{val}(b), \mathrm{val}(a))$. If a bit string
$x$ decodes, under the canonical bitstring encoding, as a list $E$ of pairs of natural numbers,
then for all bit strings $a$ and $b$, $\mathrm{joins}(a, b, x)$ is $\mathrm{true}$ exactly when
$(\mathrm{val}(a), \mathrm{val}(b)) \in E$ or $(\mathrm{val}(b), \mathrm{val}(a)) \in E$.

Source: derived here. -/
theorem anyF_joinsRaw {x : List Bool} {E : List (ℕ × ℕ)} (hx : bitDecode x = some E)
    (a b : List Bool) :
    anyF joinsRaw (delimit a ++ b) x =
      decide ((decodeNat a, decodeNat b) ∈ E ∨ (decodeNat b, decodeNat a) ∈ E) := by
  rw [anyF_decode hx (Q := fun e : ℕ × ℕ => decide (e = (decodeNat a, decodeNat b)) ||
    decide (e = (decodeNat b, decodeNat a))) fun e p he => ?_]
  · rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨p, hp, h⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | rfl
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (h | h)
      · exact ⟨_, h, by simp⟩
      · exact ⟨_, h, by simp⟩
  · obtain ⟨p₁, p₂⟩ := p
    obtain ⟨h₁, h₂⟩ := decode_pair_fields he
    have e₁ : decodeNat (firstFrame e) = p₁ := Option.some.inj h₁
    have e₂ : decodeNat (afterFrame e) = p₂ := Option.some.inj h₂
    simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, e₁, e₂, Prod.mk.injEq,
      Bool.decide_and]

-- The edge test, read on `delimit c ++ e`, is polynomial-time. Public, without a page.
theorem isPolyTime_joinsRaw : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
      (polyNatEq (hA.comp hA) (hF.comp hA)))
    (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
      (polyNatEq (hA.comp hA) (hF.comp hF)))

end MetaMathlibExt.Complexity.NPComplete.GraphColoring.EdgeListCheck
