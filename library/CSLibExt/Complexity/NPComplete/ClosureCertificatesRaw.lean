/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrimeAttributeNameDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Attribute-closure certificates on raw bit strings

Decision problems about functional dependencies often take as instance a number `n` of attribute
names `0, …, n - 1` and a list `F : List (List ℕ × List ℕ)` of dependencies `(L, R)`, read as the
dependencies `L → R` between the sets of names listed in `L` and `R`
(`MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName.attrs` and `deps`; `mem_attrs` and
`mem_deps` read membership in them). This module checks, on such lists and on their raw
bitstring encodings, the two certificates of `CSLibExt.Databases.ClosureCertificates` for a
*closure claim* `(X, C)`: a list `X` of names, the base, and a list `C` of pairs `(a, r)` of a name
and a rank. The names *claimed* by `(X, C)` are those of `X` and the first entries of the pairs of
`C` (`claimed`).

* `keepsClaimClosed X C (L, R)`: some name of `L` is not claimed or every name of `R` is. When every
  dependency of `F` passes and names only attributes below `n`, the claimed names below `n` form a
  set of attributes that contains those of `X` and is closed under the dependencies of `F`.
* `rankedStep F X C (a, r)`: some dependency `(L, R)` of `F` has `a` in `R` and every name of `L` in
  `X` or the first entry of a pair of `C` whose rank is below `r`. When every pair of `C` passes,
  the pairs of `C` whose names are below `n` form a ranked derivation from the attributes of `X`,
  so those names are in its closure.

The raw versions `claimedRaw`, `keepsClaimClosedRaw` and `rankedStepRaw` are loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`, with `lowerRankRaw`, `lhsRankedRaw` and
`fdDerivesRankedRaw` as their parts. Whenever their parts decode to `X`, `C` and `F`, they compute
`claimed`, `keepsClaimClosed` and `rankedStep` (`claimedRaw_eq`, `keepsClaimClosedRaw_eq`,
`rankedStepRaw_eq`), and they are polynomial-time (`polyClaimedRaw`, `polyKeepsClaimClosedRaw`,
`polyRankedStepRaw`). Their arguments follow the loops `allF` and `anyF`, which apply a test
`P c x` to a fixed `c` and to each frame `x` of a list, read on `delimit c ++ x`. The basic tests
`natMemRaw` and `fstEqRaw` look a binary natural number up in a raw list and compare it with the
first entry of a raw pair, and `fdBelowRaw` checks that a dependency names only attributes below
`n`. Numbers are compared inline, through FrameLoop's `polyNatEq` and `polyNatLt` for polynomial
time. Building raw tests from these loops and reading them on decoded values follows the raw check
of `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName

theorem mem_attrs {n : ℕ} {l : List ℕ} {a : Fin n} : a ∈ attrs n l ↔ (a : ℕ) ∈ l := by
  simp [attrs]

theorem mem_deps {n : ℕ} {F : List (List ℕ × List ℕ)} {g : Cslib.Databases.FD (Fin n)} :
    g ∈ deps n F ↔ ∃ p ∈ F, (⟨attrs n p.1, attrs n p.2⟩ : Cslib.Databases.FD (Fin n)) = g := by
  simp only [deps, List.mem_toFinset, List.mem_map]

end MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName

namespace MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Closure claims on decoded lists -/

/-- **A name claimed by a closure claim.** For a list $X$ of natural numbers, a list $C$ of pairs of
natural numbers and a natural number $a$, the result is true exactly when $a$ occurs in $X$ or is
the first entry of some pair of $C$.

Source: derived here. -/
def claimed (X : List ℕ) (C : List (ℕ × ℕ)) (a : ℕ) : Bool :=
  X.contains a || C.any fun q => decide (q.1 = a)

/-- **A ranked step of a closure claim.** For a list $F$ of pairs $(L, R)$ of lists of natural
numbers, a list $X$ of natural numbers, a list $C$ of pairs of natural numbers and a pair
$q = (a, r)$ of natural numbers, the result is true exactly when some pair $(L, R)$ of $F$ has $a$
in $R$ and every entry $l$ of $L$ occurs in $X$ or is the first entry of a pair $(l, r')$ of $C$
with $r' < r$.

Source: derived here. -/
def rankedStep (F : List (List ℕ × List ℕ)) (X : List ℕ) (C : List (ℕ × ℕ)) (q : ℕ × ℕ) : Bool :=
  F.any fun p => p.2.contains q.1 && p.1.all fun l =>
    X.contains l || C.any fun q' => decide (q'.1 = l) && decide (q'.2 < q.2)

/-- **A dependency that keeps a closure claim closed.** For a list $X$ of natural numbers, a list
$C$ of pairs of natural numbers and a pair $p = (L, R)$ of lists of natural numbers, the result is
true exactly when some entry of $L$ is not claimed by $(X, C)$ or every entry of $R$ is, where a
natural number is claimed by $(X, C)$ when it occurs in $X$ or is the first entry of a pair of $C$.

Source: derived here. -/
def keepsClaimClosed (X : List ℕ) (C : List (ℕ × ℕ)) (p : List ℕ × List ℕ) : Bool :=
  p.1.any (fun l => !claimed X C l) || p.2.all (claimed X C)

theorem claimed_eq_true {X : List ℕ} {C : List (ℕ × ℕ)} {a : ℕ} :
    claimed X C a = true ↔ a ∈ X ∨ ∃ q ∈ C, q.1 = a := by
  simp only [claimed, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, decide_eq_true_eq]

theorem rankedStep_eq_true {F : List (List ℕ × List ℕ)} {X : List ℕ} {C : List (ℕ × ℕ)}
    {q : ℕ × ℕ} :
    rankedStep F X C q = true ↔
      ∃ p ∈ F, q.1 ∈ p.2 ∧ ∀ l ∈ p.1, l ∈ X ∨ ∃ q' ∈ C, q'.1 = l ∧ q'.2 < q.2 := by
  simp only [rankedStep, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem keepsClaimClosed_eq_true {X : List ℕ} {C : List (ℕ × ℕ)} {p : List ℕ × List ℕ} :
    keepsClaimClosed X C p = true ↔
      (∃ l ∈ p.1, claimed X C l = false) ∨ ∀ r ∈ p.2, claimed X C r = true := by
  simp only [keepsClaimClosed, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true',
    List.all_eq_true]

/-! ### Natural numbers on raw bit strings -/

/-- **A binary natural number listed in a raw list.** Write $\mathrm{val}(p)$ for the natural number
that the binary decoding of natural numbers assigns to a bit string $p$, canonical or not: reading
$\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and
$p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$, and say that a bit string $x$ lists
the bit strings $y_1, \dots, y_k$, for some $k \ge 0$, when $x = \delta(y_1) \cdots \delta(y_k)$.
For bit strings $L$ and $a$, taken in this order, the result is true exactly when $L$ lists bit
strings $y_1, \dots, y_k$ with $\mathrm{val}(y_i) = \mathrm{val}(a)$ for some $i$.

Source: derived here. -/
def natMemRaw (L a : List Bool) : Bool := anyF (fun a b => decide (decodeNat b = decodeNat a)) a L

/-- **A raw pair with a given first entry.** Write $\mathrm{val}(p)$ for the natural number that the
binary decoding of natural numbers assigns to a bit string $p$, canonical or not: reading
$\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and
$p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Write $\mathrm{first}(s)$ and
$\mathrm{after}(s)$ for the payload of the first self-delimiting frame of a bit string $s$ and the
bits after it: $\mathrm{first}(\delta(p)\,r) = p$ and $\mathrm{after}(\delta(p)\,r) = r$ for all bit
strings $p$ and $r$, and when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, then $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty.
For bit strings $a$ and $q$, taken in this order, the result is true exactly when
$\mathrm{val}(\mathrm{first}(q)) = \mathrm{val}(a)$.

Source: derived here. -/
def fstEqRaw (a q : List Bool) : Bool := decide (decodeNat (firstFrame q) = decodeNat a)

theorem natMemRaw_eq {L : List Bool} {l : List ℕ} (hL : bitDecode L = some l) (a : List Bool) :
    natMemRaw L a = l.contains (decodeNat a) := by
  rw [natMemRaw, anyF_decode hL (Q := fun b => decide (b = decodeNat a))]
  · exact List.any_beq'
  · intro b v hb
    simp only [(Option.some.inj hb : decodeNat b = v)]

theorem anyF_fstEqRaw_eq (a : List Bool) {Cr : List Bool} {C : List (ℕ × ℕ)}
    (hC : bitDecode Cr = some C) :
    anyF fstEqRaw a Cr = C.any fun q => decide (q.1 = decodeNat a) := by
  rw [anyF_decode hC (Q := fun q => decide (q.1 = decodeNat a))]
  intro b q hb
  obtain ⟨q₁, q₂⟩ := q
  rw [fstEqRaw, (Option.some.inj (decode_pair_fields hb).1 : decodeNat (firstFrame b) = q₁)]

theorem polyNatMemRaw {L a : List Bool → List Bool} (hL : IsPolyTime L) (ha : IsPolyTime a) :
    IsPolyTime fun s => natMemRaw (L s) (a s) :=
  polyAnyF (P := fun a b => decide (decodeNat b = decodeNat a))
    (polyNatEq polyAfterFrame polyFirstFrame) ha hL

theorem polyFstEqRaw {a q : List Bool → List Bool} (ha : IsPolyTime a) (hq : IsPolyTime q) :
    IsPolyTime fun s => fstEqRaw (a s) (q s) :=
  polyNatEq (hq.comp polyFirstFrame) ha

/-! ### Dependencies on raw bit strings -/

/-- **A raw dependency on names below a bound.** Write $\mathrm{val}(p)$ for the natural number that
the binary decoding of natural numbers assigns to a bit string $p$, canonical or not: reading
$\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and
$p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$, and say that a bit string $x$ lists
the bit strings $y_1, \dots, y_k$, for some $k \ge 0$, when $x = \delta(y_1) \cdots \delta(y_k)$.
Write $\mathrm{first}(s)$ and $\mathrm{after}(s)$ for the payload of the first self-delimiting frame
of a bit string $s$ and the bits after it: $\mathrm{first}(\delta(p)\,r) = p$ and
$\mathrm{after}(\delta(p)\,r) = r$ for all bit strings $p$ and $r$, and when $s$ is
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, then $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty.
For bit strings $N$ and $p$, taken in this order, the result is true exactly when
$\mathrm{first}(p)$ lists bit strings $x_1, \dots, x_k$ and $\mathrm{after}(p)$ lists bit strings
$y_1, \dots, y_m$ with $\mathrm{val}(x_i) < \mathrm{val}(N)$ and
$\mathrm{val}(y_j) < \mathrm{val}(N)$ for all $i$ and $j$.

Source: derived here. -/
def fdBelowRaw (N p : List Bool) : Bool :=
  allF (fun N a => decide (decodeNat a < decodeNat N)) N (firstFrame p) &&
    allF (fun N a => decide (decodeNat a < decodeNat N)) N (afterFrame p)

theorem fdBelowRaw_eq (N : List Bool) {p : List Bool} {d : List ℕ × List ℕ}
    (hp : bitDecode p = some d) :
    fdBelowRaw N p = (d.1.all (fun a => decide (a < decodeNat N)) &&
      d.2.all fun a => decide (a < decodeNat N)) := by
  obtain ⟨L, R⟩ := d
  obtain ⟨hL, hR⟩ := decode_pair_fields hp
  rw [fdBelowRaw, allF_decode hL, allF_decode hR]
  all_goals
    intro b a hb
    rw [(Option.some.inj hb : decodeNat b = a)]

theorem polyFdBelowRaw {N p : List Bool → List Bool} (hN : IsPolyTime N) (hp : IsPolyTime p) :
    IsPolyTime fun s => fdBelowRaw (N s) (p s) :=
  combine Bool.and
    (polyAllF (P := fun N a => decide (decodeNat a < decodeNat N))
      (polyNatLt polyAfterFrame polyFirstFrame) hN (hp.comp polyFirstFrame))
    (polyAllF (P := fun N a => decide (decodeNat a < decodeNat N))
      (polyNatLt polyAfterFrame polyFirstFrame) hN (hp.comp polyAfterFrame))

/-! ### Closure claims on raw bit strings -/

/-- **A name claimed by a raw closure claim.** Write $\mathrm{val}(p)$ for the natural number that
the binary decoding of natural numbers assigns to a bit string $p$, canonical or not: reading
$\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and
$p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$, and say that a bit string $x$ lists
the bit strings $y_1, \dots, y_k$, for some $k \ge 0$, when $x = \delta(y_1) \cdots \delta(y_k)$.
Write $\mathrm{first}(s)$ and $\mathrm{after}(s)$ for the payload of the first self-delimiting frame
of a bit string $s$ and the bits after it: $\mathrm{first}(\delta(p)\,r) = p$ and
$\mathrm{after}(\delta(p)\,r) = r$ for all bit strings $p$ and $r$, and when $s$ is
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, then $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty.
For bit strings $c$ and $a$, taken in this order, the result is true exactly when
$\mathrm{first}(c)$ lists bit strings $x_1, \dots, x_k$ with $\mathrm{val}(x_i) = \mathrm{val}(a)$
for some $i$, or $\mathrm{after}(c)$ lists bit strings $y_1, \dots, y_m$ with
$\mathrm{val}(\mathrm{first}(y_j)) = \mathrm{val}(a)$ for some $j$.

Source: derived here. -/
def claimedRaw (c a : List Bool) : Bool :=
  natMemRaw (firstFrame c) a || anyF fstEqRaw a (afterFrame c)

/-- **A raw dependency that keeps a raw closure claim closed.** Write $\mathrm{val}(p)$ for the
natural number that the binary decoding of natural numbers assigns to a bit string $p$, canonical or
not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$,
and $p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$, and say that a bit string $x$ lists
the bit strings $y_1, \dots, y_k$, for some $k \ge 0$, when $x = \delta(y_1) \cdots \delta(y_k)$.
Write $\mathrm{first}(s)$ and $\mathrm{after}(s)$ for the payload of the first self-delimiting frame
of a bit string $s$ and the bits after it: $\mathrm{first}(\delta(p)\,r) = p$ and
$\mathrm{after}(\delta(p)\,r) = r$ for all bit strings $p$ and $r$, and when $s$ is
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, then $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty.
Say that a bit string $a$ is claimed by a bit string $c$ when $\mathrm{first}(c)$ lists bit strings
$x_1, \dots, x_k$ with $\mathrm{val}(x_i) = \mathrm{val}(a)$ for some $i$, or $\mathrm{after}(c)$
lists bit strings $y_1, \dots, y_m$ with $\mathrm{val}(\mathrm{first}(y_j)) = \mathrm{val}(a)$ for
some $j$. For bit strings $c$ and $p$, taken in this order, the result is true exactly when
$\mathrm{first}(p)$ lists bit strings one of which is not claimed by $c$, or $\mathrm{after}(p)$
lists bit strings all of which are claimed by $c$.

Source: derived here. -/
def keepsClaimClosedRaw (c p : List Bool) : Bool :=
  anyF (fun c a => !claimedRaw c a) c (firstFrame p) || allF claimedRaw c (afterFrame p)

-- Adapted from the private `pairEqRaw` of `ConjunctiveBooleanQueryMemNP.lean` (with `<` on the
-- second entry).
/-- **A raw pair of lower rank.** Write $\mathrm{val}(p)$ for the natural number that the binary
decoding of natural numbers assigns to a bit string $p$, canonical or not: reading $\mathrm{true}$
as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and $p = (p_0, \dots, p_m)$
has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and $\sum_{i < m} p_i 2^i + 2^{m+1}$ if
$p_m = 0$. Write $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for
the self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Write $\mathrm{first}(s)$ and
$\mathrm{after}(s)$ for the payload of the first self-delimiting frame of a bit string $s$ and the
bits after it: $\mathrm{first}(\delta(p)\,r) = p$ and $\mathrm{after}(\delta(p)\,r) = r$ for all bit
strings $p$ and $r$, and when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, then $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty.
For bit strings $c$ and $q$, taken in this order, the result is true exactly when
$\mathrm{val}(\mathrm{first}(q)) = \mathrm{val}(\mathrm{first}(c))$ and
$\mathrm{val}(\mathrm{after}(q)) < \mathrm{val}(\mathrm{after}(c))$. In particular, for
$c = \delta(l)\,r$ it is true exactly when $\mathrm{val}(\mathrm{first}(q)) = \mathrm{val}(l)$ and
$\mathrm{val}(\mathrm{after}(q)) < \mathrm{val}(r)$.

Source: derived here. -/
def lowerRankRaw (c q : List Bool) : Bool :=
  decide (decodeNat (firstFrame q) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame q) < decodeNat (afterFrame c))

/-- **A raw left-side name justified by a closure claim.** Write $\mathrm{val}(p)$ for the natural
number that the binary decoding of natural numbers assigns to a bit string $p$, canonical or not:
reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and
$p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$, and say that a bit string $x$ lists
the bit strings $y_1, \dots, y_k$, for some $k \ge 0$, when $x = \delta(y_1) \cdots \delta(y_k)$.
Write $\mathrm{first}(s)$ and $\mathrm{after}(s)$ for the payload of the first self-delimiting frame
of a bit string $s$ and the bits after it: $\mathrm{first}(\delta(p)\,r) = p$ and
$\mathrm{after}(\delta(p)\,r) = r$ for all bit strings $p$ and $r$, and when $s$ is
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, then $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty.
For bit strings $c$ and $l$, taken in this order, the result is true exactly when
$\mathrm{first}(\mathrm{after}(c))$ lists bit strings $x_1, \dots, x_k$ with
$\mathrm{val}(x_i) = \mathrm{val}(l)$ for some $i$, or $\mathrm{after}(\mathrm{after}(c))$ lists bit
strings $y_1, \dots, y_m$ with $\mathrm{val}(\mathrm{first}(y_j)) = \mathrm{val}(l)$ and
$\mathrm{val}(\mathrm{after}(y_j)) < \mathrm{val}(\mathrm{after}(\mathrm{first}(c)))$ for some $j$.

Source: derived here. -/
def lhsRankedRaw (c l : List Bool) : Bool :=
  natMemRaw (firstFrame (afterFrame c)) l ||
    anyF lowerRankRaw (delimit l ++ afterFrame (firstFrame c)) (afterFrame (afterFrame c))

/-- **A raw dependency deriving a ranked pair.** Write $\mathrm{val}(p)$ for the natural number that
the binary decoding of natural numbers assigns to a bit string $p$, canonical or not: reading
$\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and
$p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$, and say that a bit string $x$ lists
the bit strings $y_1, \dots, y_k$, for some $k \ge 0$, when $x = \delta(y_1) \cdots \delta(y_k)$.
Write $\mathrm{first}(s)$ and $\mathrm{after}(s)$ for the payload of the first self-delimiting frame
of a bit string $s$ and the bits after it: $\mathrm{first}(\delta(p)\,r) = p$ and
$\mathrm{after}(\delta(p)\,r) = r$ for all bit strings $p$ and $r$, and when $s$ is
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, then $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty.
Say that a bit string $l$ is justified in a bit string $c$ when $\mathrm{first}(\mathrm{after}(c))$
lists bit strings $x_1, \dots, x_k$ with $\mathrm{val}(x_i) = \mathrm{val}(l)$ for some $i$, or
$\mathrm{after}(\mathrm{after}(c))$ lists bit strings $y_1, \dots, y_m$ with
$\mathrm{val}(\mathrm{first}(y_j)) = \mathrm{val}(l)$ and
$\mathrm{val}(\mathrm{after}(y_j)) < \mathrm{val}(\mathrm{after}(\mathrm{first}(c)))$ for some $j$.
For bit strings $c$ and $p$, taken in this order, the result is true exactly when
$\mathrm{after}(p)$ lists bit strings $z_1, \dots, z_t$ with
$\mathrm{val}(z_i) = \mathrm{val}(\mathrm{first}(\mathrm{first}(c)))$ for some $i$, and
$\mathrm{first}(p)$ lists bit strings all of which are justified in $c$.

Source: derived here. -/
def fdDerivesRankedRaw (c p : List Bool) : Bool :=
  natMemRaw (afterFrame p) (firstFrame (firstFrame c)) && allF lhsRankedRaw c (firstFrame p)

/-- **A ranked step of a raw closure claim.** Write $\mathrm{val}(p)$ for the natural number that
the binary decoding of natural numbers assigns to a bit string $p$, canonical or not: reading
$\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and
$p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$, and say that a bit string $x$ lists
the bit strings $y_1, \dots, y_k$, for some $k \ge 0$, when $x = \delta(y_1) \cdots \delta(y_k)$.
Write $\mathrm{first}(s)$ and $\mathrm{after}(s)$ for the payload of the first self-delimiting frame
of a bit string $s$ and the bits after it: $\mathrm{first}(\delta(p)\,r) = p$ and
$\mathrm{after}(\delta(p)\,r) = r$ for all bit strings $p$ and $r$, and when $s$ is
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, then $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty.
Say that a bit string $l$ is justified for bit strings $c$ and $q$ when
$\mathrm{first}(\mathrm{after}(c))$ lists bit strings $x_1, \dots, x_k$ with
$\mathrm{val}(x_i) = \mathrm{val}(l)$ for some $i$, or $\mathrm{after}(\mathrm{after}(c))$ lists bit
strings $y_1, \dots, y_m$ with $\mathrm{val}(\mathrm{first}(y_j)) = \mathrm{val}(l)$ and
$\mathrm{val}(\mathrm{after}(y_j)) < \mathrm{val}(\mathrm{after}(q))$ for some $j$. For bit strings
$c$ and $q$, taken in this order, the result is true exactly when $\mathrm{first}(c)$ lists bit
strings one of which, $p$, has two properties: $\mathrm{after}(p)$ lists bit strings
$z_1, \dots, z_t$ with $\mathrm{val}(z_i) = \mathrm{val}(\mathrm{first}(q))$ for some $i$, and
$\mathrm{first}(p)$ lists bit strings all of which are justified for $c$ and $q$.

Source: derived here. -/
def rankedStepRaw (c q : List Bool) : Bool :=
  anyF fdDerivesRankedRaw (delimit q ++ afterFrame c) (firstFrame c)

theorem claimedRaw_eq {Xr Cr : List Bool} {X : List ℕ} {C : List (ℕ × ℕ)}
    (hX : bitDecode Xr = some X) (hC : bitDecode Cr = some C) (a : List Bool) :
    claimedRaw (delimit Xr ++ Cr) a = claimed X C (decodeNat a) := by
  simp only [claimedRaw, firstFrame_delimit, afterFrame_delimit]
  rw [natMemRaw_eq hX a, anyF_fstEqRaw_eq a hC, claimed]

theorem keepsClaimClosedRaw_eq {Xr Cr : List Bool} {X : List ℕ} {C : List (ℕ × ℕ)}
    (hX : bitDecode Xr = some X) (hC : bitDecode Cr = some C) {p : List Bool}
    {d : List ℕ × List ℕ} (hp : bitDecode p = some d) :
    keepsClaimClosedRaw (delimit Xr ++ Cr) p = keepsClaimClosed X C d := by
  obtain ⟨L, R⟩ := d
  obtain ⟨hL, hR⟩ := decode_pair_fields hp
  rw [keepsClaimClosedRaw, keepsClaimClosed, anyF_decode hL (Q := fun l => !claimed X C l),
    allF_decode hR (Q := claimed X C)]
  all_goals
    intro b l hb
    have e : decodeNat b = l := Option.some.inj hb
    simp only [claimedRaw_eq hX hC, e]

theorem lowerRankRaw_eq (l r : List Bool) {q : List Bool} {e : ℕ × ℕ}
    (hq : bitDecode q = some e) :
    lowerRankRaw (delimit l ++ r) q =
      (decide (e.1 = decodeNat l) && decide (e.2 < decodeNat r)) := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
  simp only [lowerRankRaw, firstFrame_delimit, afterFrame_delimit,
    (Option.some.inj h₁ : decodeNat (firstFrame q) = e₁),
    (Option.some.inj h₂ : decodeNat (afterFrame q) = e₂)]

theorem lhsRankedRaw_eq {q Xr Cr : List Bool} {X : List ℕ} {C : List (ℕ × ℕ)}
    (hX : bitDecode Xr = some X) (hC : bitDecode Cr = some C) (l : List Bool) :
    lhsRankedRaw (delimit q ++ (delimit Xr ++ Cr)) l =
      (X.contains (decodeNat l) || C.any fun q' =>
        decide (q'.1 = decodeNat l) && decide (q'.2 < decodeNat (afterFrame q))) := by
  simp only [lhsRankedRaw, firstFrame_delimit, afterFrame_delimit]
  rw [natMemRaw_eq hX l, anyF_decode hC (Q := fun q' =>
    decide (q'.1 = decodeNat l) && decide (q'.2 < decodeNat (afterFrame q)))]
  intro b e hb
  exact lowerRankRaw_eq l (afterFrame q) hb

theorem fdDerivesRankedRaw_eq {q Xr Cr : List Bool} {X : List ℕ} {C : List (ℕ × ℕ)}
    {e : ℕ × ℕ} (hq : bitDecode q = some e) (hX : bitDecode Xr = some X)
    (hC : bitDecode Cr = some C) {p : List Bool} {d : List ℕ × List ℕ}
    (hp : bitDecode p = some d) :
    fdDerivesRankedRaw (delimit q ++ (delimit Xr ++ Cr)) p =
      (d.2.contains e.1 && d.1.all fun l =>
        X.contains l || C.any fun q' => decide (q'.1 = l) && decide (q'.2 < e.2)) := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨L, R⟩ := d
  obtain ⟨he₁, he₂⟩ := decode_pair_fields hq
  obtain ⟨hL, hR⟩ := decode_pair_fields hp
  have ee₁ : decodeNat (firstFrame q) = e₁ := Option.some.inj he₁
  have ee₂ : decodeNat (afterFrame q) = e₂ := Option.some.inj he₂
  simp only [fdDerivesRankedRaw, firstFrame_delimit]
  rw [natMemRaw_eq hR, ee₁, allF_decode hL (Q := fun l =>
    X.contains l || C.any fun q' => decide (q'.1 = l) && decide (q'.2 < e₂))]
  intro b l hb
  rw [lhsRankedRaw_eq hX hC, (Option.some.inj hb : decodeNat b = l), ee₂]

theorem rankedStepRaw_eq {Fr Xr Cr : List Bool} {F : List (List ℕ × List ℕ)} {X : List ℕ}
    {C : List (ℕ × ℕ)} (hF : bitDecode Fr = some F) (hX : bitDecode Xr = some X)
    (hC : bitDecode Cr = some C) {q : List Bool} {e : ℕ × ℕ} (hq : bitDecode q = some e) :
    rankedStepRaw (delimit Fr ++ (delimit Xr ++ Cr)) q = rankedStep F X C e := by
  simp only [rankedStepRaw, firstFrame_delimit, afterFrame_delimit]
  rw [rankedStep, anyF_decode hF]
  intro p d hp
  exact fdDerivesRankedRaw_eq hq hX hC hp

theorem polyClaimedRaw {c a : List Bool → List Bool} (hc : IsPolyTime c) (ha : IsPolyTime a) :
    IsPolyTime fun s => claimedRaw (c s) (a s) :=
  combine Bool.or (polyNatMemRaw (hc.comp polyFirstFrame) ha)
    (polyAnyF (polyFstEqRaw polyFirstFrame polyAfterFrame) ha (hc.comp polyAfterFrame))

theorem polyKeepsClaimClosedRaw {c p : List Bool → List Bool} (hc : IsPolyTime c)
    (hp : IsPolyTime p) : IsPolyTime fun s => keepsClaimClosedRaw (c s) (p s) :=
  combine Bool.or
    (polyAnyF (P := fun c a => !claimedRaw c a)
      (polyNotB (polyClaimedRaw polyFirstFrame polyAfterFrame)) hc (hp.comp polyFirstFrame))
    (polyAllF (polyClaimedRaw polyFirstFrame polyAfterFrame) hc (hp.comp polyAfterFrame))

theorem polyLowerRankRaw {c q : List Bool → List Bool} (hc : IsPolyTime c) (hq : IsPolyTime q) :
    IsPolyTime fun s => lowerRankRaw (c s) (q s) :=
  combine Bool.and (polyNatEq (hq.comp polyFirstFrame) (hc.comp polyFirstFrame))
    (polyNatLt (hq.comp polyAfterFrame) (hc.comp polyAfterFrame))

theorem polyLhsRankedRaw {c l : List Bool → List Bool} (hc : IsPolyTime c) (hl : IsPolyTime l) :
    IsPolyTime fun s => lhsRankedRaw (c s) (l s) :=
  combine Bool.or (polyNatMemRaw ((hc.comp polyAfterFrame).comp polyFirstFrame) hl)
    (polyAnyF (polyLowerRankRaw polyFirstFrame polyAfterFrame)
      (polyPack hl ((hc.comp polyFirstFrame).comp polyAfterFrame))
      ((hc.comp polyAfterFrame).comp polyAfterFrame))

theorem polyFdDerivesRankedRaw {c p : List Bool → List Bool} (hc : IsPolyTime c)
    (hp : IsPolyTime p) : IsPolyTime fun s => fdDerivesRankedRaw (c s) (p s) :=
  combine Bool.and
    (polyNatMemRaw (hp.comp polyAfterFrame) ((hc.comp polyFirstFrame).comp polyFirstFrame))
    (polyAllF (polyLhsRankedRaw polyFirstFrame polyAfterFrame) hc (hp.comp polyFirstFrame))

theorem polyRankedStepRaw {c q : List Bool → List Bool} (hc : IsPolyTime c) (hq : IsPolyTime q) :
    IsPolyTime fun s => rankedStepRaw (c s) (q s) :=
  polyAnyF (polyFdDerivesRankedRaw polyFirstFrame polyAfterFrame)
    (polyPack hq (hc.comp polyAfterFrame)) (hc.comp polyFirstFrame)

end MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw
