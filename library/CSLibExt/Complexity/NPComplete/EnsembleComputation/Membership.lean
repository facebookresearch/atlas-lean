/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EnsembleComputation.Certificate
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.NormalizeRun
import CSLibExt.Computability.Complexity.PolynomialEncoding.PairSplit
import CSLibExt.Computability.CookLevin
import MathlibExt.Computability.TuringMachine.BitOps
import MathlibExt.Computability.TuringMachine.Cleanup
import MathlibExt.Computability.TuringMachine.StackEmbedding
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ENSEMBLE COMPUTATION belongs to NP

A certificate lists the results of the union operations, last operation first, one row of labeled
entries per operation (`Verification.ok`, in
`CSLibExt.Complexity.NPComplete.EnsembleComputation.Certificate`).
The functional verifier `Verification.check` reads an instance and a certificate with finite
scans over the raw bit blocks, without decoding them first:

* it splits the instance into `m`, the members of `C` and `J`, rejecting undecodable input and
  `J = 0`;
* for each member of `C`, a local scan checks that its entries are strictly increasing and below
  `m`, a search checks that no later member lists the same entries, and a second search finds a
  certificate row that lists them;
* for each certificate row, a local scan checks that its elements are strictly increasing and
  below `m` and counts the entries of each operand, and for each operand with more than one entry
  a search finds a later row that lists its elements;
* it accepts when there are at most `J` rows.

`Verification.check_iff` shows that `check` decides `ok` on decoded data, and
`Verification.dec_iff_check` that some certificate of length at most `32 (|x| + 1)³` is accepted
exactly when the instance is well formed and feasible. A multi-stack Turing machine computes
`check` (`Verification.isPolyTime_check`, within `300 (|x| + |w| + 5)⁴` steps). It reuses the
repository's block splitter (`PolynomialEncoding.PairSplit`), number normalizer
(`FramedCNF.NormalizeMachine`), binary increment (`ClosestBinarySucc.carry`), copy and cleanup
statements, and the restoring bit-serial comparison tests `ltRaw_test` and `eqRaw_test` of the
GRAPH COLORING verifier. The layout of the raw verifier and of the machine, and several private
lemmas about decoding and stack states, follow the FLOW-SHOP SCHEDULING verifier
(`CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership`).

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [PO9] ENSEMBLE COMPUTATION.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EnsembleComputation

namespace Verification

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top (decode_nat)

/-! ## The raw verifier

### Raw scans -/

private theorem undelimit_lt {x p r : List Bool} (h : undelimit x = some (p, r)) :
    r.length < x.length := by
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h]
  simp only [List.length_append, length_delimit]
  omega

/-- **Local scan of an encoded row.** Write booleans as bits, with false as $0$ and true as $1$. The
self-delimiting form of a bit string $(b_1, \dots, b_n)$ is $(1, b_1, \dots, 1, b_n, 0)$, just $(0)$
for the empty string. Splitting a block off the front of a bit string reads pairs $1\,b$, each
adding the bit $b$ to the block's payload, until a $0$, and fails if the string runs out first. For
a bit string $p = (p_0, \dots, p_{k-1})$, $\nu(p)$ is the natural number that the binary decoder of
natural numbers reads from it: $\nu(p) = 0$ when $k = 0$, and otherwise
$\nu(p) = \sum_{i < k} p_i 2^i$, plus $2^k$ when $p_{k-1} = 0$. Given a flag $\lambda$, natural
numbers $m$, $\ell$, $k_0$ and $k_1$, and a bit string $r$, the scan succeeds exactly when $r$ is
the concatenation of the self-delimiting forms of bit strings $p_1, \dots, p_n$, $n \ge 0$, whose
values satisfy $\ell \le v_1 < \dots < v_n < m$, where $v_i = \nu(p_i)$ when $\lambda$ is false and
$v_i = \lfloor \nu(p_i)/2 \rfloor$ when $\lambda$ is true. On success it returns $(k_0, k_1)$ when
$\lambda$ is false, and $(k_0 + n_0, k_1 + n_1)$ when $\lambda$ is true, where $n_0$ and $n_1$ are
the numbers of indices $i$ with $\nu(p_i)$ even and with $\nu(p_i)$ odd. The flag is true for a
certificate row, whose entry $\nu(p_i)$ carries the element $\lfloor \nu(p_i)/2 \rfloor$, from the
first operand when $\nu(p_i)$ is even and from the second when it is odd, and false for a member of
the collection of the instance, whose entries are its elements.

Source: derived here. -/
def locScan (lab : Bool) (m lo k₀ k₁ : ℕ) (r : List Bool) : Option (ℕ × ℕ) :=
  if r = [] then some (k₀, k₁) else
  match _h : undelimit r with
  | some (p, r') =>
    if (if lab then decodeNat p / 2 else decodeNat p) < m ∧
        lo ≤ (if lab then decodeNat p / 2 else decodeNat p) then
      locScan lab m ((if lab then decodeNat p / 2 else decodeNat p) + 1)
        (if lab && !side (decodeNat p) then k₀ + 1 else k₀)
        (if lab && side (decodeNat p) then k₁ + 1 else k₁) r'
    else none
  | none => none
termination_by r.length
decreasing_by exact undelimit_lt _h

/-- **Comparison modes of the raw ENSEMBLE COMPUTATION verifier.** The raw verifier compares a first
row with a second row in one of four modes. A member of the collection $C$ of the instance is a list
of elements. A certificate row is a list of labeled entries: the entry $e$ carries the element
$\lfloor e/2 \rfloor$ and the side $e \bmod 2$, which is $0$ when the element comes from the first
operand of the row's union operation and $1$ when it comes from the second.

* In the duplicate mode, the first row is a member of $C$ and the second a later member of $C$;
  their entries are compared as they are.
* In the cover mode, the first row is a member of $C$ and the second a certificate row; the entries
  of the member are compared with the elements of the row's entries.
* In the operand mode $b$, for each side $b \in \{0, 1\}$, a boolean written as a bit with false as
  $0$ and true as $1$, the first row is a certificate row and the second a later certificate row;
  the elements of the first row's entries of side $b$ are compared with the elements of the second
  row's entries.

Source: derived here. -/
inductive Mode | nodup | cover | op (b : Bool)
  deriving DecidableEq

/-- **Entries of the first row that a comparison reads.** The raw verifier compares a first row with
a second row in one of four modes: the duplicate mode (a member of the collection $C$ against a
later member of $C$), the cover mode (a member of $C$ against a certificate row) and, for each side
$b \in \{0, 1\}$, the operand mode $b$ (a certificate row against a later certificate row). A
certificate row lists labeled entries, the entry $n$ having the side $n \bmod 2$: $0$ when its
element comes from the first operand of the row's union operation and $1$ when it comes from the
second. For a mode and a natural number $n$, an entry of the first row, the comparison reads $n$ in
the duplicate and cover modes, and in the operand mode $b$ exactly when $n \bmod 2 = b$.

Source: derived here. -/
def Mode.keep : Mode → ℕ → Bool
  | .op b, n => side n == b
  | _, _ => true

/-- **Value compared for an entry of the first row.** The raw verifier compares a first row with a
second row in one of four modes: the duplicate mode (a member of the collection $C$ against a later
member of $C$), the cover mode (a member of $C$ against a certificate row) and, for each side
$b \in \{0, 1\}$, the operand mode $b$ (a certificate row against a later certificate row). A
certificate row lists labeled entries, the entry $n$ carrying the element $\lfloor n/2 \rfloor$. For
a mode and a natural number $n$, an entry of the first row, the value compared is $n$ in the
duplicate and cover modes, where the first row is a member of $C$, and $\lfloor n/2 \rfloor$ in the
operand modes, where it is a certificate row.

Source: derived here. -/
def Mode.v₁ : Mode → ℕ → ℕ
  | .op _, n => val n
  | _, n => n

/-- **Value compared for an entry of the second row.** The raw verifier compares a first row with a
second row in one of four modes: the duplicate mode (a member of the collection $C$ against a later
member of $C$), the cover mode (a member of $C$ against a certificate row) and, for each side
$b \in \{0, 1\}$, the operand mode $b$ (a certificate row against a later certificate row). A
certificate row lists labeled entries, the entry $n$ carrying the element $\lfloor n/2 \rfloor$. For
a mode and a natural number $n$, an entry of the second row, the value compared is $n$ in the
duplicate mode, where the second row is a member of $C$, and $\lfloor n/2 \rfloor$ in the cover and
operand modes, where it is a certificate row.

Source: derived here. -/
def Mode.v₂ : Mode → ℕ → ℕ
  | .nodup, n => n
  | _, n => val n

/-- **Comparison of two encoded rows.** Write booleans as bits, with false as $0$ and true as $1$.
The self-delimiting form of a bit string $(b_1, \dots, b_n)$ is $(1, b_1, \dots, 1, b_n, 0)$, just
$(0)$ for the empty string. Splitting a block off the front of a bit string reads pairs $1\,b$, each
adding the bit $b$ to the block's payload, until a $0$, and fails if the string runs out first. For
a bit string $p = (p_0, \dots, p_{k-1})$, $\nu(p)$ is the natural number that the binary decoder of
natural numbers reads from it: $\nu(p) = 0$ when $k = 0$, and otherwise
$\nu(p) = \sum_{i < k} p_i 2^i$, plus $2^k$ when $p_{k-1} = 0$. An encoded row is the concatenation
of the self-delimiting forms of bit strings $p$, one per entry, the entry being $\nu(p)$. In each
mode an entry $n$ of the first row is read or skipped, and a value $v_1(n)$ is compared with a value
$v_2(n')$ for an entry $n'$ of the second row. In the duplicate mode (a member of the collection $C$
against a later member of $C$) every entry is read, $v_1(n) = n$ and $v_2(n') = n'$. In the cover
mode (a member of $C$ against a certificate row) every entry is read, $v_1(n) = n$ and
$v_2(n') = \lfloor n'/2 \rfloor$. In the operand mode $b$, for each side $b \in \{0, 1\}$ (a
certificate row against a later certificate row), the entry $n$ is read exactly when
$n \bmod 2 = b$, $v_1(n) = \lfloor n/2 \rfloor$ and $v_2(n') = \lfloor n'/2 \rfloor$. A certificate
row lists labeled entries: the entry $e$ carries the element $\lfloor e/2 \rfloor$, from the first
operand of the row's union operation when $e \bmod 2 = 0$ and from the second when $e \bmod 2 = 1$.

Given a mode and bit strings $r_1$ and $r_2$, the comparison works from the front. If $r_1$ is
empty, it returns true when $r_2$ is empty and false otherwise. Otherwise it splits a block with
payload $p$ off $r_1$. If the entry $\nu(p)$ is skipped, it compares the rest of $r_1$ with $r_2$.
If it is read, it returns false when $r_2$ is empty; otherwise it splits a block with payload $q$
off $r_2$, compares the two rests when $v_1(\nu(p)) = v_2(\nu(q))$, and returns false when not. It
fails when one of these splits fails.

Source: derived here. -/
def eqScan (md : Mode) (r₁ r₂ : List Bool) : Option Bool :=
  if r₁ = [] then some (decide (r₂ = [])) else
  match _h : undelimit r₁ with
  | some (p, r₁') =>
    if md.keep (decodeNat p) then
      if r₂ = [] then some false else
      match undelimit r₂ with
      | some (q, r₂') =>
        if md.v₁ (decodeNat p) = md.v₂ (decodeNat q) then eqScan md r₁' r₂' else some false
      | none => none
    else eqScan md r₁' r₂
  | none => none
termination_by r₁.length
decreasing_by all_goals exact undelimit_lt _h

/-- **Search for a matching encoded row.** Write booleans as bits, with false as $0$ and true as
$1$. The self-delimiting form of a bit string $(b_1, \dots, b_n)$ is $(1, b_1, \dots, 1, b_n, 0)$,
just $(0)$ for the empty string. Splitting a block off the front of a bit string reads pairs $1\,b$,
each adding the bit $b$ to the block's payload, until a $0$, and fails if the string runs out first.
For a bit string $p = (p_0, \dots, p_{k-1})$, $\nu(p)$ is the natural number that the binary decoder
of natural numbers reads from it: $\nu(p) = 0$ when $k = 0$, and otherwise
$\nu(p) = \sum_{i < k} p_i 2^i$, plus $2^k$ when $p_{k-1} = 0$. An encoded row is the concatenation
of the self-delimiting forms of bit strings $p$, one per entry, the entry being $\nu(p)$. The raw
verifier compares a first row with a second row in one of four modes: the duplicate mode (a member
of the collection $C$ against a later member of $C$), the cover mode (a member of $C$ against a
certificate row) and, for each side $b \in \{0, 1\}$, the operand mode $b$ (a certificate row
against a later certificate row). The comparison of an encoded first row with an encoded second row
in a mode reads both from the front, one block per entry. It returns true when the compared values
of the read entries of the first row and of the entries of the second row agree pair by pair and
both rows run out together, and false as soon as two compared values differ or one row still has an
entry to compare when the other has none. It fails when a block it reads cannot be split off. Given
a mode and bit strings $r$, an encoded first row, and $R$, the search splits blocks off the front of
$R$ one at a time, with payloads $u_1, u_2, \dots$, and compares $r$ with each $u_i$ in turn in that
mode. It returns true at the first $u_i$ for which the comparison returns true, and false when $R$
is empty or used up first. It fails when a block cannot be split off $R$, or when a comparison fails
before one returns true.

Source: derived here. -/
def anyScan (md : Mode) (r rows : List Bool) : Option Bool :=
  if rows = [] then some false else
  match _h : undelimit rows with
  | some (row, rows') =>
    match eqScan md r row with
    | some true => some true
    | some false => anyScan md r rows'
    | none => none
  | none => none
termination_by rows.length
decreasing_by exact undelimit_lt _h

/-- **Member loop of the raw ENSEMBLE COMPUTATION verifier.** Write booleans as bits, with false as
$0$ and true as $1$. The self-delimiting form of a bit string $(b_1, \dots, b_n)$ is
$(1, b_1, \dots, 1, b_n, 0)$, just $(0)$ for the empty string. Splitting a block off the front of a
bit string reads pairs $1\,b$, each adding the bit $b$ to the block's payload, until a $0$, and
fails if the string runs out first. For a bit string $p = (p_0, \dots, p_{k-1})$, $\nu(p)$ is the
natural number that the binary decoder of natural numbers reads from it: $\nu(p) = 0$ when $k = 0$,
and otherwise $\nu(p) = \sum_{i < k} p_i 2^i$, plus $2^k$ when $p_{k-1} = 0$. An encoded row is the
concatenation of the self-delimiting forms of bit strings $p$, one per entry, the entry being
$\nu(p)$. A certificate row lists labeled entries, the entry $e$ carrying the element
$\lfloor e/2 \rfloor$. Let $c$ be a bit string. In the duplicate mode the value compared for an
entry $n$ of $c$ is $n$, and for an entry $n'$ of the other bit string it is $n'$; in the cover mode
they are $n$ and $\lfloor n'/2 \rfloor$. The comparison of $c$ with a bit string $u$ in a mode works
from the front. If $c$ is empty, it returns true when $u$ is empty and false otherwise. Otherwise it
splits a block with payload $p$ off $c$; it returns false when $u$ is empty, and otherwise splits a
block with payload $q$ off $u$, returns false when the values compared for the entries $\nu(p)$ and
$\nu(q)$ differ, and otherwise compares the rest of $c$ with the rest of $u$. It fails when one of
these splits fails. The search for $c$ among the blocks of a bit string in a mode splits the blocks
off it one at a time, with payloads $u_1, u_2, \dots$, and compares $c$ with each $u_i$ in turn. It
returns true at the first $u_i$ for which the comparison returns true, and false when the bit string
is used up first. It fails when a block cannot be split off, or when a comparison fails before one
returns true. Given a natural number $m$ and bit strings $W$ and $C$, the loop accepts exactly when
$C$ is the concatenation of the self-delimiting forms of bit strings $c_1, \dots, c_n$, $n \ge 0$,
the encoded members of the collection, and for every $i \le n$:

* $c_i$ is the concatenation of the self-delimiting forms of bit strings $p_1, \dots, p_k$ with
  $\nu(p_1) < \dots < \nu(p_k) < m$;
* the search for $c_i$ among $c_{i+1}, \dots, c_n$ in the duplicate mode returns false;
* the search for $c_i$ among the blocks of $W$, the encoded certificate rows, in the cover mode
  returns true.

Source: derived here. -/
def outerC (m : ℕ) (W C : List Bool) : Bool :=
  if C = [] then true else
  match _h : undelimit C with
  | some (c, C') =>
    (locScan false m 0 0 0 c).isSome && anyScan .nodup c C' == some false &&
      anyScan .cover c W == some true && outerC m W C'
  | none => false
termination_by C.length
decreasing_by exact undelimit_lt _h

/-- **Row loop of the raw ENSEMBLE COMPUTATION verifier.** Write booleans as bits, with false as $0$
and true as $1$. The self-delimiting form of a bit string $(b_1, \dots, b_n)$ is
$(1, b_1, \dots, 1, b_n, 0)$, just $(0)$ for the empty string. Splitting a block off the front of a
bit string reads pairs $1\,b$, each adding the bit $b$ to the block's payload, until a $0$, and
fails if the string runs out first. For a bit string $p = (p_0, \dots, p_{k-1})$, $\nu(p)$ is the
natural number that the binary decoder of natural numbers reads from it: $\nu(p) = 0$ when $k = 0$,
and otherwise $\nu(p) = \sum_{i < k} p_i 2^i$, plus $2^k$ when $p_{k-1} = 0$. An encoded row is the
concatenation of the self-delimiting forms of bit strings $p$, one per entry, the entry being
$\nu(p)$. A certificate row lists labeled entries: the entry $e$ carries the element
$\lfloor e/2 \rfloor$, from the first operand of the row's union operation when $e$ is even and from
the second when $e$ is odd. In the operand mode $b$, for a side $b \in \{0, 1\}$, an entry $n$ of a
bit string $z$ is read when $n \bmod 2 = b$ and skipped otherwise; the value compared for a read
entry $n$ is $\lfloor n/2 \rfloor$, and for an entry $n'$ of the other bit string it is
$\lfloor n'/2 \rfloor$. The comparison of $z$ with a bit string $u$ in the operand mode $b$ works
from the front. If $z$ is empty, it returns true when $u$ is empty and false otherwise. Otherwise it
splits a block with payload $p$ off $z$. If the entry $\nu(p)$ is skipped, it compares the rest of
$z$ with $u$. If it is read, it returns false when $u$ is empty; otherwise it splits a block with
payload $q$ off $u$, returns false when the values compared for the entries $\nu(p)$ and $\nu(q)$
differ, and otherwise compares the rest of $z$ with the rest of $u$. It fails when one of these
splits fails. The search for $z$ among the blocks of a bit string in the operand mode $b$ splits the
blocks off it one at a time, with payloads $u_1, u_2, \dots$, and compares $z$ with each $u_i$ in
turn. It returns true at the first $u_i$ for which the comparison returns true, and false when the
bit string is used up first. It fails when a block cannot be split off, or when a comparison fails
before one returns true. Given a natural number $m$ and a bit string $W$, the loop returns a natural
number $n$ exactly when $W$ is the concatenation of the self-delimiting forms of bit strings
$w_1, \dots, w_n$, the encoded certificate rows, such that for every $i \le n$:

* $w_i$ is the concatenation of the self-delimiting forms of bit strings $p_1, \dots, p_k$ with
  $\lfloor \nu(p_1)/2 \rfloor < \dots < \lfloor \nu(p_k)/2 \rfloor < m$;
* for each $b \in \{0, 1\}$, exactly one index $j$ has $\nu(p_j) \bmod 2 = b$, or the search for
  $w_i$ among $w_{i+1}, \dots, w_n$ in the operand mode $b$ returns true.

Otherwise the loop fails.

Source: derived here. -/
def outerW (m : ℕ) (W : List Bool) : Option ℕ :=
  if W = [] then some 0 else
  match _h : undelimit W with
  | some (z, W') =>
    match locScan true m 0 0 0 z with
    | some (k₀, k₁) =>
      if (k₀ == 1 || anyScan (.op false) z W' == some true) &&
          (k₁ == 1 || anyScan (.op true) z W' == some true) then
        (outerW m W').map (· + 1)
      else none
    | none => none
  | none => none
termination_by W.length
decreasing_by exact undelimit_lt _h

/-- **Raw verifier for ENSEMBLE COMPUTATION.** Write booleans as bits, with false as $0$ and true as
$1$. The self-delimiting form of a bit string $(b_1, \dots, b_n)$ is $(1, b_1, \dots, 1, b_n, 0)$,
just $(0)$ for the empty string. Splitting a block off the front of a bit string reads pairs $1\,b$,
each adding the bit $b$ to the block's payload, until a $0$, and fails if the string runs out first.
For a bit string $p = (p_0, \dots, p_{k-1})$, $\nu(p)$ is the natural number that the binary decoder
of natural numbers reads from it: $\nu(p) = 0$ when $k = 0$, and otherwise
$\nu(p) = \sum_{i < k} p_i 2^i$, plus $2^k$ when $p_{k-1} = 0$. Given bit strings $x$, an encoded
instance, and $w$, an encoded certificate, the verifier splits two blocks off the front of $x$, with
payloads $M$ and $P$, and lets $E$ be the rest of $x$; it rejects when either split fails.
Otherwise, with $m = \nu(M)$ and $J = \nu(E)$, it accepts exactly when $0 < J$, the member loop
accepts $m$, $w$ and $P$, and the row loop on $m$ and $w$ returns a number at most $J$. When $w$ is
a concatenation of self-delimiting forms of bit strings that are themselves concatenations of
self-delimiting forms, the member loop accepts exactly when $P$ is a concatenation of
self-delimiting forms, one per member of the collection, and each member's entries, read as the
values $\nu$ of its blocks, are strictly increasing and below $m$, differ as a list from every later
member, and equal the list of elements of some certificate row encoded in $w$. The row loop returns
the number of blocks of $w$ when each block encodes a certificate row of labeled entries, the entry
$e$ carrying the element $\lfloor e/2 \rfloor$ from the first operand when $e$ is even and from the
second when $e$ is odd, whose elements are strictly increasing and below $m$ and whose list of
elements from each operand has exactly one entry or equals the list of elements of a later row;
otherwise it fails.

Source: derived here. -/
def check (x w : List Bool) : Bool :=
  match undelimit x with
  | none => false
  | some (M, R) =>
    match undelimit R with
    | none => false
    | some (Cp, E) =>
      decide (0 < decodeNat E) && outerC (decodeNat M) w Cp &&
        (outerW (decodeNat M) w).any (· ≤ decodeNat E)

/-! ### Decoder equations -/

/-- The list decoder of `List α`. -/
private abbrev dec {α : Type} [BitstringEncoding α] (x : List Bool) : Option (List α) :=
  bitDecode (α := List α) x

private theorem dec_nil {α : Type} [BitstringEncoding α] : dec (α := α) [] = some [] := rfl

private theorem dec_split {α : Type} [BitstringEncoding α] {x p r : List Bool}
    (h : undelimit x = some (p, r)) :
    dec (α := α) x = (bitDecode (α := α) p).bind fun a => (dec (α := α) r).map (a :: ·) := by
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h]
  exact Cslib.Complexity.PolynomialEncoding.decode_list_delimit p r

private theorem dec_bad {α : Type} [BitstringEncoding α] {x : List Bool} (hx : x ≠ [])
    (h : undelimit x = none) : dec (α := α) x = none :=
  Cslib.Complexity.PolynomialEncoding.decode_list_none_of_undelimit_none hx h

private theorem dec_eq_nil {α : Type} [BitstringEncoding α] {x : List Bool}
    (h : dec (α := α) x = some []) : x = [] := by
  by_contra hx
  cases hu : undelimit x with
  | none => rw [dec_bad hx hu] at h; cases h
  | some pr =>
    obtain ⟨p, r⟩ := pr
    rw [dec_split hu] at h
    cases hp : bitDecode (α := α) p <;> cases hr : dec (α := α) r <;>
      simp [hp, hr] at h

private theorem dec_eq_cons {α : Type} [BitstringEncoding α] {x : List Bool} {a : α} {l : List α}
    (h : dec (α := α) x = some (a :: l)) :
    ∃ p r, undelimit x = some (p, r) ∧ bitDecode (α := α) p = some a ∧ dec (α := α) r = some l := by
  have hx : x ≠ [] := by rintro rfl; cases h
  cases hu : undelimit x with
  | none => rw [dec_bad hx hu] at h; cases h
  | some pr =>
    obtain ⟨p, r⟩ := pr
    rw [dec_split hu] at h
    cases hp : bitDecode (α := α) p <;> cases hr : dec (α := α) r <;>
      simp only [hp, hr, Option.bind_some, Option.map_some, Option.bind_none, Option.map_none,
        reduceCtorEq, Option.some.injEq, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨p, r, rfl, hp, hr⟩

/-! ### The local scan -/

private theorem locScan_cons (lab : Bool) (m lo k₀ k₁ : ℕ) {r p r' : List Bool}
    (h : undelimit r = some (p, r')) :
    locScan lab m lo k₀ k₁ r =
      if (if lab then decodeNat p / 2 else decodeNat p) < m ∧
          lo ≤ (if lab then decodeNat p / 2 else decodeNat p) then
        locScan lab m ((if lab then decodeNat p / 2 else decodeNat p) + 1)
          (if lab && !side (decodeNat p) then k₀ + 1 else k₀)
          (if lab && side (decodeNat p) then k₁ + 1 else k₁) r'
      else none := by
  have hr : r ≠ [] := by rintro rfl; cases h
  rw [locScan]
  simp only [hr, ↓reduceIte]
  split
  · rename_i p' r'' heq
    rw [h] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rfl
  · rename_i heq; rw [h] at heq; cases heq

private theorem locScan_bad (lab : Bool) (m lo k₀ k₁ : ℕ) {r : List Bool} (hr : r ≠ [])
    (h : undelimit r = none) : locScan lab m lo k₀ k₁ r = none := by
  rw [locScan]
  simp only [hr, ↓reduceIte]
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rfl

/-- The local scan fails on an undecodable row. -/
private theorem locScan_of_dec_none (lab : Bool) (m : ℕ) :
    ∀ (r : List Bool), dec (α := ℕ) r = none →
      ∀ (lo k₀ k₁ : ℕ), locScan lab m lo k₀ k₁ r = none := by
  intro r
  induction h : r.length using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    subst h
    intro hr lo k₀ k₁
    by_cases h0 : r = []
    · subst h0; cases hr
    cases hu : undelimit r with
    | none => exact locScan_bad lab m lo k₀ k₁ h0 hu
    | some pr =>
      obtain ⟨p, r'⟩ := pr
      have hr' : dec (α := ℕ) r' = none := by
        rw [dec_split hu, decode_nat] at hr
        cases h' : dec (α := ℕ) r' <;> simp_all
      rw [locScan_cons lab m lo k₀ k₁ hu]
      exact ite_eq_right_iff.mpr fun _ => ih r'.length (undelimit_lt hu) r' rfl hr' _ _ _

/-- The local scan of an unlabeled row decides `rowOk`. -/
private theorem locScan_false (m k₀ k₁ : ℕ) {r : List Bool} {l : List ℕ} (hr : dec r = some l) :
    ∀ lo : ℕ, (locScan false m lo k₀ k₁ r).isSome = rowOk m lo l := by
  induction l generalizing r with
  | nil =>
    intro lo
    rw [dec_eq_nil hr, locScan]
    rfl
  | cons a l ih =>
    intro lo
    obtain ⟨p, r', hu, hp, hr'⟩ := dec_eq_cons hr
    rw [decode_nat] at hp
    cases hp
    rw [locScan_cons false m lo k₀ k₁ hu, rowOk]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : decodeNat p < m ∧ lo ≤ decodeNat p
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ih hr' (decodeNat p + 1)]
      simp [hc.1, hc.2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      by_cases h₁ : decodeNat p < m
      · have h₂ : ¬lo ≤ decodeNat p := fun h => hc ⟨h₁, h⟩
        simp [h₁, h₂]
      · simp [h₁]

/-- The local scan of a labeled row decides `rowOk` of its elements and counts the entries of
each operand. -/
private theorem locScan_true (m : ℕ) {r : List Bool} {l : List ℕ} (hr : dec r = some l) :
    ∀ (lo k₀ k₁ : ℕ), locScan true m lo k₀ k₁ r =
      if rowOk m lo (l.map val) then
        some (k₀ + (part false l).length, k₁ + (part true l).length)
      else none := by
  induction l generalizing r with
  | nil =>
    intro lo k₀ k₁
    rw [dec_eq_nil hr, locScan]
    rfl
  | cons a l ih =>
    intro lo k₀ k₁
    obtain ⟨p, r', hu, hp, hr'⟩ := dec_eq_cons hr
    rw [decode_nat] at hp
    cases hp
    rw [locScan_cons true m lo k₀ k₁ hu, List.map_cons, rowOk]
    simp only [↓reduceIte, Bool.true_and]
    have hv : val (decodeNat p) = decodeNat p / 2 := rfl
    by_cases hc : decodeNat p / 2 < m ∧ lo ≤ decodeNat p / 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ih hr']
      simp only [hv, hc.1, hc.2, decide_true, Bool.true_and]
      cases hs : side (decodeNat p) <;> simp [part, hs, Nat.add_assoc, Nat.add_comm 1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      by_cases h₁ : decodeNat p / 2 < m
      · have h₂ : ¬lo ≤ decodeNat p / 2 := fun h => hc ⟨h₁, h⟩
        simp [hv, h₁, h₂]
      · simp [hv, h₁]

/-! ### Row comparisons -/

/-- The values that the first row of a comparison contributes. -/
private def Mode.view₁ (md : Mode) (l : List ℕ) : List ℕ := (l.filter md.keep).map md.v₁

/-- The values that the second row of a comparison contributes. -/
private def Mode.view₂ (md : Mode) (l : List ℕ) : List ℕ := l.map md.v₂

private theorem eqScan_nil (md : Mode) (r₂ : List Bool) :
    eqScan md [] r₂ = some (decide (r₂ = [])) := by
  rw [eqScan]; rfl

private theorem eqScan_cons (md : Mode) {r₁ p r₁' : List Bool} (r₂ : List Bool)
    (h : undelimit r₁ = some (p, r₁')) :
    eqScan md r₁ r₂ =
      if md.keep (decodeNat p) then
        if r₂ = [] then some false else
        match undelimit r₂ with
        | some (q, r₂') =>
          if md.v₁ (decodeNat p) = md.v₂ (decodeNat q) then eqScan md r₁' r₂' else some false
        | none => none
      else eqScan md r₁' r₂ := by
  have hr : r₁ ≠ [] := by rintro rfl; cases h
  rw [eqScan]
  simp only [hr, ↓reduceIte]
  split
  · rename_i p' r'' heq
    rw [h] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rfl
  · rename_i heq; rw [h] at heq; cases heq

private theorem eqScan_bad (md : Mode) {r₁ : List Bool} (r₂ : List Bool) (hr : r₁ ≠ [])
    (h : undelimit r₁ = none) : eqScan md r₁ r₂ = none := by
  rw [eqScan]
  simp only [hr, ↓reduceIte]
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rfl

/-- On decodable rows, `eqScan` compares the views of the two rows. -/
private theorem eqScan_eq (md : Mode) {r₁ : List Bool} {l₁ : List ℕ} (h₁ : dec r₁ = some l₁) :
    ∀ {r₂ : List Bool} {l₂ : List ℕ}, dec r₂ = some l₂ →
      eqScan md r₁ r₂ = some (md.view₁ l₁ == md.view₂ l₂) := by
  induction l₁ generalizing r₁ with
  | nil =>
    intro r₂ l₂ h₂
    rw [dec_eq_nil h₁, eqScan_nil]
    cases l₂ with
    | nil => rw [dec_eq_nil h₂]; rfl
    | cons b l₂ =>
      have : r₂ ≠ [] := by rintro rfl; cases h₂
      simp [this, Mode.view₁, Mode.view₂]
  | cons a l₁ ih =>
    intro r₂ l₂ h₂
    obtain ⟨p, r₁', hu, hp, hr⟩ := dec_eq_cons h₁
    rw [decode_nat] at hp
    cases hp
    rw [eqScan_cons md r₂ hu]
    by_cases hk : md.keep (decodeNat p) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
      cases l₂ with
      | nil =>
        rw [dec_eq_nil h₂]
        simp [Mode.view₁, Mode.view₂, hk]
      | cons b l₂ =>
        obtain ⟨q, r₂', hv, hq, hr₂⟩ := dec_eq_cons h₂
        rw [decode_nat] at hq
        cases hq
        have hne : r₂ ≠ [] := by rintro rfl; cases hv
        simp only [hne, ↓reduceIte, hv]
        by_cases he : md.v₁ (decodeNat p) = md.v₂ (decodeNat q)
        · simp [he, ih hr hr₂, Mode.view₁, Mode.view₂, hk]
        · simp [he, Mode.view₁, Mode.view₂, hk]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), ih hr h₂]
      simp [Mode.view₁, hk]

private theorem anyScan_nil (md : Mode) (r : List Bool) : anyScan md r [] = some false := by
  rw [anyScan]; rfl

private theorem anyScan_cons (md : Mode) (r : List Bool) {rows row rows' : List Bool}
    (h : undelimit rows = some (row, rows')) :
    anyScan md r rows = match eqScan md r row with
      | some true => some true
      | some false => anyScan md r rows'
      | none => none := by
  have hr : rows ≠ [] := by rintro rfl; cases h
  rw [anyScan]
  simp only [hr, ↓reduceIte]
  split
  · rename_i p' r'' heq
    rw [h] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rfl
  · rename_i heq; rw [h] at heq; cases heq

private theorem anyScan_bad (md : Mode) (r : List Bool) {rows : List Bool} (hr : rows ≠ [])
    (h : undelimit rows = none) : anyScan md r rows = none := by
  rw [anyScan]
  simp only [hr, ↓reduceIte]
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rfl

/-- On decodable rows, `anyScan` asks whether some row matches. -/
private theorem anyScan_eq (md : Mode) {r : List Bool} {l : List ℕ} (hr : dec r = some l) :
    ∀ {rows : List Bool} {ls : List (List ℕ)}, dec rows = some ls →
      anyScan md r rows = some (ls.any fun l₂ => md.view₁ l == md.view₂ l₂) := by
  intro rows ls h
  induction ls generalizing rows with
  | nil => rw [dec_eq_nil h, anyScan_nil]; rfl
  | cons l₂ ls ih =>
    obtain ⟨row, rows', hu, hrow, hrows⟩ := dec_eq_cons h
    rw [anyScan_cons md r hu, eqScan_eq md hr hrow, ih hrows, List.any_cons]
    cases (md.view₁ l == md.view₂ l₂) <;> rfl

/-! ### The outer loops -/

private theorem view₁_plain (md : Mode) (h : ∀ n, md.keep n = true ∧ md.v₁ n = n) :
    ∀ l : List ℕ, md.view₁ l = l
  | [] => rfl
  | a :: l => by
    have := view₁_plain md h l
    simp only [Mode.view₁, List.filter_cons, (h a).1, ↓reduceIte, List.map_cons, (h a).2] at this ⊢
    rw [this]

private theorem view_nodup (l l₂ : List ℕ) :
    (Mode.nodup.view₁ l == Mode.nodup.view₂ l₂) = (l == l₂) := by
  rw [view₁_plain .nodup (fun _ => ⟨rfl, rfl⟩)]
  change (l == l₂.map fun n => n) = (l == l₂)
  rw [List.map_id']

private theorem view_cover (l l₂ : List ℕ) :
    (Mode.cover.view₁ l == Mode.cover.view₂ l₂) = (l₂.map val == l) := by
  rw [view₁_plain .cover (fun _ => ⟨rfl, rfl⟩), Bool.beq_comm]
  rfl

private theorem view_op (b : Bool) (l l₂ : List ℕ) :
    ((Mode.op b).view₁ l == (Mode.op b).view₂ l₂) = (l₂.map val == part b l) := by
  rw [Bool.beq_comm]
  rfl

private theorem opt_beq_false (b : Bool) : (some b == some false) = !b := by cases b <;> rfl

private theorem opt_beq_true (b : Bool) : (some b == some true) = b := by cases b <;> rfl

private theorem outerC_nil (m : ℕ) (W : List Bool) : outerC m W [] = true := by
  rw [outerC]; rfl

private theorem outerC_cons (m : ℕ) (W : List Bool) {C c C' : List Bool}
    (h : undelimit C = some (c, C')) :
    outerC m W C = ((locScan false m 0 0 0 c).isSome && anyScan .nodup c C' == some false &&
      anyScan .cover c W == some true && outerC m W C') := by
  have hr : C ≠ [] := by rintro rfl; cases h
  rw [outerC]
  simp only [hr, ↓reduceIte]
  split
  · rename_i p' r'' heq
    rw [h] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rfl
  · rename_i heq; rw [h] at heq; cases heq

private theorem outerC_bad (m : ℕ) (W : List Bool) {C : List Bool} (hC : C ≠ [])
    (h : undelimit C = none) : outerC m W C = false := by
  rw [outerC]
  simp only [hC, ↓reduceIte]
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rfl

/-- On a decodable certificate, the loop over the members of `C` decides `checkC`. -/
private theorem outerC_iff (m : ℕ) {W : List Bool} {Ws : List (List ℕ)} (hW : dec W = some Ws) :
    ∀ C : List Bool, outerC m W C = true ↔
      ∃ Cs : List (List ℕ), dec C = some Cs ∧ checkC m Ws Cs = true := by
  intro C
  induction h : C.length using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    subst h
    by_cases hC : C = []
    · subst hC
      simp [outerC_nil, dec_nil, checkC]
    cases hu : undelimit C with
    | none =>
      rw [outerC_bad m W hC hu, dec_bad hC hu]
      simp
    | some pr =>
      obtain ⟨c, C'⟩ := pr
      rw [outerC_cons m W hu, dec_split hu]
      have ih' := ih C'.length (undelimit_lt hu) C' rfl
      cases hc : dec (α := ℕ) c with
      | none =>
        rw [locScan_of_dec_none false m c hc]
        simp only [dec] at hc
        simp [hc]
      | some l =>
        have hc' := hc
        simp only [dec] at hc'
        simp only [hc', Option.bind_some]
        rw [locScan_false m 0 0 hc 0]
        constructor
        · intro h'
          simp only [Bool.and_eq_true] at h'
          obtain ⟨⟨⟨hl, hnd⟩, hcov⟩, hrest⟩ := h'
          obtain ⟨Cs', hCs', hck⟩ := ih'.mp hrest
          refine ⟨l :: Cs', by simp [hCs'], ?_⟩
          rw [anyScan_eq .nodup hc hCs', opt_beq_false, Bool.not_eq_true'] at hnd
          rw [anyScan_eq .cover hc hW, opt_beq_true] at hcov
          simp only [checkC, hl, hck, Bool.true_and, Bool.and_true, Bool.and_eq_true,
            Bool.not_eq_true']
          refine ⟨?_, ?_⟩
          · rw [List.contains_eq_any_beq]
            simpa only [view_nodup] using hnd
          · simpa [view_cover] using hcov
        · rintro ⟨Cs, hCs, hck⟩
          cases hd : dec (α := List ℕ) C' with
          | none => simp [hd] at hCs
          | some Cs' =>
            simp only [hd, Option.map_some, Option.some.injEq] at hCs
            subst hCs
            simp only [checkC, Bool.and_eq_true, Bool.not_eq_true'] at hck
            obtain ⟨⟨⟨hl, hnd⟩, hcov⟩, hrest⟩ := hck
            rw [anyScan_eq .nodup hc hd, anyScan_eq .cover hc hW, hl, opt_beq_false, opt_beq_true]
            simp only [ih'.mpr ⟨Cs', hd, hrest⟩, Bool.and_true, Bool.true_and,
              Bool.and_eq_true, Bool.not_eq_true']
            refine ⟨?_, ?_⟩
            · rw [List.contains_eq_any_beq] at hnd
              simpa only [view_nodup] using hnd
            · simpa [view_cover] using hcov

private theorem outerW_nil (m : ℕ) : outerW m [] = some 0 := by
  rw [outerW]; rfl

private theorem outerW_cons (m : ℕ) {W z W' : List Bool} (h : undelimit W = some (z, W')) :
    outerW m W = match locScan true m 0 0 0 z with
      | some (k₀, k₁) =>
        if (k₀ == 1 || anyScan (.op false) z W' == some true) &&
            (k₁ == 1 || anyScan (.op true) z W' == some true) then
          (outerW m W').map (· + 1)
        else none
      | none => none := by
  have hr : W ≠ [] := by rintro rfl; cases h
  rw [outerW]
  simp only [hr, ↓reduceIte]
  split
  · rename_i p' r'' heq
    rw [h] at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rfl
  · rename_i heq; rw [h] at heq; cases heq

private theorem outerW_bad (m : ℕ) {W : List Bool} (hW : W ≠ []) (h : undelimit W = none) :
    outerW m W = none := by
  rw [outerW]
  simp only [hW, ↓reduceIte]
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rfl

/-- The loop over the certificate rows counts the rows of a decodable certificate that passes
`checkW`, and fails otherwise. -/
private theorem outerW_eq (m : ℕ) : ∀ W : List Bool, outerW m W =
    match dec (α := List ℕ) W with
    | some Ws => if checkW m Ws then some Ws.length else none
    | none => none := by
  intro W
  induction h : W.length using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    subst h
    by_cases hW : W = []
    · subst hW
      rw [outerW_nil, dec_nil]
      rfl
    cases hu : undelimit W with
    | none => rw [outerW_bad m hW hu, dec_bad hW hu]
    | some pr =>
      obtain ⟨z, W'⟩ := pr
      rw [outerW_cons m hu, dec_split hu, ih W'.length (undelimit_lt hu) W' rfl]
      cases hz : dec (α := ℕ) z with
      | none =>
        rw [locScan_of_dec_none true m z hz]
        simp only [dec] at hz
        rw [hz]
        rfl
      | some l =>
        have hz' := hz
        simp only [dec] at hz'
        simp only [hz', Option.bind_some]
        rw [locScan_true m hz]
        cases hd : dec (α := List ℕ) W' with
        | none =>
          by_cases hr : rowOk m 0 (l.map val) = true
          · simp only [hr, ↓reduceIte]
            split_ifs <;> rfl
          · simp [hr]
        | some Ws' =>
          simp only [Option.map_some, checkW]
          rw [anyScan_eq (.op false) hz hd, anyScan_eq (.op true) hz hd, opt_beq_true,
            opt_beq_true]
          by_cases hr : rowOk m 0 (l.map val) = true
          · simp only [hr, ↓reduceIte, Bool.true_and]
            simp only [Nat.zero_add, view_op, opOk]
            by_cases hc : checkW m Ws' = true
            · simp only [hc, ↓reduceIte, Bool.and_true]
              split_ifs <;> simp
            · simp only [hc, Bool.and_false]
              split_ifs <;> simp_all
          · simp [hr]

private theorem decode_pair {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    (x : List Bool) :
    bitDecode (α := β × γ) x =
      match undelimit x with
      | none => none
      | some (block, rest) =>
        match bitDecode (α := β) block, bitDecode (α := γ) rest with
        | some a, some b => some (a, b)
        | _, _ => none := rfl

/-- The instance decoder in terms of the three raw blocks. -/
private theorem decode_instance (x : List Bool) :
    bitDecode (α := EnsembleComputationInstance) x =
      match undelimit x with
      | none => none
      | some (M, R) =>
        match undelimit R with
        | none => none
        | some (Cp, E) => (dec (α := List ℕ) Cp).map fun C => (decodeNat M, C, decodeNat E) := by
  simp only [dec]
  rw [decode_pair]
  cases hx : undelimit x with
  | none => rfl
  | some pr =>
    obtain ⟨M, R⟩ := pr
    dsimp only
    rw [decode_pair, decode_nat]
    cases hR : undelimit R with
    | none => rfl
    | some qr =>
      obtain ⟨Cp, E⟩ := qr
      dsimp only
      rw [decode_nat]
      cases bitDecode (α := List (List ℕ)) Cp <;> rfl

/-- **The raw verifier decides the certificate check.** For bit strings $x$ and $w$, the raw
verifier for ENSEMBLE COMPUTATION, which checks an encoded certificate $w$ against an encoded
instance $x$ by scans over their self-delimiting blocks, accepts $(x, w)$ exactly when the canonical
decoder reads an instance $(m, C, J)$ from $x$ and a list $W$ of rows from $w$, and $W$ passes the
certificate check for $(m, C, J)$. Here $m$ and $J$ are natural numbers, and $C$ and $W$ are finite
lists of finite lists of natural numbers. Write booleans as bits, with false as $0$ and true as $1$.
The self-delimiting form of a bit string $(b_1, \dots, b_n)$ is $(1, b_1, \dots, 1, b_n, 0)$, just
$(0)$ for the empty string. Splitting a block off the front of a bit string reads pairs $1\,b$, each
adding the bit $b$ to the block's payload, until a $0$, and fails if the string runs out first. For
a bit string $p = (p_0, \dots, p_{k-1})$, $\nu(p)$ is the natural number that the binary decoder of
natural numbers reads from it: $\nu(p) = 0$ when $k = 0$, and otherwise
$\nu(p) = \sum_{i < k} p_i 2^i$, plus $2^k$ when $p_{k-1} = 0$. The canonical decoder reads a pair
as a block split off the front, for the first component, followed by the rest, for the second; a
list as a concatenation of self-delimiting forms, one per entry; and a natural number from any bit
string $p$ as $\nu(p)$. It fails when a split fails. The certificate check for $(m, C, J)$ asks of a
finite list $W$ of rows that $0 < J$, that $W$ have at most $J$ rows, that every member of $C$ be
strictly increasing with entries below $m$, listed once and equal to the list of elements of some
row, and that the elements of every row be strictly increasing and below $m$, with each operand part
(the list of the elements a row takes from one operand) a single element or the list of elements of
a later row. Here a row is a finite list of natural numbers read as labeled entries: the entry $e$
carries the element $\lfloor e/2 \rfloor$, from the first operand when $e$ is even and from the
second when $e$ is odd.

Source: derived here. -/
theorem check_iff (x w : List Bool) : check x w = true ↔
    ∃ m C J W, bitDecode (α := EnsembleComputationInstance) x = some (m, C, J) ∧
      bitDecode (α := List (List ℕ)) w = some W ∧ ok m J C W = true := by
  change _ ↔ ∃ m C J W, _ ∧ dec (α := List ℕ) w = some W ∧ ok m J C W = true
  rw [decode_instance]
  unfold check
  cases hx : undelimit x with
  | none => simp
  | some pr =>
    obtain ⟨M, R⟩ := pr
    cases hR : undelimit R with
    | none => simp [hR]
    | some qr =>
      obtain ⟨Cp, E⟩ := qr
      simp only [hR]
      rw [outerW_eq]
      cases hw : dec (α := List ℕ) w with
      | none => simp
      | some Ws =>
        rw [Bool.and_eq_true, Bool.and_eq_true, outerC_iff (decodeNat M) hw]
        constructor
        · rintro ⟨⟨hJ, Cs, hCs, hck⟩, hW⟩
          refine ⟨decodeNat M, Cs, decodeNat E, Ws, by simp [hCs], rfl, ?_⟩
          by_cases hc : checkW (decodeNat M) Ws = true
          · simp only [hc, ↓reduceIte, Option.any_some, decide_eq_true_eq] at hW
            simp only [ok, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨by simpa using hJ, hW⟩, hck⟩, hc⟩
          · simp [hc] at hW
        · rintro ⟨m, C, J, W, hdec, hW, hok⟩
          cases hd : dec (α := List ℕ) Cp with
          | none => simp [hd] at hdec
          | some Cs =>
            simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdec
            obtain ⟨rfl, rfl, rfl⟩ := hdec
            cases hW
            simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
            obtain ⟨⟨⟨hJ, hl⟩, hck⟩, hc⟩ := hok
            refine ⟨⟨by simpa using hJ, Cs, rfl, hck⟩, ?_⟩
            simp [hc, hl]

/-! ### Certificate length -/

private theorem rows_encode_length_le (W : List (List ℕ)) (R E : ℕ)
    (hR : ∀ r ∈ W, r.length ≤ R) (hE : ∀ r ∈ W, ∀ e ∈ r, e.size ≤ E) :
    (bitEncode W).length ≤ W.length * (2 * (R * (2 * E + 1)) + 1) := by
  induction W with
  | nil => change 0 ≤ 0 * _; simp
  | cons r W ih =>
    have hr := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le r E
      (hE r List.mem_cons_self)
    have hr' : r.length * (2 * E + 1) ≤ R * (2 * E + 1) :=
      Nat.mul_le_mul_right _ (hR r List.mem_cons_self)
    have ht := ih (fun r' h => hR r' (List.mem_cons_of_mem _ h))
      (fun r' h => hE r' (List.mem_cons_of_mem _ h))
    change (delimit (bitEncode r) ++ bitEncode W).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_length_le {Cp : List Bool} : ∀ {C : List (List ℕ)},
    dec (α := List ℕ) Cp = some C → (C.map List.length).sum ≤ Cp.length := by
  intro C
  induction C generalizing Cp with
  | nil => intro; simp
  | cons c C ih =>
    intro h
    obtain ⟨p, r, hu, hp, hr⟩ := dec_eq_cons h
    have hc := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hp
    have := ih hr
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu]
    simp only [List.map_cons, List.sum_cons, List.length_append, length_delimit]
    omega

private theorem size_le_of_lt_two_mul {e m : ℕ} (h : e < 2 * m) : e.size ≤ m.size + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self m
  rw [Nat.pow_succ]
  omega

/-- **Certificate characterization of ENSEMBLE COMPUTATION.** For every bit string $x$, of length
$|x|$, the decision problem ENSEMBLE COMPUTATION accepts $x$ exactly when some bit string $w$ of
length at most $32(|x| + 1)^3$ makes the raw verifier accept $(x, w)$. The raw verifier is the
function on pairs of bit strings that checks an encoded certificate $w$ against an encoded instance
$x$ by scans over their self-delimiting blocks. It accepts $(x, w)$ exactly when the canonical
decoder reads an instance $(m, C, J)$ from $x$ and a list $W$ of rows from $w$, and $W$ passes the
certificate check for $(m, C, J)$. Here $m$ and $J$ are natural numbers, and $C$ and $W$ are finite
lists of finite lists of natural numbers.

The decision problem accepts $x$ exactly when the canonical decoder reads from $x$ an instance
$(m, C, J)$ that is well formed and feasible. Well formed means that every member of $C$ is strictly
increasing with entries below $m$, no member is listed twice, and $0 < J$. Feasible means that for
some $j \le J$ there are subsets $z_1, \dots, z_j$ of $A = \{0, \dots, m - 1\}$ and operands $x_t$,
$y_t$ for $t = 1, \dots, j$, each a singleton $\{a\}$ with $a \in A$ or an earlier set $z_k$ with
$k < t$, such that $x_t$ and $y_t$ are disjoint and $z_t = x_t \cup y_t$ for every $t$, and for
every member $c$ of $C$ some $z_t$ is the set of the entries of $c$ that lie in $A$.

Write booleans as bits, with false as $0$ and true as $1$. The self-delimiting form of a bit string
$(b_1, \dots, b_n)$ is $(1, b_1, \dots, 1, b_n, 0)$, just $(0)$ for the empty string. Splitting a
block off the front of a bit string reads pairs $1\,b$, each adding the bit $b$ to the block's
payload, until a $0$, and fails if the string runs out first. For a bit string
$p = (p_0, \dots, p_{k-1})$, $\nu(p)$ is the natural number that the binary decoder of natural
numbers reads from it: $\nu(p) = 0$ when $k = 0$, and otherwise $\nu(p) = \sum_{i < k} p_i 2^i$,
plus $2^k$ when $p_{k-1} = 0$. The canonical decoder reads a pair as a block split off the front,
for the first component, followed by the rest, for the second; a list as a concatenation of
self-delimiting forms, one per entry; and a natural number from any bit string $p$ as $\nu(p)$. It
fails when a split fails.

The certificate check for $(m, C, J)$ asks of a finite list $W$ of rows that $0 < J$, that $W$ have
at most $J$ rows, that every member of $C$ be strictly increasing with entries below $m$, listed
once and equal to the list of elements of some row, and that the elements of every row be strictly
increasing and below $m$, with each operand part (the list of the elements a row takes from one
operand) a single element or the list of elements of a later row. Here a row is a finite list of
natural numbers read as labeled entries: the entry $e$ carries the element $\lfloor e/2 \rfloor$,
from the first operand when $e$ is even and from the second when $e$ is odd.

Source: derived here. -/
theorem dec_iff_check (x : List Bool) :
    ensembleComputationDec x = true ↔
      ∃ w : List Bool, w.length ≤ 32 * (x.length + 1) ^ 3 ∧ check x w = true := by
  constructor
  · intro hx
    unfold ensembleComputationDec at hx
    cases hd : bitDecode (α := EnsembleComputationInstance) x with
    | none => rw [hd] at hx; cases hx
    | some i =>
      obtain ⟨m, C, J⟩ := i
      rw [hd] at hx
      simp only [decide_eq_true_eq] at hx
      obtain ⟨W, hok, hl, hR, hE⟩ := exists_ok hx.1 hx.2
      refine ⟨bitEncode W, ?_, (check_iff x _).mpr ⟨m, C, J, W, hd, bitDecode_bitEncode W, hok⟩⟩
      -- the sizes of the instance
      have hdx := hd
      rw [decode_instance] at hdx
      cases hu : undelimit x with
      | none => rw [hu] at hdx; cases hdx
      | some pr =>
        obtain ⟨M, R⟩ := pr
        rw [hu] at hdx
        cases hv : undelimit R with
        | none => simp [hv] at hdx
        | some qr =>
          obtain ⟨Cp, E⟩ := qr
          simp only [hv] at hdx
          cases hC : dec (α := List ℕ) Cp with
          | none => rw [hC] at hdx; cases hdx
          | some C' =>
            rw [hC] at hdx
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdx
            obtain ⟨rfl, rfl, rfl⟩ := hdx
            have hx' : x = delimit M ++ (delimit Cp ++ E) := by
              rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu,
                (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hv]
            have hS := sum_length_le hC
            have hm : (decodeNat M).size ≤ M.length + 1 := by
              have := Cslib.Complexity.FramedCNF.length_normalizeNat_le M
              rwa [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
                MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at this
            set n := x.length with hn
            have hxl : 2 * M.length + 1 + (2 * Cp.length + 1) ≤ n := by
              rw [hn, hx']
              simp only [List.length_append, length_delimit]
              omega
            set S := (C'.map List.length).sum with hSdef
            have hb := rows_encode_length_le W (2 * S) ((decodeNat M).size + 1) hR
              (fun r hr e he => size_le_of_lt_two_mul (hE r hr e he))
            have h₁ : W.length ≤ n := by omega
            have h₂ : 2 * S ≤ 2 * n := by omega
            have h₃ : (decodeNat M).size + 1 ≤ n + 1 := by omega
            calc (bitEncode W).length
                ≤ W.length * (2 * (2 * S * (2 * ((decodeNat M).size + 1) + 1)) + 1) := hb
              _ ≤ n * (2 * (2 * n * (2 * (n + 1) + 1)) + 1) := by
                apply Nat.mul_le_mul h₁
                have := Nat.mul_le_mul h₂ (show 2 * ((decodeNat M).size + 1) + 1 ≤
                  2 * (n + 1) + 1 by omega)
                omega
              _ ≤ 32 * (n + 1) ^ 3 := by
                ring_nf; have := Nat.zero_le (n ^ 2); have := Nat.zero_le (n ^ 3); linarith
  · rintro ⟨w, -, hw⟩
    obtain ⟨m, C, J, W, hd, -, hok⟩ := (check_iff x w).mp hw
    unfold ensembleComputationDec
    rw [hd]
    simpa using ok_sound hok

/-! ## The verifier machine -/

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
  (eqRaw ltRaw moveAll eqRaw_test ltRaw_test ltSer ltSer_false_encodeNat)

section Machine

private instance instFintypeMode : Fintype Mode :=
  Fintype.ofList [.nodup, .cover, .op false, .op true] (by
    intro md; cases md with
    | op b => cases b <;> decide
    | _ => decide)

private inductive K
  | x | w | mraw | mn | jj | cO | row | cur | rows | row2 | pay | num | num2 | lo | cnt | n0 | n1
  | splitTemp | normTemp | copyTemp | s1 | s2 | incrTemp
  deriving DecidableEq

private def keys : List K :=
  [.x, .w, .mraw, .mn, .jj, .cO, .row, .cur, .rows, .row2, .pay, .num, .num2, .lo, .cnt, .n0,
    .n1, .splitTemp, .normTemp, .copyTemp, .s1, .s2, .incrTemp]

private theorem mem_keys (k : K) : k ∈ keys := by cases k <;> decide

private instance instFintypeK : Fintype K := Fintype.ofList keys mem_keys

/-- Block splitting sites. -/
private inductive SplitSite
  | top1 | top2 | outC | outW | any (md : Mode) | loc (lab : Bool) | eq₁ (md : Mode)
  | eq₂ (md : Mode)
  deriving DecidableEq, Fintype

/-- Number normalization sites. -/
private inductive NormSite | jj | mn | loc (lab : Bool) | eq₁ (md : Mode) | eq₂ (md : Mode)
  deriving DecidableEq, Fintype

/-- Strict comparison sites: the entry below `m`, the entry at least the lower bound, and `J`
below the number of rows. -/
private inductive LtSite | bound (lab : Bool) | order (lab : Bool) | count
  deriving DecidableEq, Fintype

/-- Increment sites: the lower bound of a local scan and the row counter. -/
private inductive IncrSite | lo (lab : Bool) | cnt
  deriving DecidableEq, Fintype

/-- Copy sites. -/
private inductive CopySite | loc (lab : Bool) | nodup | cover | op (b : Bool) | any (md : Mode)
  deriving DecidableEq, Fintype

/-- Cleanup sites. -/
private inductive CleanSite
  | lo (lab : Bool) | locEnd (lab : Bool) | skip (b : Bool) | step (md : Mode)
  | eqDone (md : Mode) (res : Bool) | anyHit (md : Mode) | rowEnd (lab : Bool)
  deriving DecidableEq, Fintype

private inductive Lab
  | split (s : SplitSite) (l : PairSplit.Lab)
  | norm (s : NormSite) (l : NormalizeMachine.Lab)
  | lt (s : LtSite) (f : Bool) | ltR₁ (s : LtSite) (o : Bool) | ltR₂ (s : LtSite) (o : Bool)
  | eq (md : Mode) | eqR₁ (md : Mode) (o : Bool) | eqR₂ (md : Mode) (o : Bool)
  | incr (s : IncrSite) (back : Bool)
  | copy (s : CopySite) (second : Bool)
  | move (lab : Bool) (second : Bool)
  | clean (s : CleanSite)
  | popLoc | popEq₁ (b : Bool) | popEq₂ (md : Mode)
  | checkJ | outerC | loc (lab : Bool) | eqLoop (md : Mode) | peek₂ (md : Mode) | any (md : Mode)
  | outerW | test (b : Bool) | yes | no
  deriving DecidableEq, Fintype

/-! ### Stack assignments of the sites -/

private def splitIn : SplitSite → K
  | .top1 | .top2 => .x | .outC => .cO | .outW => .w | .any _ => .rows | .loc _ => .cur
  | .eq₁ _ => .cur | .eq₂ _ => .row2

private def splitOut : SplitSite → K
  | .top1 => .mraw | .top2 => .cO | .outC | .outW => .row | .any _ => .row2
  | .loc _ | .eq₁ _ | .eq₂ _ => .pay

private def normIn : NormSite → K
  | .jj => .x | .mn => .mraw | _ => .pay

private def normOut : NormSite → K
  | .jj => .jj | .mn => .mn | .loc _ | .eq₁ _ => .num | .eq₂ _ => .num2

private def ltArgs : LtSite → K × K
  | .bound _ => (.num, .mn) | .order _ => (.num, .lo) | .count => (.jj, .cnt)

private def incrStk : IncrSite → K
  | .lo _ => .lo | .cnt => .cnt

private def copySrc : CopySite → K
  | .loc _ | .any _ => .row | .nodup => .cO | .cover | .op _ => .w

private def copyDst : CopySite → K
  | .loc _ | .any _ => .cur | .nodup | .cover | .op _ => .rows

private def nStk : Bool → K
  | false => .n0 | true => .n1

private def cleanKs : CleanSite → List K
  | .lo _ | .locEnd _ => [.lo]
  | .skip _ => [.num]
  | .step _ => [.num, .num2]
  | .eqDone _ _ => [.cur, .row2, .num, .num2]
  | .anyHit _ => [.rows]
  | .rowEnd false => [.row]
  | .rowEnd true => [.row, .n0, .n1]

/-! ### Continuations -/

private def afterSplit : SplitSite → Lab
  | .top1 => .split .top2 .read
  | .top2 => .norm .jj (.read none)
  | .outC => .copy (.loc false) false
  | .outW => .incr .cnt false
  | .any md => .copy (.any md) false
  | .loc lab => .norm (.loc lab) (.read none)
  | .eq₁ md => .norm (.eq₁ md) (.read none)
  | .eq₂ md => .norm (.eq₂ md) (.read none)

private def afterNorm : NormSite → Lab
  | .jj => .checkJ
  | .mn => .outerC
  | .loc true => .popLoc
  | .loc false => .lt (.bound false) false
  | .eq₁ (.op b) => .popEq₁ b
  | .eq₁ .nodup => .peek₂ .nodup
  | .eq₁ .cover => .peek₂ .cover
  | .eq₂ .nodup => .eq .nodup
  | .eq₂ md => .popEq₂ md

private def afterLt : LtSite → Bool → Lab
  | .bound lab, true => .lt (.order lab) false
  | .order _, true => .no
  | .order lab, false => .clean (.lo lab)
  | .count, true => .no
  | .count, false => .yes
  | .bound _, false => .no

private def afterEq (md : Mode) : Bool → Lab
  | true => .clean (.step md)
  | false => .clean (.eqDone md false)

private def afterIncr : IncrSite → Lab
  | .lo lab => .loc lab
  | .cnt => .copy (.loc true) false

private def afterCopy : CopySite → Lab
  | .loc lab => .loc lab
  | .nodup => .any .nodup
  | .cover => .any .cover
  | .op b => .any (.op b)
  | .any md => .eqLoop md

/-- After the operand test `b` succeeds: the next operand, or the end of the row. -/
private def testOne : Bool → Lab
  | false => .test true
  | true => .clean (.rowEnd true)

private def afterAny : Mode → Bool → Lab
  | .nodup, true => .no
  | .nodup, false => .copy .cover false
  | .cover, true => .clean (.rowEnd false)
  | .cover, false => .no
  | .op b, true => testOne b
  | .op _, false => .no

private def afterClean : CleanSite → Lab
  | .lo lab => .move lab false
  | .locEnd false => .copy .nodup false
  | .locEnd true => .test false
  | .skip b => .eqLoop (.op b)
  | .step md => .eqLoop md
  | .eqDone md true => .clean (.anyHit md)
  | .eqDone md false => .any md
  | .anyHit md => afterAny md true
  | .rowEnd false => .outerC
  | .rowEnd true => .outerW

private def splitLabel (s : SplitSite) : PairSplit.Lab → Lab
  | .good => afterSplit s
  | .bad => .no
  | l => .split s l

private def normLabel (s : NormSite) : NormalizeMachine.Lab → Lab
  | .done => afterNorm s
  | l => .norm s l

/-! ### Embeddings -/

private def boolEmb {A : Type} (f : A → K) (hf : Injective f) :
    SEmb (fun _ : A => Bool) (fun _ : K => Bool) :=
  ⟨f, hf, fun _ => Equiv.refl _⟩

private def splitKey (s : SplitSite) : PairSplit.K → K
  | .input => splitIn s
  | .left => splitOut s
  | .scratch => .splitTemp

private def splitEmb (s : SplitSite) : SEmb (fun _ : PairSplit.K => Bool) (fun _ : K => Bool) :=
  boolEmb (splitKey s) (by
    intro a b h
    cases s <;> cases a <;> cases b <;> simp_all [splitKey, splitIn, splitOut])

private def normKey (s : NormSite) : NormalizeMachine.K → K
  | .input => normIn s
  | .output => normOut s
  | .buffer => .normTemp

private def normEmb (s : NormSite) :
    SEmb (fun _ : NormalizeMachine.K => Bool) (fun _ : K => Bool) :=
  boolEmb (normKey s) (by
    intro a b h
    cases s <;> cases a <;> cases b <;> simp_all [normKey, normIn, normOut])

/-! ### The program -/

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .split s l => mapS (splitEmb s) (splitLabel s) (PairSplit.prog l)
  | .norm s l => mapS (normEmb s) (normLabel s) (NormalizeMachine.prog l)
  | .lt s f => ltRaw (ltArgs s).1 (ltArgs s).2 .s1 .s2 (fun f => .lt s f) (fun o => .ltR₁ s o) f
  | .ltR₁ s o => moveAll .s1 (ltArgs s).1 (.ltR₁ s o) (.ltR₂ s o)
  | .ltR₂ s o => moveAll .s2 (ltArgs s).2 (.ltR₂ s o) (afterLt s o)
  | .eq md => eqRaw .num .num2 .s1 .s2 (.eq md) (.eqR₁ md true) (.eqR₁ md false)
  | .eqR₁ md o => moveAll .s1 .num (.eqR₁ md o) (.eqR₂ md o)
  | .eqR₂ md o => moveAll .s2 .num2 (.eqR₂ md o) (afterEq md o)
  | .incr s false =>
    Cslib.Complexity.ClosestBinarySucc.carry (incrStk s) .incrTemp (.incr s false) (.incr s true)
  | .incr s true => moveB .incrTemp (incrStk s) some id (.incr s true) (afterIncr s)
  | .copy s false => moveB (copySrc s) .copyTemp some id (.copy s false) (.copy s true)
  | .copy s true => splitB .copyTemp (copySrc s) (copyDst s) some id id (.copy s true)
      (afterCopy s)
  | .move lab false => moveB .num .copyTemp some id (.move lab false) (.move lab true)
  | .move lab true => moveB .copyTemp .lo some id (.move lab true) (.incr (.lo lab) false)
  | .clean s => cleanS (cleanKs s) (.clean s) (afterClean s)
  | .popLoc =>
    .pop .num (fun _ o => o.getD false) <| .branch id
      (.push .n1 (fun _ => true) <| .goto fun _ => .lt (.bound true) false)
      (.push .n0 (fun _ => true) <| .goto fun _ => .lt (.bound true) false)
  | .popEq₁ b =>
    .pop .num (fun _ o => o.getD false) <| .branch (fun s => s == b)
      (.goto fun _ => .peek₂ (.op b)) (.goto fun _ => .clean (.skip b))
  | .popEq₂ md => .pop .num2 (fun s _ => s) <| .goto fun _ => .eq md
  | .checkJ =>
    .peek .jj (fun _ o => o.isNone) <| .branch id (.goto fun _ => .no)
      (.goto fun _ => .norm .mn (.read none))
  | .outerC =>
    .peek .cO (fun _ o => o.isNone) <| .branch id (.goto fun _ => .outerW)
      (.goto fun _ => .split .outC .read)
  | .loc lab =>
    .peek .cur (fun _ o => o.isNone) <| .branch id (.goto fun _ => .clean (.locEnd lab))
      (.goto fun _ => .split (.loc lab) .read)
  | .eqLoop md =>
    .peek .cur (fun _ o => o.isNone) <| .branch id
      (.peek .row2 (fun _ o => o.isNone) <| .branch id
        (.goto fun _ => .clean (.eqDone md true)) (.goto fun _ => .clean (.eqDone md false)))
      (.goto fun _ => .split (.eq₁ md) .read)
  | .peek₂ md =>
    .peek .row2 (fun _ o => o.isNone) <| .branch id (.goto fun _ => .clean (.eqDone md false))
      (.goto fun _ => .split (.eq₂ md) .read)
  | .any md =>
    .peek .rows (fun _ o => o.isNone) <| .branch id (.goto fun _ => afterAny md false)
      (.goto fun _ => .split (.any md) .read)
  | .outerW =>
    .peek .w (fun _ o => o.isNone) <| .branch id (.goto fun _ => .lt .count false)
      (.goto fun _ => .split .outW .read)
  | .test b =>
    .pop (nStk b) (fun _ o => o.isSome) <| .branch id
      (.peek (nStk b) (fun _ o => o.isNone) <| .branch id (.goto fun _ => testOne b)
        (.goto fun _ => .copy (.op b) false))
      (.goto fun _ => .copy (.op b) false)
  | .yes | .no => .halt

private theorem split_embeds (s : SplitSite) :
    Embeds (splitEmb s) (splitLabel s) PairSplit.prog prog := by
  intro l
  cases l <;> simp [splitLabel, prog, PairSplit.prog]

private theorem norm_embeds (s : NormSite) :
    Embeds (normEmb s) (normLabel s) NormalizeMachine.prog prog := by
  intro l
  cases l <;> simp [normLabel, prog, NormalizeMachine.prog]

end Machine

section Comp

/-! ### Run lemmas of the components at every site -/

open MetaMathlibExt.BitstringEncoding Computability

private theorem eq_of_agrees {A : Type} {E : SEmb (fun _ : A => Bool) (fun _ : K => Bool)}
    {S T U : K → List Bool} {Q : A → List Bool}
    (hT : Agree E Q T) (hU : Agree E Q U) (hFT : Frame E S T) (hFU : Frame E S U) :
    T = U := by
  classical
  funext k
  by_cases hk : ∃ a, E.e a = k
  · obtain ⟨a, rfl⟩ := hk
    exact (hT a).trans (hU a).symm
  · have hne : ∀ a, E.e a ≠ k := fun a ha => hk ⟨a, ha⟩
    exact (hFT k hne).trans (hFU k hne).symm

private theorem splitIn_ne_out : ∀ s, splitIn s ≠ splitOut s := by decide
private theorem splitTemp_ne_in : ∀ s, K.splitTemp ≠ splitIn s := by decide
private theorem splitTemp_ne_out : ∀ s, K.splitTemp ≠ splitOut s := by decide
private theorem normIn_ne_out : ∀ s, normIn s ≠ normOut s := by decide
private theorem normTemp_ne_in : ∀ s, K.normTemp ≠ normIn s := by decide
private theorem normTemp_ne_out : ∀ s, K.normTemp ≠ normOut s := by decide
private theorem normTemp_ne_split : ∀ s, K.normTemp ≠ splitIn s := by decide
private theorem copySrc_ne_dst : ∀ s, copySrc s ≠ copyDst s := by decide
private theorem copySrc_ne_temp : ∀ s, copySrc s ≠ .copyTemp := by decide
private theorem copyDst_ne_temp : ∀ s, copyDst s ≠ .copyTemp := by decide
private theorem incrStk_ne_temp : ∀ s, incrStk s ≠ .incrTemp := by decide
private theorem cleanKs_nodup : ∀ s, (cleanKs s).Nodup := by decide

private theorem split_run (s : SplitSite) (S : K → List Bool) (v : Bool)
    (hout : S (splitOut s) = []) (hbuf : S .splitTemp = []) :
    ∃ v' T, RunLe prog ((S (splitIn s)).length + 1)
      ⟨some (.split s .read), v, S⟩
      ⟨some (if (undelimit (S (splitIn s))).isSome then afterSplit s else .no), v', T⟩ ∧
      ∀ p r, undelimit (S (splitIn s)) = some (p, r) →
        T = update (update S (splitIn s) r) (splitOut s) p := by
  have h₁ := splitIn_ne_out s
  have h₂ := splitTemp_ne_in s
  have h₃ := splitTemp_ne_out s
  obtain ⟨v', T, hr, hf, ha⟩ := PairSplit.run_embedded (splitEmb s) (splitLabel s)
    (split_embeds s) (S (splitIn s)) v S (by
      intro k
      cases k <;> simp [splitEmb, boolEmb, splitKey, PairSplit.st, hout, hbuf])
  refine ⟨v', T, ?_, fun p r hp => ?_⟩
  · cases h : (undelimit (S (splitIn s))).isSome <;> simpa [h, splitLabel] using hr
  · refine eq_of_agrees (ha p r hp) ?_ hf ?_
    · intro k
      cases k <;> simp [splitEmb, boolEmb, splitKey, PairSplit.st, hbuf, h₁, h₂, h₃]
    · intro k hk
      have h₁ := hk PairSplit.K.input
      have h₂ := hk PairSplit.K.left
      simp only [splitEmb, boolEmb, splitKey] at h₁ h₂
      simp [update_of_ne h₁.symm, update_of_ne h₂.symm]

private theorem norm_run (s : NormSite) (S : K → List Bool) (v : Bool)
    (hout : S (normOut s) = []) (hbuf : S .normTemp = []) :
    ∃ v', RunLe prog (2 * (S (normIn s)).length + 3)
      ⟨some (.norm s (.read none)), v, S⟩ ⟨some (afterNorm s), v',
        update (update S (normIn s) []) (normOut s) (normalizeNat (S (normIn s)))⟩ := by
  have h₁ := normIn_ne_out s
  have h₂ := normTemp_ne_in s
  have h₃ := normTemp_ne_out s
  obtain ⟨v', hr⟩ := normalizeNat_run_frame (S (normIn s)) [] v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed (normLabel s) (norm_embeds s) hr (S' := S) (by
    intro k
    cases k <;> simp [normEmb, boolEmb, normKey, NormalizeMachine.st, hout, hbuf])
  have hs : T = update (update S (normIn s) []) (normOut s) (normalizeNat (S (normIn s))) := by
    refine eq_of_agrees ha ?_ hf ?_
    · intro k
      cases k <;> simp [normEmb, boolEmb, normKey, NormalizeMachine.st, hbuf, h₁, h₂, h₃]
    · intro k hk
      have h₁ := hk NormalizeMachine.K.input
      have h₂ := hk NormalizeMachine.K.output
      simp only [normEmb, boolEmb, normKey] at h₁ h₂
      simp [update_of_ne h₁.symm, update_of_ne h₂.symm]
  exact ⟨v', hs ▸ ht⟩

/-- Normalized number. -/
private abbrev enc (p : List Bool) : List Bool := encodeNat (decodeNat p)

private theorem enc_length_le (p : List Bool) : (enc p).length ≤ p.length + 1 := by
  change (encodeNat (decodeNat p)).length ≤ _
  rw [← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

private theorem block_length {x p r : List Bool} (h : undelimit x = some (p, r)) :
    p.length + 1 ≤ x.length ∧ r.length + 1 ≤ x.length := by
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h]
  simp only [List.length_append, length_delimit]
  omega

/-- Reading one number: split a block off a row stack and normalize it onto a number stack. -/
private theorem num_run (s : SplitSite) (s' : NormSite) (hs : afterSplit s = .norm s' (.read none))
    (ho : splitOut s = .pay) (hi : normIn s' = .pay) (hd : normOut s' ≠ splitIn s)
    (hdp : normOut s' ≠ .pay) (hsp : splitIn s ≠ .pay)
    (S : K → List Bool) (v : Bool) (x : List Bool) (hx : S (splitIn s) = x)
    (hp : S .pay = []) (hn : S (normOut s') = []) (hst : S .splitTemp = [])
    (hnt : S .normTemp = []) :
    ∃ v' T, RunLe prog (3 * x.length + 4)
      ⟨some (.split s .read), v, S⟩
      ⟨some (if (undelimit x).isSome then afterNorm s' else .no), v', T⟩ ∧
      ∀ p rest, undelimit x = some (p, rest) →
        T = update (update S (splitIn s) rest) (normOut s') (enc p) := by
  subst hx
  obtain ⟨v₁, U, h₁, hu⟩ := split_run s S v (ho ▸ hp) hst
  cases hx : undelimit (S (splitIn s)) with
  | none =>
    refine ⟨v₁, U, ?_, by simp⟩
    simpa [hx] using h₁.mono (by omega)
  | some pr =>
    obtain ⟨p, rest⟩ := pr
    have hU := hu p rest hx
    rw [ho] at hU
    have hb := block_length hx
    obtain ⟨v₂, h₂⟩ := norm_run s' U v₁ (by
      rw [hU, update_of_ne hdp, update_of_ne hd, hn]) (by
      rw [hU, update_of_ne (by decide : K.normTemp ≠ .pay), update_of_ne (normTemp_ne_split s),
        hnt])
    have hpay : U (normIn s') = p := by rw [hU, hi]; simp
    rw [hpay] at h₂
    refine ⟨v₂, update (update U (normIn s') []) (normOut s') (normalizeNat p), ?_,
      fun p' rest' h' => ?_⟩
    · have h₁' : RunLe prog ((S (splitIn s)).length + 1) ⟨some (.split s .read), v, S⟩
          ⟨some (.norm s' (.read none)), v₁, U⟩ := by
        simpa [hx, hs] using h₁
      simpa [hx] using (h₁'.trans h₂).mono (by omega)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      rw [hU, normalizeNat_eq_encode_decode, hi]
      funext k
      by_cases h₁ : k = normOut s'
      · subst h₁; simp
      · rw [update_of_ne h₁, update_of_ne h₁]
        by_cases h₂ : k = .pay
        · subst h₂; simp [update_of_ne hsp.symm, hp]
        · simp [update_of_ne h₂]

private theorem copy_run (s : CopySite) (S : K → List Bool) (v : Bool) (x y : List Bool)
    (hx : S (copySrc s) = x) (hy : S (copyDst s) = y) (htemp : S .copyTemp = []) :
    ∃ v', RunLe prog (2 * x.length + 2) ⟨some (.copy s false), v, S⟩
      ⟨some (afterCopy s), v', update S (copyDst s) (x ++ y)⟩ := by
  subst hx hy
  have h₁ := copySrc_ne_dst s
  have h₂ := copySrc_ne_temp s
  have h₃ := copyDst_ne_temp s
  obtain ⟨S', hr, ha, ht, hb, hk⟩ := copyB_run (M := prog) (a := copySrc s) (b := copyDst s)
    (t := .copyTemp) (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
    (first := .copy s false) (second := .copy s true) (next := afterCopy s) rfl rfl
    h₁ h₂ h₃ (fun _ => rfl) (fun _ => rfl)
    (S (copySrc s)) [] v S (by simp) (by simp [EndsBitBlock]) (by simp [EndsBitBlock, htemp])
  have he : S' = update S (copyDst s) (S (copySrc s) ++ S (copyDst s)) := by
    funext k
    by_cases e₁ : k = copyDst s
    · subst e₁; simpa using hb
    · rw [update_of_ne e₁]
      by_cases e₂ : k = copySrc s
      · subst e₂; exact ha
      · by_cases e₃ : k = .copyTemp
        · subst e₃; exact ht
        · exact hk k e₂ e₁ e₃
  exact ⟨false, he ▸ hr.le le_rfl⟩

/-- Moving the read number onto the lower-bound stack, in its order. -/
private theorem move_run (lab : Bool) (S : K → List Bool) (v : Bool) (x y : List Bool)
    (hx : S .num = x) (hy : S .lo = y) (htemp : S .copyTemp = []) :
    ∃ v', RunLe prog (2 * x.length + 2) ⟨some (.move lab false), v, S⟩
      ⟨some (.incr (.lo lab) false), v', update (update S .num []) .lo (x ++ y)⟩ := by
  subst hx hy
  obtain ⟨v₁, U, h₁, ha₁, hb₁, hk₁⟩ := moveB_run (M := prog) (self := .move lab false)
    (next := .move lab true) (a := .num) (b := .copyTemp) (d := some) (g := id) rfl
    (by decide) (S .num) (S .num) [] v S (by simp) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  obtain ⟨v₂, T, h₂, ha₂, hb₂, hk₂⟩ := moveB_run (M := prog) (self := .move lab true)
    (next := .incr (.lo lab) false) (a := .copyTemp) (b := .lo) (d := some) (g := id) rfl
    (by decide) (S .num).reverse (S .num).reverse [] v₁ U
    (by simp [hb₁, htemp]) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have he : T = update (update S .num []) .lo (S .num ++ S .lo) := by
    funext k
    by_cases e₁ : k = .lo
    · subst e₁
      rw [hb₂, hk₁ _ (by decide) (by decide)]
      simp
    · rw [update_of_ne e₁]
      by_cases e₂ : k = .copyTemp
      · subst e₂; rw [ha₂, update_of_ne (by decide), htemp]
      · rw [hk₂ k e₂ e₁]
        by_cases e₃ : k = .num
        · subst e₃; simp [ha₁]
        · rw [update_of_ne e₃, hk₁ k e₃ e₂]
  refine ⟨v₂, ?_⟩
  rw [← he]
  exact ((h₁.trans h₂).le (by simp; omega))

private theorem clean_run' (s : CleanSite) (S : K → List Bool) (v : Bool) (m : ℕ)
    (hm : ∀ k ∈ cleanKs s, (S k).length ≤ m) :
    ∃ v', RunLe prog (m + 1) ⟨some (.clean s), v, S⟩
      ⟨some (afterClean s), v', fun k => if k ∈ cleanKs s then [] else S k⟩ :=
  ⟨_, clean_run (M := prog) (ks := cleanKs s) (self := .clean s) (next := afterClean s) rfl
    (cleanKs_nodup s) m v S hm⟩

private theorem incBits_length (c : List Bool) :
    (Cslib.Complexity.ClosestBinarySucc.incBits c).length ≤ c.length + 1 := by
  induction c with
  | nil => simp [Cslib.Complexity.ClosestBinarySucc.incBits]
  | cons b r ih =>
    cases b
    · simp [Cslib.Complexity.ClosestBinarySucc.incBits]
    · simp [Cslib.Complexity.ClosestBinarySucc.incBits]; omega

private theorem incr_run (s : IncrSite) (S : K → List Bool) (v : Bool) (c : List Bool)
    (hc : S (incrStk s) = c) (htemp : S .incrTemp = []) :
    ∃ v', RunLe prog (2 * c.length + 4) ⟨some (.incr s false), v, S⟩
      ⟨some (afterIncr s), v',
        update S (incrStk s) (Cslib.Complexity.ClosestBinarySucc.incBits c)⟩ := by
  obtain ⟨v', h⟩ := Cslib.Complexity.ClosestBinarySucc.run_bits (M := prog) (a := incrStk s)
    (t := .incrTemp) (self := .incr s false) (back := .incr s true) (next := afterIncr s) rfl rfl
    (incrStk_ne_temp s) S v htemp
  subst hc
  exact ⟨v', h.mono (by omega)⟩

private theorem ltArgs_distinct (s : LtSite) : Distinct4 (ltArgs s).1 (ltArgs s).2 .s1 .s2 := by
  have h : ∀ s : LtSite, (ltArgs s).1 ≠ (ltArgs s).2 ∧ (ltArgs s).1 ≠ .s1 ∧
      (ltArgs s).1 ≠ .s2 ∧ (ltArgs s).2 ≠ .s1 ∧ (ltArgs s).2 ≠ .s2 := by decide
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h s
  exact ⟨h₁, h₂, h₃, h₄, h₅, by decide⟩

private theorem lt_run (s : LtSite) (S : K → List Bool) (v : Bool) (p q : List Bool)
    (hp : S (ltArgs s).1 = p) (hq : S (ltArgs s).2 = q) (h₁ : S .s1 = []) (h₂ : S .s2 = []) :
    ∃ v', RunLe prog (3 * p.length + 5) ⟨some (.lt s false), v, S⟩
      ⟨some (afterLt s (ltSer false p q)), v', S⟩ :=
  ltRaw_test (M := prog) (self := fun f => .lt s f) (r₁ := fun o => .ltR₁ s o)
    (r₂ := fun o => .ltR₂ s o) (out := afterLt s) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (ltArgs_distinct s)
    hp hq h₁ h₂ v

private theorem eq_run (md : Mode) (S : K → List Bool) (v : Bool) (p q : List Bool)
    (hp : S .num = p) (hq : S .num2 = q) (h₁ : S .s1 = []) (h₂ : S .s2 = []) :
    ∃ v', RunLe prog (3 * p.length + 5) ⟨some (.eq md), v, S⟩
      ⟨some (afterEq md (decide (p = q))), v', S⟩ :=
  eqRaw_test (M := prog) (self := .eq md) (r₁ := fun o => .eqR₁ md o)
    (r₂ := fun o => .eqR₂ md o) (out := afterEq md) rfl (fun _ => rfl) (fun _ => rfl)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ hp hq h₁ h₂ v

end Comp

section State

/-! ### Stack states and single steps -/

open Computability

/-- The live stacks; every other stack is empty. -/
private structure Tp where
  x : List Bool := []
  w : List Bool := []
  mraw : List Bool := []
  mn : List Bool := []
  jj : List Bool := []
  cO : List Bool := []
  row : List Bool := []
  cur : List Bool := []
  rows : List Bool := []
  row2 : List Bool := []
  num : List Bool := []
  num2 : List Bool := []
  lo : List Bool := []
  cnt : List Bool := []
  n0 : List Bool := []
  n1 : List Bool := []

private def Tp.get (t : Tp) : K → List Bool
  | .x => t.x | .w => t.w | .mraw => t.mraw | .mn => t.mn | .jj => t.jj | .cO => t.cO
  | .row => t.row | .cur => t.cur | .rows => t.rows | .row2 => t.row2 | .num => t.num
  | .num2 => t.num2 | .lo => t.lo | .cnt => t.cnt | .n0 => t.n0 | .n1 => t.n1
  | _ => []

private def live : K → Bool
  | .pay | .splitTemp | .normTemp | .copyTemp | .s1 | .s2 | .incrTemp => false
  | _ => true

private def Tp.set (t : Tp) : K → List Bool → Tp
  | .x, v => { t with x := v } | .w, v => { t with w := v } | .mraw, v => { t with mraw := v }
  | .mn, v => { t with mn := v } | .jj, v => { t with jj := v } | .cO, v => { t with cO := v }
  | .row, v => { t with row := v } | .cur, v => { t with cur := v }
  | .rows, v => { t with rows := v } | .row2, v => { t with row2 := v }
  | .num, v => { t with num := v } | .num2, v => { t with num2 := v }
  | .lo, v => { t with lo := v } | .cnt, v => { t with cnt := v }
  | .n0, v => { t with n0 := v } | .n1, v => { t with n1 := v }
  | _, _ => t

private theorem update_get (t : Tp) (k : K) (hk : live k = true) (v : List Bool) :
    update t.get k v = (t.set k v).get := by
  cases k <;> simp only [live, Bool.false_eq_true] at hk <;> funext j <;> cases j <;> rfl

private theorem head_encodeNat (n : ℕ) :
    (encodeNat n).head?.getD false = side n ∧ (encodeNat n).tail = encodeNat (val n) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨rfl, rfl⟩
  rw [TM2Recursive.encodeNat_eq_cons hn]
  refine ⟨?_, rfl⟩
  simp only [List.head?_cons, Option.getD_some, side]
  by_cases h : n % 2 = 1 <;> simp [h]

private theorem encodeNat_eq_nil_iff (n : ℕ) : encodeNat n = [] ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    rw [TM2Recursive.encodeNat_eq_cons hn] at h
    cases h
  · rintro rfl; rfl

private theorem one_step {l l' : Lab} {v v' : Bool} {S S' : K → List Bool}
    (h : TM2.step prog ⟨some l, v, S⟩ = some ⟨some l', v', S'⟩) :
    RunLe prog 1 ⟨some l, v, S⟩ ⟨some l', v', S'⟩ :=
  (Run.head h (Run.zero _)).le le_rfl

private theorem peek_step {l : Lab} {k : K} {a b : Lab} (hl : prog l =
    .peek k (fun _ o => o.isNone) (.branch id (.goto fun _ => a) (.goto fun _ => b)))
    (t : Tp) (v : Bool) :
    RunLe prog 1 ⟨some l, v, t.get⟩ ⟨some (if t.get k = [] then a else b), (t.get k).isEmpty,
      t.get⟩ := by
  apply one_step
  rcases h : t.get k with _ | ⟨c, cs⟩ <;> simp [TM2.step, hl, TM2.stepAux, h]

private theorem one_step' {l l' : Lab} {v : Bool} {S S' : K → List Bool}
    (h : ∃ v', TM2.step prog ⟨some l, v, S⟩ = some ⟨some l', v', S'⟩) :
    ∃ v', RunLe prog 1 ⟨some l, v, S⟩ ⟨some l', v', S'⟩ :=
  let ⟨v', h⟩ := h; ⟨v', one_step h⟩

private theorem eqLoop_step (md : Mode) (t : Tp) (v : Bool) :
    ∃ v', RunLe prog 1 ⟨some (.eqLoop md), v, t.get⟩
      ⟨some (if t.cur = [] then .clean (.eqDone md (decide (t.row2 = [])))
        else .split (.eq₁ md) .read), v', t.get⟩ := by
  apply one_step'
  rcases h₁ : t.cur with _ | ⟨c, cs⟩ <;> rcases h₂ : t.row2 with _ | ⟨d, ds⟩ <;>
    simp [TM2.step, prog, TM2.stepAux, Tp.get, h₁, h₂]

private theorem popLoc_step (t : Tp) (v : Bool) (n : ℕ) (h : t.num = encodeNat n) :
    ∃ v', RunLe prog 1 ⟨some .popLoc, v, t.get⟩ ⟨some (.lt (.bound true) false), v',
      ((t.set .num (encodeNat (val n))).set (nStk (side n))
        (true :: t.get (nStk (side n)))).get⟩ := by
  obtain ⟨h₁, h₂⟩ := head_encodeNat n
  apply one_step'
  have hn : live (nStk (side n)) = true := by cases side n <;> rfl
  rw [← update_get _ _ hn, ← update_get _ _ rfl]
  have hp : t.get .num = encodeNat n := h
  cases hs : side n <;> simp [TM2.step, prog, TM2.stepAux, hp, h₁, h₂, hs, nStk]

private theorem popEq₁_step (b : Bool) (t : Tp) (v : Bool) (n : ℕ) (h : t.num = encodeNat n) :
    ∃ v', RunLe prog 1 ⟨some (.popEq₁ b), v, t.get⟩
      ⟨some (if side n = b then .peek₂ (.op b) else .clean (.skip b)), v',
        (t.set .num (encodeNat (val n))).get⟩ := by
  obtain ⟨h₁, h₂⟩ := head_encodeNat n
  apply one_step'
  rw [← update_get _ _ rfl]
  have hp : t.get .num = encodeNat n := h
  by_cases hs : side n = b
  · simp [TM2.step, prog, TM2.stepAux, hp, h₁, h₂, hs]
  · have : (side n == b) = false := by simpa using hs
    simp [TM2.step, prog, TM2.stepAux, hp, h₁, h₂, hs, this]

private theorem popEq₂_step (md : Mode) (t : Tp) (v : Bool) (n : ℕ) (h : t.num2 = encodeNat n) :
    ∃ v', RunLe prog 1 ⟨some (.popEq₂ md), v, t.get⟩
      ⟨some (.eq md), v', (t.set .num2 (encodeNat (val n))).get⟩ := by
  obtain ⟨-, h₂⟩ := head_encodeNat n
  apply one_step'
  rw [← update_get _ _ rfl]
  have hp : t.get .num2 = encodeNat n := h
  simp [TM2.step, prog, TM2.stepAux, hp, h₂]

private theorem test_step (b : Bool) (t : Tp) (v : Bool) (k : ℕ)
    (h : t.get (nStk b) = List.replicate k true) :
    ∃ v', RunLe prog 1 ⟨some (.test b), v, t.get⟩
      ⟨some (if k = 1 then testOne b else .copy (.op b) false), v',
        (t.set (nStk b) (List.replicate (k - 1) true)).get⟩ := by
  apply one_step'
  have hn : live (nStk b) = true := by cases b <;> rfl
  rw [← update_get t _ hn]
  match k with
  | 0 => simp [TM2.step, prog, TM2.stepAux, h]
  | 1 => simp [TM2.step, prog, TM2.stepAux, h]
  | k + 2 => simp [TM2.step, prog, TM2.stepAux, h, List.replicate_succ]

end State

section Loc

/-! ### The local scan of one row -/

open Computability MetaMathlibExt.BitstringEncoding

/-- The local scan state: the rest `r` of the row, the lower bound and the operand counts. -/
private def locT (t : Tp) (r : List Bool) (lo k₀ k₁ : ℕ) : Tp :=
  { t with
    cur := r
    lo := encodeNat lo
    n0 := List.replicate k₀ true
    n1 := List.replicate k₁ true }

private theorem encodeNat_val_length (n : ℕ) :
    (encodeNat (val n)).length ≤ (encodeNat n).length := by
  rw [← (head_encodeNat n).2]; simp

private theorem entry_length (lab : Bool) (p : List Bool) :
    (encodeNat (if lab then decodeNat p / 2 else decodeNat p)).length ≤ p.length + 1 := by
  have := enc_length_le p
  cases lab
  · exact this
  · exact (encodeNat_val_length _).trans this

/-- Reading one entry of the row onto `num`: its element and the operand counts. -/
private theorem loc_read (lab : Bool) (t : Tp) (hnum : t.num = []) (r p r' : List Bool)
    (lo k₀ k₁ : ℕ) (v : Bool) (hu : undelimit r = some (p, r')) :
    ∃ v', RunLe prog (3 * r.length + 5) ⟨some (.split (.loc lab) .read), v, (locT t r lo k₀ k₁).get⟩
      ⟨some (.lt (.bound lab) false), v',
        ((locT t r' lo (if lab && !side (decodeNat p) then k₀ + 1 else k₀)
          (if lab && side (decodeNat p) then k₁ + 1 else k₁)).set .num
          (encodeNat (if lab then decodeNat p / 2 else decodeNat p))).get⟩ := by
  obtain ⟨v₁, T₁, h₁, hT₁⟩ := num_run (.loc lab) (.loc lab) rfl rfl rfl (by cases lab <;> decide)
    (by cases lab <;> decide) (by cases lab <;> decide) (locT t r lo k₀ k₁).get v r rfl rfl
    (by simp [locT, Tp.get, hnum, normOut]) rfl rfl
  have e₁ := hT₁ p r' hu
  simp only [splitIn, normOut] at e₁
  rw [update_get _ _ rfl, update_get _ _ rfl] at e₁
  subst e₁
  simp only [hu, Option.isSome_some, ↓reduceIte] at h₁
  cases lab
  · refine ⟨v₁, ?_⟩
    have h := h₁.mono (show 3 * r.length + 4 ≤ 3 * r.length + 5 by omega)
    have hst : (((locT t r lo k₀ k₁).set .cur r').set .num (enc p)).get =
        ((locT t r' lo k₀ k₁).set .num (encodeNat (decodeNat p))).get := by
      funext k; cases k <;> rfl
    rw [hst] at h
    simpa [afterNorm] using h
  · obtain ⟨v₂, h₂⟩ := popLoc_step (((locT t r lo k₀ k₁).set .cur r').set .num (enc p)) v₁
      (decodeNat p) rfl
    refine ⟨v₂, ?_⟩
    have h₁' : RunLe prog (3 * r.length + 4) ⟨some (.split (.loc true) .read), v,
        (locT t r lo k₀ k₁).get⟩ ⟨some .popLoc, v₁,
          (((locT t r lo k₀ k₁).set .cur r').set .num (enc p)).get⟩ := by
      simpa [afterNorm] using h₁
    have h := (h₁'.trans h₂).mono (show 3 * r.length + 4 + 1 ≤ 3 * r.length + 5 by omega)
    have hst : (((((locT t r lo k₀ k₁).set .cur r').set .num (enc p)).set .num
        (encodeNat (val (decodeNat p)))).set (nStk (side (decodeNat p)))
          (true :: (((locT t r lo k₀ k₁).set .cur r').set .num (enc p)).get
            (nStk (side (decodeNat p))))).get =
        ((locT t r' lo (if !side (decodeNat p) then k₀ + 1 else k₀)
          (if side (decodeNat p) then k₁ + 1 else k₁)).set .num
          (encodeNat (decodeNat p / 2))).get := by
      funext k
      cases hs : side (decodeNat p) <;> cases k <;> simp [locT, Tp.set, Tp.get, nStk, val,
        List.replicate_succ]
    rw [hst] at h
    simpa using h

/-- The local scan of a row ends where `locScan` says, with the operand counts on `n0` and
`n1`. -/
private theorem loc_loop (N m : ℕ) (lab : Bool) (t : Tp) (hmn : t.mn = encodeNat m)
    (hnum : t.num = []) :
    ∀ (r : List Bool) (lo k₀ k₁ : ℕ) (v : Bool), r.length + 1 ≤ N → (encodeNat lo).length ≤ N →
      ∃ v' T, RunLe prog (20 * (N + 2) * (r.length + 1))
        ⟨some (.loc lab), v, (locT t r lo k₀ k₁).get⟩
        ⟨some (if (locScan lab m lo k₀ k₁ r).isSome then afterClean (.locEnd lab) else .no), v',
          T⟩ ∧
        ∀ k₀' k₁', locScan lab m lo k₀ k₁ r = some (k₀', k₁') → T = (locT t [] 0 k₀' k₁').get := by
  intro r
  induction h : r.length using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    subst h
    intro lo k₀ k₁ v hr hlo
    have h₀ := peek_step (l := .loc lab) (k := .cur) rfl (locT t r lo k₀ k₁) v
    by_cases hemp : r = []
    · subst hemp
      obtain ⟨v₁, h₁⟩ := clean_run' (.locEnd lab) (locT t [] lo k₀ k₁).get (List.isEmpty []) N (by
        intro k hk
        simp only [cleanKs, List.mem_singleton] at hk
        subst hk
        exact hlo)
      have hc : (fun k => if k ∈ cleanKs (.locEnd lab) then [] else (locT t [] lo k₀ k₁).get k) =
          (locT t [] 0 k₀ k₁).get := by
        funext k; cases k <;> rfl
      rw [hc] at h₁
      have hs : locScan lab m lo k₀ k₁ [] = some (k₀, k₁) := by rw [locScan]; rfl
      refine ⟨v₁, (locT t [] 0 k₀ k₁).get, ?_, fun k₀' k₁' h' => ?_⟩
      · rw [hs]
        simpa [locT, Tp.get] using (h₀.trans h₁).mono (by nlinarith)
      · rw [hs] at h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        rfl
    have h₀' : RunLe prog 1 ⟨some (.loc lab), v, (locT t r lo k₀ k₁).get⟩
        ⟨some (.split (.loc lab) .read), (r.isEmpty), (locT t r lo k₀ k₁).get⟩ := by
      simpa [locT, Tp.get, hemp] using h₀
    cases hu : undelimit r with
    | none =>
      obtain ⟨v₁, T₁, h₁, -⟩ := num_run (.loc lab) (.loc lab) rfl rfl rfl
        (by cases lab <;> decide) (by cases lab <;> decide) (by cases lab <;> decide)
        (locT t r lo k₀ k₁).get (r.isEmpty) r rfl rfl (by simp [locT, Tp.get, hnum, normOut])
        rfl rfl
      refine ⟨v₁, T₁, ?_, fun k₀' k₁' h' => ?_⟩
      · rw [locScan_bad lab m lo k₀ k₁ hemp hu]
        simpa [hu] using (h₀'.trans h₁).mono (by nlinarith)
      · rw [locScan_bad lab m lo k₀ k₁ hemp hu] at h'; cases h'
    | some pr =>
      obtain ⟨p, r'⟩ := pr
      have hb := block_length hu
      have hscan := locScan_cons lab m lo k₀ k₁ hu
      obtain ⟨v₁, h₁⟩ := loc_read lab t hnum r p r' lo k₀ k₁ (r.isEmpty) hu
      have hal := entry_length lab p
      set a := if lab then decodeNat p / 2 else decodeNat p with ha
      set k₀'' := if lab && !side (decodeNat p) then k₀ + 1 else k₀ with hk₀
      set k₁'' := if lab && side (decodeNat p) then k₁ + 1 else k₁ with hk₁
      set R := (locT t r' lo k₀'' k₁'').set .num (encodeNat a) with hR
      have hA := h₀'.trans h₁
      -- the entry is below `m`
      obtain ⟨v₂, h₂⟩ := lt_run (.bound lab) R.get v₁ (encodeNat a) (encodeNat m) rfl
        (by simp [hR, locT, Tp.get, Tp.set, ltArgs, hmn]) rfl rfl
      rw [ltSer_false_encodeNat] at h₂
      by_cases hm : a < m
      swap
      · have hnone : locScan lab m lo k₀ k₁ r = none := by
          rw [hscan]; simp [hm]
        refine ⟨v₂, R.get, ?_, fun k₀' k₁' h' => by rw [hnone] at h'; cases h'⟩
        rw [hnone]
        simpa [hm, afterLt] using (hA.trans h₂).mono (by nlinarith)
      have h₂' : RunLe prog (3 * (encodeNat a).length + 5)
          ⟨some (.lt (.bound lab) false), v₁, R.get⟩
          ⟨some (.lt (.order lab) false), v₂, R.get⟩ := by
        simpa [hm, afterLt] using h₂
      -- the entry is at least the lower bound
      obtain ⟨v₃, h₃⟩ := lt_run (.order lab) R.get v₂ (encodeNat a) (encodeNat lo) rfl
        (by simp [hR, locT, Tp.get, Tp.set, ltArgs]) rfl rfl
      rw [ltSer_false_encodeNat] at h₃
      by_cases hlo' : lo ≤ a
      swap
      · have hnone : locScan lab m lo k₀ k₁ r = none := by
          rw [hscan]; simp [hlo']
        refine ⟨v₃, R.get, ?_, fun k₀' k₁' h' => by rw [hnone] at h'; cases h'⟩
        rw [hnone]
        have : a < lo := by omega
        simpa [this, afterLt] using ((hA.trans h₂').trans h₃).mono (by nlinarith)
      have h₃' : RunLe prog (3 * (encodeNat a).length + 5)
          ⟨some (.lt (.order lab) false), v₂, R.get⟩ ⟨some (.clean (.lo lab)), v₃, R.get⟩ := by
        have : ¬a < lo := by omega
        simpa [this, afterLt] using h₃
      -- the new lower bound `a + 1`
      obtain ⟨v₄, h₄⟩ := clean_run' (.lo lab) R.get v₃ N (by
        intro k hk
        simp only [cleanKs, List.mem_singleton] at hk
        subst hk
        simpa [hR, locT, Tp.get, Tp.set] using hlo)
      have hc₄ : (fun k => if k ∈ cleanKs (.lo lab) then [] else R.get k) = (R.set .lo []).get := by
        funext k; cases k <;> simp [cleanKs, Tp.get, Tp.set]
      rw [hc₄] at h₄
      obtain ⟨v₅, h₅⟩ := move_run lab (R.set .lo []).get v₄ (encodeNat a) [] rfl rfl rfl
      rw [update_get _ _ rfl, update_get _ _ rfl, List.append_nil] at h₅
      obtain ⟨v₆, h₆⟩ := incr_run (.lo lab) (((R.set .lo []).set .num []).set .lo (encodeNat a)).get
        v₅ (encodeNat a) rfl rfl
      rw [update_get _ _ rfl, Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat] at h₆
      have hR₆ : ((((R.set .lo []).set .num []).set .lo (encodeNat a)).set (incrStk (.lo lab))
          (encodeNat (a + 1))).get = (locT t r' (a + 1) k₀'' k₁'').get := by
        funext k; cases k <;> simp [hR, locT, Tp.set, Tp.get, incrStk, hnum]
      rw [hR₆] at h₆
      have hB := ((((hA.trans h₂').trans h₃').trans h₄).trans h₅).trans h₆
      have hla : (encodeNat (a + 1)).length ≤ N := by
        rw [← Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat]
        have := incBits_length (encodeNat a)
        omega
      obtain ⟨v₇, T, h₇, hT⟩ := ih r'.length (by omega) r' rfl (a + 1) k₀'' k₁'' v₆ (by omega) hla
      have hscan' : locScan lab m lo k₀ k₁ r = locScan lab m (a + 1) k₀'' k₁'' r' := by
        rw [hscan]; simp [hm, hlo']
      refine ⟨v₇, T, ?_, fun k₀' k₁' h' => hT k₀' k₁' (hscan' ▸ h')⟩
      rw [hscan']
      refine (hB.trans h₇).mono ?_
      have : (encodeNat a).length ≤ N := by omega
      nlinarith

end Loc

section Eq

/-! ### Comparing two rows -/

open Computability MetaMathlibExt.BitstringEncoding

/-- The comparison state: the rest `r₁` of the copied row and the rest `r₂` of the other row. -/
private def eqT (t : Tp) (r₁ r₂ : List Bool) : Tp := { t with cur := r₁, row2 := r₂ }

private theorem v₁_length (md : Mode) (n : ℕ) :
    (encodeNat (md.v₁ n)).length ≤ (encodeNat n).length := by
  cases md <;> simp only [Mode.v₁] <;> first | exact le_rfl | exact encodeNat_val_length n

private theorem v₂_length (md : Mode) (n : ℕ) :
    (encodeNat (md.v₂ n)).length ≤ (encodeNat n).length := by
  cases md <;> simp only [Mode.v₂] <;> first | exact le_rfl | exact encodeNat_val_length n

private theorem eq_sites (md : Mode) :
    (normOut (.eq₁ md) ≠ splitIn (.eq₁ md) ∧ normOut (.eq₁ md) ≠ .pay ∧
      splitIn (.eq₁ md) ≠ .pay) ∧
    (normOut (.eq₂ md) ≠ splitIn (.eq₂ md) ∧ normOut (.eq₂ md) ≠ .pay ∧
      splitIn (.eq₂ md) ≠ .pay) := by
  revert md; decide

/-- Reading one entry of the copied row: its value, and whether it is compared. -/
private theorem eq_read₁ (md : Mode) (t : Tp) (hnum : t.num = []) (r₁ r₂ p r₁' : List Bool)
    (v : Bool) (hu : undelimit r₁ = some (p, r₁')) :
    ∃ v', RunLe prog (3 * r₁.length + 5) ⟨some (.split (.eq₁ md) .read), v, (eqT t r₁ r₂).get⟩
      ⟨some (match md with
        | .op b => if side (decodeNat p) = b then .peek₂ md else .clean (.skip b)
        | _ => .peek₂ md), v',
        ((eqT t r₁' r₂).set .num (encodeNat (md.v₁ (decodeNat p)))).get⟩ := by
  obtain ⟨v₁, T₁, h₁, hT₁⟩ := num_run (.eq₁ md) (.eq₁ md) rfl rfl rfl (eq_sites md).1.1
    (eq_sites md).1.2.1 (eq_sites md).1.2.2 (eqT t r₁ r₂).get v r₁ rfl rfl
    (by simp [eqT, Tp.get, hnum, normOut]) rfl rfl
  have e₁ := hT₁ p r₁' hu
  simp only [splitIn, normOut] at e₁
  rw [update_get _ _ rfl, update_get _ _ rfl] at e₁
  subst e₁
  simp only [hu, Option.isSome_some, ↓reduceIte] at h₁
  have hst : (((eqT t r₁ r₂).set .cur r₁').set .num (enc p)).get =
      ((eqT t r₁' r₂).set .num (encodeNat (decodeNat p))).get := by
    funext k; cases k <;> rfl
  rw [hst] at h₁
  cases md with
  | op b =>
    obtain ⟨v₂, h₂⟩ := popEq₁_step b ((eqT t r₁' r₂).set .num (encodeNat (decodeNat p))) v₁
      (decodeNat p) rfl
    have hst' : (((eqT t r₁' r₂).set .num (encodeNat (decodeNat p))).set .num
        (encodeNat (val (decodeNat p)))).get =
        ((eqT t r₁' r₂).set .num (encodeNat ((Mode.op b).v₁ (decodeNat p)))).get := by
      funext k; cases k <;> rfl
    rw [hst'] at h₂
    have h₁' : RunLe prog (3 * r₁.length + 4)
        ⟨some (.split (.eq₁ (.op b)) .read), v, (eqT t r₁ r₂).get⟩
        ⟨some (.popEq₁ b), v₁, ((eqT t r₁' r₂).set .num (encodeNat (decodeNat p))).get⟩ := by
      simpa [afterNorm] using h₁
    exact ⟨v₂, (h₁'.trans h₂).mono (by omega)⟩
  | nodup => exact ⟨v₁, by simpa [afterNorm, Mode.v₁] using h₁.mono (by omega)⟩
  | cover => exact ⟨v₁, by simpa [afterNorm, Mode.v₁] using h₁.mono (by omega)⟩

/-- Reading one entry of the other row. -/
private theorem eq_read₂ (md : Mode) (t : Tp) (hnum2 : t.num2 = []) (r₂ q r₂' : List Bool)
    (v : Bool) (hu : undelimit r₂ = some (q, r₂')) :
    ∃ v', RunLe prog (3 * r₂.length + 5)
      ⟨some (.split (.eq₂ md) .read), v, ({ t with row2 := r₂ }).get⟩
      ⟨some (.eq md), v',
        ({ t with row2 := r₂', num2 := encodeNat (md.v₂ (decodeNat q)) }).get⟩ := by
  obtain ⟨v₁, T₁, h₁, hT₁⟩ := num_run (.eq₂ md) (.eq₂ md) rfl rfl rfl (eq_sites md).2.1
    (eq_sites md).2.2.1 (eq_sites md).2.2.2 ({ t with row2 := r₂ }).get v r₂ rfl rfl
    (by simp [Tp.get, hnum2, normOut]) rfl rfl
  have e₁ := hT₁ q r₂' hu
  simp only [splitIn, normOut] at e₁
  rw [update_get _ _ rfl, update_get _ _ rfl] at e₁
  subst e₁
  simp only [hu, Option.isSome_some, ↓reduceIte] at h₁
  have hst : ((({ t with row2 := r₂ } : Tp).set .row2 r₂').set .num2 (enc q)).get =
      ({ t with row2 := r₂', num2 := encodeNat (decodeNat q) } : Tp).get := by
    funext k; cases k <;> rfl
  rw [hst] at h₁
  cases md with
  | nodup => exact ⟨v₁, by simpa [afterNorm, Mode.v₂] using h₁.mono (by omega)⟩
  | _ =>
    obtain ⟨v₂, h₂⟩ := popEq₂_step _ ({ t with row2 := r₂', num2 := encodeNat (decodeNat q) })
      v₁ (decodeNat q) rfl
    have hst' : (({ t with row2 := r₂', num2 := encodeNat (decodeNat q) } : Tp).set .num2
        (encodeNat (val (decodeNat q)))).get =
        ({ t with row2 := r₂', num2 := encodeNat (val (decodeNat q)) } : Tp).get := by
      funext k; cases k <;> rfl
    rw [hst'] at h₂
    exact ⟨v₂, ((show RunLe prog (3 * r₂.length + 4) _ _ by simpa [afterNorm] using h₁).trans
      h₂).mono (by omega)⟩

/-- A row comparison ends where `eqScan` says, with the four stacks it uses cleaned. -/
private theorem eq_loop (N : ℕ) (md : Mode) (t : Tp) (hnum : t.num = []) (hnum2 : t.num2 = []) :
    ∀ (r₁ r₂ : List Bool) (v : Bool), r₁.length + 1 ≤ N → r₂.length + 1 ≤ N →
      ∃ v' T, RunLe prog (20 * (N + 2) * (r₁.length + 1))
        ⟨some (.eqLoop md), v, (eqT t r₁ r₂).get⟩
        ⟨some (match eqScan md r₁ r₂ with
          | some b => afterClean (.eqDone md b)
          | none => .no), v', T⟩ ∧
        ∀ b, eqScan md r₁ r₂ = some b → T = (eqT t [] []).get := by
  intro r₁
  induction h : r₁.length using Nat.strong_induction_on generalizing r₁ with
  | _ n ih =>
    subst h
    intro r₂ v hr₁ hr₂
    obtain ⟨v₀, h₀⟩ := eqLoop_step md (eqT t r₁ r₂) v
    -- the end of a comparison: clean the four stacks it uses
    have hdone : ∀ (b : Bool) (T : Tp) (v' : Bool), T.cur.length ≤ N → T.row2.length ≤ N →
        T.num.length ≤ N → T.num2.length ≤ N →
        (∀ k, k ≠ .cur → k ≠ .row2 → k ≠ .num → k ≠ .num2 → T.get k = (eqT t [] []).get k) →
        ∃ v'', RunLe prog (N + 1) ⟨some (.clean (.eqDone md b)), v', T.get⟩
          ⟨some (afterClean (.eqDone md b)), v'', (eqT t [] []).get⟩ := by
      intro b T v' h₁ h₂ h₃ h₄ hk
      obtain ⟨v'', hc⟩ := clean_run' (.eqDone md b) T.get v' N (by
        intro k hk'
        simp only [cleanKs, List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with rfl | rfl | rfl | rfl <;> assumption)
      have hc' : (fun k => if k ∈ cleanKs (.eqDone md b) then [] else T.get k) =
          (eqT t [] []).get := by
        funext k
        by_cases e : k ∈ cleanKs (.eqDone md b)
        · simp only [e, ↓reduceIte]
          simp only [cleanKs, List.mem_cons, List.not_mem_nil, or_false] at e
          rcases e with rfl | rfl | rfl | rfl <;> simp [eqT, Tp.get, hnum, hnum2]
        · simp only [e, ↓reduceIte]
          simp only [cleanKs, List.mem_cons, List.not_mem_nil, or_false, not_or] at e
          exact hk k e.1 e.2.1 e.2.2.1 e.2.2.2
      rw [hc'] at hc
      exact ⟨v'', hc⟩
    by_cases hemp : r₁ = []
    · subst hemp
      have h₀' : RunLe prog 1 ⟨some (.eqLoop md), v, (eqT t [] r₂).get⟩
          ⟨some (.clean (.eqDone md (decide (r₂ = [])))), v₀, (eqT t [] r₂).get⟩ := by
        convert h₀ using 3
        simp only [eqT, ↓reduceIte]
        exact congrArg _ (congrArg _ (decide_eq_decide.mpr Iff.rfl))
      obtain ⟨v₁, h₁⟩ := hdone (decide (r₂ = [])) (eqT t [] r₂) v₀ (by simp [eqT])
        (by simp [eqT]; omega) (by simp [eqT, hnum]) (by simp [eqT, hnum2])
        (by intro k h₁ h₂ h₃ h₄; cases k <;> first | rfl | contradiction)
      refine ⟨v₁, (eqT t [] []).get, ?_, fun b _ => rfl⟩
      rw [eqScan_nil]
      exact (h₀'.trans h₁).mono (by nlinarith)
    have h₀' : RunLe prog 1 ⟨some (.eqLoop md), v, (eqT t r₁ r₂).get⟩
        ⟨some (.split (.eq₁ md) .read), v₀, (eqT t r₁ r₂).get⟩ := by
      simpa [eqT, hemp] using h₀
    cases hu : undelimit r₁ with
    | none =>
      obtain ⟨v₁, T₁, h₁, -⟩ := num_run (.eq₁ md) (.eq₁ md) rfl rfl rfl (eq_sites md).1.1
        (eq_sites md).1.2.1 (eq_sites md).1.2.2 (eqT t r₁ r₂).get v₀ r₁ rfl rfl
        (by simp [eqT, Tp.get, hnum, normOut]) rfl rfl
      refine ⟨v₁, T₁, ?_, fun b h' => ?_⟩
      · rw [eqScan_bad md r₂ hemp hu]
        simpa [hu] using (h₀'.trans h₁).mono (by nlinarith)
      · rw [eqScan_bad md r₂ hemp hu] at h'; cases h'
    | some pr =>
      obtain ⟨p, r₁'⟩ := pr
      have hb := block_length hu
      have hscan := eqScan_cons md r₂ hu
      obtain ⟨v₁, h₁⟩ := eq_read₁ md t hnum r₁ r₂ p r₁' v₀ hu
      have hA := h₀'.trans h₁
      set n₁ := decodeNat p with hn₁
      have hl₁ : (encodeNat (md.v₁ n₁)).length ≤ p.length + 1 :=
        (v₁_length md n₁).trans (enc_length_le p)
      set R₁ := (eqT t r₁' r₂).set .num (encodeNat (md.v₁ n₁)) with hR₁
      -- the step on to the rest of the copied row, with `num` cleaned
      have hnext : ∀ (L : Lab) (v' : Bool) (B : ℕ) (r₂' : List Bool),
          RunLe prog B ⟨some (.eqLoop md), v, (eqT t r₁ r₂).get⟩ ⟨some L, v', (eqT t r₁' r₂').get⟩ →
          L = .eqLoop md → r₂'.length + 1 ≤ N → B + 20 * (N + 2) * (r₁'.length + 1) ≤
            20 * (N + 2) * (r₁.length + 1) → eqScan md r₁ r₂ = eqScan md r₁' r₂' →
          ∃ v' T, RunLe prog (20 * (N + 2) * (r₁.length + 1))
            ⟨some (.eqLoop md), v, (eqT t r₁ r₂).get⟩
            ⟨some (match eqScan md r₁ r₂ with
              | some b => afterClean (.eqDone md b)
              | none => .no), v', T⟩ ∧
            ∀ b, eqScan md r₁ r₂ = some b → T = (eqT t [] []).get := by
        intro L v' B r₂' hB hL hr₂' hle he
        subst hL
        obtain ⟨v'', T, h', hT⟩ := ih r₁'.length (by omega) r₁' rfl r₂' v' (by omega) hr₂'
        refine ⟨v'', T, ?_, fun b hb' => hT b (he ▸ hb')⟩
        rw [he]
        exact (hB.trans h').mono hle
      -- the value of the entry is compared exactly when it is kept
      by_cases hk : md.keep n₁ = true
      swap
      · -- only the operand comparisons skip entries
        cases md with
        | op b =>
          have hs : side n₁ ≠ b := by simpa [Mode.keep] using hk
          have h₁' : RunLe prog (1 + (3 * r₁.length + 5)) ⟨some (.eqLoop (.op b)), v,
              (eqT t r₁ r₂).get⟩ ⟨some (.clean (.skip b)), v₁, R₁.get⟩ := by
            simpa [hs] using hA
          obtain ⟨v₂, h₂⟩ := clean_run' (.skip b) R₁.get v₁ N (by
            intro k hk'
            simp only [cleanKs, List.mem_singleton] at hk'
            subst hk'
            exact (show (encodeNat ((Mode.op b).v₁ n₁)).length ≤ N by omega))
          have hc : (fun k => if k ∈ cleanKs (.skip b) then [] else R₁.get k) =
              (eqT t r₁' r₂).get := by
            funext k; cases k <;> simp [cleanKs, Tp.get, Tp.set, hR₁, eqT, hnum]
          rw [hc] at h₂
          refine hnext _ v₂ _ r₂ (h₁'.trans h₂) rfl hr₂ (by nlinarith) ?_
          rw [hscan]; simp [hk]
        | nodup => exact absurd rfl hk
        | cover => exact absurd rfl hk
      have hA' : RunLe prog (1 + (3 * r₁.length + 5)) ⟨some (.eqLoop md), v, (eqT t r₁ r₂).get⟩
          ⟨some (.peek₂ md), v₁, R₁.get⟩ := by
        cases md with
        | op b =>
          have hs : side n₁ = b := by simpa [Mode.keep] using hk
          simpa [hs] using hA
        | nodup => exact hA
        | cover => exact hA
      have h₂ := peek_step (l := .peek₂ md) (k := .row2) rfl R₁ v₁
      by_cases hr₂e : r₂ = []
      · -- the other row has ended
        subst hr₂e
        have h₂' : RunLe prog 1 ⟨some (.peek₂ md), v₁, R₁.get⟩
            ⟨some (.clean (.eqDone md false)), true, R₁.get⟩ := by
          simpa [hR₁, eqT, Tp.get, Tp.set] using h₂
        obtain ⟨v₃, h₃⟩ := hdone false R₁ true (show r₁'.length ≤ N by omega)
          (show ([] : List Bool).length ≤ N by simp)
          (show (encodeNat (md.v₁ n₁)).length ≤ N by omega) (show t.num2.length ≤ N by simp [hnum2])
          (by intro k h₁ h₂ h₃ h₄; cases k <;> first | rfl | contradiction)
        have hscan' : eqScan md r₁ [] = some false := by rw [hscan]; simp [hk]
        refine ⟨v₃, (eqT t [] []).get, ?_, fun b _ => rfl⟩
        rw [hscan']
        exact ((hA'.trans h₂').trans h₃).mono (by nlinarith)
      have h₂' : RunLe prog 1 ⟨some (.peek₂ md), v₁, R₁.get⟩
          ⟨some (.split (.eq₂ md) .read), r₂.isEmpty, R₁.get⟩ := by
        simpa [hR₁, eqT, Tp.get, Tp.set, hr₂e] using h₂
      have hR₁' : R₁ = { R₁ with row2 := r₂ } := rfl
      cases hv : undelimit r₂ with
      | none =>
        obtain ⟨v₃, T₃, h₃, -⟩ := num_run (.eq₂ md) (.eq₂ md) rfl rfl rfl (eq_sites md).2.1
          (eq_sites md).2.2.1 (eq_sites md).2.2.2 R₁.get r₂.isEmpty r₂
          (by simp [hR₁, eqT, Tp.get, Tp.set, splitIn]) rfl
          (by simp [hR₁, eqT, Tp.get, Tp.set, hnum2, normOut]) rfl rfl
        have hscan' : eqScan md r₁ r₂ = none := by rw [hscan]; simp [hk, hr₂e, hv]
        refine ⟨v₃, T₃, ?_, fun b h' => by rw [hscan'] at h'; cases h'⟩
        rw [hscan']
        simpa [hv] using ((hA'.trans h₂').trans h₃).mono (by nlinarith)
      | some qr =>
        obtain ⟨q, r₂'⟩ := qr
        have hb₂ := block_length hv
        obtain ⟨v₃, h₃⟩ := eq_read₂ md R₁ (by simp [hR₁, eqT, Tp.set, hnum2]) r₂ q r₂' r₂.isEmpty hv
        rw [← hR₁'] at h₃
        set n₂ := decodeNat q with hn₂
        have hl₂ : (encodeNat (md.v₂ n₂)).length ≤ q.length + 1 :=
          (v₂_length md n₂).trans (enc_length_le q)
        set R₂ := { R₁ with row2 := r₂', num2 := encodeNat (md.v₂ n₂) } with hR₂
        obtain ⟨v₄, h₄⟩ := eq_run md R₂.get v₃ (encodeNat (md.v₁ n₁)) (encodeNat (md.v₂ n₂))
          (by simp [hR₂, hR₁, Tp.get, Tp.set]) rfl rfl rfl
        have hdec : decide (encodeNat (md.v₁ n₁) = encodeNat (md.v₂ n₂)) =
            decide (md.v₁ n₁ = md.v₂ n₂) := by
          congr 1
          exact propext ⟨fun h => by simpa using congrArg decodeNat h, fun h => h ▸ rfl⟩
        rw [hdec] at h₄
        have hB := ((hA'.trans h₂').trans h₃).trans h₄
        by_cases he : md.v₁ n₁ = md.v₂ n₂
        · -- equal entries: on to the rest of both rows
          have h₄' : RunLe prog (3 * (encodeNat (md.v₁ n₁)).length + 5) ⟨some (.eq md), v₃, R₂.get⟩
              ⟨some (.clean (.step md)), v₄, R₂.get⟩ := by simpa [he, afterEq] using h₄
          obtain ⟨v₅, h₅⟩ := clean_run' (.step md) R₂.get v₄ N (by
            intro k hk'
            simp only [cleanKs, List.mem_cons, List.not_mem_nil, or_false] at hk'
            rcases hk' with rfl | rfl
            · exact (show (encodeNat (md.v₁ n₁)).length ≤ N by omega)
            · exact (show (encodeNat (md.v₂ n₂)).length ≤ N by omega))
          have hc : (fun k => if k ∈ cleanKs (.step md) then [] else R₂.get k) =
              (eqT t r₁' r₂').get := by
            funext k; cases k <;> simp [cleanKs, Tp.get, Tp.set, hR₂, hR₁, eqT, hnum, hnum2]
          rw [hc] at h₅
          refine hnext _ v₅ _ r₂' (((hA'.trans h₂').trans h₃).trans h₄' |>.trans h₅) rfl
            (by omega) (by nlinarith) ?_
          rw [hscan]; simp only [hk, hr₂e, hv, ↓reduceIte]; rw [← hn₂]; simp [he]
        · -- different entries: the rows differ
          have h₄' : RunLe prog (3 * (encodeNat (md.v₁ n₁)).length + 5) ⟨some (.eq md), v₃, R₂.get⟩
              ⟨some (.clean (.eqDone md false)), v₄, R₂.get⟩ := by simpa [he, afterEq] using h₄
          obtain ⟨v₅, h₅⟩ := hdone false R₂ v₄ (show r₁'.length ≤ N by omega)
            (show r₂'.length ≤ N by omega) (show (encodeNat (md.v₁ n₁)).length ≤ N by omega)
            (show (encodeNat (md.v₂ n₂)).length ≤ N by omega)
            (by intro k h₁ h₂ h₃ h₄; cases k <;> first | rfl | contradiction)
          have hscan' : eqScan md r₁ r₂ = some false := by
            rw [hscan]; simp only [hk, hr₂e, hv, ↓reduceIte]; rw [← hn₂]; simp [he]
          refine ⟨v₅, (eqT t [] []).get, ?_, fun b _ => rfl⟩
          rw [hscan']
          exact (((hA'.trans h₂').trans h₃).trans h₄' |>.trans h₅).mono (by nlinarith)

end Eq

section Any

/-! ### Searching a list of rows -/

open Computability MetaMathlibExt.BitstringEncoding

/-- A search of a list of rows ends where `anyScan` says, with `rows` cleaned. -/
private theorem any_loop (N : ℕ) (md : Mode) (t : Tp) (hcur : t.cur = []) (hrow2 : t.row2 = [])
    (hnum : t.num = []) (hnum2 : t.num2 = []) (hrow : t.row.length + 1 ≤ N) :
    ∀ (R : List Bool) (v : Bool), R.length + 1 ≤ N →
      ∃ v' T, RunLe prog (30 * (N + 2) * (N + 2) * (R.length + 1))
        ⟨some (.any md), v, ({ t with rows := R } : Tp).get⟩
        ⟨some (match anyScan md t.row R with
          | some b => afterAny md b
          | none => .no), v', T⟩ ∧
        ∀ b, anyScan md t.row R = some b → T = ({ t with rows := [] } : Tp).get := by
  intro R
  induction h : R.length using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    subst h
    intro v hR
    have h₀ := peek_step (l := .any md) (k := .rows) rfl ({ t with rows := R } : Tp) v
    by_cases hemp : R = []
    · subst hemp
      refine ⟨([] : List Bool).isEmpty, ({ t with rows := [] } : Tp).get, ?_, fun b _ => rfl⟩
      rw [anyScan_nil]
      simpa [Tp.get] using h₀.mono (by nlinarith)
    have h₀' : RunLe prog 1 ⟨some (.any md), v, ({ t with rows := R } : Tp).get⟩
        ⟨some (.split (.any md) .read), R.isEmpty, ({ t with rows := R } : Tp).get⟩ := by
      simpa [Tp.get, hemp] using h₀
    obtain ⟨v₁, T₁, h₁, hT₁⟩ := split_run (.any md) ({ t with rows := R } : Tp).get R.isEmpty
      (by simp [Tp.get, splitOut, hrow2]) rfl
    simp only [splitIn, splitOut] at h₁ hT₁
    have hR₀ : ({ t with rows := R } : Tp).get .rows = R := rfl
    rw [hR₀] at hT₁
    simp only [hR₀] at h₁
    cases hu : undelimit R with
    | none =>
      refine ⟨v₁, T₁, ?_, fun b h' => by rw [anyScan_bad md t.row hemp hu] at h'; cases h'⟩
      rw [anyScan_bad md t.row hemp hu]
      have : 2 * (R.length + 1) ≤ 30 * (N + 2) * (N + 2) * (R.length + 1) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      simpa [hu] using (h₀'.trans h₁).mono (by omega)
    | some pr =>
      obtain ⟨row, R'⟩ := pr
      have hb := block_length hu
      have e₁ := hT₁ row R' hu
      rw [update_get _ _ rfl, update_get _ _ rfl] at e₁
      subst e₁
      have h₁' : RunLe prog (R.length + 1) ⟨some (.split (.any md) .read), R.isEmpty,
          ({ t with rows := R } : Tp).get⟩ ⟨some (.copy (.any md) false), v₁,
            ((({ t with rows := R } : Tp).set .rows R').set .row2 row).get⟩ := by
        simpa [hu, afterSplit] using h₁
      obtain ⟨v₂, h₂⟩ := copy_run (.any md) ((({ t with rows := R } : Tp).set .rows R').set .row2
        row).get v₁ t.row [] rfl (by simp [Tp.get, Tp.set, copyDst, hcur]) rfl
      rw [update_get _ _ rfl] at h₂
      have hst : (((({ t with rows := R } : Tp).set .rows R').set .row2 row).set (copyDst (.any md))
          (t.row ++ [])).get = (eqT ({ t with rows := R' } : Tp) t.row row).get := by
        funext k; cases k <;> simp [Tp.get, Tp.set, eqT, copyDst]
      rw [hst] at h₂
      obtain ⟨v₃, T₃, h₃, hT₃⟩ := eq_loop N md ({ t with rows := R' } : Tp) hnum hnum2 t.row row
        v₂ hrow (by omega)
      have hA := ((h₀'.trans h₁').trans h₂).trans h₃
      have hscan := anyScan_cons md t.row hu
      have hT₃' : (eqT ({ t with rows := R' } : Tp) [] []).get =
          ({ t with rows := R' } : Tp).get := by
        funext k; cases k <;> simp [Tp.get, eqT, hcur, hrow2]
      have hbig : 30 * (N + 2) * (N + 2) ≤ 30 * (N + 2) * (N + 2) * (R.length + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      cases he : eqScan md t.row row with
      | none =>
        have hn : anyScan md t.row R = none := by rw [hscan, he]
        refine ⟨v₃, T₃, ?_, fun b h' => by rw [hn] at h'; cases h'⟩
        rw [hn]
        simpa [he] using hA.mono (by nlinarith)
      | some b =>
        have hT := hT₃ b he
        subst hT
        rw [hT₃'] at h₃
        cases b with
        | true =>
          have h₃' : RunLe prog (20 * (N + 2) * (t.row.length + 1)) ⟨some (.eqLoop md), v₂,
              (eqT ({ t with rows := R' } : Tp) t.row row).get⟩ ⟨some (.clean (.anyHit md)), v₃,
                ({ t with rows := R' } : Tp).get⟩ := by simpa [he, afterClean] using h₃
          obtain ⟨v₄, h₄⟩ := clean_run' (.anyHit md) ({ t with rows := R' } : Tp).get v₃ N (by
            intro k hk
            simp only [cleanKs, List.mem_singleton] at hk
            subst hk
            exact (show R'.length ≤ N by omega))
          have hc : (fun k => if k ∈ cleanKs (.anyHit md) then [] else
              ({ t with rows := R' } : Tp).get k) = ({ t with rows := [] } : Tp).get := by
            funext k; cases k <;> simp [cleanKs, Tp.get]
          rw [hc] at h₄
          have hn : anyScan md t.row R = some true := by rw [hscan, he]
          refine ⟨v₄, _, ?_, fun _ _ => rfl⟩
          rw [hn]
          exact ((((h₀'.trans h₁').trans h₂).trans h₃').trans h₄).mono (by nlinarith)
        | false =>
          have h₃' : RunLe prog (20 * (N + 2) * (t.row.length + 1)) ⟨some (.eqLoop md), v₂,
              (eqT ({ t with rows := R' } : Tp) t.row row).get⟩ ⟨some (.any md), v₃,
                ({ t with rows := R' } : Tp).get⟩ := by simpa [he, afterClean] using h₃
          obtain ⟨v₄, T, h₄, hT⟩ := ih R'.length (by omega) R' rfl v₃ (by omega)
          have hn : anyScan md t.row R = anyScan md t.row R' := by rw [hscan, he]
          refine ⟨v₄, T, ?_, fun b' h' => hT b' (hn ▸ h')⟩
          rw [hn]
          refine ((((h₀'.trans h₁').trans h₂).trans h₃').trans h₄).mono ?_
          have hX : 20 * (N + 2) * (t.row.length + 1) ≤ 20 * (N + 2) * (N + 2) :=
            Nat.mul_le_mul_left _ (by omega)
          have hY : 30 * (N + 2) * (N + 2) * (R'.length + 1 + 1) ≤
              30 * (N + 2) * (N + 2) * (R.length + 1) := Nat.mul_le_mul_left _ (by omega)
          nlinarith

end Any

section OuterC

/-! ### The loop over the members of `C` -/

open Computability MetaMathlibExt.BitstringEncoding

private theorem locScan_false_counts (m : ℕ) : ∀ (r : List Bool) (lo k₀ k₁ a b : ℕ),
    locScan false m lo k₀ k₁ r = some (a, b) → a = k₀ ∧ b = k₁ := by
  intro r
  induction h : r.length using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    subst h
    intro lo k₀ k₁ a b hs
    by_cases hemp : r = []
    · subst hemp
      rw [locScan] at hs
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
      exact ⟨hs.1.symm, hs.2.symm⟩
    cases hu : undelimit r with
    | none => rw [locScan_bad false m lo k₀ k₁ hemp hu] at hs; cases hs
    | some pr =>
      obtain ⟨p, r'⟩ := pr
      rw [locScan_cons false m lo k₀ k₁ hu] at hs
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs
      split at hs
      · exact ih r'.length (undelimit_lt hu) r' rfl _ _ _ a b hs
      · cases hs

private theorem sq_ge (N : ℕ) : N + 2 ≤ (N + 2) * (N + 2) := Nat.le_mul_of_pos_right _ (by omega)

private theorem cube_ge (N : ℕ) : (N + 2) * (N + 2) ≤ (N + 2) * (N + 2) * (N + 2) :=
  Nat.le_mul_of_pos_right _ (by omega)

/-- A bound of one round by `100 (N + 2)³` bounds every number of rounds. -/
private theorem fin_le {N L S : ℕ} (h : S ≤ 100 * (N + 2) * (N + 2) * (N + 2)) :
    S ≤ 100 * (N + 2) * (N + 2) * (N + 2) * (L + 1) :=
  h.trans (Nat.le_mul_of_pos_right _ (by omega))

/-- The loop over the members of `C` reaches the loop over the rows exactly when `outerC`
accepts. -/
private theorem outerC_loop (N m : ℕ) (t : Tp) (hmn : t.mn = encodeNat m)
    (hw : t.w.length + 1 ≤ N) (hrow : t.row = []) (hcur : t.cur = []) (hrows : t.rows = [])
    (hrow2 : t.row2 = []) (hnum : t.num = []) (hnum2 : t.num2 = []) (hlo : t.lo = [])
    (hn0 : t.n0 = []) (hn1 : t.n1 = []) :
    ∀ (C : List Bool) (v : Bool), C.length + 1 ≤ N →
      ∃ v' T, RunLe prog (100 * (N + 2) * (N + 2) * (N + 2) * (C.length + 1))
        ⟨some .outerC, v, ({ t with cO := C } : Tp).get⟩
        ⟨some (if outerC m t.w C then .outerW else .no), v', T⟩ ∧
        (outerC m t.w C = true → T = ({ t with cO := [] } : Tp).get) := by
  intro C
  induction h : C.length using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    subst h
    intro v hC
    have h₀ := peek_step (l := .outerC) (k := .cO) rfl ({ t with cO := C } : Tp) v
    have hsq := sq_ge N
    have hcu := cube_ge N
    by_cases hemp : C = []
    · subst hemp
      refine ⟨([] : List Bool).isEmpty, ({ t with cO := [] } : Tp).get, ?_, fun _ => rfl⟩
      rw [outerC_nil]
      have hb : 1 ≤ 100 * (N + 2) * (N + 2) * (N + 2) * (([] : List Bool).length + 1) :=
        fin_le (Nat.succ_le_of_lt (by positivity))
      simpa [Tp.get] using h₀.mono hb
    have h₀' : RunLe prog 1 ⟨some .outerC, v, ({ t with cO := C } : Tp).get⟩
        ⟨some (.split .outC .read), C.isEmpty, ({ t with cO := C } : Tp).get⟩ := by
      simpa [Tp.get, hemp] using h₀
    obtain ⟨v₁, T₁, h₁, hT₁⟩ := split_run .outC ({ t with cO := C } : Tp).get C.isEmpty
      (by simp [Tp.get, splitOut, hrow]) rfl
    simp only [splitIn, splitOut] at h₁ hT₁
    have hC₀ : ({ t with cO := C } : Tp).get .cO = C := rfl
    rw [hC₀] at hT₁
    simp only [hC₀] at h₁
    cases hu : undelimit C with
    | none =>
      refine ⟨v₁, T₁, ?_, fun h' => by rw [outerC_bad m t.w hemp hu] at h'; cases h'⟩
      rw [outerC_bad m t.w hemp hu]
      simpa [hu] using (h₀'.trans h₁).mono (fin_le (by nlinarith))
    | some pr =>
      obtain ⟨c, C'⟩ := pr
      have hb := block_length hu
      have e₁ := hT₁ c C' hu
      rw [update_get _ _ rfl, update_get _ _ rfl] at e₁
      subst e₁
      set t₁ : Tp := { t with cO := C', row := c } with ht₁
      have hS₁ : ((({ t with cO := C } : Tp).set .cO C').set .row c).get = t₁.get := by
        funext k; cases k <;> rfl
      rw [hS₁] at h₁
      have h₁' : RunLe prog (C.length + 1) ⟨some (.split .outC .read), C.isEmpty,
          ({ t with cO := C } : Tp).get⟩ ⟨some (.copy (.loc false) false), v₁, t₁.get⟩ := by
        simpa [hu, afterSplit] using h₁
      have hscan := outerC_cons m t.w hu
      -- the local scan of the member
      obtain ⟨v₂, h₂⟩ := copy_run (.loc false) t₁.get v₁ c [] rfl
        (by simp [ht₁, Tp.get, copyDst, hcur]) rfl
      rw [update_get _ _ rfl] at h₂
      have hS₂ : (t₁.set (copyDst (.loc false)) (c ++ [])).get = (locT t₁ c 0 0 0).get := by
        funext k; cases k <;> simp [Tp.get, Tp.set, locT, copyDst, ht₁, hlo, hn0, hn1]; rfl
      rw [hS₂] at h₂
      obtain ⟨v₃, T₃, h₃, hT₃⟩ := loc_loop N m false t₁ hmn hnum c 0 0 0 v₂ (by omega)
        (by simp)
      have hA := ((h₀'.trans h₁').trans h₂).trans h₃
      have hX₃ : 20 * (N + 2) * (c.length + 1) ≤ 20 * (N + 2) * (N + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      cases hl : locScan false m 0 0 0 c with
      | none =>
        have hf : outerC m t.w C = false := by rw [hscan, hl]; rfl
        refine ⟨v₃, T₃, ?_, fun h' => by rw [hf] at h'; cases h'⟩
        rw [hf]
        simpa [hl] using hA.mono (fin_le (by nlinarith))
      | some ks =>
      obtain ⟨k₀, k₁⟩ := ks
      obtain ⟨rfl, rfl⟩ := locScan_false_counts m c 0 0 0 k₀ k₁ hl
      rw [hT₃ 0 0 hl] at h₃
      have hS₃ : (locT t₁ [] 0 0 0).get = t₁.get := by
        funext k; cases k <;> simp [Tp.get, locT, ht₁, hcur, hlo, hn0, hn1]; rfl
      rw [hS₃] at h₃
      have h₃' : RunLe prog (20 * (N + 2) * (c.length + 1)) ⟨some (.loc false), v₂,
          (locT t₁ c 0 0 0).get⟩ ⟨some (.copy .nodup false), v₃, t₁.get⟩ := by
        simpa [hl, afterClean] using h₃
      -- no later member equals it
      obtain ⟨v₄, h₄⟩ := copy_run .nodup t₁.get v₃ C' [] rfl (by simp [ht₁, Tp.get, copyDst, hrows])
        rfl
      rw [update_get _ _ rfl] at h₄
      have hS₄ : (t₁.set (copyDst .nodup) (C' ++ [])).get = ({ t₁ with rows := C' } : Tp).get := by
        funext k; cases k <;> simp [Tp.get, Tp.set, copyDst]
      rw [hS₄] at h₄
      obtain ⟨v₅, T₅, h₅, hT₅⟩ := any_loop N .nodup t₁ hcur hrow2 hnum hnum2 (by simp [ht₁]; omega)
        C' v₄ (by omega)
      have hB := ((((h₀'.trans h₁').trans h₂).trans h₃').trans h₄).trans h₅
      have hX₅ : 30 * (N + 2) * (N + 2) * (C'.length + 1) ≤ 30 * (N + 2) * (N + 2) * (N + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      cases hn : anyScan .nodup t₁.row C' with
      | none =>
        have hf : outerC m t.w C = false := by rw [hscan, hl]; simp [ht₁] at hn; simp [hn]
        refine ⟨v₅, T₅, ?_, fun h' => by rw [hf] at h'; cases h'⟩
        rw [hf]
        simpa [hn] using hB.mono (fin_le (by nlinarith))
      | some b =>
      cases b with
      | true =>
        have hf : outerC m t.w C = false := by rw [hscan, hl]; simp [ht₁] at hn; simp [hn]
        refine ⟨v₅, T₅, ?_, fun h' => by rw [hf] at h'; cases h'⟩
        rw [hf]
        simpa [hn, afterAny] using hB.mono (fin_le (by nlinarith))
      | false =>
      rw [hT₅ false hn] at h₅
      have hS₅ : ({ t₁ with rows := [] } : Tp).get = t₁.get := by
        funext k; cases k <;> simp [Tp.get, ht₁, hrows]
      rw [hS₅] at h₅
      have h₅' : RunLe prog (30 * (N + 2) * (N + 2) * (C'.length + 1)) ⟨some (.any .nodup), v₄,
          ({ t₁ with rows := C' } : Tp).get⟩ ⟨some (.copy .cover false), v₅, t₁.get⟩ := by
        simpa [hn, afterAny] using h₅
      -- some certificate row lists it
      obtain ⟨v₆, h₆⟩ := copy_run .cover t₁.get v₅ t.w [] rfl
        (by simp [ht₁, Tp.get, copyDst, hrows]) rfl
      rw [update_get _ _ rfl] at h₆
      have hS₆ : (t₁.set (copyDst .cover) (t.w ++ [])).get =
          ({ t₁ with rows := t.w } : Tp).get := by
        funext k; cases k <;> simp [Tp.get, Tp.set, copyDst]
      rw [hS₆] at h₆
      obtain ⟨v₇, T₇, h₇, hT₇⟩ := any_loop N .cover t₁ hcur hrow2 hnum hnum2
        (by simp [ht₁]; omega) t.w v₆ hw
      have hX₇ : 30 * (N + 2) * (N + 2) * (t.w.length + 1) ≤ 30 * (N + 2) * (N + 2) * (N + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have hC := (((((h₀'.trans h₁').trans h₂).trans h₃').trans h₄).trans h₅').trans h₆ |>.trans h₇
      cases hc : anyScan .cover t₁.row t.w with
      | none =>
        have hf : outerC m t.w C = false := by
          rw [hscan, hl]; simp [ht₁] at hn hc; simp [hn, hc]
        refine ⟨v₇, T₇, ?_, fun h' => by rw [hf] at h'; cases h'⟩
        rw [hf]
        simpa [hc] using hC.mono (fin_le (by nlinarith))
      | some b =>
      cases b with
      | false =>
        have hf : outerC m t.w C = false := by
          rw [hscan, hl]; simp [ht₁] at hn hc; simp [hn, hc]
        refine ⟨v₇, T₇, ?_, fun h' => by rw [hf] at h'; cases h'⟩
        rw [hf]
        simpa [hc, afterAny] using hC.mono (fin_le (by nlinarith))
      | true =>
      rw [hT₇ true hc, hS₅] at h₇
      have h₇' : RunLe prog (30 * (N + 2) * (N + 2) * (t.w.length + 1)) ⟨some (.any .cover), v₆,
          ({ t₁ with rows := t.w } : Tp).get⟩ ⟨some (.clean (.rowEnd false)), v₇, t₁.get⟩ := by
        simpa [hc, afterAny] using h₇
      -- the end of the member
      obtain ⟨v₈, h₈⟩ := clean_run' (.rowEnd false) t₁.get v₇ N (by
        intro k hk
        simp only [cleanKs, List.mem_singleton] at hk
        subst hk
        exact (show c.length ≤ N by omega))
      have hS₈ : (fun k => if k ∈ cleanKs (.rowEnd false) then [] else t₁.get k) =
          ({ t with cO := C' } : Tp).get := by
        funext k; cases k <;> simp [cleanKs, Tp.get, ht₁, hrow]
      rw [hS₈] at h₈
      have hD := (((((((h₀'.trans h₁').trans h₂).trans h₃').trans h₄).trans h₅').trans h₆).trans
        h₇').trans h₈
      obtain ⟨v₉, T, h₉, hT⟩ := ih C'.length (by omega) C' rfl v₈ (by omega)
      have hscan' : outerC m t.w C = outerC m t.w C' := by
        rw [hscan, hl]; simp [ht₁] at hn hc; simp [hn, hc]
      refine ⟨v₉, T, ?_, fun h' => hT (hscan' ▸ h')⟩
      rw [hscan']
      refine (hD.trans h₉).mono ?_
      have hY : 100 * (N + 2) * (N + 2) * (N + 2) * (C'.length + 1 + 1) ≤
          100 * (N + 2) * (N + 2) * (N + 2) * (C.length + 1) := Nat.mul_le_mul_left _ (by omega)
      nlinarith

end OuterC

section OuterW

/-! ### The loop over the certificate rows -/

open Computability MetaMathlibExt.BitstringEncoding

private theorem encodeNat_length_le_self (n : ℕ) : (encodeNat n).length ≤ n := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem locScan_counts_le (lab : Bool) (m : ℕ) : ∀ (r : List Bool) (lo k₀ k₁ a b : ℕ),
    locScan lab m lo k₀ k₁ r = some (a, b) → a + b ≤ k₀ + k₁ + r.length := by
  intro r
  induction h : r.length using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    subst h
    intro lo k₀ k₁ a b hs
    by_cases hemp : r = []
    · subst hemp
      rw [locScan] at hs
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp
    cases hu : undelimit r with
    | none => rw [locScan_bad lab m lo k₀ k₁ hemp hu] at hs; cases hs
    | some pr =>
      obtain ⟨p, r'⟩ := pr
      have hl := undelimit_lt hu
      rw [locScan_cons lab m lo k₀ k₁ hu] at hs
      by_cases hc : (if lab then decodeNat p / 2 else decodeNat p) < m ∧
          lo ≤ (if lab then decodeNat p / 2 else decodeNat p)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hs
        have := ih r'.length hl r' rfl _ _ _ a b hs
        cases lab <;> cases hsd : side (decodeNat p) <;> simp only [hsd, Bool.false_and,
          Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at this <;>
          omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hs; cases hs

/-- The test of operand `b` of the current row: one entry, or the part is the elements of a later
row. -/
private theorem test_phase (N : ℕ) (b : Bool) (T : Tp) (k : ℕ)
    (hk : T.get (nStk b) = List.replicate k true) (hcur : T.cur = []) (hrow2 : T.row2 = [])
    (hnum : T.num = []) (hnum2 : T.num2 = []) (hrows : T.rows = []) (hrow : T.row.length + 1 ≤ N)
    (hw : T.w.length + 1 ≤ N) (v : Bool) :
    ∃ v' T', RunLe prog (40 * (N + 2) * (N + 2) * (N + 2)) ⟨some (.test b), v, T.get⟩
      ⟨some (if (k == 1 || anyScan (.op b) T.row T.w == some true) then testOne b else .no), v',
        T'⟩ ∧
      ((k == 1 || anyScan (.op b) T.row T.w == some true) = true →
        ∃ j, j ≤ k ∧ T' = (T.set (nStk b) (List.replicate j true)).get) := by
  have hsq := sq_ge N
  have hcu := cube_ge N
  obtain ⟨v₁, h₁⟩ := test_step b T v k hk
  set T₁ := T.set (nStk b) (List.replicate (k - 1) true) with hT₁
  have hn : nStk b ≠ .rows ∧ nStk b ≠ .row ∧ nStk b ≠ .w ∧ nStk b ≠ .cur ∧ nStk b ≠ .row2 ∧
      nStk b ≠ .num ∧ nStk b ≠ .num2 := by cases b <;> decide
  have e₁ : T₁.rows = [] ∧ T₁.row = T.row ∧ T₁.w = T.w ∧ T₁.cur = [] ∧ T₁.row2 = [] ∧
      T₁.num = [] ∧ T₁.num2 = [] := by
    cases b <;> simp [hT₁, Tp.set, nStk, hrows, hcur, hrow2, hnum, hnum2]
  by_cases h1 : k = 1
  · refine ⟨v₁, T₁.get, ?_, fun _ => ⟨k - 1, by omega, rfl⟩⟩
    have hc : (k == 1 || anyScan (.op b) T.row T.w == some true) = true := by simp [h1]
    rw [hc]
    simpa [h1] using h₁.mono (by nlinarith)
  have h₁' : RunLe prog 1 ⟨some (.test b), v, T.get⟩ ⟨some (.copy (.op b) false), v₁, T₁.get⟩ := by
    simpa [h1] using h₁
  obtain ⟨v₂, h₂⟩ := copy_run (.op b) T₁.get v₁ T.w [] (by simp [copySrc, Tp.get, e₁.2.2.1])
    (by simp [copyDst, Tp.get, e₁.1]) rfl
  rw [update_get _ _ rfl] at h₂
  have hS₂ : (T₁.set (copyDst (.op b)) (T.w ++ [])).get = ({ T₁ with rows := T.w } : Tp).get := by
    funext j; cases j <;> simp [Tp.get, Tp.set, copyDst]
  rw [hS₂] at h₂
  obtain ⟨v₃, T₃, h₃, hT₃⟩ := any_loop N (.op b) T₁ e₁.2.2.2.1 e₁.2.2.2.2.1 e₁.2.2.2.2.2.1
    e₁.2.2.2.2.2.2 (by rw [e₁.2.1]; exact hrow) T.w v₂ hw
  have har : anyScan (.op b) T₁.row T.w = anyScan (.op b) T.row T.w := by rw [e₁.2.1]
  rw [har] at h₃ hT₃
  have hA := (h₁'.trans h₂).trans h₃
  have hX : 30 * (N + 2) * (N + 2) * (T.w.length + 1) ≤ 30 * (N + 2) * (N + 2) * (N + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hk1 : (k == 1) = false := by simpa using h1
  cases ha : anyScan (.op b) T.row T.w with
  | none =>
    refine ⟨v₃, T₃, ?_, fun h' => by simp [hk1] at h'⟩
    simpa [hk1, ha] using hA.mono (by nlinarith)
  | some c =>
    cases c with
    | false =>
      refine ⟨v₃, T₃, ?_, fun h' => by simp [hk1] at h'⟩
      simpa [hk1, ha, afterAny] using hA.mono (by nlinarith)
    | true =>
      refine ⟨v₃, T₃, ?_, fun _ => ⟨k - 1, by omega, ?_⟩⟩
      · simpa [hk1, ha, afterAny] using hA.mono (by nlinarith)
      · rw [hT₃ true ha]
        funext j; cases j <;> first | rfl | exact e₁.1.symm

/-- The loop over the certificate rows reaches the final comparison, with the number of rows
on `cnt`, exactly when `outerW` returns that number. -/
private theorem outerW_loop (N m : ℕ) (t : Tp) (hmn : t.mn = encodeNat m)
    (hrow : t.row = []) (hcur : t.cur = []) (hrows : t.rows = []) (hrow2 : t.row2 = [])
    (hnum : t.num = []) (hnum2 : t.num2 = []) (hlo : t.lo = []) (hn0 : t.n0 = [])
    (hn1 : t.n1 = []) :
    ∀ (W : List Bool) (k : ℕ) (v : Bool), W.length + 1 ≤ N → k + W.length + 1 ≤ N →
      ∃ v' T, RunLe prog (100 * (N + 2) * (N + 2) * (N + 2) * (W.length + 1))
        ⟨some .outerW, v, ({ t with w := W, cnt := encodeNat k } : Tp).get⟩
        ⟨some (match outerW m W with
          | some _ => .lt .count false
          | none => .no), v', T⟩ ∧
        ∀ c, outerW m W = some c → T = ({ t with w := [], cnt := encodeNat (k + c) } : Tp).get := by
  intro W
  induction h : W.length using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    subst h
    intro k v hW hk
    have h₀ := peek_step (l := .outerW) (k := .w) rfl ({ t with w := W, cnt := encodeNat k } : Tp) v
    have hsq := sq_ge N
    have hcu := cube_ge N
    by_cases hemp : W = []
    · subst hemp
      refine ⟨([] : List Bool).isEmpty, ({ t with w := [], cnt := encodeNat k } : Tp).get, ?_,
        fun c hc => ?_⟩
      · rw [outerW_nil]
        have hb : 1 ≤ 100 * (N + 2) * (N + 2) * (N + 2) * (([] : List Bool).length + 1) :=
          fin_le (Nat.succ_le_of_lt (by positivity))
        simpa [Tp.get] using h₀.mono hb
      · rw [outerW_nil] at hc
        cases hc
        rfl
    have h₀' : RunLe prog 1 ⟨some .outerW, v, ({ t with w := W, cnt := encodeNat k } : Tp).get⟩
        ⟨some (.split .outW .read), W.isEmpty,
          ({ t with w := W, cnt := encodeNat k } : Tp).get⟩ := by
      simpa [Tp.get, hemp] using h₀
    obtain ⟨v₁, T₁, h₁, hT₁⟩ := split_run .outW ({ t with w := W, cnt := encodeNat k } : Tp).get
      W.isEmpty (by simp [Tp.get, splitOut, hrow]) rfl
    simp only [splitIn, splitOut] at h₁ hT₁
    have hW₀ : ({ t with w := W, cnt := encodeNat k } : Tp).get .w = W := rfl
    rw [hW₀] at hT₁
    simp only [hW₀] at h₁
    cases hu : undelimit W with
    | none =>
      refine ⟨v₁, T₁, ?_, fun c h' => by rw [outerW_bad m hemp hu] at h'; cases h'⟩
      rw [outerW_bad m hemp hu]
      simpa [hu] using (h₀'.trans h₁).mono (fin_le (by nlinarith))
    | some pr =>
      obtain ⟨z, W'⟩ := pr
      have hb := block_length hu
      have e₁ := hT₁ z W' hu
      rw [update_get _ _ rfl, update_get _ _ rfl] at e₁
      subst e₁
      have hS₁ : ((({ t with w := W, cnt := encodeNat k } : Tp).set .w W').set .row z).get =
          ({ t with w := W', row := z, cnt := encodeNat k } : Tp).get := by
        funext j; cases j <;> rfl
      rw [hS₁] at h₁
      have h₁' : RunLe prog (W.length + 1) ⟨some (.split .outW .read), W.isEmpty,
          ({ t with w := W, cnt := encodeNat k } : Tp).get⟩ ⟨some (.incr .cnt false), v₁,
            ({ t with w := W', row := z, cnt := encodeNat k } : Tp).get⟩ := by
        simpa [hu, afterSplit] using h₁
      have hscan := outerW_cons m hu
      -- count the row
      obtain ⟨v₂, h₂⟩ := incr_run .cnt ({ t with w := W', row := z, cnt := encodeNat k } : Tp).get
        v₁ (encodeNat k) rfl rfl
      rw [update_get _ _ rfl, Cslib.Complexity.ClosestBinarySucc.incBits_encodeNat] at h₂
      set t₁ : Tp := { t with w := W', row := z, cnt := encodeNat (k + 1) } with ht₁
      have hS₂ : (({ t with w := W', row := z, cnt := encodeNat k } : Tp).set (incrStk .cnt)
          (encodeNat (k + 1))).get = t₁.get := by
        funext j; cases j <;> rfl
      rw [hS₂] at h₂
      have hck : (encodeNat k).length ≤ N := (encodeNat_length_le_self k).trans (by omega)
      -- the local scan of the row
      obtain ⟨v₃, h₃⟩ := copy_run (.loc true) t₁.get v₂ z [] rfl
        (by simp [ht₁, Tp.get, copyDst, hcur]) rfl
      rw [update_get _ _ rfl] at h₃
      have hS₃ : (t₁.set (copyDst (.loc true)) (z ++ [])).get = (locT t₁ z 0 0 0).get := by
        funext j; cases j <;> simp [Tp.get, Tp.set, locT, copyDst, ht₁, hlo, hn0, hn1]; rfl
      rw [hS₃] at h₃
      obtain ⟨v₄, T₄, h₄, hT₄⟩ := loc_loop N m true t₁ hmn hnum z 0 0 0 v₃ (by omega)
        (by simp)
      have hA := (((h₀'.trans h₁').trans h₂).trans h₃).trans h₄
      have hX₄ : 20 * (N + 2) * (z.length + 1) ≤ 20 * (N + 2) * (N + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      cases hl : locScan true m 0 0 0 z with
      | none =>
        have hf : outerW m W = none := by rw [hscan, hl]
        refine ⟨v₄, T₄, ?_, fun c h' => by rw [hf] at h'; cases h'⟩
        rw [hf]
        simpa [hl] using hA.mono (fin_le (by nlinarith))
      | some ks =>
      obtain ⟨k₀, k₁⟩ := ks
      rw [hT₄ k₀ k₁ hl] at h₄
      have h₄' : RunLe prog (20 * (N + 2) * (z.length + 1)) ⟨some (.loc true), v₃,
          (locT t₁ z 0 0 0).get⟩ ⟨some (.test false), v₄, (locT t₁ [] 0 k₀ k₁).get⟩ := by
        simpa [hl, afterClean] using h₄
      have hB := (((h₀'.trans h₁').trans h₂).trans h₃).trans h₄'
      -- the first operand
      obtain ⟨v₅, T₅, h₅, hT₅⟩ := test_phase N false (locT t₁ [] 0 k₀ k₁) k₀ rfl rfl
        (by simp [locT, ht₁, hrow2]) (by simp [locT, ht₁, hnum]) (by simp [locT, ht₁, hnum2])
        (by simp [locT, ht₁, hrows]) (by simp [locT, ht₁]; omega) (by simp [locT, ht₁]; omega) v₄
      have hrw : (locT t₁ [] 0 k₀ k₁).row = z ∧ (locT t₁ [] 0 k₀ k₁).w = W' := ⟨rfl, rfl⟩
      rw [hrw.1, hrw.2] at h₅ hT₅
      by_cases hc₀ : (k₀ == 1 || anyScan (.op false) z W' == some true) = true
      swap
      · have hf : outerW m W = none := by
          rw [hscan, hl]; simp only [Bool.not_eq_true] at hc₀; simp [hc₀]
        refine ⟨v₅, T₅, ?_, fun c h' => by rw [hf] at h'; cases h'⟩
        rw [hf]
        simpa [hc₀] using (hB.trans h₅).mono (fin_le (by nlinarith))
      obtain ⟨j₀, hj₀k, hj₀⟩ := hT₅ hc₀
      rw [hj₀] at h₅
      have h₅' : RunLe prog (40 * (N + 2) * (N + 2) * (N + 2)) ⟨some (.test false), v₄,
          (locT t₁ [] 0 k₀ k₁).get⟩ ⟨some (.test true), v₅,
            ((locT t₁ [] 0 k₀ k₁).set (nStk false) (List.replicate j₀ true)).get⟩ := by
        simpa [hc₀, testOne] using h₅
      set T₆ := (locT t₁ [] 0 k₀ k₁).set (nStk false) (List.replicate j₀ true) with hT₆
      -- the second operand
      obtain ⟨v₆, T₇, h₆, hT₇⟩ := test_phase N true T₆ k₁ rfl
        (by simp [hT₆, locT, ht₁, Tp.set, nStk, hcur])
        (by simp [hT₆, locT, ht₁, Tp.set, nStk, hrow2])
        (by simp [hT₆, locT, ht₁, Tp.set, nStk, hnum])
        (by simp [hT₆, locT, ht₁, Tp.set, nStk, hnum2])
        (by simp [hT₆, locT, ht₁, Tp.set, nStk, hrows])
        (by simp [hT₆, locT, ht₁, Tp.set, nStk]; omega)
        (by simp [hT₆, locT, ht₁, Tp.set, nStk]; omega)
        v₅
      have hrw₆ : T₆.row = z ∧ T₆.w = W' := ⟨rfl, rfl⟩
      rw [hrw₆.1, hrw₆.2] at h₆ hT₇
      have hC := hB.trans h₅' |>.trans h₆
      by_cases hc₁ : (k₁ == 1 || anyScan (.op true) z W' == some true) = true
      swap
      · have hf : outerW m W = none := by
          rw [hscan, hl]; simp only [Bool.not_eq_true] at hc₁; simp [hc₀, hc₁]
        refine ⟨v₆, T₇, ?_, fun c h' => by rw [hf] at h'; cases h'⟩
        rw [hf]
        simpa [hc₁] using hC.mono (fin_le (by nlinarith))
      obtain ⟨j₁, hj₁k, hj₁⟩ := hT₇ hc₁
      rw [hj₁] at h₆
      have h₆' : RunLe prog (40 * (N + 2) * (N + 2) * (N + 2)) ⟨some (.test true), v₅, T₆.get⟩
          ⟨some (.clean (.rowEnd true)), v₆,
            (T₆.set (nStk true) (List.replicate j₁ true)).get⟩ := by
        simpa [hc₁, testOne] using h₆
      -- the end of the row
      have hkz := locScan_counts_le true m z 0 0 0 k₀ k₁ hl
      obtain ⟨v₇, h₇⟩ := clean_run' (.rowEnd true) (T₆.set (nStk true) (List.replicate j₁ true)).get
        v₆ N (by
        intro j hj
        simp only [cleanKs, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> simp [hT₆, locT, ht₁, Tp.set, Tp.get, nStk] <;> omega)
      have hS₇ : (fun j => if j ∈ cleanKs (.rowEnd true) then [] else
          (T₆.set (nStk true) (List.replicate j₁ true)).get j) =
          ({ t with w := W', cnt := encodeNat (k + 1) } : Tp).get := by
        funext j; cases j <;> simp [cleanKs, Tp.get, Tp.set, hT₆, locT, ht₁, nStk, hcur, hlo, hrow,
          hn0, hn1]; rfl
      rw [hS₇] at h₇
      have hD := ((hB.trans h₅').trans h₆').trans h₇
      obtain ⟨v₈, T, h₈, hT⟩ := ih W'.length (by omega) W' rfl (k + 1) v₇ (by omega) (by omega)
      have hscan' : outerW m W = (outerW m W').map (· + 1) := by
        rw [hscan, hl]; simp [hc₀, hc₁]
      refine ⟨v₈, T, ?_, fun c hc => ?_⟩
      · rw [hscan']
        have hlab : (match (outerW m W').map (· + 1) with
            | some _ => Lab.lt .count false
            | none => .no) = (match outerW m W' with
            | some _ => .lt .count false
            | none => .no) := by cases outerW m W' <;> rfl
        rw [hlab]
        refine (hD.trans h₈).mono ?_
        have hY : 100 * (N + 2) * (N + 2) * (N + 2) * (W'.length + 1 + 1) ≤
            100 * (N + 2) * (N + 2) * (N + 2) * (W.length + 1) := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · rw [hscan'] at hc
        obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
        rw [hT c' hc', show k + 1 + c' = k + (c' + 1) by omega]

end OuterW

section Top

/-! ### The whole verifier run and its polynomial-time bound -/

open Computability MetaMathlibExt.BitstringEncoding

private theorem check_eq {x w M R Cp E : List Bool} (hx : undelimit x = some (M, R))
    (hR : undelimit R = some (Cp, E)) :
    check x w = (decide (0 < decodeNat E) && outerC (decodeNat M) w Cp &&
      (outerW (decodeNat M) w).any (· ≤ decodeNat E)) := by
  unfold check
  rw [hx]
  dsimp only
  rw [hR]

/-- The machine computes `check` within `300 (|x| + |w| + 5)⁴` steps. -/
private theorem run (x w : List Bool) :
    ∃ v T, RunLe prog (300 * (x.length + w.length + 5) ^ 4)
      ⟨some (.split .top1 .read), false, ({ x := x, w := w } : Tp).get⟩
      ⟨some (if check x w then .yes else .no), v, T⟩ := by
  set N := x.length + w.length + 3 with hN
  have hsq := sq_ge N
  have hcu := cube_ge N
  have hP : 300 * (x.length + w.length + 5) ^ 4 =
      300 * (N + 2) * (N + 2) * (N + 2) * (N + 2) := by rw [hN]; ring
  rw [hP]
  have hq : (N + 2) * (N + 2) * (N + 2) ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  set T₀ : Tp := { x := x, w := w } with hT₀
  obtain ⟨v₁, T₁, h₁, hT₁⟩ := split_run .top1 T₀.get false rfl rfl
  simp only [splitIn, splitOut] at h₁ hT₁
  have hx₀ : T₀.get .x = x := rfl
  rw [hx₀] at hT₁
  simp only [hx₀] at h₁
  cases hu₁ : undelimit x with
  | none =>
    have hc : check x w = false := by unfold check; rw [hu₁]
    refine ⟨v₁, T₁, ?_⟩
    simpa [hu₁, hc] using h₁.mono (by nlinarith)
  | some pr₁ =>
  obtain ⟨M, R⟩ := pr₁
  have hb₁ := block_length hu₁
  have e₁ := hT₁ _ _ hu₁
  rw [update_get _ _ rfl, update_get _ _ rfl] at e₁
  subst e₁
  have h₁' := h₁
  simp only [hu₁, Option.isSome_some, ↓reduceIte, afterSplit] at h₁'
  set T₁ := (T₀.set .x R).set .mraw M with hT₁d
  obtain ⟨v₂, T₂, h₂, hT₂⟩ := split_run .top2 T₁.get v₁ rfl rfl
  simp only [splitIn, splitOut] at h₂ hT₂
  have hr₁ : T₁.get .x = R := rfl
  rw [hr₁] at hT₂
  simp only [hr₁] at h₂
  cases hu₂ : undelimit R with
  | none =>
    have hc : check x w = false := by unfold check; rw [hu₁]; dsimp only; rw [hu₂]
    refine ⟨v₂, T₂, ?_⟩
    simpa [hu₂, hc] using (h₁'.trans h₂).mono (by nlinarith)
  | some pr₂ =>
  obtain ⟨Cp, E⟩ := pr₂
  have hb₂ := block_length hu₂
  have e₂ := hT₂ _ _ hu₂
  rw [update_get _ _ rfl, update_get _ _ rfl] at e₂
  subst e₂
  have h₂' := h₂
  simp only [hu₂, Option.isSome_some, ↓reduceIte, afterSplit] at h₂'
  set T₂ := (T₁.set .x E).set .cO Cp with hT₂d
  obtain ⟨v₃, h₃⟩ := norm_run .jj T₂.get v₂ rfl rfl
  simp only [normIn, normOut, afterNorm] at h₃
  have hE : T₂.get .x = E := rfl
  rw [hE, update_get _ _ rfl, update_get _ _ rfl, normalizeNat_eq_encode_decode] at h₃
  set T₃ := (T₂.set .x []).set .jj (encodeNat (decodeNat E)) with hT₃d
  have hc := check_eq (w := w) hu₁ hu₂
  have hlE : (encodeNat (decodeNat E)).length ≤ E.length + 1 := enc_length_le E
  have hlM : (encodeNat (decodeNat M)).length ≤ M.length + 1 := enc_length_le M
  have hA := h₁'.trans h₂'
  -- `J > 0`
  have h₄ := peek_step (l := .checkJ) (k := .jj) rfl T₃ v₃
  by_cases hD : decodeNat E = 0
  · have hz : encodeNat (decodeNat E) = [] := (encodeNat_eq_nil_iff _).mpr hD
    have hf : check x w = false := by rw [hc, hD]; simp
    refine ⟨(T₃.get .jj).isEmpty, T₃.get, ?_⟩
    have h₄' : RunLe prog 1 ⟨some .checkJ, v₃, T₃.get⟩
        ⟨some .no, (T₃.get .jj).isEmpty, T₃.get⟩ := by
      simpa [hT₃d, Tp.set, Tp.get, hz] using h₄
    simpa [hf] using ((hA.trans h₃).trans h₄').mono (by nlinarith)
  have hnz : encodeNat (decodeNat E) ≠ [] := fun h => hD ((encodeNat_eq_nil_iff _).mp h)
  have h₄' : RunLe prog 1 ⟨some .checkJ, v₃, T₃.get⟩
      ⟨some (.norm .mn (.read none)), (T₃.get .jj).isEmpty, T₃.get⟩ := by
    simpa [hT₃d, Tp.set, Tp.get, hnz] using h₄
  obtain ⟨v₅, h₅⟩ := norm_run .mn T₃.get (T₃.get .jj).isEmpty rfl rfl
  simp only [normIn, normOut, afterNorm] at h₅
  have hMr : T₃.get .mraw = M := rfl
  rw [hMr, update_get _ _ rfl, update_get _ _ rfl, normalizeNat_eq_encode_decode] at h₅
  set t : Tp := { w := w, mn := encodeNat (decodeNat M), jj := encodeNat (decodeNat E) } with ht
  have hT₄ : ((T₃.set .mraw []).set .mn (encodeNat (decodeNat M))).get =
      ({ t with cO := Cp } : Tp).get := by
    funext k; cases k <;> rfl
  rw [hT₄] at h₅
  have hB := ((hA.trans h₃).trans h₄').trans h₅
  -- the members of `C`
  obtain ⟨v₆, T₆, h₆, hT₆⟩ := outerC_loop N (decodeNat M) t rfl (show w.length + 1 ≤ N by omega)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl Cp v₅ (by omega)
  have hY₆ : 100 * (N + 2) * (N + 2) * (N + 2) * (Cp.length + 1) ≤
      100 * (N + 2) * (N + 2) * (N + 2) * (N + 2) := Nat.mul_le_mul_left _ (by omega)
  have hpos : 0 < decodeNat E := Nat.pos_of_ne_zero hD
  by_cases hoc : outerC (decodeNat M) w Cp = true
  swap
  · have hf : check x w = false := by rw [hc]; simp [hoc]
    refine ⟨v₆, T₆, ?_⟩
    rw [hf]
    simpa [ht, hoc] using (hB.trans h₆).mono (by nlinarith)
  rw [hT₆ hoc] at h₆
  have h₆' : RunLe prog (100 * (N + 2) * (N + 2) * (N + 2) * (Cp.length + 1))
      ⟨some .outerC, v₅, ({ t with cO := Cp } : Tp).get⟩ ⟨some .outerW, v₆,
        ({ t with w := w, cnt := encodeNat 0 } : Tp).get⟩ := by
    have ht' : ({ t with cO := [] } : Tp).get =
        ({ t with w := w, cnt := encodeNat 0 } : Tp).get := by
      funext k; cases k <;> rfl
    rw [← ht']
    simpa [ht, hoc] using h₆
  -- the certificate rows
  obtain ⟨v₇, T₇, h₇, hT₇⟩ := outerW_loop N (decodeNat M) t rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    w 0 v₆
    (by omega) (by omega)
  have hY₇ : 100 * (N + 2) * (N + 2) * (N + 2) * (w.length + 1) ≤
      100 * (N + 2) * (N + 2) * (N + 2) * (N + 2) := Nat.mul_le_mul_left _ (by omega)
  have hC := (hB.trans h₆').trans h₇
  cases hw : outerW (decodeNat M) w with
  | none =>
    have hf : check x w = false := by rw [hc]; simp [hw]
    refine ⟨v₇, T₇, ?_⟩
    rw [hf]
    simpa [hw] using hC.mono (by nlinarith)
  | some c =>
  rw [hT₇ c hw] at h₇
  have h₇' : RunLe prog (100 * (N + 2) * (N + 2) * (N + 2) * (w.length + 1))
      ⟨some .outerW, v₆, ({ t with w := w, cnt := encodeNat 0 } : Tp).get⟩
      ⟨some (.lt .count false), v₇, ({ t with w := [], cnt := encodeNat (0 + c) } : Tp).get⟩ := by
    rw [hw] at h₇; exact h₇
  -- at most `J` rows
  obtain ⟨v₈, h₈⟩ := lt_run .count ({ t with w := [], cnt := encodeNat (0 + c) } : Tp).get v₇
    (encodeNat (decodeNat E)) (encodeNat (0 + c)) rfl rfl rfl rfl
  rw [ltSer_false_encodeNat] at h₈
  have hcc : check x w = decide (c ≤ decodeNat E) := by rw [hc]; simp [hoc, hw, hpos]
  have hJ : (encodeNat (decodeNat E)).length ≤ N := by omega
  have hD' := ((hB.trans h₆').trans h₇').trans h₈
  refine ⟨v₈, ({ t with w := [], cnt := encodeNat (0 + c) } : Tp).get, ?_⟩
  rw [hcc]
  have hX : (N + 2) * (N + 2) * (N + 2) * (N + 2) ≥ 0 := Nat.zero_le _
  have hfin := hD'.mono (B' := 300 * (N + 2) * (N + 2) * (N + 2) * (N + 2)) (by
    have h4 : N + 2 ≤ (N + 2) * (N + 2) * (N + 2) * (N + 2) := by nlinarith
    linarith)
  by_cases hle : c ≤ decodeNat E
  · have : ¬decodeNat E < c := by omega
    have hlab : afterLt .count (decide (decodeNat E < 0 + c)) = .yes := by simp [this, afterLt]
    rw [hlab] at hfin
    simpa [hle] using hfin
  · have : decodeNat E < c := by omega
    have hlab : afterLt .count (decide (decodeNat E < 0 + c)) = .no := by simp [this, afterLt]
    rw [hlab] at hfin
    simpa [hle] using hfin

private abbrev comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := keys
  ks_nodup := by decide
  mem_ks := mem_keys

/-- **The raw verifier is polynomial-time.** The raw verifier for ENSEMBLE COMPUTATION is the
function that sends a pair $(x, w)$ of bit strings, an encoded instance and an encoded certificate,
to true or false by scans over their self-delimiting blocks. It accepts $(x, w)$ exactly when the
canonical decoder reads an instance $(m, C, J)$ from $x$ and a list $W$ of rows from $w$, and $W$
passes the certificate check for $(m, C, J)$. Here $m$ and $J$ are natural numbers, and $C$ and $W$
are finite lists of finite lists of natural numbers. This function is polynomial-time computable
with respect to the canonical bitstring encodings: there are a multi-stack Turing machine with
finitely many stacks, function labels and internal states and a finite input stack alphabet,
identifications of its input and output stack alphabets with the booleans, and a polynomial $p$ with
natural-number coefficients, such that for every pair $(x, w)$ the machine, started at its main
function in its initial state with the encoding of $(x, w)$ on its input stack and every other stack
empty, halts within $p(n)$ steps, where $n$ is the length of that encoding, with the encoding of the
verifier's answer on its output stack, every other stack empty and its internal state equal to its
initial state.

Write booleans as bits, with false as $0$ and true as $1$. The self-delimiting form of a bit string
$(b_1, \dots, b_n)$ is $(1, b_1, \dots, 1, b_n, 0)$, just $(0)$ for the empty string. Splitting a
block off the front of a bit string reads pairs $1\,b$, each adding the bit $b$ to the block's
payload, until a $0$, and fails if the string runs out first. For a bit string
$p = (p_0, \dots, p_{k-1})$, $\nu(p)$ is the natural number that the binary decoder of natural
numbers reads from it: $\nu(p) = 0$ when $k = 0$, and otherwise $\nu(p) = \sum_{i < k} p_i 2^i$,
plus $2^k$ when $p_{k-1} = 0$. The canonical decoder reads a pair as a block split off the front,
for the first component, followed by the rest, for the second; a list as a concatenation of
self-delimiting forms, one per entry; and a natural number from any bit string $p$ as $\nu(p)$. It
fails when a split fails.

The certificate check for $(m, C, J)$ asks of a finite list $W$ of rows that $0 < J$, that $W$ have
at most $J$ rows, that every member of $C$ be strictly increasing with entries below $m$, listed
once and equal to the list of elements of some row, and that the elements of every row be strictly
increasing and below $m$, with each operand part (the list of the elements a row takes from one
operand) a single element or the list of elements of a later row. Here a row is a finite list of
natural numbers read as labeled entries: the entry $e$ carries the element $\lfloor e/2 \rfloor$,
from the first operand when $e$ is even and from the second when $e$ is odd.

For the machine, the answer is encoded as one bit, a bit string $(b_1, \dots, b_k)$ as
$(1, b_1, 0, \dots, 1, b_k, 0)$, and the pair $(x, w)$ as the self-delimiting form of the encoding
of $x$ followed by the encoding of $w$.

Source: derived here. -/
theorem isPolyTime_check :
    ComplexityTheory.IsPolyTime (fun q : List Bool × List Bool => check q.1 q.2) :=
  Cslib.Complexity.Host.isPolyTime_verifier
    (c := comp) (cX := .x) (cW := .w) (gX := id) (gW := id)
    (start := .split .top1 .read) (yes := .yes) (no := .no) check
    (Polynomial.C 300 * (Polynomial.X + Polynomial.C 5) ^ 4) (by decide) (by decide) rfl rfl
    fun x w => by
      obtain ⟨v, T, h⟩ := run x w
      have hS : update (update (fun _ => ([] : List Bool)) K.x (x.map id)) K.w
          (w.map id) = ({ x := x, w := w } : Tp).get := by
        funext k; cases k <;> simp [Tp.get]
      refine ⟨v, T, ?_⟩
      rw [hS]
      simpa using h

end Top

end Verification

/-- **ENSEMBLE COMPUTATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem ensembleComputation_mem_NP :
    ensembleComputationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 3, fun q => Verification.check q.1 q.2,
    Verification.isPolyTime_check, fun x => ?_⟩
  have h := Verification.dec_iff_check x
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  exact h

end MetaMathlibExt.Complexity.NPComplete.EnsembleComputation
