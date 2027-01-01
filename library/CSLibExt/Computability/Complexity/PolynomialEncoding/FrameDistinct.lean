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

/-!
# Distinctness and bit-for-bit equality of self-delimiting frames

This module packages two reusable polynomial-time checks on raw bit strings built from
`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`:

* `distinctFrames`: tests whether a bit string is a concatenation of pairwise distinct
  self-delimiting frames (`distinctFrames_iff`, `polyDistinctFrames`).
* `sameFrame`: compares two raw frame payloads bit for bit by checking whether framing them side by
  side fails `distinctFrames` (`sameFrame_iff`, `polySameFrame`).

Derived here.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-- **Distinctness of self-delimiting frames.** Write $uv$ for the concatenation of bit strings $u$
and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_k, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_k)$. For a bit string $x$,
$\mathrm{distinctFrames}(x)$ is $\mathrm{true}$ when $x = \delta(p_1) \cdots \delta(p_n)$ for some
$n \ge 0$ and pairwise distinct bit strings $p_1, \dots, p_n$, and $\mathrm{false}$ otherwise (in
particular it is $\mathrm{true}$ when $x$ is empty and $\mathrm{false}$ when $x$ is not a
concatenation of self-delimiting forms).

Source: derived here. -/
def distinctFrames (x : List Bool) : Bool :=
  FrameCount.countCheck false x [true, true]

/-- **Characterisation of frame distinctness.** Write
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_k, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_k)$. If a bit string $x$ parses into the
sequence of self-delimiting block payloads $(p_1, \dots, p_n)$ (with $n \ge 0$), then
$\mathrm{distinctFrames}(x) = \mathrm{true}$ if and only if $p_1, \dots, p_n$ are pairwise
distinct.

Source: derived here. -/
theorem distinctFrames_iff {x : List Bool} {ps : List (List Bool)}
    (h : undelimitBlocks x = some ps) : distinctFrames x = true ↔ ps.Nodup := by
  simp only [distinctFrames, FrameCount.countCheck, h, List.all_eq_true, beq_iff_eq,
    decide_eq_false_iff_not, List.length_cons, List.length_nil, List.nodup_iff_count_eq_one]
  exact forall_congr' fun p => forall_congr' fun hp => by
    have := List.count_pos_iff.mpr hp
    omega

/-- **Bit-for-bit equality of two frame payloads.** Write $uv$ for the concatenation of bit strings
$u$ and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_k, \mathrm{false})$ for
the self-delimiting form of a bit string $p = (p_1, \dots, p_k)$. For bit strings $p$ and $q$,
$\mathrm{sameFrame}(p, q)$ is the negation of $\mathrm{distinctFrames}(\delta(p)\delta(q))$, which
is $\mathrm{true}$ when $p = q$ and $\mathrm{false}$ when $p \ne q$.

Source: derived here. -/
def sameFrame (p q : List Bool) : Bool :=
  !distinctFrames (delimit p ++ delimit q)

/-- **Characterisation of raw frame equality.** For all bit strings $p$ and $q$ (empty included),
$\mathrm{sameFrame}(p, q) = \mathrm{true}$ if and only if $p = q$.

Source: derived here. -/
theorem sameFrame_iff (p q : List Bool) : sameFrame p q = true ↔ p = q := by
  have h : undelimitBlocks (delimit p ++ delimit q) = some [p, q] := by
    simpa using undelimitBlocks_flatten_delimit [p, q]
  rw [sameFrame, Bool.not_eq_true', ← Bool.not_eq_true, distinctFrames_iff h]
  simp

/-- **Testing frame distinctness is polynomial-time.** Let $f$ be a polynomial-time computable map
from bit strings to bit strings. Then the map $s \mapsto \mathrm{distinctFrames}(f(s))$, testing
whether $f(s)$ is a concatenation of pairwise distinct self-delimiting frames, is polynomial-time
computable. Polynomial-time computability refers to the canonical bitstring encodings of bit
strings and Booleans.

Source: derived here. -/
theorem polyDistinctFrames {x : List Bool → List Bool} (hx : IsPolyTime x) :
    IsPolyTime fun s => distinctFrames (x s) :=
  (StreamScan.polyPair hx (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)

/-- **Testing raw frame equality is polynomial-time.** Let $\mathrm{first}(s)$ be the payload of
the first self-delimiting frame of a bit string $s$ and $\mathrm{after}(s)$ the bit string after
that frame (when $s$ has no complete first frame, $\mathrm{first}(s)$ holds the payload bits read
before $s$ ends and $\mathrm{after}(s)$ is empty). Then the map
$s \mapsto \mathrm{sameFrame}(\mathrm{first}(s), \mathrm{after}(s))$ is polynomial-time computable.
Polynomial-time computability refers to the canonical bitstring encodings of bit strings and
Booleans.

Source: derived here. -/
theorem polySameFrame : IsPolyTime fun s => sameFrame (firstFrame s) (afterFrame s) :=
  polyNotB (polyDistinctFrames
    (polyPack polyFirstFrame (polyAfterFrame.comp StreamScan.polyDelimit)))

end Cslib.Complexity.PolynomialEncoding.FrameLoop
