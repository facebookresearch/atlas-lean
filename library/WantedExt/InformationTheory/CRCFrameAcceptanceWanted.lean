/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.BufferedCRCFrames

/-!
# The CRC frame parser accepts exactly the well-formed frames

The target statement characterizes every acceptance of the fixed-length CRC frame parser
`CSLibExt.Coding.FixedLengthCRCFramesWanted.parser` on an arbitrary finite token list, and records
the single-step rejections of malformed segments.
-/

@[expose] public section

namespace CSLibExt.Coding.FixedLengthCRCFramesWanted

open UnreflectedSerialCRC
open FixedLengthCRCFrames (FrameToken)

open scoped Classical in
/-- **The CRC frame parser accepts exactly the well-formed frames.** Let $g$ be a monic
polynomial over $\mathbb F_2$ of degree $r \ge 1$, let $l \in \mathbb N$, and run the
fixed-length frame parser `parser r l (g.toBitVec r)`, whose feedback taps are the low $r$
coefficients of $g$, from the idle state on a finite token list. Then:

1. The payloads it accepts, in output order, are the payloads $w_0 \dots w_{l-1}$ of the blocks
   `start`, `bit w_0`, …, `bit w_{l+r-1}`, `endTok` of $l + r + 2$ consecutive tokens whose body
   polynomial $\sum_j w_j X^{l+r-1-j}$ (`messagePoly`) is divisible by $g$, one for each position
   of the list at which such a block begins, in increasing order of position. It accepts at no
   other time; in particular a frame still open at the end of the input gives no payload.
2. From the idle state, a `bit` or `endTok` token outputs `reject`.
3. In an open frame with fewer than $l + r$ body bits, `endTok` outputs `reject` and returns to
   idle; with $l + r$ body bits, a further `bit` outputs `reject` and returns to idle.
4. In an open frame, `start` outputs `reject` and opens a fresh frame with count $0$, zero
   register and empty body.

Sources: A. S. Tanenbaum and D. J. Wetherall, *Computer Networks*, 5th ed., Pearson, 2011,
Chapter 3, for framing and cyclic redundancy checks (not read; unverified); W. W. Peterson and
D. T. Brown, "Cyclic codes for error detection", *Proceedings of the IRE* 49(1), 1961,
pp. 228–235 (not read; unverified). The parser and this characterization are this
repository's. -/
public theorem_wanted parser_accepts_exactly_well_formed_frames
    (g : Polynomial (ZMod 2)) (r l : ℕ) (hg : g.Monic) (hdegree : g.natDegree = r)
    (hr : 1 ≤ r) (tokens : List FrameToken) :
    let P := parser r l (g.toBitVec r)
    ((P.runFrom .idle tokens).2.filterMap
        (fun o => match o with
          | .accept payload => some payload
          | .reject => none) =
      (List.range tokens.length).filterMap
        (fun i =>
          if h : ∃ w : List Bool, w.length = l + r ∧ g ∣ messagePoly w ∧
              (tokens.drop i).take (l + r + 2) =
                FrameToken.start :: w.map FrameToken.bit ++ [FrameToken.endTok]
          then some ((Classical.choose h).take l)
          else none)) ∧
    (∀ b, P.step .idle (.bit b) = (.idle, [.reject])) ∧
    P.step .idle .endTok = (.idle, [.reject]) ∧
    (∀ k register body, k < l + r →
      P.step (.inFrame k register body) .endTok = (.idle, [.reject])) ∧
    (∀ register body b,
      P.step (.inFrame (l + r) register body) (.bit b) = (.idle, [.reject])) ∧
    (∀ k register body,
      P.step (.inFrame k register body) .start = (.inFrame 0 (0#r) [], [.reject]))

end CSLibExt.Coding.FixedLengthCRCFramesWanted
