/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.FramedCNF.Normalize
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PairEncodingConverter
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Small helpers for checks on raw bit strings

Helpers that several membership proofs use when they read a raw tuple
`delimit t₀ ++ delimit t₁ ++ ⋯` or a raw list of binary naturals:

* `fld₀`, `fld₁`, `fld₂`: the first three fields of a raw tuple, with `polyFld₀`, `polyFld₁`,
  `polyFld₂` saying that they are polynomial-time;
* `posRaw`, `notEmpty_eq`, `isEmpty_eq`: a binary payload is positive exactly when it is nonempty;
* `normFrames`, `normFrames_frames`, `polyNormFrames`: normalizing every frame of a raw list of
  binary naturals, in polynomial time.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FrameHelpers

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- **First field of a raw tuple.** `fld₀ q = firstFrame q`, so `fld₀ (delimit t₀ ++ r) = t₀` for
all bit strings `t₀` and `r`.

Source: derived here. -/
def fld₀ (q : List Bool) : List Bool := firstFrame q

/-- **Second field of a raw tuple.** `fld₁ q = firstFrame (afterFrame q)`, so
`fld₁ (delimit t₀ ++ delimit t₁ ++ r) = t₁` for all bit strings `t₀`, `t₁` and `r`.

Source: derived here. -/
def fld₁ (q : List Bool) : List Bool := firstFrame (afterFrame q)

/-- **Third field of a raw tuple.** `fld₂ q = firstFrame (afterFrame (afterFrame q))`, so
`fld₂ (delimit t₀ ++ delimit t₁ ++ delimit t₂ ++ r) = t₂` for all bit strings `t₀`, `t₁`, `t₂`
and `r`.

Source: derived here. -/
def fld₂ (q : List Bool) : List Bool := firstFrame (afterFrame (afterFrame q))

/-- **The first field takes polynomial time.** `fld₀` is polynomial-time computable
(`IsPolyTime fld₀`).

Source: derived here. -/
theorem polyFld₀ : IsPolyTime fld₀ := polyFirstFrame

/-- **The second field takes polynomial time.** `fld₁` is polynomial-time computable
(`IsPolyTime fld₁`).

Source: derived here. -/
theorem polyFld₁ : IsPolyTime fld₁ := polyAfterFrame.comp polyFirstFrame

/-- **The third field takes polynomial time.** `fld₂` is polynomial-time computable
(`IsPolyTime fld₂`).

Source: derived here. -/
theorem polyFld₂ : IsPolyTime fld₂ :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame

/-- **Positivity test on a binary payload.** `posRaw c b` ignores the context argument `c` of the
frame checks and is `true` exactly when `b` is nonempty, that is, when `decodeNat b` is positive
(`notEmpty_eq`).

Source: derived here. -/
def posRaw (_c b : List Bool) : Bool := !b.isEmpty

/-- **A nonempty payload decodes to a positive natural.** For every bit string `p`,
`!p.isEmpty = decide (0 < decodeNat p)`.

Source: derived here. -/
theorem notEmpty_eq (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp only [List.isEmpty_cons, Bool.not_false]
    exact (decide_eq_true (Nat.pos_of_ne_zero this)).symm

/-- **An empty payload decodes to zero.** For every bit string `p`,
`p.isEmpty = decide (decodeNat p = 0)`.

Source: derived here. -/
theorem isEmpty_eq (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  have h := decodeNat_eq_zero_iff p
  cases p with
  | nil => simp [h.2 rfl]
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h0 => by simpa using h.1 h0
    simp [this]

/-- **Normalizing every frame.** On a concatenation of self-delimiting frames, `normFrames` replaces
each frame `delimit p` by `delimit (normalizeNat p)` (`normFrames_frames`).

Source: derived here. -/
def normFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun o => if o = some false then [true, true, false] else [false])

/-- **`normFrames` normalizes each frame.** For every list of payloads `bs`,
`normFrames (bs.map delimit).flatten` is the concatenation of the frames
`delimit (normalizeNat p)` for `p` in `bs`.

Source: derived here. -/
theorem normFrames_frames (bs : List (List Bool)) :
    normFrames (bs.map delimit).flatten =
      (bs.map fun p => delimit (Cslib.Complexity.FramedCNF.normalizeNat p)).flatten := by
  induction bs with
  | nil => simp [normFrames]
  | cons p bs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [normFrames, blocks_frame, ← normFrames, ih, List.nil_append,
      Cslib.Complexity.FramedCNF.normalizeNat]
    congr 1
    split
    · simp [Cslib.Complexity.DenseSAT.Converter.delimit_eq, List.flatMap_append]
    · simp [Cslib.Complexity.DenseSAT.Converter.delimit_eq]

/-- **Normalizing every frame takes polynomial time.** `normFrames` is polynomial-time
computable (`IsPolyTime normFrames`).

Source: derived here. -/
theorem polyNormFrames : IsPolyTime normFrames := polyBlocks _ _ _

end Cslib.Complexity.PolynomialEncoding.FrameHelpers
