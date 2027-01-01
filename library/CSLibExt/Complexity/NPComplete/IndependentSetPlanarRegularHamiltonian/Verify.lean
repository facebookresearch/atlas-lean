/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Reading the three input fields

On a successful decode we can repack the fields into a vertex count and an edge list,
or append an empty edge list to the size field for the induced pattern. A separate test
requires a successful decode and a positive threshold. The argument uses the decoded
values and does not assume that the input is the encoder's chosen representation.
-/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- There are polynomial-time maps from bitstrings to the two graph inputs and
a polynomial-time test for successful decoding with positive size. Whenever the
input decodes to `(n, E, K)`, the two outputs decode to `(n, E)` and `(n, E, K, [])`,
respectively. The test rejects every undecodable string. -/
public theorem graph_fields :
    ∃ (g f : List Bool → List Bool) (t : List Bool → Bool),
      IsPolyTime g ∧ IsPolyTime f ∧ IsPolyTime t ∧
      (∀ x, MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) x = none →
        t x = false) ∧
      ∀ x (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ),
        MetaMathlibExt.BitstringEncoding.bitDecode x = some (n, E, K) →
        MetaMathlibExt.BitstringEncoding.bitDecode (g x) = some (n, E) ∧
        MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × List (ℕ × ℕ))
          (f x) = some (n, E, K, []) ∧ (t x = true ↔ 0 < K) := by
  let g := fun x => MetaMathlibExt.BitstringEncoding.delimit (firstFrame x) ++
    firstFrame (afterFrame x)
  let f := fun x => MetaMathlibExt.BitstringEncoding.delimit (firstFrame x) ++
    (MetaMathlibExt.BitstringEncoding.delimit (firstFrame (afterFrame x)) ++
      MetaMathlibExt.BitstringEncoding.delimit (afterFrame (afterFrame x)))
  let t := fun x =>
    (MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ) x).isSome &&
      !(afterFrame (afterFrame x)).isEmpty
  have hn := polyDecodable_nat
  have hE := polyDecodable_list (polyDecodable_prod hn hn)
  have hid : IsPolyTime (fun x : List Bool => x) :=
    MetaMathlibExt.ComplexityTheory.isPolyTime_dup.comp isPolyTime_fst
  have hf := polyAfterFrame.comp polyFirstFrame
  have hk := polyAfterFrame.comp polyAfterFrame
  refine ⟨g, f, t, polyPack polyFirstFrame hf,
    polyPack polyFirstFrame (polyPack hf (hk.comp StreamScan.polyDelimit)),
    MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and
      (polyDecodable_prod hn (polyDecodable_prod hE hn) _ hid)
      (polyNotB (hk.comp polyIsEmpty)), ?_, ?_⟩
  · intro x hx
    simp [t, hx]
  intro x n E K hx
  obtain ⟨hn', hr⟩ := decode_pair_fields hx
  obtain ⟨he, hK⟩ := decode_pair_fields hr
  have hpair :=
    @MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top.decode_delimit_append
  have hpat : MetaMathlibExt.BitstringEncoding.bitDecode (α := ℕ × List (ℕ × ℕ))
      (MetaMathlibExt.BitstringEncoding.delimit (afterFrame (afterFrame x))) = some (K, []) := by
    rw [← List.append_nil (MetaMathlibExt.BitstringEncoding.delimit _), hpair, hK]
    rfl
  refine ⟨by simp [g, hpair, hn', he], by simp [f, hpair, hn', he, hpat], ?_⟩
  change some (Computability.decodeNat (afterFrame (afterFrame x))) = some K at hK
  rw [Option.some.injEq] at hK
  simp only [t, hx, Option.isSome_some, Bool.true_and, Bool.not_eq_true', ← hK,
    Nat.pos_iff_ne_zero]
  simp [decodeNat_eq_zero_iff]

end Cslib.Complexity.PolynomialEncoding.FrameLoop
