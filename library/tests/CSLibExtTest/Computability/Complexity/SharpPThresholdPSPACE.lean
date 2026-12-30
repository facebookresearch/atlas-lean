/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.SharpPThresholdPSPACE
import MathlibExt.Computability.Complexity
import MathlibExt.Computability.BinaryNatEncoding

/-!
# Tests for `#P` threshold languages in `PSPACE`

Tests:
- `thresholdLang_empty`: the empty bitstring fails pair decoding and is rejected.
- `thresholdLang_malformed`: a malformed bitstring `[true, false]` fails decoding and is rejected.
- `thresholdLang_zero_threshold`: valid encodings `(x, 0)` (including `x = []`) are accepted for
  every counting function `f`.
- `thresholdLang_boundary_accept` and `thresholdLang_boundary_reject`: for `f x = x.length`,
  `(x, x.length)` is accepted and `(x, x.length + 1)` is rejected.
- `thresholdLang_trailing_false_k`: non-canonical `delimit (bitEncode x) ++ [false]` decodes to
  `(x, 2)` under Mathlib's binary natural encoding (implicit MSB `1`), so a function with value `1`
  rejects it while a function with value `2` accepts it.
- `const_mem_sharpP`, `constZero_thresholdLang_mem_PSPACE`, and
  `constOne_thresholdLang_mem_PSPACE`: explicit `TM2ComputableInPolyTime` constant verifiers put
  both `fun _ => 0` and `fun _ => 1` in `SharpP`, and `sharpP_threshold_pspace` places their
  threshold languages in `PSPACE`.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Tests

open Computability Turing
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Classes

private theorem thresholdLang_empty (f : List Bool → ℕ) :
    thresholdLang f [] = false := by
  have h : bitDecode (α := List Bool × ℕ) [] = none := by
    simp [bitDecode, BitstringEncoding.toEncoding, undelimit]
  simp [thresholdLang, h]

private theorem thresholdLang_malformed (f : List Bool → ℕ) :
    thresholdLang f [true, false] = false := by
  have h : bitDecode (α := List Bool × ℕ) [true, false] = none := by
    simp [bitDecode, BitstringEncoding.toEncoding, undelimit]
  simp [thresholdLang, h]

private theorem thresholdLang_zero_threshold (f : List Bool → ℕ) (x : List Bool) :
    thresholdLang f (bitEncode (x, (0 : ℕ))) = true := by
  simp [thresholdLang, bitDecode_bitEncode]

private theorem thresholdLang_boundary_accept (x : List Bool) :
    thresholdLang (fun s => s.length) (bitEncode (x, x.length)) = true := by
  simp [thresholdLang, bitDecode_bitEncode]

private theorem thresholdLang_boundary_reject (x : List Bool) :
    thresholdLang (fun s => s.length) (bitEncode (x, x.length + 1)) = false := by
  simp [thresholdLang, bitDecode_bitEncode]

private theorem thresholdLang_trailing_false_k (x : List Bool) :
    thresholdLang (fun _ => 1) (delimit (bitEncode x) ++ [false]) = false ∧
      thresholdLang (fun _ => 2) (delimit (bitEncode x) ++ [false]) = true := by
  have hdec : bitDecode (α := List Bool × ℕ) (delimit (bitEncode x) ++ [false]) = some (x, 2) := by
    simp only [bitDecode, BitstringEncoding.toEncoding, undelimit_delimit]
    have hx : bitDecode (α := List Bool) (bitEncode x) = some x := bitDecode_bitEncode x
    simp only [bitDecode, BitstringEncoding.toEncoding] at hx
    rw [hx]
    have h2 : encodingNatBool.decode [false] = some 2 := by
      change some (Computability.decodeNat [false]) = some 2
      rfl
    rw [h2]
  simp [thresholdLang, hdec]

private def constFinTM2 (b : Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := fun _ =>
    .pop () (fun _ o => o.isSome)
      (.branch id (.goto fun _ => ()) (.push () (fun _ => b) .halt))

private theorem constFinTM2_eval (b : Bool) (l : List Bool) :
    (flip bind (constFinTM2 b).step)^[l.length + 1] (some (initList (constFinTM2 b) l)) =
      some (haltList (constFinTM2 b) [b]) := by
  have hgen : ∀ (s : List Bool) (v : Bool),
      (flip bind (constFinTM2 b).step)^[s.length + 1]
        (some (⟨some (constFinTM2 b).main, v, fun _ => s⟩ : (constFinTM2 b).Cfg)) =
        some (haltList (constFinTM2 b) [b]) := by
    intro s
    induction s with
    | nil => intro v; rfl
    | cons c t ih =>
      intro v
      rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply]
      have hstep : flip bind (constFinTM2 b).step
          (some (⟨some (constFinTM2 b).main, v, fun _ => c :: t⟩ : (constFinTM2 b).Cfg)) =
          some (⟨some (constFinTM2 b).main, true, fun _ => t⟩ : (constFinTM2 b).Cfg) := by
        change some (⟨some (constFinTM2 b).main, true,
          Function.update (fun _ : (constFinTM2 b).K => c :: t) () t⟩ : (constFinTM2 b).Cfg) = _
        congr 2
      exact (congrArg ((flip bind (constFinTM2 b).step)^[t.length + 1]) hstep).trans (ih true)
  have hinit : initList (constFinTM2 b) l =
      (⟨some (constFinTM2 b).main, false, fun _ => l⟩ : (constFinTM2 b).Cfg) := by
    cases l <;> rfl
  rw [hinit]
  exact hgen l false

private noncomputable def constComputable (b : Bool) :
    TM2ComputableInPolyTime (α := List Bool × List Bool) (β := Bool)
      bitEncode bitEncode (fun _ => b) where
  tm := constFinTM2 b
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun := fun p =>
    { steps := (bitEncode p).length + 1
      evals_in_steps := by
        have h := constFinTM2_eval b (List.map (Equiv.refl Bool).invFun (bitEncode p))
        simp only [List.length_map] at h
        exact h
      steps_le_m := by simp }

private theorem const_mem_sharpP (b : Bool) :
    (fun _ : List Bool => b.toNat) ∈ SharpP := by
  refine ⟨0, fun _ => b, ⟨constComputable b⟩, fun x => ?_⟩
  cases b with
  | false => simp
  | true => simp [Set.ncard_univ]

private theorem constZero_thresholdLang_mem_PSPACE :
    thresholdLang (fun _ => 0) ∈ PSPACE :=
  sharpP_threshold_pspace _ (const_mem_sharpP false)

private theorem constOne_thresholdLang_mem_PSPACE :
    thresholdLang (fun _ => 1) ∈ PSPACE :=
  sharpP_threshold_pspace _ (const_mem_sharpP true)

end MetaMathlibExt.Complexity.KeyTheorems.SharpPThresholdPSPACE.Tests
