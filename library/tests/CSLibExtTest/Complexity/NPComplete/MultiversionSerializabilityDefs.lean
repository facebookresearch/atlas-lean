/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiversionSerializabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MultiversionSerializabilityInstance) :
    multiversionSerializabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiversionSerializabilityFeasible i := by
  simp [multiversionSerializabilityDec, bitDecode_bitEncode]

/-- `standard` lets a read see the last earlier write of its variable, or the initial value. -/
example : standard [(0, 0, true), (1, 0, true), (1, 0, false)] 2 = some 1 ∧
    standard [(0, 0, true), (1, 1, true), (1, 0, false)] 2 = some 0 ∧
    standard [(0, 1, true), (1, 0, false)] 1 = none := by
  decide

/-- An interpretation may not let a read see a later write. -/
example : ¬ IsInterpretation [(0, 0, false), (1, 0, true)] (fun _ => some 1) := by
  intro h
  exact absurd (h 0 (by decide) rfl 1 rfl).1 (by decide)

/-- `serial` runs the transactions one after another in the given order. -/
example : serial [(0, 0, false), (1, 1, false), (0, 1, true)] [1, 0] =
    [(1, 1, false), (0, 0, false), (0, 1, true)] := by
  decide

/-- One transaction writing `x₀`. -/
private abbrev oneWrite : MultiversionSerializabilityInstance := (1, [(0, 0, true)])

/-- The standard interpretation of a schedule without reads is an interpretation. -/
private theorem oneWrite_interp : IsInterpretation oneWrite.2 (standard oneWrite.2) := by
  intro p hp hr
  obtain rfl : p = 0 := by change p < 1 at hp; omega
  exact absurd hr (by decide)

/-- A schedule with a single transaction is its own serial schedule. -/
example : multiversionSerializabilityDec (bitEncode oneWrite) = true := by
  have hs : serial oneWrite.2 [0] = oneWrite.2 := by decide
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, standard oneWrite.2,
    oneWrite_interp, [0], by decide, fun x => ?_⟩
  rw [hs]

/-- `r₀(x₀) r₁(x₁) w₀(x₁) w₁(x₀)`: each transaction reads what the other one writes. -/
private abbrev crossed : MultiversionSerializabilityInstance :=
  (2, [(0, 0, false), (1, 1, false), (0, 1, true), (1, 0, true)])

/-- Both reads of `crossed` come before every write, so they see the initial values. -/
private theorem crossed_values (V : ℕ → Option ℕ) (h : IsInterpretation crossed.2 V) :
    values crossed.2 V = values crossed.2 (fun _ => none) := by
  have h0 : V 0 = none := by
    rcases hV : V 0 with _ | q
    · rfl
    · exact absurd (h 0 (by decide) rfl q hV).1 (Nat.not_lt_zero _)
  have h1 : V 1 = none := by
    rcases hV : V 1 with _ | q
    · rfl
    · obtain ⟨hq, hw, -⟩ := h 1 (by decide) rfl q hV
      obtain rfl : q = 0 := by omega
      exact absurd hw (by decide)
  simp [values, stepValue, h0, h1]

/-- Every serial order makes one transaction read the other's write, so no interpretation of
`crossed` has the final values of a serial schedule. -/
private theorem crossed_infeasible : ¬ MultiversionSerializabilityFeasible crossed := by
  rintro ⟨V, hV, π, hπ, hfin⟩
  have hv := crossed_values V hV
  have hlen : π.length = 2 := by simpa using hπ.length_eq
  have hnd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  have hmem : ∀ a ∈ π, a < 2 := fun a ha => by simpa using hπ.subset ha
  match π, hlen, hnd, hmem, hfin with
  | [a, b], _, hnd, hmem, hfin =>
    have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hab : a ≠ b := by simpa using hnd
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    · have h := hfin 0
      rw [show finalValue crossed.2 V 0 = finalValue crossed.2 (fun _ => none) 0 by
        unfold finalValue; rw [hv]] at h
      have e₁ : finalValue crossed.2 (fun _ => none) 0 = .app 1 1 [.init 1] := by rfl
      have e₂ : finalValue (serial crossed.2 [0, 1]) (standard (serial crossed.2 [0, 1])) 0 =
          .app 1 1 [.app 0 1 [.init 0]] := by rfl
      rw [e₁, e₂] at h
      simp at h
    · have h := hfin 1
      rw [show finalValue crossed.2 V 1 = finalValue crossed.2 (fun _ => none) 1 by
        unfold finalValue; rw [hv]] at h
      have e₁ : finalValue crossed.2 (fun _ => none) 1 = .app 0 1 [.init 0] := by rfl
      have e₂ : finalValue (serial crossed.2 [1, 0]) (standard (serial crossed.2 [1, 0])) 1 =
          .app 0 1 [.app 1 1 [.init 1]] := by rfl
      rw [e₁, e₂] at h
      simp at h

/-- The decision problem rejects the well-formed crossed schedule. -/
example : WellFormed crossed ∧ multiversionSerializabilityDec (bitEncode crossed) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [multiversionSerializabilityDec, bitDecode_bitEncode, crossed_infeasible]⟩

/-- An action of transaction `3` when there are only two transactions is malformed. -/
example : ¬ WellFormed ((2, [(3, 0, true)]) : MultiversionSerializabilityInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiversionSerializabilityDec [true] = false := by
  have h : bitDecode (α := MultiversionSerializabilityInstance) [true] = none := rfl
  simp [multiversionSerializabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
