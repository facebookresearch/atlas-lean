/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationPaddedDistance
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.ClosestOuterRowScan

@[expose] public section

/-! # First failing real target under padded relative distance -/

namespace Cslib.Complexity.PermutationPaddedDistanceScan

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open PermutationPaddedDistance (values accepts encode_values)
open PermutationOrbitMinimum (table)

/- A canonical candidate at ambient degree `n+k`, and a real target of degree `n`. -/
def Domain (n k : ℕ) (x y : List Nat) : Prop :=
  ∃ (a : Equiv.Perm (Fin (n + k))) (q : Equiv.Perm (Fin n)), values a = x ∧ values q = y

/- The canonical image sequence uniquely identifies a permutation of its stated degree. -/
theorem values_injective (n : ℕ) : Injective (@values n) := by
  intro p q h
  have h' := List.ofFn_inj.mp h
  exact Equiv.ext fun i => Fin.ext (congrFun h' i)

/- Specification on the raw lists. The witness is unique on the valid domain. -/
noncomputable def radius (n k : ℕ) (x y : List Nat) (d : ℕ) : Bool :=
  open scoped Classical in
  decide (∃ (a : Equiv.Perm (Fin (n + k))) (q : Equiv.Perm (Fin n)),
    values a = x ∧ values q = y ∧ accepts k a q d = true)

/- On a valid pair this is exactly the padded distance verdict. -/
theorem radius_values {n : ℕ} (k : ℕ) (a : Equiv.Perm (Fin (n + k)))
    (q : Equiv.Perm (Fin n)) (d : ℕ) : radius n k (values a) (values q) d = accepts k a q d := by
  apply Bool.eq_iff_iff.mpr
  simp only [radius, decide_eq_true_eq]
  constructor
  · rintro ⟨a', q', ha, hq, h⟩
    rw [values_injective _ ha, values_injective _ hq] at h
    exact h
  · intro h
    exact ⟨a, q, rfl, rfl, h⟩

private theorem boundary_eq (a q : List Bool) (r : ℕ) :
    ClosestOuterRowScan.callStacks (.wire .candidate : PermutationPaddedDistance.K)
      (.wire .tested) (.wire .radius) a q r = PermutationPaddedDistance.boundary a q r := by
  funext i
  cases i with
  | wire i => cases i <;> rfl
  | count b i => cases i <;> rfl
  | temp | pad | dist => rfl

/- The scanner's inner program counts the encoded candidate and target lengths, calls the
padding and distance components, and returns with all its derived sizes cleared. -/
noncomputable def inner (n k : ℕ) :
    ClosestOuterRowScan.Inner PermutationPaddedDistance.K PermutationPaddedDistance.Lab where
  candidate := .wire .candidate
  tested := .wire .tested
  budget := .wire .radius
  xy := by decide
  xd := by decide
  yd := by decide
  entry := .measure false
  exit := .done
  initial := false
  exit_injective := fun _ _ h => PermutationPaddedDistance.Lab.done.inj h
  prog := PermutationPaddedDistance.prog true
  halt_exit _ := rfl
  Domain x y _ := Domain n k x y
  radius := radius n k
  cost x y d := PermutationPaddedDistance.time n (n + k) (bitEncode x).length (bitEncode y).length d
  runs x y d h := by
    obtain ⟨a, q, rfl, rfl⟩ := h
    rw [radius_values, boundary_eq, encode_values, encode_values]
    exact ⟨false, PermutationPaddedDistance.run k a q d false⟩

/- Pure first failure in the given target order. -/
noncomputable def firstFailing {n : ℕ} (k : ℕ) (a : Equiv.Perm (Fin (n + k)))
    (qs : List (Equiv.Perm (Fin n))) (d : ℕ) : Option (Equiv.Perm (Fin n)) :=
  qs.find? fun q => !(accepts k a q d)

private theorem firstFailing_values {n : ℕ} (k : ℕ) (a : Equiv.Perm (Fin (n + k)))
    (qs : List (Equiv.Perm (Fin n))) (d : ℕ) :
    ClosestOuterRowScan.firstFailing (inner n k) (values a) d (qs.map values) =
      (firstFailing k a qs d).map values := by
  unfold ClosestOuterRowScan.firstFailing firstFailing
  rw [List.find?_map]
  have h (q : Equiv.Perm (Fin n)) : (inner n k).radius (values a) (values q) d =
      accepts k a q d := radius_values k a q d
  simp [h]

private theorem payload_le (y : List Nat) (rows : List (List Nat)) (h : y ∈ rows) :
    (bitEncode y).length ≤ (bitEncode rows).length := by
  induction rows with
  | nil => simp at h
  | cons z rows ih =>
    change _ ≤ (delimit (bitEncode z) ++ bitEncode rows).length
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp only [List.length_append, length_delimit]
      omega
    · have h' := ih h
      simp only [List.length_append]
      omega

private theorem time_mono_right (n m A r L₁ L₂ : ℕ) (h : L₁ ≤ L₂) :
    PermutationPaddedDistance.time n m A L₁ r ≤ PermutationPaddedDistance.time n m A L₂ r := by
  simp only [PermutationPaddedDistance.time, PermutationPaddedDistance.sizedTime,
    PermutationFixedPadding.time]
  omega

/- Polynomial bound in physical input lengths, degree, and unary radius. -/
def time (n m candidateBits targetBits rad : ℕ) : ℕ :=
  7 * targetBits + 3 +
    PermutationPaddedDistance.time n m candidateBits targetBits rad * targetBits

private theorem charge_bound {n : ℕ} (k : ℕ) (a : Equiv.Perm (Fin (n + k)))
    (qs : List (Equiv.Perm (Fin n))) (r : ℕ) :
    let rows := qs.map values
    let L := (bitEncode rows).length
    ClosestOuterRowScan.charge (inner n k) (values a) r rows ≤
      PermutationPaddedDistance.time n (n + k) (table a).length L r * L := by
  let rows := qs.map values
  let L := (bitEncode rows).length
  let B := PermutationPaddedDistance.time n (n + k) (table a).length L r
  have ht := ClosestOuterRowScan.charge_le (inner n k) (values a) r B rows (by
    intro y hy
    change PermutationPaddedDistance.time n (n + k) (bitEncode (values a)).length
      (bitEncode y).length r ≤ B
    rw [encode_values]
    exact time_mono_right n (n + k) (table a).length r _ _ (payload_le y rows hy))
  have hL : rows.length ≤ L := decoded_list_length_le (bitDecode_bitEncode rows)
  exact ht.trans (Nat.mul_le_mul_left B hL)

/- Scan canonical nested real-target tables in order. A failed call returns the first
failing **real** table in `ClosestOuterRowScan.failedRow`; all scratch is clear. -/
theorem run {n : ℕ} (k : ℕ) (a : Equiv.Perm (Fin (n + k)))
    (qs : List (Equiv.Perm (Fin n))) (r : ℕ) (v : Bool) :
    let rows := bitEncode (qs.map values)
    let bad := firstFailing k a qs r
    let P := inner n k
    RunLe (ClosestOuterRowScan.prog P) (time n (n + k) (table a).length rows.length r)
      ⟨some .copy, v, ClosestOuterRowScan.initial P rows (table a) r⟩
      ⟨some (if bad.isSome then .firstFail else .all), false,
        ClosestOuterRowScan.st P rows [] (table a) r ((bad.map table).getD [])⟩ := by
  have h := ClosestOuterRowScan.run (inner n k) (values a) (qs.map values) r v (by
    intro y hy
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨a, q, rfl, rfl⟩)
  simp only [firstFailing_values, encode_values, Option.isSome_map, Option.map_map] at h
  have hb := charge_bound k a qs r
  exact h.mono (Nat.add_le_add_left hb _)

/- The bounded first-failure scan lifts to a caller with exact frame preservation. -/
theorem run_embedded {J L : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : ClosestOuterRowScan.K PermutationPaddedDistance.K => Bool) Γ)
    (φ : ClosestOuterRowScan.Lab PermutationPaddedDistance.Lab → L)
    {M : L → TM2.Stmt Γ L Bool} {n : ℕ} (k : ℕ) (a : Equiv.Perm (Fin (n + k)))
    (qs : List (Equiv.Perm (Fin n))) (r : ℕ) (v : Bool)
    (he : Embeds E φ (ClosestOuterRowScan.prog (inner n k)) M) (S : ∀ j, List (Γ j))
    (hs : Agree E (ClosestOuterRowScan.initial (inner n k) (bitEncode (qs.map values))
      (table a) r) S) :
    let rows := bitEncode (qs.map values)
    let bad := firstFailing k a qs r
    let P := inner n k
    ∃ T, RunLe M (time n (n + k) (table a).length rows.length r) ⟨some (φ .copy), v, S⟩
      ⟨some (φ (if bad.isSome then .firstFail else .all)), false, T⟩ ∧
      Agree E (ClosestOuterRowScan.st P rows [] (table a) r ((bad.map table).getD [])) T ∧
      Frame E S T :=
  runLe_embed φ he (run k a qs r v) hs

end Cslib.Complexity.PermutationPaddedDistanceScan
