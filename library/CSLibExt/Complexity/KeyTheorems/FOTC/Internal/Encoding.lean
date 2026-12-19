/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.Arithmetic
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
public import MathlibExt.Computability.BinaryNatEncoding

/-! # Bitstring encoding characterization and FO + TC input-tape predicates -/

@[expose] public section

namespace Cslib.Complexity.FOTC.Internal

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.BinaryNatEncoding
open MetaMathlibExt.Complexity.KeyTheorems.FOTC
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.PolynomialEncoding

-- Bit-level characterization of Mathlib's `Computability.encodePosNum` and `encodeNat`.

theorem encodePosNum_getElem_eq_testBit (p : PosNum) (j : ℕ)
    (hj : j < (Computability.encodePosNum p).length) :
    (Computability.encodePosNum p)[j] = (p : ℕ).testBit j := by
  induction p generalizing j with
  | one =>
    simp only [Computability.encodePosNum, List.length_singleton] at hj ⊢
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | bit0 p ih =>
    cases j with
    | zero =>
      simp only [Computability.encodePosNum, List.getElem_cons_zero, Nat.testBit_zero,
        PosNum.cast_bit0]
      exact (decide_eq_false (by omega)).symm
    | succ j =>
      simp only [Computability.encodePosNum, List.length_cons] at hj ⊢
      rw [List.getElem_cons_succ, ih j (by omega), PosNum.cast_bit0, Nat.testBit_succ]
      have hdiv : ((p : ℕ) + (p : ℕ)) / 2 = (p : ℕ) := by omega
      rw [hdiv]
  | bit1 p ih =>
    cases j with
    | zero =>
      simp only [Computability.encodePosNum, List.getElem_cons_zero, Nat.testBit_zero,
        PosNum.cast_bit1]
      exact (decide_eq_true (by omega)).symm
    | succ j =>
      simp only [Computability.encodePosNum, List.length_cons] at hj ⊢
      rw [List.getElem_cons_succ, ih j (by omega), PosNum.cast_bit1, Nat.testBit_succ]
      have hdiv : ((p : ℕ) + (p : ℕ) + 1) / 2 = (p : ℕ) := by omega
      rw [hdiv]

theorem encodeNat_getElem_eq_testBit (n j : ℕ)
    (hj : j < (Computability.encodeNat n).length) :
    (Computability.encodeNat n)[j] = n.testBit j := by
  unfold Computability.encodeNat at hj ⊢
  generalize hm : (n : Num) = m at hj ⊢
  have hcast : (m : ℕ) = n := by rw [← hm]; exact Num.to_of_nat n
  cases m with
  | zero => simp [Computability.encodeNum] at hj
  | pos p =>
    rw [← hcast]
    exact encodePosNum_getElem_eq_testBit p j hj

-- Exact characterization of `Computability.decodeNat` via `FramedCNF.normalizeNat`.

theorem decodeNat_eq_iff (b : List Bool) (n : ℕ) :
    Computability.decodeNat b = n ↔
      b = Computability.encodeNat n ∨
        (b.getLast? = some false ∧ b ++ [true] = Computability.encodeNat n) := by
  constructor
  · rintro rfl
    have h := (normalizeNat_eq_encode_decode b).symm
    unfold normalizeNat at h
    by_cases hf : b.getLast? = some false
    · rw [ite_eq_left hf] at h
      exact Or.inr ⟨hf, h.symm⟩
    · rw [ite_eq_right hf] at h
      exact Or.inl h.symm
  · rintro (rfl | ⟨hf, heq⟩)
    · exact Computability.decode_encodeNat n
    · have h := (normalizeNat_eq_encode_decode b).symm
      unfold normalizeNat at h
      rw [ite_eq_left hf, heq] at h
      exact Computability.encodingNatBool.encode_injective h

theorem length_le_size_decodeNat (b : List Bool) :
    b.length ≤ (Computability.decodeNat b).size := by
  have h := congrArg List.length (normalizeNat_eq_encode_decode b)
  rw [length_encodeNat] at h
  unfold normalizeNat at h
  split_ifs at h
  · simp only [List.length_append, List.length_singleton] at h; omega
  · omega

theorem size_decodeNat_le (b : List Bool) :
    (Computability.decodeNat b).size ≤ b.length + 1 := by
  have h := congrArg List.length (normalizeNat_eq_encode_decode b)
  rw [length_encodeNat] at h
  exact h ▸ length_normalizeNat_le b

-- Canonical list-of-booleans encoding (`[true, b, false]` per bit) and `TCOrderedGraph` decoding.

def encodeBoolList (T : List Bool) : List Bool :=
  ((T.map fun b => [b]).map delimit).flatten

theorem bitEncode_list_bool (T : List Bool) : bitEncode T = encodeBoolList T := rfl

@[simp] theorem encodeBoolList_nil : encodeBoolList [] = [] := rfl

@[simp] theorem encodeBoolList_cons (b : Bool) (T : List Bool) :
    encodeBoolList (b :: T) = true :: b :: false :: encodeBoolList T := rfl

@[simp] theorem length_encodeBoolList (T : List Bool) :
    (encodeBoolList T).length = 3 * T.length := by
  induction T with
  | nil => rfl
  | cons b T ih => simp [ih]; omega

theorem bitDecode_list_bool_eq_some_iff (y T : List Bool) :
    bitDecode (α := List Bool) y = some T ↔ y = encodeBoolList T := by
  change (undelimitBlocks y).bind (·.mapM (bitDecode (α := Bool))) = some T ↔ _
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨bs, hbs, hmap⟩
    have hy : y = (bs.map delimit).flatten := blocks_decode_sound hbs
    suffices h : bs = T.map fun b => [b] by rw [hy, h]; rfl
    clear hbs hy
    induction bs generalizing T with
    | nil =>
      simp only [List.mapM_nil, pure, Option.some.injEq] at hmap
      subst hmap; rfl
    | cons block bs ih =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hmap
      rcases hmap with ⟨b, hb, T', hrest, rfl⟩
      have hbl : block = [b] := by
        cases block with
        | nil => cases hb
        | cons b' r =>
          cases r with
          | nil =>
            change some b' = some b at hb
            cases hb; rfl
          | cons _ _ => cases hb
      rw [hbl, ih T' hrest]
      rfl
  · rintro rfl
    refine ⟨T.map fun b => [b], undelimitBlocks_flatten_delimit _, ?_⟩
    exact mapM_bitDecode_map_bitEncode T

theorem bitDecode_tcOrderedGraph_eq_some_iff (x : List Bool) (n : ℕ) (T : List Bool) :
    bitDecode (α := TCOrderedGraph) x = some (n, T) ↔
      ∃ b : List Bool, x = delimit b ++ encodeBoolList T ∧ Computability.decodeNat b = n := by
  constructor
  · intro h
    obtain ⟨b, rest, rfl, hb, hrest⟩ := decoded_pair_parts h
    have hn : Computability.decodeNat b = n := Option.some.inj hb
    have ht : rest = encodeBoolList T := (bitDecode_list_bool_eq_some_iff rest T).mp hrest
    exact ⟨b, ht ▸ rfl, hn⟩
  · rintro ⟨b, rfl, hdec⟩
    have hdecN : bitDecode (α := ℕ) b = some n := congrArg some hdec
    have hdecT : bitDecode (α := List Bool) (encodeBoolList T) = some T :=
      (bitDecode_list_bool_eq_some_iff _ _).mpr rfl
    unfold bitDecode MetaMathlibExt.BitstringEncoding.instProd
    simp [hdecN, hdecT]

theorem tcEncodings_eq_true_iff (K : Set TCOrderedGraph) (x : List Bool) :
    tcEncodings K x = true ↔
      ∃ (n : ℕ) (T : List Bool), (n, T) ∈ K ∧ T.length = n * n ∧
        ∃ b : List Bool, x = delimit b ++ encodeBoolList T ∧ Computability.decodeNat b = n := by
  simp only [tcEncodings, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨n, T⟩, hK, hdec, hlen⟩
    exact ⟨n, T, hK, hlen, (bitDecode_tcOrderedGraph_eq_some_iff x n T).mp hdec⟩
  · rintro ⟨n, T, hK, hlen, hb⟩
    exact ⟨(n, T), hK, (bitDecode_tcOrderedGraph_eq_some_iff x n T).mpr hb, hlen⟩

-- Length and element indexing of `delimit`, `encodeBoolList`, and `bitEncode G`.

theorem delimit_getElem? (b : List Bool) (i : ℕ) :
    (delimit b)[i]? =
      if i < 2 * b.length then (if i % 2 = 0 then some true else b[i / 2]?)
      else if i = 2 * b.length then some false
      else none := by
  induction b generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i => simp [delimit]
  | cons c b ih =>
    rcases i with _ | _ | i
    · rfl
    · rfl
    · simp only [delimit, List.getElem?_cons_succ, List.length_cons, ih i]
      have hmod : (i + 2) % 2 = i % 2 := by omega
      have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
      rw [hmod, hdiv]
      split_ifs <;> try omega
      · rfl
      · rfl
      · rfl
      · rfl

theorem encodeBoolList_getElem? (T : List Bool) (i : ℕ) :
    (encodeBoolList T)[i]? =
      if i < 3 * T.length then
        if i % 3 = 0 then some true
        else if i % 3 = 1 then T[i / 3]?
        else some false
      else none := by
  induction T generalizing i with
  | nil => simp [encodeBoolList]
  | cons c T ih =>
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · simp only [encodeBoolList_cons, List.getElem?_cons_succ, List.length_cons, ih i]
      have hmod : (i + 3) % 3 = i % 3 := by omega
      have hdiv : (i + 3) / 3 = i / 3 + 1 := by omega
      rw [hmod, hdiv]
      split_ifs <;> try omega
      · rfl
      · rfl
      · rfl
      · rfl

theorem length_bitEncode_tcOrderedGraph (G : TCOrderedGraph) :
    (bitEncode G).length = 2 * G.1.size + 1 + 3 * G.2.length := by
  change (delimit (Computability.encodeNat G.1) ++ encodeBoolList G.2).length = _
  rw [List.length_append, length_delimit, length_encodeNat, length_encodeBoolList]

theorem length_bitEncode_tcOrderedGraph_lt_cube {G : TCOrderedGraph}
    (hT : G.2.length = G.1 * G.1) (h5 : 5 ≤ G.1) :
    (bitEncode G).length + 2 < G.1 ^ 3 := by
  rw [length_bitEncode_tcOrderedGraph, hT]
  have hs : G.1.size < G.1 := nat_size_lt_self (by omega)
  have h1 : 2 * G.1 + 3 < 2 * (G.1 * G.1) := by
    have : 5 * G.1 ≤ G.1 * G.1 := Nat.mul_le_mul_right G.1 h5
    omega
  have h2 : 5 * (G.1 * G.1) ≤ G.1 ^ 3 := by
    calc 5 * (G.1 * G.1) ≤ G.1 * (G.1 * G.1) := Nat.mul_le_mul_right _ h5
      _ = G.1 ^ 3 := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
  omega

theorem bitEncode_tcOrderedGraph_getElem? (G : TCOrderedGraph) (i : ℕ) :
    (bitEncode G)[i]? =
      if i < 2 * G.1.size then
        if i % 2 = 0 then some true else some (G.1.testBit (i / 2))
      else if i = 2 * G.1.size then some false
      else if i < 2 * G.1.size + 1 + 3 * G.2.length then
        let off := i - (2 * G.1.size + 1)
        if off % 3 = 0 then some true
        else if off % 3 = 1 then G.2[off / 3]?
        else some false
      else none := by
  change (delimit (Computability.encodeNat G.1) ++ encodeBoolList G.2)[i]? = _
  have hdl : (delimit (Computability.encodeNat G.1)).length = 2 * G.1.size + 1 := by
    rw [length_delimit, length_encodeNat]
  by_cases h1 : i < 2 * G.1.size
  · have hlt : i < (delimit (Computability.encodeNat G.1)).length := by omega
    rw [List.getElem?_append_left hlt, delimit_getElem?, length_encodeNat,
      ite_eq_left h1, ite_eq_left h1]
    split_ifs with hmod
    · rfl
    · have hj : i / 2 < (Computability.encodeNat G.1).length := by rw [length_encodeNat]; omega
      rw [List.getElem?_eq_getElem hj, encodeNat_getElem_eq_testBit _ _ hj]
  · by_cases h2 : i = 2 * G.1.size
    · have hlt : i < (delimit (Computability.encodeNat G.1)).length := by omega
      rw [List.getElem?_append_left hlt, delimit_getElem?, length_encodeNat,
        ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
    · have hge : (delimit (Computability.encodeNat G.1)).length ≤ i := by omega
      rw [List.getElem?_append_right hge, hdl, encodeBoolList_getElem?,
        ite_eq_right h1, ite_eq_right h2]
      by_cases h3 : i < 2 * G.1.size + 1 + 3 * G.2.length
      · have h3' : i - (2 * G.1.size + 1) < 3 * G.2.length := by omega
        rw [ite_eq_left h3', ite_eq_left h3]
      · have h3' : ¬(i - (2 * G.1.size + 1) < 3 * G.2.length) := by omega
        rw [ite_eq_right h3', ite_eq_right h3]

-- Input-tape symbol read at position `pos` (`0` and `≥ x.length + 1` are blank `none`).
def inputTapeAt (x : List Bool) (pos : ℕ) : Option Bool :=
  if pos = 0 then none else x[pos - 1]?

-- FO + TC formulas for `|bitEncode G|` and `inputTapeAt (bitEncode G)` on 3-tuples (for `5 ≤ G.1`).

-- `tupleVal h0 = 2 * G.1.size ∧ tupleVal hdr = 2 * G.1.size + 1`.
def headerLenF (h0 hdr : Fin 3 → ℕ) : TCFO :=
  existsN 3 (.and (isMinF 0) (.and (isMinF 1) (.and (natSizeF 2)
    (.and
      (tupleAddF (d := 3) (fun i => i.val) (fun i => i.val) (fun i => h0 i + 3))
      (tupleSuccF (d := 3) (fun i => h0 i + 3) (fun i => hdr i + 3))))))

theorem tcEval_headerLenF (G : TCOrderedGraph) (h5 : 5 ≤ G.1) (ρ : ℕ → Fin G.1)
    (h0 hdr : Fin 3 → ℕ) :
    tcEval G ρ (tcBase G) (headerLenF h0 hdr) ↔
      tupleVal (ρ ∘ h0) = 2 * G.1.size ∧ tupleVal (ρ ∘ hdr) = 2 * G.1.size + 1 := by
  simp only [headerLenF, tcEval_existsN, tcEval_and, tcEval_isMinF,
    tcEval_natSizeF G (by omega), tcEval_tupleAddF, tcEval_tupleSuccF]
  have hv0 : ∀ v : Fin 3 → Fin G.1, (extendEnv v ρ ∘ fun i : Fin 3 => i.val) = v :=
    fun v => funext fun i => extendEnv_lt v ρ i
  have hh0 : ∀ v : Fin 3 → Fin G.1, (extendEnv v ρ ∘ fun i : Fin 3 => h0 i + 3) = ρ ∘ h0 :=
    fun v => funext fun i => extendEnv_add v ρ (h0 i)
  have hhdr : ∀ v : Fin 3 → Fin G.1, (extendEnv v ρ ∘ fun i : Fin 3 => hdr i + 3) = ρ ∘ hdr :=
    fun v => funext fun i => extendEnv_add v ρ (hdr i)
  simp only [hv0, hh0, hhdr]
  constructor
  · rintro ⟨v, hv0', hv1', hv2', hadd, hsucc⟩
    have htv : tupleVal v = G.1.size := by
      rw [tupleVal_three]
      have h0' : (v 0).val = 0 := by simpa [extendEnv] using hv0'
      have h1' : (v 1).val = 0 := by simpa [extendEnv] using hv1'
      have h2' : (v 2).val = G.1.size := by simpa [extendEnv] using hv2'
      simp [h0', h1', h2']
    omega
  · rintro ⟨heq0, heq1⟩
    have hs : G.1.size < G.1 := nat_size_lt_self (by omega)
    let v : Fin 3 → Fin G.1 := fun i =>
      if i.val = 0 then ⟨0, by omega⟩
      else if i.val = 1 then ⟨0, by omega⟩
      else ⟨G.1.size, hs⟩
    refine ⟨v, by simp [extendEnv, v], by simp [extendEnv, v], by simp [extendEnv, v], ?_, ?_⟩
    · have htv : tupleVal v = G.1.size := by rw [tupleVal_three]; simp [v]
      omega
    · omega

-- `tupleVal len = (bitEncode G).length` (for canonical `G` with `5 ≤ G.1`).
def inputLenF (len : Fin 3 → ℕ) : TCFO :=
  existsN 3 (existsN 3 (existsN 3 (.and
    (headerLenF (fun i => i.val + 6) (fun i => i.val + 3))
    (.and (isConstF 3 0) (.and (isMinF 1) (.and (isMinF 2)
      (tupleAddF (d := 3) (fun i => i.val + 3) (fun i => i.val) (fun i => len i + 9))))))))

theorem tcEval_inputLenF (G : TCOrderedGraph) (hT : G.2.length = G.1 * G.1) (h5 : 5 ≤ G.1)
    (ρ : ℕ → Fin G.1) (len : Fin 3 → ℕ) :
    tcEval G ρ (tcBase G) (inputLenF len) ↔ tupleVal (ρ ∘ len) = (bitEncode G).length := by
  rw [length_bitEncode_tcOrderedGraph, hT]
  simp only [inputLenF, tcEval_existsN, tcEval_and, tcEval_headerLenF G h5,
    tcEval_isConstF, tcEval_isMinF, tcEval_tupleAddF]
  have hf6 : ∀ (v₁ v₂ v₃ : Fin 3 → Fin G.1),
      (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ)) ∘ fun i : Fin 3 => i.val + 6) = v₁ :=
    fun v₁ v₂ v₃ => funext fun i => by
      simp only [Function.comp_apply, show i.val + 6 = (i.val + 3) + 3 by omega,
        extendEnv_add, extendEnv_lt]
  have hf3 : ∀ (v₁ v₂ v₃ : Fin 3 → Fin G.1),
      (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ)) ∘ fun i : Fin 3 => i.val + 3) = v₂ :=
    fun v₁ v₂ v₃ => funext fun i => by
      simp only [Function.comp_apply, extendEnv_add, extendEnv_lt]
  have hf0 : ∀ (v₁ v₂ v₃ : Fin 3 → Fin G.1),
      (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ)) ∘ fun i : Fin 3 => i.val) = v₃ :=
    fun v₁ v₂ v₃ => funext fun i => extendEnv_lt v₃ _ i
  have hfl : ∀ (v₁ v₂ v₃ : Fin 3 → Fin G.1),
      (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ)) ∘ fun i : Fin 3 => len i + 9) = ρ ∘ len :=
    fun v₁ v₂ v₃ => funext fun i => by
      simp only [Function.comp_apply, show len i + 9 = ((len i + 3) + 3) + 3 by omega,
        extendEnv_add]
  simp only [hf6, hf3, hf0, hfl]
  constructor
  · rintro ⟨v₁, v₂, v₃, ⟨_, hv2⟩, hc0, hc1, hc2, hadd⟩
    have hv3 : tupleVal v₃ = 3 * (G.1 * G.1) := by
      rw [tupleVal_three]
      have h0' : (v₃ 0).val = 3 := by simpa [extendEnv] using hc0
      have h1' : (v₃ 1).val = 0 := by simpa [extendEnv] using hc1
      have h2' : (v₃ 2).val = 0 := by simpa [extendEnv] using hc2
      simp [h0', h1', h2', Nat.pow_two]
    omega
  · intro hlen
    have hcube := length_bitEncode_tcOrderedGraph_lt_cube hT h5
    rw [length_bitEncode_tcOrderedGraph, hT] at hcube
    let v₁ := ofNatTuple (by omega : 0 < G.1) 3 (2 * G.1.size)
    let v₂ := ofNatTuple (by omega : 0 < G.1) 3 (2 * G.1.size + 1)
    let v₃ : Fin 3 → Fin G.1 := fun i =>
      if i.val = 0 then ⟨3, by omega⟩ else ⟨0, by omega⟩
    have hv1 : tupleVal v₁ = 2 * G.1.size := tupleVal_ofNatTuple _ 3 _ (by omega)
    have hv2 : tupleVal v₂ = 2 * G.1.size + 1 := tupleVal_ofNatTuple _ 3 _ (by omega)
    have hv3 : tupleVal v₃ = 3 * (G.1 * G.1) := by
      rw [tupleVal_three]; simp [v₃, Nat.pow_two]
    refine ⟨v₁, v₂, v₃, ⟨hv1, hv2⟩, by simp [extendEnv, v₃], by simp [extendEnv, v₃],
      by simp [extendEnv, v₃], ?_⟩
    omega

-- Helper: `(bitEncode G)[tupleVal idx]? = some b` (for canonical `G` with `5 ≤ G.1`).
def boolLitF (b : Bool) : TCFO := if b then tt else ff

@[simp] theorem tcEval_boolLitF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (b : Bool) :
    tcEval G ρ (tcBase G) (boolLitF b) ↔ b = true := by
  cases b <;> simp [boolLitF]

def eqBoolF (b : Bool) (φ : TCFO) : TCFO := if b then φ else .not φ

@[simp] theorem tcEval_eqBoolF (G : TCOrderedGraph) (ρ : ℕ → Fin G.1) (b : Bool)
    (φ : TCFO) :
    tcEval G ρ (tcBase G) (eqBoolF b φ) ↔ (tcEval G ρ (tcBase G) φ ↔ b = true) := by
  cases b <;> simp [eqBoolF]

def bitEncodeAtF (idx : Fin 3 → ℕ) (b : Bool) : TCFO :=
  existsN 3 (existsN 3 (existsN 3 (.and
    (headerLenF (fun i => i.val + 6) (fun i => i.val + 3))
    (.and (inputLenF (fun i => i.val))
    (.and (tupleLtF (fun i => idx i + 9) (fun i => i.val))
      (.or
        -- Header bit: `idx < 2 * n.size`
        (.and (tupleLtF (fun i => idx i + 9) (fun i => i.val + 6))
          (existsN 3 (.exists (.and
            (tupleDivMod2F (d := 3) (fun i => idx i + 13) (fun i => i.val + 1) 0)
            (.or
              (.and (isConstF 0 0) (boolLitF b))
              (.and (isConstF 1 0) (eqBoolF b (domainBitF 3))))))))
        (.or
          -- Header delimiter: `idx = 2 * n.size`
          (.and (tupleEqF (fun i => idx i + 9) (fun i => i.val + 6)) (boolLitF (!b)))
          -- Edge-table bit: `2 * n.size + 1 ≤ idx < |bitEncode G|`
          (existsN 3 (existsN 3 (.exists (.and
            (tupleAddF (d := 3) (fun i => i.val + 10) (fun i => i.val + 4) (fun i => idx i + 16))
            (.and
              (tupleDivMod3F (d := 3) (fun i => i.val + 4) (fun i => i.val + 1) 0)
              (.or
                (.and (isConstF 0 0) (boolLitF b))
                (.or
                  (.and (isConstF 1 0) (eqBoolF b (edgeF 2 3)))
                  (.and (isConstF 2 0) (boolLitF (!b)))))))))))))))))

theorem tcEval_bitEncodeAtF (G : TCOrderedGraph) (hT : G.2.length = G.1 * G.1) (h5 : 5 ≤ G.1)
    (ρ : ℕ → Fin G.1) (idx : Fin 3 → ℕ) (b : Bool) :
    tcEval G ρ (tcBase G) (bitEncodeAtF idx b) ↔
      (bitEncode G)[tupleVal (ρ ∘ idx)]? = some b := by
  have hcube := length_bitEncode_tcOrderedGraph_lt_cube hT h5
  have hlenG : (bitEncode G).length = 2 * G.1.size + 1 + 3 * (G.1 * G.1) := by
    rw [length_bitEncode_tcOrderedGraph, hT]
  have hs : G.1.size < G.1 := nat_size_lt_self (by omega)
  simp only [bitEncodeAtF, tcEval_existsN, tcEval_exists, tcEval_and, tcEval_or,
    tcEval_headerLenF G h5, tcEval_inputLenF G hT h5, tcEval_tupleLtF, tcEval_tupleEqF,
    tcEval_tupleDivMod2F, tcEval_tupleDivMod3F, tcEval_tupleAddF, tcEval_isConstF,
    tcEval_boolLitF, tcEval_eqBoolF, tcEval_domainBitF G (by omega), tcEval_edgeF]
  -- Simplify environment projections under the nested binders.
  have e9_6 : ∀ (v₁ v₂ v₃ : Fin 3 → Fin G.1),
      (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ)) ∘ fun i : Fin 3 => i.val + 6) = v₁ :=
    fun v₁ v₂ v₃ => funext fun i => by
      simp only [Function.comp_apply, show i.val + 6 = (i.val + 3) + 3 by omega,
        extendEnv_add, extendEnv_lt]
  have e9_3 : ∀ (v₁ v₂ v₃ : Fin 3 → Fin G.1),
      (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ)) ∘ fun i : Fin 3 => i.val + 3) = v₂ :=
    fun v₁ v₂ v₃ => funext fun i => by simp [extendEnv_add, extendEnv_lt]
  have e9_0 : ∀ (v₁ v₂ v₃ : Fin 3 → Fin G.1),
      (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ)) ∘ fun i : Fin 3 => i.val) = v₃ :=
    fun v₁ v₂ v₃ => funext fun i => extendEnv_lt v₃ _ i
  have e9_idx : ∀ (v₁ v₂ v₃ : Fin 3 → Fin G.1),
      (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ)) ∘ fun i : Fin 3 => idx i + 9) = ρ ∘ idx :=
    fun v₁ v₂ v₃ => funext fun i => by
      simp only [Function.comp_apply, show idx i + 9 = ((idx i + 3) + 3) + 3 by omega,
        extendEnv_add]
  have e13_idx : ∀ (v₁ v₂ v₃ q : Fin 3 → Fin G.1) (r : Fin G.1),
      (consEnv r (extendEnv q (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ)))) ∘
        fun i : Fin 3 => idx i + 13) = ρ ∘ idx := fun v₁ v₂ v₃ q r => funext fun i => by
    simp only [Function.comp_apply, show idx i + 13 = ((((idx i + 3) + 3) + 3) + 3) + 1 by omega,
      consEnv_succ, extendEnv_add]
  have e13_q : ∀ (v₁ v₂ v₃ q : Fin 3 → Fin G.1) (r : Fin G.1),
      (consEnv r (extendEnv q (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ)))) ∘
        fun i : Fin 3 => i.val + 1) = q := fun v₁ v₂ v₃ q r => funext fun i => by
    simp [consEnv_succ, extendEnv_lt]
  have e16_hdr : ∀ (v₁ v₂ v₃ off e : Fin 3 → Fin G.1) (r : Fin G.1),
      (consEnv r (extendEnv e (extendEnv off (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ))))) ∘
        fun i : Fin 3 => i.val + 10) = v₂ := fun v₁ v₂ v₃ off e r => funext fun i => by
    simp only [Function.comp_apply, show i.val + 10 = (((i.val + 3) + 3) + 3) + 1 by omega,
      consEnv_succ, extendEnv_add, extendEnv_lt]
  have e16_off : ∀ (v₁ v₂ v₃ off e : Fin 3 → Fin G.1) (r : Fin G.1),
      (consEnv r (extendEnv e (extendEnv off (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ))))) ∘
        fun i : Fin 3 => i.val + 4) = off := fun v₁ v₂ v₃ off e r => funext fun i => by
    simp only [Function.comp_apply, show i.val + 4 = (i.val + 3) + 1 by omega,
      consEnv_succ, extendEnv_add, extendEnv_lt]
  have e16_e : ∀ (v₁ v₂ v₃ off e : Fin 3 → Fin G.1) (r : Fin G.1),
      (consEnv r (extendEnv e (extendEnv off (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ))))) ∘
        fun i : Fin 3 => i.val + 1) = e := fun v₁ v₂ v₃ off e r => funext fun i => by
    simp [consEnv_succ, extendEnv_lt]
  have e16_idx : ∀ (v₁ v₂ v₃ off e : Fin 3 → Fin G.1) (r : Fin G.1),
      (consEnv r (extendEnv e (extendEnv off (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ))))) ∘
        fun i : Fin 3 => idx i + 16) = ρ ∘ idx := fun v₁ v₂ v₃ off e r => funext fun i => by
    simp only [Function.comp_apply,
      show idx i + 16 = (((((idx i + 3) + 3) + 3) + 3) + 3) + 1 by omega,
      consEnv_succ, extendEnv_add]
  simp only [e9_6, e9_3, e9_0, e9_idx, e13_idx, e13_q, e16_hdr, e16_off, e16_e, e16_idx,
    consEnv_zero]
  have e13_q2 : ∀ (v₁ v₂ v₃ q : Fin 3 → Fin G.1) (r : Fin G.1),
      consEnv r (extendEnv q (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ)))) 3 = q 2 :=
    fun _ _ _ _ _ => rfl
  have e16_e1 : ∀ (v₁ v₂ v₃ off e : Fin 3 → Fin G.1) (r : Fin G.1),
      consEnv r (extendEnv e (extendEnv off (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ))))) 2 =
        e 1 := fun _ _ _ _ _ _ => rfl
  have e16_e2 : ∀ (v₁ v₂ v₃ off e : Fin 3 → Fin G.1) (r : Fin G.1),
      consEnv r (extendEnv e (extendEnv off (extendEnv v₃ (extendEnv v₂ (extendEnv v₁ ρ))))) 3 =
        e 2 := fun _ _ _ _ _ _ => rfl
  simp only [e13_q2, e16_e1, e16_e2]
  rw [bitEncode_tcOrderedGraph_getElem?, hT]
  set k := tupleVal (ρ ∘ idx)
  constructor
  · rintro ⟨v₁, v₂, v₃, ⟨hv1, hv2⟩, hv3, hklen, hcases⟩
    rw [hv1] at hcases
    rw [hv3, hlenG] at hklen
    rcases hcases with ⟨hkl, q, r, ⟨hr, hdm⟩, hbit⟩ | ⟨hkeq, hb⟩ |
      ⟨off, e, r, hadd, ⟨hr, hdm⟩, hbit⟩
    · rw [ite_eq_left hkl]
      have hq : tupleVal q = k / 2 := by omega
      have hqlt : tupleVal q < G.1 := by omega
      have hq0 : (q 0).val = 0 := by
        have h3 := tupleVal_three q
        by_contra hne
        have hge : 1 * G.1 ^ 2 ≤ (q 0).val * G.1 ^ 2 := Nat.mul_le_mul_right _ (by omega)
        have hsq : G.1 ≤ G.1 ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hq1 : (q 1).val = 0 := by
        have h3 := tupleVal_three q
        by_contra hne
        have hge : 1 * G.1 ≤ (q 1).val * G.1 := Nat.mul_le_mul_right _ (by omega)
        omega
      have hq2 : (q 2).val = k / 2 := by have h3 := tupleVal_three q; simp [hq0, hq1] at h3; omega
      rcases hbit with ⟨hr0, hb⟩ | ⟨hr1, hb⟩
      · have hmod : k % 2 = 0 := by omega
        rw [ite_eq_left hmod, hb]
      · have hmod : k % 2 ≠ 0 := by omega
        rw [ite_eq_right hmod, ← hq2]
        cases b
        · simp only [Bool.false_eq_true, iff_false, Bool.not_eq_true] at hb
          exact congrArg some hb
        · simp only [iff_true] at hb
          exact congrArg some hb
    · rw [ite_eq_right (by omega), ite_eq_left hkeq]
      cases b <;> simp at hb ⊢
    · rw [hv2] at hadd
      have hkl : ¬(k < 2 * G.1.size) := by omega
      have hke : k ≠ 2 * G.1.size := by omega
      rw [ite_eq_right hkl, ite_eq_right hke, ite_eq_left hklen]
      have hoff : tupleVal off = k - (2 * G.1.size + 1) := by omega
      have he : tupleVal e = tupleVal off / 3 := by omega
      have helt : tupleVal e < G.1 * G.1 := by omega
      have he0 : (e 0).val = 0 := by
        have h3 := tupleVal_three e
        by_contra hne
        have hge : 1 * G.1 ^ 2 ≤ (e 0).val * G.1 ^ 2 := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.one_mul, Nat.pow_two] at hge
        rw [Nat.pow_two] at h3
        omega
      have heval : (e 1).val * G.1 + (e 2).val = (k - (2 * G.1.size + 1)) / 3 := by
        have h3 := tupleVal_three e; simp [he0] at h3; omega
      rcases hbit with ⟨hr0, hb⟩ | ⟨hr1, hb⟩ | ⟨hr2, hb⟩
      · have hmod : (k - (2 * G.1.size + 1)) % 3 = 0 := by omega
        simp [hmod, hb]
      · have hmod : (k - (2 * G.1.size + 1)) % 3 = 1 := by omega
        have hposlt : (k - (2 * G.1.size + 1)) / 3 < G.2.length := by omega
        simp only [hmod, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte,
          List.getElem?_eq_getElem hposlt, Option.some.injEq]
        have hget : G.2.getD ((e 1).val * G.1 + (e 2).val) false =
            G.2[(k - (2 * G.1.size + 1)) / 3]'hposlt := by
          rw [heval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hposlt]; rfl
        simp only [tcEdge, hget] at hb
        cases b
        · simp only [Bool.false_eq_true, iff_false, Bool.not_eq_true] at hb
          exact hb
        · simp only [iff_true] at hb
          exact hb
      · have hmod : (k - (2 * G.1.size + 1)) % 3 = 2 := by omega
        simp only [hmod, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        cases b <;> simp at hb ⊢
  · intro hget
    let v₁ := ofNatTuple (by omega : 0 < G.1) 3 (2 * G.1.size)
    let v₂ := ofNatTuple (by omega : 0 < G.1) 3 (2 * G.1.size + 1)
    let v₃ := ofNatTuple (by omega : 0 < G.1) 3 (bitEncode G).length
    have hv1 : tupleVal v₁ = 2 * G.1.size := tupleVal_ofNatTuple _ 3 _ (by omega)
    have hv2 : tupleVal v₂ = 2 * G.1.size + 1 := tupleVal_ofNatTuple _ 3 _ (by omega)
    have hv3 : tupleVal v₃ = (bitEncode G).length := tupleVal_ofNatTuple _ 3 _ (by omega)
    by_cases h1 : k < 2 * G.1.size
    · rw [ite_eq_left h1] at hget
      refine ⟨v₁, v₂, v₃, ⟨hv1, hv2⟩, hv3, by omega, Or.inl ⟨by omega, ?_⟩⟩
      let q : Fin 3 → Fin G.1 := fun i =>
        if i.val = 0 then ⟨0, by omega⟩
        else if i.val = 1 then ⟨0, by omega⟩
        else ⟨k / 2, by omega⟩
      let r : Fin G.1 := ⟨k % 2, by omega⟩
      have hq : tupleVal q = k / 2 := by rw [tupleVal_three]; simp [q]
      refine ⟨q, r, ⟨by simp [r]; omega, by simp [r, hq]; omega⟩, ?_⟩
      by_cases hmod : k % 2 = 0
      · rw [ite_eq_left hmod] at hget
        left; exact ⟨by simp [r, hmod], by cases hget; rfl⟩
      · rw [ite_eq_right hmod] at hget
        right
        refine ⟨by simp [r]; omega, ?_⟩
        simp only [q, show (2 : Fin 3).val ≠ 0 by decide, show (2 : Fin 3).val ≠ 1 by decide,
          ↓reduceIte]
        cases hget; simp
    · rw [ite_eq_right h1] at hget
      by_cases h2 : k = 2 * G.1.size
      · rw [ite_eq_left h2] at hget
        refine ⟨v₁, v₂, v₃, ⟨hv1, hv2⟩, hv3, by omega, Or.inr (Or.inl ⟨by omega, ?_⟩)⟩
        cases hget; rfl
      · rw [ite_eq_right h2] at hget
        by_cases h3 : k < 2 * G.1.size + 1 + 3 * (G.1 * G.1)
        · rw [ite_eq_left h3] at hget
          refine ⟨v₁, v₂, v₃, ⟨hv1, hv2⟩, hv3, by omega, Or.inr (Or.inr ?_)⟩
          set offN := k - (2 * G.1.size + 1)
          let off := ofNatTuple (by omega : 0 < G.1) 3 offN
          let e := ofNatTuple (by omega : 0 < G.1) 3 (offN / 3)
          let r : Fin G.1 := ⟨offN % 3, by omega⟩
          have hoff : tupleVal off = offN := tupleVal_ofNatTuple _ 3 _ (by omega)
          have he : tupleVal e = offN / 3 := tupleVal_ofNatTuple _ 3 _ (by omega)
          refine ⟨off, e, r, by rw [hv2, hoff]; omega,
            ⟨by simp [r]; omega, by simp [r, hoff, he]; omega⟩, ?_⟩
          by_cases hm0 : offN % 3 = 0
          · rw [ite_eq_left hm0] at hget
            left; exact ⟨by simp [r, hm0], by cases hget; rfl⟩
          · rw [ite_eq_right hm0] at hget
            by_cases hm1 : offN % 3 = 1
            · rw [ite_eq_left hm1] at hget
              right; left
              refine ⟨by simp [r, hm1], ?_⟩
              have he0 : (e 0).val = 0 := by
                have h3' := tupleVal_three e
                by_contra hne
                have hge : 1 * G.1 ^ 2 ≤ (e 0).val * G.1 ^ 2 := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.one_mul, Nat.pow_two] at hge
                rw [Nat.pow_two] at h3'
                omega
              have heval : (e 1).val * G.1 + (e 2).val = offN / 3 := by
                have h3' := tupleVal_three e; simp [he0] at h3'; omega
              have hposlt : offN / 3 < G.2.length := by omega
              rw [List.getElem?_eq_getElem hposlt, Option.some.injEq] at hget
              have hgetD : G.2.getD ((e 1).val * G.1 + (e 2).val) false = G.2[offN / 3]'hposlt := by
                rw [heval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hposlt]; rfl
              rw [tcEdge, hgetD, hget]
            · rw [ite_eq_right hm1] at hget
              right; right
              refine ⟨by simp [r]; omega, ?_⟩
              cases hget; rfl
        · rw [ite_eq_right h3] at hget
          cases hget

-- `inputTapeAt (bitEncode G) (tupleVal pos) = sym` (for canonical `G` with `5 ≤ G.1`).
def inputSymbolF (pos : Fin 3 → ℕ) : Option Bool → TCFO
  | none =>
      existsN 3 (.and (inputLenF (fun i => i.val))
        (.or (tupleMinF (fun i => pos i + 3))
          (tupleLtF (fun i => i.val) (fun i => pos i + 3))))
  | some b =>
      existsN 3 (.and
        (tupleSuccF (d := 3) (fun i => i.val) (fun i => pos i + 3))
        (bitEncodeAtF (fun i => i.val) b))

theorem tcEval_inputSymbolF (G : TCOrderedGraph) (hT : G.2.length = G.1 * G.1) (h5 : 5 ≤ G.1)
    (ρ : ℕ → Fin G.1) (pos : Fin 3 → ℕ) (sym : Option Bool) :
    tcEval G ρ (tcBase G) (inputSymbolF pos sym) ↔
      inputTapeAt (bitEncode G) (tupleVal (ρ ∘ pos)) = sym := by
  have hcube := length_bitEncode_tcOrderedGraph_lt_cube hT h5
  cases sym with
  | none =>
    simp only [inputSymbolF, tcEval_existsN, tcEval_and, tcEval_or,
      tcEval_inputLenF G hT h5, tcEval_tupleMinF, tcEval_tupleLtF]
    have hv : ∀ v : Fin 3 → Fin G.1, (extendEnv v ρ ∘ fun i : Fin 3 => i.val) = v :=
      fun v => funext fun i => extendEnv_lt v ρ i
    have hp : ∀ v : Fin 3 → Fin G.1, (extendEnv v ρ ∘ fun i : Fin 3 => pos i + 3) = ρ ∘ pos :=
      fun v => funext fun i => extendEnv_add v ρ (pos i)
    simp only [hv, hp, inputTapeAt]
    constructor
    · rintro ⟨v, hvlen, h0 | hgt⟩
      · simp [h0]
      · split_ifs with h0'
        · rfl
        · exact List.getElem?_eq_none (by omega)
    · intro h
      have hlenVal : tupleVal (ofNatTuple (by omega : 0 < G.1) 3 (bitEncode G).length) =
          (bitEncode G).length := tupleVal_ofNatTuple _ 3 _ (by omega)
      refine ⟨ofNatTuple (by omega : 0 < G.1) 3 (bitEncode G).length, hlenVal, ?_⟩
      by_cases h0 : tupleVal (ρ ∘ pos) = 0
      · exact Or.inl h0
      · rw [ite_eq_right h0] at h
        right
        have hge : (bitEncode G).length ≤ tupleVal (ρ ∘ pos) - 1 :=
          List.getElem?_eq_none_iff.mp h
        omega
  | some b =>
    simp only [inputSymbolF, tcEval_existsN, tcEval_and,
      tcEval_tupleSuccF, tcEval_bitEncodeAtF G hT h5]
    have hv : ∀ v : Fin 3 → Fin G.1, (extendEnv v ρ ∘ fun i : Fin 3 => i.val) = v :=
      fun v => funext fun i => extendEnv_lt v ρ i
    have hp : ∀ v : Fin 3 → Fin G.1, (extendEnv v ρ ∘ fun i : Fin 3 => pos i + 3) = ρ ∘ pos :=
      fun v => funext fun i => extendEnv_add v ρ (pos i)
    simp only [hv, hp, inputTapeAt]
    constructor
    · rintro ⟨v, hsucc, hbit⟩
      rw [ite_eq_right (by omega)]
      have : tupleVal (ρ ∘ pos) - 1 = tupleVal v := by omega
      rwa [this]
    · intro h
      by_cases h0 : tupleVal (ρ ∘ pos) = 0
      · rw [ite_eq_left h0] at h; cases h
      · rw [ite_eq_right h0] at h
        have hlt : tupleVal (ρ ∘ pos) - 1 < G.1 ^ 3 :=
          lt_of_le_of_lt (Nat.sub_le _ _) (tupleVal_lt (ρ ∘ pos))
        refine ⟨ofNatTuple (by omega : 0 < G.1) 3 (tupleVal (ρ ∘ pos) - 1), ?_, ?_⟩
        · rw [tupleVal_ofNatTuple _ 3 _ hlt]; omega
        · rwa [tupleVal_ofNatTuple _ 3 _ hlt]

end Cslib.Complexity.FOTC.Internal
