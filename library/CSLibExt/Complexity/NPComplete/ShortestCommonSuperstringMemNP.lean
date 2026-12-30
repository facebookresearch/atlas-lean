/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortestCommonSuperstringSatDecPolyManyOneRedShortestCommonSuperstring
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.VerifierHelpers
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-!
# SHORTEST COMMON SUPERSTRING belongs to NP

This module proves `shortestCommonSuperstring_mem_NP`: SHORTEST COMMON SUPERSTRING belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCommonSuperstring

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- The certificate is a word `w` together with, for each string `x` of `R` in order, the parts of
-- `w` before and after an occurrence of `x`. The splits `D` recompose `w` around the strings of
-- `R`.
private def Splits (w : List ℕ) (R : List (List ℕ)) (D : List (List ℕ × List ℕ)) : Prop :=
  List.Forall₂ (fun x p => p.1 ++ x ++ p.2 = w) R D

/-! ### Soundness and completeness of the certificates -/

private theorem sound_of_splits {k K : ℕ} {R : List (List ℕ)} {w : List ℕ}
    {D : List (List ℕ × List ℕ)} (ha : ∀ a ∈ w, a < k) (hl : w.length ≤ K) (hK : 0 < K)
    (hs : Splits w R D) :
    WellFormed (k, R, K) ∧ ShortestCommonSuperstringFeasible (k, R, K) := by
  have hinf : ∀ x ∈ R, x <:+: w :=
    ((List.forall₂_and_left _ _).mp (hs.imp fun _ p he => ⟨⟨p.1, p.2, he⟩, he⟩)).1
  exact ⟨⟨fun x hx a hax => ha a ((hinf x hx).subset hax), hK⟩, w, ha, hl, hinf⟩

private theorem exists_certificate {x : List Bool} {k K : ℕ} {R : List (List ℕ)}
    (hx : bitDecode x = some (k, R, K)) (hw : WellFormed (k, R, K))
    (hf : ShortestCommonSuperstringFeasible (k, R, K)) :
    ∃ (w : List ℕ) (D : List (List ℕ × List ℕ)),
      (bitEncode (w, D)).length ≤ 12 * (x.length + 1) ^ 3 ∧
        (∀ a ∈ w, a < k) ∧ w.length ≤ K ∧ 0 < K ∧ Splits w R D := by
  classical
  -- A witness with at most as many symbols as `R` lists: the given one, or `R.flatten`.
  obtain ⟨w, hwa, hwK, hwL, hwR⟩ : ∃ w : List ℕ, (∀ a ∈ w, a < k) ∧ w.length ≤ K ∧
      w.length ≤ R.flatten.length ∧ ∀ y ∈ R, y <:+: w := by
    obtain ⟨w, hwa, hwK, hwR⟩ := hf
    dsimp only at hwa hwK hwR
    by_cases hle : w.length ≤ R.flatten.length
    · exact ⟨w, hwa, hwK, hle, hwR⟩
    refine ⟨R.flatten, fun a ha => ?_, by omega, le_rfl, fun y hy => List.infix_of_mem_flatten hy⟩
    obtain ⟨y, hy, hay⟩ := List.mem_flatten.mp ha
    exact hw.1 y hy a hay
  have hsplit : ∀ y ∈ R, ∃ p : List ℕ × List ℕ, p.1 ++ y ++ p.2 = w := fun y hy => by
    obtain ⟨s, t, he⟩ := hwR y hy
    exact ⟨(s, t), he⟩
  let f : List ℕ → List ℕ × List ℕ := fun y =>
    if h : ∃ p : List ℕ × List ℕ, p.1 ++ y ++ p.2 = w then h.choose else ([], [])
  have hfR : ∀ y ∈ R, (f y).1 ++ y ++ (f y).2 = w := fun y hy => by
    have h := hsplit y hy
    have hfy : f y = h.choose := dite_eq_left h
    rw [hfy]
    exact h.choose_spec
  refine ⟨w, R.map f, ?_, hwa, hwK, hw.2,
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr hfR)⟩
  -- The size bound: `k` and the total length of `R` are at most `|x|`.
  have hR := decoded_middle_list_length_le hx
  have hsize : k.size ≤ x.length ∧ R.flatten.length ≤ x.length := by
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
    obtain ⟨q, r', rfl, hq, -⟩ := decoded_pair_parts hr
    have hk := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hp] at hk
    have hL := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hq
    simp only [List.length_flatten, List.length_append, length_delimit]
    omega
  set n := x.length
  -- A list of symbols below `k` with at most `n` entries has at most `n (2 n + 1)` bits.
  have hword : ∀ u : List ℕ, u.length ≤ n → (∀ a ∈ u, a < k) →
      (bitEncode u).length ≤ n * (2 * n + 1) := fun u hu hua =>
    (list_nat_encode_length_le u n fun a ha =>
      (Nat.size_le_size (hua a ha).le).trans hsize.1).trans (Nat.mul_le_mul_right _ hu)
  have hwn : w.length ≤ n := hwL.trans hsize.2
  have hpair : ∀ p ∈ R.map f, (bitEncode p).length ≤ 3 * (n * (2 * n + 1)) + 1 := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    have he := hfR y hy
    have h1 : (f y).1 <+: w := ⟨y ++ (f y).2, by rw [← List.append_assoc, he]⟩
    have h2 : (f y).2 <:+ w := ⟨(f y).1 ++ y, he⟩
    have e1 := hword _ (h1.length_le.trans hwn) fun a ha => hwa a (h1.subset ha)
    have e2 := hword _ (h2.length_le.trans hwn) fun a ha => hwa a (h2.subset ha)
    change (delimit (bitEncode (f y).1) ++ bitEncode (f y).2).length ≤ _
    rw [List.length_append, length_delimit]
    omega
  have hD := PolyRaw.length_encode_list_le (R.map f) _ hpair
  rw [List.length_map] at hD
  have hD' := hD.trans (Nat.mul_le_mul_right _ hR)
  have hW := hword w hwn hwa
  change (delimit (bitEncode w) ++ bitEncode (R.map f)).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [Nat.zero_le n]

/-! ### The check on the raw input -/

-- The check on the raw instance `x = δ(k) δ(R) K` and the raw certificate `c = δ(w) D`: each
-- split recomposes the word, every symbol of the word is below `k`, the word is no longer than
-- `K`, and `0 < K`.
private def checkRaw (x c : List Bool) : Bool :=
  all2 (fun w X Q => all2 (fun _ a b => decide (decodeNat a = decodeNat b)) []
      (firstFrame Q ++ X ++ afterFrame Q) w) (firstFrame c) (firstFrame (afterFrame x))
      (afterFrame c) &&
    allF (fun k a => decide (decodeNat a < decodeNat k)) (firstFrame x) (firstFrame c) &&
    !frameLt (afterFrame (afterFrame x)) (firstFrame c) &&
    decide (0 < decodeNat (afterFrame (afterFrame x)))

private theorem checkRaw_iff {x c : List Bool} {k K : ℕ} {R : List (List ℕ)} {w : List ℕ}
    {D : List (List ℕ × List ℕ)} (hx : bitDecode x = some (k, R, K))
    (hc : bitDecode c = some (w, D)) :
    checkRaw x c = true ↔ (∀ a ∈ w, a < k) ∧ w.length ≤ K ∧ 0 < K ∧ Splits w R D := by
  obtain ⟨hk, hRK⟩ := decode_pair_fields hx
  obtain ⟨hR, hK⟩ := decode_pair_fields hRK
  obtain ⟨hw, hD⟩ := decode_pair_fields hc
  -- Frames concatenate: the raw concatenation decodes to the concatenation of the lists.
  have happ : ∀ {u v : List Bool} {a b : List ℕ}, bitDecode u = some a →
      bitDecode v = some b → bitDecode (u ++ v) = some (a ++ b) := by
    intro u v a b hu hv
    rw [decode_list_nat] at hu hv ⊢
    obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [blocks_decode_sound hus, blocks_decode_sound hvs, ← List.flatten_append,
      ← List.map_append, undelimitBlocks_flatten_delimit, Option.map_some, List.map_append]
  have heq : ∀ l₁ l₂ : List ℕ, List.Forall₂ (fun a b : ℕ => a = b) l₁ l₂ ↔ l₁ = l₂ := by
    intro l₁ l₂
    rw [List.forall₂_eq_eq_eq]
  -- One split against the word.
  have hrow : ∀ X Q y p, bitDecode X = some y → bitDecode (α := List ℕ × List ℕ) Q = some p →
      all2 (fun _ a b => decide (decodeNat a = decodeNat b)) []
        (firstFrame Q ++ X ++ afterFrame Q) (firstFrame c) = decide (p.1 ++ y ++ p.2 = w) := by
    intro X Q y p hX hQ
    obtain ⟨hS, hT⟩ := decode_pair_fields hQ
    rw [all2_decode (happ (happ hS hX) hT) hw (Q := fun a b => decide (a = b))
      fun u v a b hu hv => by rw [Option.some.inj hu, Option.some.inj hv]]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, ← heq, List.forall₂_iff_zip]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]
  have hrows := all2_decode (P := fun w X Q => all2 (fun _ a b => decide (decodeNat a =
    decodeNat b)) [] (firstFrame Q ++ X ++ afterFrame Q) w) (c := firstFrame c)
    (Q := fun y p => decide (p.1 ++ y ++ p.2 = w)) hR hD hrow
  have hsym : allF (fun k a => decide (decodeNat a < decodeNat k)) (firstFrame x) (firstFrame c) =
      w.all fun a => decide (a < k) :=
    allF_decode hw fun u a hu => by rw [Option.some.inj hu, Option.some.inj hk]
  simp only [checkRaw, hrows, hsym, frameLt_decode hw, Option.some.inj hK, Splits,
    List.forall₂_iff_zip, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq, List.all_eq_true, Prod.forall]
  tauto

private theorem polyCheckRaw {x c : List Bool → List Bool} (hx : IsPolyTime x)
    (hc : IsPolyTime c) : IsPolyTime fun s => checkRaw (x s) (c s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hw := hc.comp hf
  have hK := (hx.comp ha).comp ha
  -- One split against the word, on `s = δ(w) δ(X) Q`.
  have hrow : IsPolyTime fun s => all2 (fun _ a b => decide (decodeNat a = decodeNat b)) []
      (firstFrame (afterFrame (afterFrame s)) ++ firstFrame (afterFrame s) ++
        afterFrame (afterFrame (afterFrame s))) (firstFrame s) :=
    polyAll2 (P := fun _ a b => decide (decodeNat a = decodeNat b))
      (polyNatEq (ha.comp hf) (ha.comp ha)) (polyConst [])
      (polyAppend (polyAppend ((ha.comp ha).comp hf) (ha.comp hf)) ((ha.comp ha).comp ha)) hf
  have hrows := polyAll2 (P := fun w X Q => all2 (fun _ a b => decide (decodeNat a =
    decodeNat b)) [] (firstFrame Q ++ X ++ afterFrame Q) w) hrow hw ((hx.comp ha).comp hf)
    (hc.comp ha)
  have hsym := polyAllF (P := fun k a => decide (decodeNat a < decodeNat k)) (polyNatLt ha hf)
    (hx.comp hf) hw
  exact combine Bool.and (combine Bool.and (combine Bool.and hrows hsym)
    (polyNotB (polyFrameLt hK hw))) (polyNatLt (polyConst []) hK)

/-- **SHORTEST COMMON SUPERSTRING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem shortestCommonSuperstring_mem_NP :
    shortestCommonSuperstringDec ∈ Cslib.Complexity.NP := by
  have hl := polyDecodable_list polyDecodable_nat
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 3,
    decodeVerify ShortestCommonSuperstringInstance (List ℕ × List (List ℕ × List ℕ)) checkRaw,
    isPolyTime_decodeVerify (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hl) polyDecodable_nat))
      (polyDecodable_prod hl (polyDecodable_list (polyDecodable_prod hl hl))) polyCheckRaw,
    fun x => ?_⟩
  cases hx : bitDecode (α := ShortestCommonSuperstringInstance) x with
  | none => simp [shortestCommonSuperstringDec, hx, decodeVerify]
  | some i =>
    obtain ⟨k, R, K⟩ := i
    simp only [shortestCommonSuperstringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, D, hl, hv⟩ := exists_certificate hx hw hf
      refine ⟨bitEncode (w, D), by simpa using hl, ?_⟩
      rw [decodeVerify_of_decode hx (bitDecode_bitEncode _)]
      exact (checkRaw_iff hx (bitDecode_bitEncode _)).mpr hv
    · rintro ⟨c, -, hv⟩
      cases hc : bitDecode (α := List ℕ × List (List ℕ × List ℕ)) c with
      | none => simp [decodeVerify, hc] at hv
      | some C =>
        obtain ⟨w, D⟩ := C
        rw [decodeVerify_of_decode hx hc] at hv
        obtain ⟨ha, hl, hK, hs⟩ := (checkRaw_iff hx hc).mp hv
        exact sound_of_splits ha hl hK hs

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSuperstring
