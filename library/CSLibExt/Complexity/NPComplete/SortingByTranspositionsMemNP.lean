/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SortingByTranspositionsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# SORTING BY TRANSPOSITIONS belongs to NP

This module proves that SORTING BY TRANSPOSITIONS belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open KAnonymity (bitDecode_pair)
open MinimumEquivalentDigraph (length_encode_list_le)

-- One move of a certificate: the list before the move cut into four consecutive blocks; the move
-- exchanges the two middle blocks.
private abbrev Cut := List ℕ × List ℕ × List ℕ × List ℕ

-- A certificate: the length `N` of the permutation, the identity list `[0, 1, …, N - 1]`, and the
-- moves in order.
private abbrev Witness := ℕ × List ℕ × List Cut

-- The list before and after the move of a cut.
private def before (s : Cut) : List ℕ := s.1 ++ s.2.1 ++ s.2.2.1 ++ s.2.2.2
private def after (s : Cut) : List ℕ := s.1 ++ s.2.2.1 ++ s.2.1 ++ s.2.2.2

-- The certificate condition on decoded data: at most `k` moves with four nonempty blocks each,
-- the first move starting from `π`, each move ending where the next one starts, and the last one
-- ending at the identity list of length `N ≥ 2`.
private def Accepts (i : SortingByTranspositionsInstance) (c : Witness) : Prop :=
  1 < c.1 ∧ c.2.2.length ≤ i.2 ∧ c.2.1 = List.range c.1 ∧
    (∀ s ∈ c.2.2, s.1 ≠ [] ∧ s.2.1 ≠ [] ∧ s.2.2.1 ≠ [] ∧ s.2.2.2 ≠ []) ∧
    (c.2.2 = [] → c.2.1 = i.1) ∧ (∀ s ∈ c.2.2.head?, before s = i.1) ∧
    ∀ p ∈ c.2.2.zip (c.2.2.tail ++ [(c.2.1, [], [], [])]), after p.1 = before p.2

-- Raw readers: the four blocks of a cut, and the lists before and after its move.
private def blk₁ (s : List Bool) := firstFrame s
private def blk₂ (s : List Bool) := firstFrame (afterFrame s)
private def blk₃ (s : List Bool) := firstFrame (afterFrame (afterFrame s))
private def blk₄ (s : List Bool) := afterFrame (afterFrame (afterFrame s))
private def rawBefore (s : List Bool) := blk₁ s ++ blk₂ s ++ blk₃ s ++ blk₄ s
private def rawAfter (s : List Bool) := blk₁ s ++ blk₃ s ++ blk₂ s ++ blk₄ s

-- Two lists of natural numbers with the same entries.
private def sameNats (u v : List Bool) : Bool :=
  all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] u v

-- The list `[0, 1, …, N - 1]` with `N = val e`: it starts at `0` and each entry, and `N` after the
-- last one, is one more than the entry before.
private def isRange (e l : List Bool) : Bool :=
  (firstFrame l).isEmpty &&
    all2 (fun _ a b => decide (decodeNat b = decodeNat (encodeNat (decodeNat a +
      decodeNat (encodeNat 1))))) [] l (afterFrame l ++ delimit e)

-- The four blocks of every cut are nonempty.
private def cutsOk (S : List Bool) : Bool :=
  allF (fun _ s => !(blk₁ s).isEmpty && !(blk₂ s).isEmpty && !(blk₃ s).isEmpty &&
    !(blk₄ s).isEmpty) [] S

-- The moves `S` form a chain from `p` to `f`.
private def chain (p f S : List Bool) : Bool :=
  (S.isEmpty && sameNats f p) ||
    (!S.isEmpty && sameNats (rawBefore (firstFrame S)) p &&
      all2 (fun _ s t => sameNats (rawAfter s) (rawBefore t)) [] S
        (afterFrame S ++ delimit (delimit f ++ (delimit [] ++ delimit []))))

-- The condition `Accepts`, read off an encoding of the instance followed by the certificate.
private def checks (z : List Bool) : Bool :=
  decide (decodeNat (encodeNat 1) < decodeNat (firstFrame (afterFrame z))) &&
    (!frameLt (afterFrame (firstFrame z)) (afterFrame (afterFrame (afterFrame z))) &&
    (isRange (firstFrame (afterFrame z)) (firstFrame (afterFrame (afterFrame z))) &&
    (cutsOk (afterFrame (afterFrame (afterFrame z))) &&
      chain (firstFrame (firstFrame z)) (firstFrame (afterFrame (afterFrame z)))
        (afterFrame (afterFrame (afterFrame z))))))

private theorem isPolyTime_checks : IsPolyTime checks := by
  have a2 := polyAfterFrame.comp polyAfterFrame
  have a3 := a2.comp polyAfterFrame
  have fa := polyAfterFrame.comp polyFirstFrame
  have fa2 := a2.comp polyFirstFrame
  have hb₁ : IsPolyTime blk₁ := polyFirstFrame
  have hb₂ : IsPolyTime blk₂ := fa
  have hb₃ : IsPolyTime blk₃ := fa2
  have hb₄ : IsPolyTime blk₄ := a3
  have app := @StreamScan.polyAppend
  have hbef : IsPolyTime rawBefore := app (app (app hb₁ hb₂) hb₃) hb₄
  have haft : IsPolyTime rawAfter := app (app (app hb₁ hb₃) hb₂) hb₄
  have hsame {u v : List Bool → List Bool} (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun x => sameNats (u x) (v x) :=
    polyAll2 (polyNatEq fa a2) (polyConst []) hu hv
  have hrange {e l : List Bool → List Bool} (he : IsPolyTime e) (hl : IsPolyTime l) :
      IsPolyTime fun x => isRange (e x) (l x) :=
    combine Bool.and (hl.comp (polyFirstFrame.comp polyIsEmpty))
      (polyAll2 (polyNatEq a2 (polyEncodeAdd fa (polyConst (encodeNat 1)))) (polyConst []) hl
        (app (hl.comp polyAfterFrame) (he.comp StreamScan.polyDelimit)))
  have hne {f : List Bool → List Bool} (hf : IsPolyTime f) :
      IsPolyTime fun x => !(f x).isEmpty := polyNotB (hf.comp polyIsEmpty)
  have hcuts {S : List Bool → List Bool} (hS : IsPolyTime S) :
      IsPolyTime fun x => cutsOk (S x) :=
    polyAllF (combine Bool.and (combine Bool.and (combine Bool.and
        (hne (polyAfterFrame.comp hb₁)) (hne (polyAfterFrame.comp hb₂)))
        (hne (polyAfterFrame.comp hb₃))) (hne (polyAfterFrame.comp hb₄))) (polyConst []) hS
  have hchain {p f S : List Bool → List Bool} (hp : IsPolyTime p) (hf : IsPolyTime f)
      (hS : IsPolyTime S) : IsPolyTime fun x => chain (p x) (f x) (S x) :=
    combine Bool.or (combine Bool.and (hS.comp polyIsEmpty) (hsame hf hp))
      (combine Bool.and
        (combine Bool.and (hne hS) (hsame (hS.comp (polyFirstFrame.comp hbef)) hp))
        (polyAll2 (hsame (fa.comp haft) (a2.comp hbef)) (polyConst []) hS
          (app (hS.comp polyAfterFrame) ((polyPack hf (polyPack (polyConst [])
            (polyConst (delimit [])))).comp StreamScan.polyDelimit))))
  exact combine Bool.and (polyNatLt (polyConst _) fa)
    (combine Bool.and (polyNotB (polyFrameLt (polyFirstFrame.comp polyAfterFrame) a3))
    (combine Bool.and (hrange (polyAfterFrame.comp polyFirstFrame) (a2.comp polyFirstFrame))
    (combine Bool.and (hcuts a3) (hchain (polyFirstFrame.comp polyFirstFrame)
      (a2.comp polyFirstFrame) a3))))

-- Decoding a list splits at a frame boundary.
private theorem decode_list_append {α : Type} [BitstringEncoding α] {x y : List Bool}
    {a b : List α} (hx : bitDecode (α := List α) x = some a)
    (hy : bitDecode (α := List α) y = some b) :
    bitDecode (α := List α) (x ++ y) = some (a ++ b) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some a at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  clear hx hb
  induction bs generalizing a with
  | nil =>
    cases hm
    simpa using hy
  | cons q bs ih =>
    rw [List.mapM_cons] at hm
    cases h₀ : bitDecode (α := α) q with
    | none => simp [h₀] at hm
    | some a₀ =>
      cases h₁ : bs.mapM (bitDecode (α := α)) with
      | none => simp [h₀, h₁] at hm
      | some as =>
        have hm' : a₀ :: as = a := by simpa [h₀, h₁] using hm
        subst hm'
        rw [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit, h₀,
          ih h₁]
        rfl

-- A decoded list is empty exactly when its encoding is.
private theorem isEmpty_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {a : List α} (h : bitDecode (α := List α) x = some a) : x.isEmpty = a.isEmpty := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some a at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  cases bs with
  | nil => cases a <;> simp_all
  | cons q bs =>
    cases a with
    | nil => simp at hl
    | cons a₀ as =>
      have hq : delimit q ≠ [] := fun h => by
        have := congrArg List.length h
        simp [length_delimit] at this
      simp [hq]

private theorem sameNats_iff {u v : List Bool} {a b : List ℕ}
    (hu : bitDecode (α := List ℕ) u = some a) (hv : bitDecode (α := List ℕ) v = some b) :
    sameNats u v = true ↔ a = b := by
  rw [sameNats, all2_decode hu hv (Q := fun m n => decide (m = n)) fun x y m n hx hy => by
    rw [Option.some.inj hx, Option.some.inj hy]]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]
  constructor
  · rintro ⟨hl, hz⟩
    apply List.ext_getElem hl
    intro j h1 h2
    have := hz a[j] b[j] (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
    simpa using this
  · rintro rfl
    refine ⟨rfl, fun m n hmn => ?_⟩
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hmn
    simp at he
    simp [← he.1, ← he.2]

-- Consecutive entries that go up by one, ending one below `N`, form the interval from `a`.
private theorem succ_chain {a N : ℕ} {rest : List ℕ} :
    (∀ p ∈ (a :: rest).zip (rest ++ [N]), p.2 = p.1 + 1) ↔
      a < N ∧ a :: rest = List.range' a (N - a) := by
  induction rest generalizing a with
  | nil =>
    simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton,
      forall_eq]
    constructor
    · intro h
      subst h
      simp
    · rintro ⟨h1, h2⟩
      have := congrArg List.length h2
      simp at this
      omega
  | cons b rest ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    constructor
    · rintro ⟨hb, hlt, heq⟩
      subst hb
      refine ⟨by omega, ?_⟩
      rw [show N - a = (N - (a + 1)) + 1 by omega, List.range'_succ, heq]
    · rintro ⟨hlt, heq⟩
      have hl := congrArg List.length heq
      simp only [List.length_cons, List.length_range'] at hl
      rw [show N - a = (N - (a + 1)) + 1 by omega, List.range'_succ] at heq
      obtain ⟨-, heq⟩ := List.cons.inj heq
      have hb : b = a + 1 := by
        rw [show N - (a + 1) = (N - (a + 1) - 1) + 1 by omega, List.range'_succ] at heq
        exact (List.cons.inj heq).1
      subst hb
      exact ⟨rfl, by omega, heq⟩

-- A list encoding with a first entry splits off its first frame.
private theorem decode_cons {α : Type} [BitstringEncoding α] {l : List Bool} {a : α}
    {rest : List α} (h : bitDecode (α := List α) l = some (a :: rest)) :
    ∃ q r, l = delimit q ++ r ∧ bitDecode (α := α) q = some a ∧
      bitDecode (α := List α) r = some rest := by
  change (undelimitBlocks l).bind (List.mapM bitDecode) = some (a :: rest) at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  cases bs with
  | nil => simp at hm
  | cons q bs =>
    rw [List.mapM_cons] at hm
    cases h₀ : bitDecode (α := α) q with
    | none => simp [h₀] at hm
    | some a₀ =>
      cases h₁ : bs.mapM (bitDecode (α := α)) with
      | none => simp [h₀, h₁] at hm
      | some as =>
        have hm' : a₀ :: as = a :: rest := by simpa [h₀, h₁] using hm
        obtain ⟨rfl, rfl⟩ := List.cons.inj hm'
        refine ⟨q, (bs.map delimit).flatten, by simpa using hl, h₀, ?_⟩
        change (undelimitBlocks _).bind (List.mapM bitDecode) = some as
        rw [undelimitBlocks_flatten_delimit, Option.bind_some, h₁]

-- `isRange e l` says that `l` lists `0, 1, …, N - 1` for `N = val e > 0`.
private theorem isRange_iff {e l : List Bool} {f : List ℕ}
    (hl : bitDecode (α := List ℕ) l = some f) :
    isRange e l = true ↔ 0 < decodeNat e ∧ f = List.range (decodeNat e) := by
  have he : bitDecode (α := List ℕ) (delimit e) = some [decodeNat e] := by
    rw [← List.append_nil (delimit e), decode_list_delimit]
    rfl
  have hQ : ∀ x y m n, bitDecode (α := ℕ) x = some m → bitDecode (α := ℕ) y = some n →
      decide (decodeNat y = decodeNat (encodeNat (decodeNat x + decodeNat (encodeNat 1)))) =
        decide (n = m + 1) := by
    intro x y m n hx hy
    rw [Option.some.inj hx, Option.some.inj hy]
    simp
  cases f with
  | nil =>
    have h0 := isEmpty_of_decode hl
    simp only [List.isEmpty_nil, List.isEmpty_iff] at h0
    subst h0
    have hd : bitDecode (α := List ℕ) (afterFrame [] ++ delimit e) = some [decodeNat e] := by
      rw [show afterFrame ([] : List Bool) = [] from rfl, List.nil_append, he]
    rw [isRange, all2_decode hl hd hQ]
    simp only [firstFrame_nil, List.isEmpty_nil, List.length_nil, List.length_cons, zero_add,
      zero_ne_one, decide_false, List.zip_nil_left, List.all_nil, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, List.nil_eq, List.range_eq_nil, false_iff, not_and]
    intro h h'
    omega
  | cons a rest =>
    obtain ⟨q, r, rfl, hq, hr⟩ := decode_cons hl
    rw [isRange, firstFrame_delimit, afterFrame_delimit,
      all2_decode hl (decode_list_append hr he) hQ]
    have ha : q.isEmpty = decide (a = 0) := by
      rw [← Option.some.inj hq]
      cases q <;> simp [decodeNat_eq_zero_iff]
    rw [ha]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_append,
      List.length_nil, Nat.zero_add, List.all_eq_true, Prod.forall, true_and]
    constructor
    · rintro ⟨rfl, h⟩
      have := succ_chain.1 fun p hp => h p.1 p.2 hp
      simpa [List.range_eq_range'] using this
    · rintro ⟨hN, heq⟩
      have ha0 : a = 0 := by
        have := congrArg List.head? heq
        rw [List.range_eq_range', show decodeNat e = (decodeNat e - 1) + 1 by omega,
          List.range'_succ] at this
        simpa using this
      subst ha0
      refine ⟨rfl, fun m n hmn => ?_⟩
      have := succ_chain.2 ⟨hN, by simpa [List.range_eq_range'] using heq⟩
      exact this (m, n) hmn

private theorem cut_fields {x : List Bool} {s : Cut} (h : bitDecode (α := Cut) x = some s) :
    bitDecode (α := List ℕ) (blk₁ x) = some s.1 ∧
      bitDecode (α := List ℕ) (blk₂ x) = some s.2.1 ∧
      bitDecode (α := List ℕ) (blk₃ x) = some s.2.2.1 ∧
        bitDecode (α := List ℕ) (blk₄ x) = some s.2.2.2 := by
  obtain ⟨A, B, C, D⟩ := s
  obtain ⟨h₁, h⟩ := decode_pair_fields h
  obtain ⟨h₂, h⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h
  exact ⟨h₁, h₂, h₃, h₄⟩

private theorem decode_rawBefore {x : List Bool} {s : Cut}
    (h : bitDecode (α := Cut) x = some s) :
    bitDecode (α := List ℕ) (rawBefore x) = some (before s) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := cut_fields h
  exact decode_list_append (decode_list_append (decode_list_append h₁ h₂) h₃) h₄

private theorem decode_rawAfter {x : List Bool} {s : Cut}
    (h : bitDecode (α := Cut) x = some s) :
    bitDecode (α := List ℕ) (rawAfter x) = some (after s) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := cut_fields h
  exact decode_list_append (decode_list_append (decode_list_append h₁ h₃) h₂) h₄

private theorem cutsOk_iff {S : List Bool} {steps : List Cut}
    (hS : bitDecode (α := List Cut) S = some steps) :
    cutsOk S = true ↔ ∀ s ∈ steps, s.1 ≠ [] ∧ s.2.1 ≠ [] ∧ s.2.2.1 ≠ [] ∧ s.2.2.2 ≠ [] := by
  rw [cutsOk, allF_decode hS (Q := fun s => !s.1.isEmpty && !s.2.1.isEmpty &&
      !s.2.2.1.isEmpty && !s.2.2.2.isEmpty) fun b a hb => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := cut_fields hb
    rw [isEmpty_of_decode h₁, isEmpty_of_decode h₂, isEmpty_of_decode h₃, isEmpty_of_decode h₄]]
  simp [and_assoc]

private theorem chain_iff {p f S : List Bool} {π fl : List ℕ} {steps : List Cut}
    (hp : bitDecode (α := List ℕ) p = some π) (hf : bitDecode (α := List ℕ) f = some fl)
    (hS : bitDecode (α := List Cut) S = some steps) :
    chain p f S = true ↔ (steps = [] → fl = π) ∧ (∀ s ∈ steps.head?, before s = π) ∧
      ∀ q ∈ steps.zip (steps.tail ++ [(fl, [], [], [])]), after q.1 = before q.2 := by
  cases steps with
  | nil =>
    have h0 := isEmpty_of_decode hS
    simp only [List.isEmpty_nil] at h0
    simp [chain, h0, sameNats_iff hf hp]
  | cons s₀ rest =>
    obtain ⟨q, r, rfl, hq, hr⟩ := decode_cons hS
    have hterm : bitDecode (α := List Cut) (delimit (delimit f ++ (delimit [] ++ delimit []))) =
        some [(fl, [], [], [])] := by
      rw [← List.append_nil (delimit (delimit f ++ _)), decode_list_delimit]
      simp [bitDecode_pair, hf]
      rfl
    have hne : (delimit q ++ r).isEmpty = false := by
      rw [isEmpty_of_decode hS]; rfl
    rw [chain, hne, firstFrame_delimit, afterFrame_delimit,
      all2_decode hS (decode_list_append hr hterm) (Q := fun s t => decide (after s = before t))
        fun x y a b hx hy => by
          rw [Bool.eq_iff_iff, sameNats_iff (decode_rawAfter hx) (decode_rawBefore hy)]
          simp]
    simp [sameNats_iff (decode_rawBefore hq) hp]

private theorem checks_iff {z : List Bool} {i : SortingByTranspositionsInstance} {c : Witness}
    (h : bitDecode z = some (i, c)) : checks z = true ↔ Accepts i c := by
  obtain ⟨π, k⟩ := i
  obtain ⟨N, fl, steps⟩ := c
  obtain ⟨hx, hw⟩ := decode_pair_fields h
  obtain ⟨hπ, hk⟩ := decode_pair_fields hx
  obtain ⟨hN, hw⟩ := decode_pair_fields hw
  obtain ⟨hf, hS⟩ := decode_pair_fields hw
  have nat {b : List Bool} {a : ℕ} (hb : bitDecode b = some a) : decodeNat b = a :=
    Option.some.inj hb
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', frameLt_decode hS,
    isRange_iff hf, cutsOk_iff hS, chain_iff hπ hf hS, nat hN, nat hk, decode_encodeNat,
    decide_eq_false_iff_not, not_lt, Accepts]
  constructor
  · rintro ⟨h1, h2, ⟨-, h3⟩, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, ⟨by omega, h3⟩, h4, h5⟩

-- The block exchange on a list split into four parts.
private theorem transposition_parts (A B C D : List ℕ) :
    transposition (A ++ B ++ C ++ D) A.length (A.length + B.length)
      (A.length + B.length + C.length) = A ++ C ++ B ++ D := by
  have e1 : A ++ B ++ C ++ D = A ++ (B ++ C ++ D) := by simp
  have e2 : A ++ B ++ C ++ D = (A ++ B) ++ (C ++ D) := by simp
  have t1 : (A ++ B ++ C ++ D).take A.length = A := by rw [e1]; exact List.take_left' rfl
  have t2 : (A ++ B ++ C ++ D).drop (A.length + B.length) = C ++ D := by
    rw [e2]; exact List.drop_left' (by simp)
  have t3 : (A ++ B ++ C ++ D).drop A.length = B ++ (C ++ D) := by
    rw [e1]; rw [List.drop_left' rfl]; simp
  have t4 : (A ++ B ++ C ++ D).drop (A.length + B.length + C.length) = D :=
    List.drop_left' (by simp; omega)
  unfold transposition
  rw [t1, t2, t3, t4,
    show A.length + B.length + C.length - (A.length + B.length) = C.length by omega,
    show A.length + B.length - A.length = B.length by omega, List.take_left' rfl,
    List.take_left' rfl]

-- Splitting a list at `i ≤ j ≤ k`.
private theorem split4 (l : List ℕ) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    l = l.take i ++ (l.drop i).take (j - i) ++ (l.drop j).take (k - j) ++ l.drop k := by
  have h1 : (l.drop i).drop (j - i) = l.drop j := by rw [List.drop_drop]; congr 1; omega
  have h2 : (l.drop j).drop (k - j) = l.drop k := by rw [List.drop_drop]; congr 1; omega
  calc l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
    _ = l.take i ++ ((l.drop i).take (j - i) ++ (l.drop i).drop (j - i)) := by
        rw [List.take_append_drop (j - i) (l.drop i)]
    _ = l.take i ++ ((l.drop i).take (j - i) ++ ((l.drop j).take (k - j) ++
          (l.drop j).drop (k - j))) := by rw [h1, List.take_append_drop (k - j) (l.drop j)]
    _ = _ := by rw [h2]; simp

-- Entries outside the two exchanged blocks stay in place.
private theorem getD_outer (A B C D : List ℕ) (m : ℕ)
    (hm : m < A.length ∨ A.length + B.length + C.length ≤ m) :
    (A ++ C ++ B ++ D).getD m 0 = (A ++ B ++ C ++ D).getD m 0 := by
  rcases hm with hm | hm
  · simp only [List.append_assoc]
    rw [List.getD_append _ _ _ _ hm, List.getD_append _ _ _ _ hm]
  · have h1 : (A ++ C ++ B).length ≤ m := by simp; omega
    have h2 : (A ++ B ++ C).length ≤ m := by simp; omega
    rw [List.getD_append_right _ _ _ _ h1, List.getD_append_right _ _ _ _ h2]
    congr 1
    simp
    omega

-- The move of a cut, as the indices of a transposition.
private def toOp (s : Cut) : ℕ × ℕ × ℕ :=
  (s.1.length, s.1.length + s.2.1.length, s.1.length + s.2.1.length + s.2.2.1.length)

-- Applying moves in order.
private def run (ops : List (ℕ × ℕ × ℕ)) (l : List ℕ) : List ℕ :=
  ops.foldl (fun l o => transposition l o.1 o.2.1 o.2.2) l

-- Following a chain of cuts with nonempty blocks from `l` reaches `f` by valid moves, keeps the
-- entries and the length, and keeps the first and last entries in place.
private theorem chain_run (f : List ℕ) :
    ∀ (steps : List Cut) (l : List ℕ),
      (∀ s ∈ steps, s.1 ≠ [] ∧ s.2.1 ≠ [] ∧ s.2.2.1 ≠ [] ∧ s.2.2.2 ≠ []) →
      (steps = [] → f = l) → (∀ s ∈ steps.head?, before s = l) →
      (∀ q ∈ steps.zip (steps.tail ++ [(f, [], [], [])]), after q.1 = before q.2) →
      run (steps.map toOp) l = f ∧
        (∀ o ∈ steps.map toOp, 0 < o.1 ∧ o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 ≤ l.length - 1) ∧
        l.Perm f ∧ l.getD 0 0 = f.getD 0 0 ∧ l.getD (l.length - 1) 0 = f.getD (l.length - 1) 0
  | [], l, _, h₁, _, _ => by
    obtain rfl := h₁ rfl
    simp [run]
  | s :: rest, l, hne, _, h₂, h₃ => by
    obtain ⟨A, B, C, D⟩ := s
    have hl : A ++ B ++ C ++ D = l := h₂ _ rfl
    obtain ⟨hA, hB, hC, hD⟩ := hne _ List.mem_cons_self
    have hD' : 0 < D.length := List.length_pos_iff.2 hD
    have hA' : 0 < A.length := List.length_pos_iff.2 hA
    have hB' : 0 < B.length := List.length_pos_iff.2 hB
    have hC' : 0 < C.length := List.length_pos_iff.2 hC
    have hnext : (rest = [] → f = A ++ C ++ B ++ D) ∧
        (∀ t ∈ rest.head?, before t = A ++ C ++ B ++ D) ∧
        ∀ q ∈ rest.zip (rest.tail ++ [(f, [], [], [])]), after q.1 = before q.2 := by
      cases rest with
      | nil =>
        have := h₃ ((A, B, C, D), (f, [], [], [])) (by simp)
        refine ⟨fun _ => ?_, by simp, by simp⟩
        simpa [after, before] using this.symm
      | cons t rest' =>
        have h1 := h₃ ((A, B, C, D), t) (by simp)
        refine ⟨by simp, fun t' ht' => ?_, fun q hq => h₃ q ?_⟩
        · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht'
          subst ht'
          simpa [after] using h1.symm
        · simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons]
          right
          simpa using hq
    obtain ⟨hn₁, hn₂, hn₃⟩ := hnext
    have ih := chain_run f rest (A ++ C ++ B ++ D)
      (fun s hs => hne s (List.mem_cons_of_mem _ hs)) hn₁ hn₂ hn₃
    obtain ⟨hrun, hvalid, hperm, h0, hlast⟩ := ih
    have hlen : (A ++ C ++ B ++ D).length = l.length := by rw [← hl]; simp; omega
    have htr : transposition l A.length (A.length + B.length) (A.length + B.length + C.length) =
        A ++ C ++ B ++ D := by rw [← hl, transposition_parts]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [run, toOp, htr] using hrun
    · intro o ho
      simp only [List.map_cons, List.mem_cons] at ho
      rcases ho with rfl | ho
      · simp only [toOp]
        rw [← hl]
        simp
        omega
      · rw [← hlen]
        exact hvalid o ho
    · refine List.Perm.trans ?_ hperm
      rw [← hl]
      have h1 : (B ++ C ++ D).Perm (C ++ B ++ D) := List.perm_append_comm.append_right D
      simpa only [List.append_assoc] using h1.append_left A
    · rw [← h0, ← hl, getD_outer A B C D 0 (Or.inl hA')]
    · have key : l.getD (l.length - 1) 0 = (A ++ C ++ B ++ D).getD (l.length - 1) 0 := by
        have hidx : A.length + B.length + C.length ≤ l.length - 1 := by rw [← hl]; simp; omega
        rw [getD_outer A B C D _ (Or.inr hidx), hl]
      rw [hlen] at hlast
      rw [key]
      exact hlast

private theorem sound {i : SortingByTranspositionsInstance} {c : Witness} (h : Accepts i c) :
    WellFormed i ∧ SortingByTranspositionsFeasible i := by
  obtain ⟨π, k⟩ := i
  obtain ⟨N, f, steps⟩ := c
  obtain ⟨hN, hk, hf, hne, h₁, h₂, h₃⟩ := h
  simp only at hN hk hf hne h₁ h₂ h₃
  obtain ⟨hrun, hvalid, hperm, h0, hlast⟩ := chain_run f steps π hne h₁ h₂ h₃
  subst hf
  have hlen : π.length = N := by simpa using hperm.length_eq
  refine ⟨⟨show 2 ≤ π.length by omega, ?_, ?_, ?_⟩, steps.map toOp, by simpa using hk, hvalid,
    ?_⟩
  · rw [hlen]
    exact hperm
  · rw [h0, List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · rw [hlast, hlen, List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  · rw [hlen]
    exact hrun

-- The prefix invariant: a permutation of `0, …, N - 1` with the first `i` entries in place and
-- the last entry in place.
private def Pre (N i : ℕ) (l : List ℕ) : Prop :=
  l.Perm (List.range N) ∧ (∀ m < i, l.getD m 0 = m) ∧ l.getD (N - 1) 0 = N - 1

-- Moves with `0 < a < b < c ≤ N - 1`.
private def Valid (N : ℕ) (ops : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ o ∈ ops, 0 < o.1 ∧ o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 ≤ N - 1

private theorem step (N i : ℕ) (l : List ℕ) (hi : 1 ≤ i) (hiN : i + 1 < N) (h : Pre N i l) :
    ∃ ops, ops.length ≤ 1 ∧ Valid N ops ∧ Pre N (i + 1) (run ops l) := by
  obtain ⟨hp, hpre, hlast⟩ := h
  have hlen : l.length = N := by simpa using hp.length_eq
  have hmem : i ∈ l := hp.mem_iff.2 (List.mem_range.2 (by omega))
  have hpl : l.idxOf i < l.length := List.idxOf_lt_length_of_mem hmem
  have hlp : l[l.idxOf i] = i := List.getElem_idxOf hpl
  have hge : i ≤ l.idxOf i := by
    by_contra hlt
    have := hpre (l.idxOf i) (by omega)
    rw [List.getD_eq_getElem _ _ hpl, hlp] at this
    omega
  have hne : l.idxOf i ≠ N - 1 := by
    intro hq
    have := hlast
    rw [← hq, List.getD_eq_getElem _ _ hpl, hlp] at this
    omega
  rcases Nat.eq_or_lt_of_le hge with heq | hlt
  · refine ⟨[], by simp, fun o ho => by simp at ho, ?_⟩
    simp only [run, List.foldl_nil]
    refine ⟨hp, fun m hm => ?_, hlast⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
    · exact hpre m hm
    · subst hm
      rw [show l.getD m 0 = l.getD (l.idxOf m) 0 by rw [← heq], List.getD_eq_getElem _ _ hpl,
        hlp]
  · set p := l.idxOf i with hpdef
    have hsplit := split4 l (le_of_lt hlt) (Nat.le_succ p)
    set A := l.take i
    set B := (l.drop i).take (p - i)
    set C := (l.drop p).take (p + 1 - p)
    set D := l.drop (p + 1)
    have hA : A.length = i := by simp [A]; omega
    have hB : B.length = p - i := by simp [B]; omega
    have hC : C.length = 1 := by simp [C]; omega
    have hrun : run [(i, p, p + 1)] l = A ++ C ++ B ++ D := by
      simp only [run, List.foldl_cons, List.foldl_nil]
      have := transposition_parts A B C D
      rw [hA, hB, hC, show i + (p - i) = p by omega, ← hsplit] at this
      exact this
    have hC0 : C.getD 0 0 = i := by
      simp only [C]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
      exact hlp
    refine ⟨[(i, p, p + 1)], by simp, fun o ho => ?_, ?_, fun m hm => ?_, ?_⟩
    · obtain rfl := List.mem_singleton.1 ho
      simp only
      omega
    · rw [hrun]
      have h1 : (C ++ B ++ D).Perm (B ++ C ++ D) := List.perm_append_comm.append_right D
      have h2 : (A ++ C ++ B ++ D).Perm (A ++ B ++ C ++ D) := by
        simpa only [List.append_assoc] using h1.append_left A
      exact h2.trans (by rw [← hsplit]; exact hp)
    · rw [hrun]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
      · rw [getD_outer A B C D m (Or.inl (by omega)), ← hsplit]
        exact hpre m hm
      · subst hm
        simp only [List.append_assoc]
        rw [List.getD_append_right _ _ _ _ (by omega), show m - A.length = 0 by omega,
          List.getD_append _ _ _ _ (by omega)]
        simpa using hC0
    · rw [hrun, getD_outer A B C D (N - 1) (Or.inr (by omega)), ← hsplit]
      exact hlast

private theorem pre_last (N : ℕ) (l : List ℕ) (hN : 1 ≤ N) (h : Pre N (N - 1) l) :
    l = List.range N := by
  obtain ⟨hp, hpre, hlast⟩ := h
  have hlen : l.length = N := by simpa using hp.length_eq
  apply List.ext_getElem (by simp [hlen])
  intro m h1 h2
  have hm : m < N := by omega
  rcases Nat.lt_or_ge m (N - 1) with hlt | hge
  · have := hpre m hlt
    rw [List.getD_eq_getElem _ _ h1] at this
    simpa using this
  · have hmN : m = N - 1 := by omega
    subst hmN
    have := hlast
    rw [List.getD_eq_getElem _ _ h1] at this
    simpa using this

private theorem sort_from (N : ℕ) :
    ∀ d i (l : List ℕ), 1 ≤ i → i + d + 1 = N → Pre N i l →
      ∃ ops, ops.length ≤ d ∧ Valid N ops ∧ run ops l = List.range N := by
  intro d
  induction d with
  | zero =>
    intro i l hi hd h
    refine ⟨[], le_rfl, fun o ho => by simp at ho, ?_⟩
    have : i = N - 1 := by omega
    subst this
    simpa [run] using pre_last N l (by omega) h
  | succ d ih =>
    intro i l hi hd h
    obtain ⟨o₁, hl₁, hv₁, hp₁⟩ := step N i l hi (by omega) h
    obtain ⟨o₂, hl₂, hv₂, hr₂⟩ := ih (i + 1) (run o₁ l) (by omega) (by omega) hp₁
    refine ⟨o₁ ++ o₂, by simp; omega, fun o ho => ?_, ?_⟩
    · rcases List.mem_append.1 ho with ho | ho
      · exact hv₁ o ho
      · exact hv₂ o ho
    · simpa [run, List.foldl_append] using hr₂

-- The cuts of valid moves applied in order from `l`.
private def cutsOf : List (ℕ × ℕ × ℕ) → List ℕ → List Cut
  | [], _ => []
  | o :: os, l => (l.take o.1, (l.drop o.1).take (o.2.1 - o.1),
      (l.drop o.2.1).take (o.2.2 - o.2.1), l.drop o.2.2) ::
        cutsOf os (transposition l o.1 o.2.1 o.2.2)

private theorem cutsOf_spec : ∀ (ops : List (ℕ × ℕ × ℕ)) (l : List ℕ), Valid l.length ops →
    (cutsOf ops l).length = ops.length ∧
      (∀ s ∈ cutsOf ops l, s.1 ≠ [] ∧ s.2.1 ≠ [] ∧ s.2.2.1 ≠ [] ∧ s.2.2.2 ≠ []) ∧
      (∀ s ∈ cutsOf ops l, (before s).Perm l) ∧
      (cutsOf ops l = [] → run ops l = l) ∧ (∀ s ∈ (cutsOf ops l).head?, before s = l) ∧
      ∀ q ∈ (cutsOf ops l).zip ((cutsOf ops l).tail ++ [(run ops l, [], [], [])]),
        after q.1 = before q.2
  | [], l, _ => by simp [cutsOf, run]
  | (a, b, c) :: os, l, hv => by
    obtain ⟨ha, hab, hbc, hc⟩ := hv _ List.mem_cons_self
    simp only at ha hab hbc hc
    have hsplit := split4 l (le_of_lt hab) (Nat.le_of_lt hbc)
    set A := l.take a
    set B := (l.drop a).take (b - a)
    set C := (l.drop b).take (c - b)
    set D := l.drop c
    have hlen : l.length = A.length + B.length + C.length + D.length := by
      conv_lhs => rw [hsplit]
      simp only [List.length_append]
    have hA : A.length = a := by simp [A]; omega
    have hB : B.length = b - a := by simp [B]; omega
    have hC : C.length = c - b := by simp [C]; omega
    have hD : D.length = l.length - c := by simp [D]
    have htr : transposition l a b c = A ++ C ++ B ++ D := by
      have := transposition_parts A B C D
      rw [hA, hB, hC, show a + (b - a) = b by omega, show b + (c - b) = c by omega,
        ← hsplit] at this
      exact this
    have hperm : (A ++ C ++ B ++ D).Perm l := by
      have h1 : (C ++ B ++ D).Perm (B ++ C ++ D) := List.perm_append_comm.append_right D
      have h2 : (A ++ C ++ B ++ D).Perm (A ++ B ++ C ++ D) := by
        simpa only [List.append_assoc] using h1.append_left A
      exact h2.trans (by rw [← hsplit])
    have hlen' : (transposition l a b c).length = l.length := by rw [htr, hperm.length_eq]
    obtain ⟨ih₁, ih₂, ih₃, ih₄, ih₅, ih₆⟩ := cutsOf_spec os (transposition l a b c)
      (fun o ho => by rw [hlen']; exact hv o (List.mem_cons_of_mem _ ho))
    have hbef : before (A, B, C, D) = l := hsplit.symm
    have haft : after (A, B, C, D) = transposition l a b c := htr.symm
    have hrun : run ((a, b, c) :: os) l = run os (transposition l a b c) := rfl
    refine ⟨by simp [cutsOf, ih₁], fun s hs => ?_, fun s hs => ?_, by simp [cutsOf],
      fun s hs => ?_, fun q hq => ?_⟩
    · simp only [cutsOf, List.mem_cons] at hs
      rcases hs with rfl | hs
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> apply List.ne_nil_of_length_pos <;> simp <;> omega
      · exact ih₂ s hs
    · simp only [cutsOf, List.mem_cons] at hs
      rcases hs with rfl | hs
      · rw [hbef]
      · exact (ih₃ s hs).trans (by rw [htr]; exact hperm)
    · simp only [cutsOf, List.head?_cons, Option.mem_def, Option.some.injEq] at hs
      subst hs
      exact hbef
    · rw [hrun] at hq
      simp only [cutsOf] at hq
      cases hcs : cutsOf os (transposition l a b c) with
      | nil =>
        rw [hcs] at hq
        simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
          List.mem_singleton] at hq
        subst hq
        simp only [before, List.append_nil]
        rw [haft]
        exact (ih₄ hcs).symm
      | cons t rest =>
        rw [hcs] at hq ih₅ ih₆
        simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · simp only
          rw [haft, ih₅ t (by simp)]
        · exact ih₆ q (by simpa using hq)

private theorem exists_witness {x : List Bool} {i : SortingByTranspositionsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : SortingByTranspositionsFeasible i) :
    ∃ c : Witness, Accepts i c ∧ (bitEncode c).length ≤ 64 * (x.length + 1) ^ 3 := by
  obtain ⟨π, k⟩ := i
  obtain ⟨h2, hp, h0, hl⟩ := hw
  obtain ⟨ops₀, hk₀, hv₀, hr₀⟩ := hf
  simp only at h2 hp h0 hl hk₀ hv₀ hr₀
  set N := π.length with hN
  -- A run of at most `N - 2` moves, from the private bound.
  obtain ⟨ops₁, hk₁, hv₁, hr₁⟩ := sort_from N (N - 2) 1 π (le_refl 1) (by omega)
    ⟨hp, fun m hm => by rw [show m = 0 by omega]; exact h0, hl⟩
  have hops : ∃ ops, ops.length ≤ k ∧ ops.length ≤ N - 2 ∧ Valid N ops ∧
      run ops π = List.range N := by
    by_cases hk : k ≤ N - 2
    · exact ⟨ops₀, hk₀, by omega, hv₀, hr₀⟩
    · exact ⟨ops₁, by omega, hk₁, hv₁, hr₁⟩
  obtain ⟨ops, hlk, hlN, hv, hr⟩ := hops
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := cutsOf_spec ops π hv
  rw [hr] at c₄ c₆
  refine ⟨(N, List.range N, cutsOf ops π),
    ⟨by simp only; omega, by simp only; rw [c₁]; exact hlk, rfl, c₂,
      fun h => (c₄ h).symm ▸ rfl, c₅, c₆⟩, ?_⟩
  -- The certificate is short.
  have hNx : N ≤ x.length := Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have hlist {P : List ℕ} (hPl : P.length ≤ N) (hP : ∀ a ∈ P, a < N) :
      (bitEncode P).length ≤ N * (2 * N + 1) :=
    Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le P N hPl hP
  have hcut : ∀ s ∈ cutsOf ops π, (bitEncode s).length ≤ 7 * (N * (2 * N + 1)) + 3 := by
    intro s hs
    have hperm := (c₃ s hs).trans hp
    have hlen : (before s).length = N := hperm.length_eq.trans (by simp)
    have hmem : ∀ a ∈ before s, a < N := fun a ha => List.mem_range.1 (hperm.mem_iff.1 ha)
    obtain ⟨A, B, C, D⟩ := s
    simp only [before, List.length_append] at hlen
    simp only [before, List.mem_append] at hmem
    have eA := hlist (P := A) (by omega) fun a ha => hmem a (by simp [ha])
    have eB := hlist (P := B) (by omega) fun a ha => hmem a (by simp [ha])
    have eC := hlist (P := C) (by omega) fun a ha => hmem a (by simp [ha])
    have eD := hlist (P := D) (by omega) fun a ha => hmem a (by simp [ha])
    change (delimit (bitEncode A) ++ (delimit (bitEncode B) ++ (delimit (bitEncode C) ++
      bitEncode D))).length ≤ _
    simp only [List.length_append, length_delimit]
    omega
  have hcuts := length_encode_list_le (cutsOf ops π) _ hcut
  rw [c₁] at hcuts
  have hrange := hlist (P := List.range N) (by simp) (by simp)
  have hsize : (bitEncode N).length ≤ N := by
    change (encodeNat N).length ≤ N
    rw [BinaryNatEncoding.length_encodeNat]
    exact Nat.size_le.2 (Nat.lt_two_pow_self)
  change (delimit (bitEncode N) ++ (delimit (bitEncode (List.range N)) ++
    bitEncode (cutsOf ops π))).length ≤ _
  simp only [List.length_append, length_delimit]
  have hX : N + 1 ≤ x.length + 1 := by omega
  have hcube : (N + 1) ^ 3 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_left hX 3
  have hops' : ops.length ≤ N := by omega
  have hmul : ops.length * (2 * (7 * (N * (2 * N + 1)) + 3) + 1) ≤
      N * (2 * (7 * (N * (2 * N + 1)) + 3) + 1) := Nat.mul_le_mul_right _ hops'
  nlinarith

-- The verifier of NP membership: an instance and a certificate that decode and pass `checks`.
private def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SortingByTranspositionsInstance × Witness) (delimit q.1 ++ q.2)).isSome &&
    checks (delimit q.1 ++ q.2)

/-- **SORTING BY TRANSPOSITIONS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem sortingByTranspositions_mem_NP :
    sortingByTranspositionsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hData : PolyDecodable (SortingByTranspositionsInstance × Witness) := polyDecodable_prod
    (polyDecodable_prod hl hn) (polyDecodable_prod hn (polyDecodable_prod hl (polyDecodable_list
      (polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod hl hl))))))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hjoin := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, verifier,
    polyFromRaw (hjoin.comp (combine Bool.and (hData _ Cslib.Complexity.isPolyTime_id)
      isPolyTime_checks)) fun q => ?_, fun x => ?_⟩
  · obtain ⟨u, w⟩ := q
    have he : bitEncode (u, w) = delimit (bitEncode u) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, id_eq, verifier]
  cases hx : bitDecode (α := SortingByTranspositionsInstance) x with
  | none => simp [sortingByTranspositionsDec, verifier, hx, bitDecode_pair]
  | some i =>
    simp only [sortingByTranspositionsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := exists_witness hx hw hf
      have hd : bitDecode (α := SortingByTranspositionsInstance × Witness)
          (delimit x ++ bitEncode c) = some (i, c) := by
        simp [bitDecode_pair, hx, bitDecode_bitEncode]
      refine ⟨bitEncode c, by simpa using hlen, ?_⟩
      simp only [verifier, hd, Option.isSome_some, Bool.true_and]
      exact (checks_iff hd).mpr hc
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Witness) w with
      | none => simp [verifier, bitDecode_pair, hx, hc] at hv
      | some c =>
        have hd : bitDecode (α := SortingByTranspositionsInstance × Witness)
            (delimit x ++ w) = some (i, c) := by
          simp [bitDecode_pair, hx, hc]
        simp only [verifier, hd, Option.isSome_some, Bool.true_and] at hv
        exact sound ((checks_iff hd).mp hv)

end MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions
