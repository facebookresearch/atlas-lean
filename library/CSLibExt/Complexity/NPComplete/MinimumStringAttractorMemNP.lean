/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Finset.Card
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Flatten

/-!
# MINIMUM STRING ATTRACTOR belongs to NP

Besides the marked positions, a certificate gives a dictionary of substrings. The verifier checks
that it contains the input word and is closed under deleting a letter at either end. Thus every
substring is listed. For each nonempty entry, the verifier looks for a factorization of the input
into a prefix, that entry and a suffix, with a mark in the middle factor. Prefixes and suffixes
can themselves be sought in the dictionary. This uses only loops over framed lists and comparisons
of decoded natural numbers, even for noncanonical encodings of letters and positions.

Source:
D. Kempa and N. Prezza, "At the roots of dictionary compression: string attractors",
Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 827-840,
doi:10.1145/3188745.3188814; full version arXiv:1710.10964, Definition 3.1 (string attractor),
Section 4 (the language `ATTRACTOR`) and Theorem 4.2 (with `k = n`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

/-- An instance: the string `T` (letters are natural numbers) and the size bound `p`. -/
abbrev MinimumStringAttractorInstance := List ℕ × ℕ

/-- The substring `T[i..j]` of `T` (0-based, both ends included); it has length `j + 1 - i`
when `i ≤ j < |T|`. -/
def substring (T : List ℕ) (i j : ℕ) : List ℕ :=
  (T.drop i).take (j + 1 - i)

/-- `Γ` is a string attractor of `T` (Kempa and Prezza, Definition 3.1): a set of positions of
`T` such that every substring `T[i..j]` with `i ≤ j < |T|` has an occurrence
`T[i'..j'] = T[i..j]` with `i' ≤ j' < |T|` and some position of `Γ` in `[i', j']`; pairs with
`j ≥ |T|` are not tested. -/
def IsStringAttractor (T : List ℕ) (Γ : Finset ℕ) : Prop :=
  (∀ x ∈ Γ, x < T.length) ∧
    ∀ i j, i ≤ j → j < T.length →
      ∃ i' j', i' ≤ j' ∧ j' < T.length ∧ substring T i' j' = substring T i j ∧
        ∃ x ∈ Γ, i' ≤ x ∧ x ≤ j'

/-- `T` has a string attractor of size at most `p`. -/
def MinimumStringAttractorFeasible (i : MinimumStringAttractorInstance) : Prop :=
  ∃ Γ : Finset ℕ, IsStringAttractor i.1 Γ ∧ Γ.card ≤ i.2

open Classical in
/-- MINIMUM STRING ATTRACTOR as a decision problem over bitstrings. -/
noncomputable def minimumStringAttractorDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumStringAttractorInstance) x with
  | some i => decide (MinimumStringAttractorFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Dictionary certificates -/

private abbrev Certificate := List ℕ × List (List ℕ)

/-- A mark lies in the copy of `u` immediately following `a`. -/
private def marked (L a u : List ℕ) : Bool :=
  L.any fun x => !decide (x < a.length) && decide (x < (a ++ u).length)

private def covered (T L : List ℕ) (D : List (List ℕ)) (u : List ℕ) : Bool :=
  D.any fun a => marked L a u && D.any fun b => decide (T = a ++ u ++ b)

/-- The two deletions need not have the same result or delete the same letter. -/
private def row (T L : List ℕ) (D : List (List ℕ)) (u : List ℕ) : Bool :=
  u.isEmpty ||
    ((D.any fun v => u.any fun x => decide (u = x :: v)) &&
      (D.any fun v => u.any fun x => decide (u = v ++ [x])) && covered T L D u)

private def check (T : List ℕ) (p : ℕ) (L : List ℕ) (D : List (List ℕ)) : Bool :=
  !decide (p < L.length) && L.all (fun x => decide (x < T.length)) &&
    D.any (fun u => decide (T = u)) && D.all (row T L D)

private theorem row_iff {T L u : List ℕ} {D : List (List ℕ)} :
    row T L D u = true ↔ u = [] ∨
      ((∃ v ∈ D, ∃ x ∈ u, u = x :: v) ∧ (∃ v ∈ D, ∃ x ∈ u, u = v ++ [x])) ∧
      ∃ a ∈ D, (∃ x ∈ L, a.length ≤ x ∧ x < a.length + u.length) ∧
        ∃ b ∈ D, T = a ++ u ++ b := by
  simp [row, covered, marked, List.any_eq_true]

/-- Closing under deletion on both sides forces the dictionary to contain every factor. -/
private theorem contains_factors {T L : List ℕ} {D : List (List ℕ)}
    (hT : T ∈ D) (hr : ∀ u ∈ D, row T L D u = true) {u : List ℕ} (hu : u <:+: T) : u ∈ D := by
  obtain ⟨a, b, hab⟩ := hu
  have h : a ++ u ++ b ∈ D := hab.symm ▸ hT
  clear hab
  have hleft : u ++ b ∈ D := by
    induction a with
    | nil => simpa using h
    | cons x a ih =>
      apply ih
      rcases (row_iff.mp (hr _ h)) with he | ⟨⟨⟨v, hv, y, -, he⟩, -⟩, -⟩
      · cases he
      · have hv' : a ++ u ++ b = v := (List.cons.inj he).2
        rwa [hv']
  clear h
  induction b using List.reverseRecOn with
  | nil => simpa using hleft
  | append_singleton b x ih =>
    apply ih
    rw [← List.append_assoc] at hleft
    rcases row_iff.mp (hr _ hleft) with he | ⟨⟨-, v, hv, y, -, he⟩, -⟩
    · simp at he
    · exact (List.append_singleton_inj.mp he).1.symm ▸ hv

/-- The inclusive index convention converted to a factorization. -/
private theorem split_at_interval (T : List ℕ) {i j : ℕ} (hi : i ≤ j) (hj : j < T.length) :
    ∃ a b : List ℕ, T = a ++ substring T i j ++ b ∧ a.length = i ∧
      a.length + (substring T i j).length = j + 1 := by
  refine ⟨T.take i, (T.drop i).drop (j + 1 - i), ?_, ?_, ?_⟩
  · rw [substring, List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rw [List.length_take, min_eq_left (by omega)]
  · simp only [substring, List.length_take, List.length_drop]
    omega

private theorem read_factor {T a u b : List ℕ} (he : T = a ++ u ++ b) (hne : u ≠ []) :
    substring T a.length (a.length + u.length - 1) = u := by
  have hl : 0 < u.length := List.length_pos_iff.mpr hne
  rw [substring, he, List.append_assoc, List.drop_left,
    show a.length + u.length - 1 + 1 - a.length = u.length by omega, List.take_left]

private theorem check_sound {T L : List ℕ} {p : ℕ} {D : List (List ℕ)}
    (h : check T p L D = true) : MinimumStringAttractorFeasible (T, p) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hL⟩, u, hu, heq⟩, hr⟩ := h
  subst T
  refine ⟨L.toFinset, ⟨fun x hx => hL x (List.mem_toFinset.mp hx), ?_⟩,
    L.toFinset_card_le.trans hp⟩
  intro i j hi hj
  obtain ⟨a, b, he, ha, hl⟩ := split_at_interval u hi hj
  have hmem := contains_factors hu hr (u := substring u i j) ⟨a, b, he.symm⟩
  have hne : substring u i j ≠ [] := by
    intro hz
    rw [hz, List.length_nil] at hl
    omega
  obtain ⟨-, c, -, ⟨x, hx, hcx, hxe⟩, d, -, hd⟩ := (row_iff.mp (hr _ hmem)).resolve_left hne
  have hlen := congrArg List.length hd
  simp only [List.length_append] at hlen
  refine ⟨c.length, c.length + (substring u i j).length - 1, by omega, ?_,
    read_factor hd hne, x, List.mem_toFinset.mpr hx, hcx, by omega⟩
  change _ < u.length
  omega

/-- The complete dictionary consists of all prefixes of all suffixes. -/
private def dictionary (T : List ℕ) : List (List ℕ) := T.tails.flatMap List.inits

private theorem mem_dictionary {T u : List ℕ} : u ∈ dictionary T ↔ u <:+: T := by
  simp only [dictionary, List.mem_flatMap, List.mem_tails, List.mem_inits]
  constructor
  · rintro ⟨v, ⟨a, rfl⟩, b, rfl⟩
    exact ⟨a, b, List.append_assoc ..⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨u ++ b, ⟨a, (List.append_assoc ..).symm⟩, b, rfl⟩

private theorem check_complete {T : List ℕ} {Γ : Finset ℕ} {p : ℕ}
    (h : IsStringAttractor T Γ) (hp : Γ.card ≤ p) :
    check T p Γ.toList (dictionary T) = true := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, Finset.length_toList, Finset.mem_toList]
  refine ⟨⟨⟨hp, h.1⟩, T, mem_dictionary.mpr ⟨[], [], by simp⟩, rfl⟩, ?_⟩
  intro u hu
  rw [row_iff]
  by_cases hn : u = []
  · exact Or.inl hn
  obtain ⟨a, b, he⟩ := mem_dictionary.mp hu
  refine Or.inr ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, v, rfl⟩ := List.exists_cons_of_ne_nil hn
    exact ⟨v, mem_dictionary.mpr ⟨a ++ [x], b, by simpa [List.append_assoc] using he⟩,
      x, by simp, rfl⟩
  · refine ⟨u.dropLast, mem_dictionary.mpr ⟨a, [u.getLast hn] ++ b, ?_⟩,
      u.getLast hn, List.getLast_mem hn, (List.dropLast_append_getLast hn).symm⟩
    rw [← List.append_assoc, List.append_assoc a u.dropLast, List.dropLast_append_getLast, he]
  · have hl := congrArg List.length he
    simp only [List.length_append] at hl
    have hpos : 0 < u.length := List.length_pos_iff.mpr hn
    obtain ⟨i, j, hij, hj, hs, x, hx, hix, hxj⟩ :=
      h.2 a.length (a.length + u.length - 1) (by omega) (by omega)
    rw [read_factor he.symm hn] at hs
    obtain ⟨c, d, hd, hc, hcd⟩ := split_at_interval T hij hj
    rw [hs] at hd hcd
    refine ⟨c, mem_dictionary.mpr ⟨[], u ++ d, by simpa [List.append_assoc] using hd.symm⟩,
      ⟨x, Finset.mem_toList.mpr hx, by omega, by omega⟩, d, ?_, hd⟩
    exact mem_dictionary.mpr ⟨c ++ u, [], by simpa using hd.symm⟩

/-! ### Certificate size -/

private theorem dictionary_length (T : List ℕ) :
    (dictionary T).length ≤ (T.length + 1) ^ 2 := by
  rw [dictionary, List.length_flatMap, pow_two]
  have h := List.sum_le_length_nsmul (T.tails.map fun v => v.inits.length) (T.length + 1) (by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    rw [List.length_inits]
    exact Nat.add_le_add_right ((List.mem_tails _ _).mp hv).length_le 1)
  simpa only [List.length_map, List.length_tails, smul_eq_mul] using h

private noncomputable def bound : Polynomial ℕ :=
  open Polynomial in
  C 2 * (X * (C 2 * X + 1)) + 1 + (X + 1) ^ 2 * (C 6 * X + 1)

private theorem certificate_length {x : List Bool} {T : List ℕ} {p : ℕ} {Γ : Finset ℕ}
    (hx : bitDecode x = some (T, p)) (h : IsStringAttractor T Γ) :
    (bitEncode (Γ.toList, dictionary T)).length ≤ bound.eval x.length := by
  have hn := decoded_fst_list_length_le hx
  have hΓ : Γ ⊆ Finset.range T.length := fun i hi => Finset.mem_range.mpr (h.1 i hi)
  have hc : Γ.card ≤ T.length := by simpa using Finset.card_le_card hΓ
  have hm := bounded_nat_list_encode_length_le Γ.toList x.length
    (by rw [Finset.length_toList]; exact hc.trans hn)
    (fun i hi => (h.1 i (Finset.mem_toList.mp hi)).trans_le hn)
  have ht : (bitEncode T).length ≤ 3 * x.length := by
    obtain ⟨q, r, rfl, hq, -⟩ := decoded_pair_parts hx
    have := decoded_list_nat_encode_length_le hq
    rw [List.length_append, length_delimit]
    omega
  have hd : (bitEncode (dictionary T)).length ≤ (x.length + 1) ^ 2 * (6 * x.length + 1) := by
    change (((dictionary T).map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (6 * x.length + 1) ?_).trans ?_
    · intro n hn'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      have hs := (mem_dictionary.mp hu).sublist
      have : (bitEncode u).length ≤ (bitEncode T).length :=
        ((hs.map bitEncode).map delimit).flatten.length_le
      rw [length_delimit]
      omega
    · simp only [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((dictionary_length T).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2))
  change (delimit (bitEncode Γ.toList) ++ bitEncode (dictionary T)).length ≤ _
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, List.length_append, length_delimit]
  omega

/-! ### Framed words -/

private abbrev Bits := List Bool

private theorem decode_concat {a b : Bits} {u v : List ℕ}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    bitDecode (a ++ b) = some (u ++ v) := by
  obtain ⟨as, has, hau⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨bs, hbs, hbv⟩ := Option.bind_eq_some_iff.mp hb
  have h : a ++ b = ((as ++ bs).map delimit).flatten := by
    rw [blocks_decode_sound has, blocks_decode_sound hbs, List.map_append, List.flatten_append]
  change (undelimitBlocks (a ++ b)).bind (List.mapM bitDecode) = _
  rw [h, undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append
    (List.mapM_eq_some_iff_forall₂.mp hau) (List.mapM_eq_some_iff_forall₂.mp hbv))

/-- Compare letters by value, not by equality of their possibly padded payloads. -/
private def wordEq (u v : Bits) : Bool :=
  all2 (fun _ x y => decide (decodeNat x = decodeNat y)) [] u v

private theorem wordEq_decode {a b : Bits} {u v : List ℕ}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    wordEq a b = decide (u = v) := by
  unfold wordEq
  rw [all2_decode (Q := fun x y => decide (x = y)) ha hb (fun _ _ _ _ hx hy => by
    simp only [Option.some.inj hx, Option.some.inj hy])]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simpa only [List.all_eq_true, Prod.forall, decide_eq_true_eq, List.forall₂_eq_eq_eq] using
    (List.forall₂_iff_zip (R := Eq) (l₁ := u) (l₂ := v)).symm

private theorem polyWordEq {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => wordEq (a s) (b s) := by
  unfold wordEq
  exact polyAll2 (polyNatEq (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) (polyConst []) ha hb

/-! ### The raw verifier -/

private def pack (a b : Bits) : Bits := delimit a ++ b

/-- On context `(u, v)` and letter `x`, test `u = x :: v` or `u = v ++ [x]`, respectively. -/
private def extension (front : Bool) (c x : Bits) : Bool :=
  wordEq (firstFrame c) (if front then delimit x ++ afterFrame c else afterFrame c ++ delimit x)

private def deletion (front : Bool) (u v : Bits) : Bool :=
  anyF (extension front) (pack u v) u

/-- The context contains the prefix before the occurrence and the prefix up to its end. -/
private def inside (c x : Bits) : Bool := !frameLt x (firstFrame c) && frameLt x (afterFrame c)

private def finish (c b : Bits) : Bool := wordEq (firstFrame c) (afterFrame c ++ b)

/-- Context `(u, T, L, D)` and candidate prefix `a`. -/
private def occurrence (c a : Bits) : Bool :=
  let au := a ++ firstFrame c
  let rest := afterFrame c
  anyF inside (pack a au) (firstFrame (afterFrame rest)) &&
    anyF finish (pack (firstFrame rest) au) (afterFrame (afterFrame rest))

/-- Context `(T, L, D)` and dictionary entry `u`. -/
private def rowRaw (c u : Bits) : Bool :=
  let D := afterFrame (afterFrame c)
  wordEq u [] || (anyF (deletion true) u D && anyF (deletion false) u D &&
    anyF occurrence (pack u c) D)

private def checkRaw (T p L D : Bits) : Bool :=
  !frameLt p L && allF (fun t x => frameLt x t) T L && anyF wordEq T D &&
    allF rowRaw (pack T (pack L D)) D

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := MinimumStringAttractorInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw (firstFrame q.1) (afterFrame q.1) (firstFrame q.2) (afterFrame q.2)

/-! ### Decoding the verifier -/

private theorem deletion_decode (front : Bool) {u v : Bits} {U V : List ℕ}
    (hu : bitDecode u = some U) (hv : bitDecode v = some V) :
    deletion front u v = U.any fun x => decide (U = if front then x :: V else V ++ [x]) := by
  refine anyF_decode hu fun x n hx => ?_
  have hs : bitDecode (delimit x) = some [n] := by
    rw [← List.append_nil (delimit x), decode_list_delimit, hx]
    rfl
  simp only [extension, pack, firstFrame_delimit, afterFrame_delimit]
  cases front
  · exact wordEq_decode hu (decode_concat hv hs)
  · exact wordEq_decode hu (decode_concat hs hv)

private theorem occurrence_decode {u t l d a : Bits} {U T L A : List ℕ} {D : List (List ℕ)}
    (hu : bitDecode u = some U) (ht : bitDecode t = some T) (hl : bitDecode l = some L)
    (hd : bitDecode d = some D) (ha : bitDecode a = some A) :
    occurrence (pack u (pack t (pack l d))) a =
      (marked L A U && D.any fun B => decide (T = A ++ U ++ B)) := by
  simp only [occurrence, pack, firstFrame_delimit, afterFrame_delimit, marked]
  have hau := decode_concat ha hu
  congr 1
  · refine anyF_decode hl fun x n hx => ?_
    simp only [inside, firstFrame_delimit, afterFrame_delimit, frameLt_decode ha,
      frameLt_decode hau, Option.some.inj hx]
  · refine anyF_decode hd fun b B hb => ?_
    simp only [finish, firstFrame_delimit, afterFrame_delimit]
    exact wordEq_decode ht (decode_concat hau hb)

private theorem rowRaw_decode {t l d u : Bits} {T L U : List ℕ} {D : List (List ℕ)}
    (ht : bitDecode t = some T) (hl : bitDecode l = some L) (hd : bitDecode d = some D)
    (hu : bitDecode u = some U) : rowRaw (pack t (pack l d)) u = row T L D U := by
  have hempty : wordEq u [] = U.isEmpty := by
    rw [wordEq_decode hu (show bitDecode [] = some ([] : List ℕ) from rfl)]
    cases U <;> rfl
  have hdel (f : Bool) := anyF_decode (P := deletion f) (c := u) hd
    (fun _ _ hv => deletion_decode f hu hv)
  have hocc : anyF occurrence (pack u (pack t (pack l d))) d = covered T L D U :=
    anyF_decode hd fun _ _ ha => occurrence_decode hu ht hl hd ha
  unfold pack at hocc
  simp only [rowRaw, row, pack, afterFrame_delimit, hempty, hdel, Bool.false_eq_true,
    ↓reduceIte, hocc]

private theorem verify_decode {x w : Bits} {T L : List ℕ} {p : ℕ} {D : List (List ℕ)}
    (hx : bitDecode x = some (T, p)) (hw : bitDecode w = some (L, D)) :
    verify (x, w) = check T p L D := by
  obtain ⟨ht, hp⟩ := decode_pair_fields hx
  obtain ⟨hl, hd⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, check,
    frameLt_decode hl, Option.some.inj hp]
  have hm : allF (fun t x => frameLt x t) (firstFrame x) (firstFrame w) =
      L.all fun i => decide (i < T.length) := by
    refine allF_decode hl fun i n hi => ?_
    rw [frameLt_decode ht, Option.some.inj hi]
  rw [hm, anyF_decode hd (fun _ _ hu => wordEq_decode ht hu),
    allF_decode hd (fun _ _ hu => rowRaw_decode ht hl hd hu)]

/-! ### Polynomial time -/

private theorem polyDeletion (front : Bool) :
    IsPolyTime fun s => deletion front (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have he : IsPolyTime fun s => extension front (firstFrame s) (afterFrame s) := by
    cases front
    · exact polyWordEq (hF.comp hF) (polyAppend (hF.comp hA) (hA.comp polyDelimit))
    · exact polyWordEq (hF.comp hF) (polyPack hA (hF.comp hA))
  exact polyAnyF he (polyPack hF hA) hF

private theorem polyOccurrence :
    IsPolyTime fun s => occurrence (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hi : IsPolyTime fun s => inside (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyFrameLt hA (hF.comp hF))) (polyFrameLt hA (hF.comp hA))
  have hf : IsPolyTime fun s => finish (firstFrame s) (afterFrame s) :=
    polyWordEq (hF.comp hF) (polyAppend (hF.comp hA) hA)
  have hau := polyAppend hA (hF.comp hF)
  have hr := hF.comp hA
  exact combine Bool.and (polyAnyF hi (polyPack hA hau) ((hr.comp hA).comp hF))
    (polyAnyF hf (polyPack (hr.comp hF) hau) ((hr.comp hA).comp hA))

private theorem polyRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := (hF.comp hA).comp hA
  exact combine Bool.or (polyWordEq hA (polyConst []))
    (combine Bool.and (combine Bool.and (polyAnyF (polyDeletion true) hA hD)
      (polyAnyF (polyDeletion false) hA hD)) (polyAnyF polyOccurrence (polyPack hA hF) hD))

private theorem polyCheckRaw {t p l d : Bits → Bits} (ht : IsPolyTime t) (hp : IsPolyTime p)
    (hl : IsPolyTime l) (hd : IsPolyTime d) :
    IsPolyTime fun s => checkRaw (t s) (p s) (l s) (d s) := by
  have hmarks := polyAllF (P := fun t x => frameLt x t)
    (polyFrameLt polyAfterFrame polyFirstFrame) ht hl
  have hmem := polyAnyF (P := wordEq) (polyWordEq polyFirstFrame polyAfterFrame) ht hd
  exact combine Bool.and (combine Bool.and
    (combine Bool.and (polyNotB (polyFrameLt hp hl)) hmarks) hmem)
    (polyAllF polyRow (polyPack ht (polyPack hl hd)) hd)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hword := polyDecodable_list polyDecodable_nat
  have hi := polyDecodable_prod hword polyDecodable_nat
  have hc := polyDecodable_prod hword (polyDecodable_list hword)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheckRaw (hx.comp polyFirstFrame) (hx.comp polyAfterFrame)
      (hw.comp polyFirstFrame) (hw.comp polyAfterFrame))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **MINIMUM STRING ATTRACTOR belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumStringAttractor_mem_NP :
    minimumStringAttractorDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumStringAttractorInstance) x with
  | none => simp [minimumStringAttractorDec, hx, verify]
  | some i =>
    obtain ⟨T, p⟩ := i
    simp only [minimumStringAttractorDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨Γ, hΓ, hp⟩
      refine ⟨bitEncode (Γ.toList, dictionary T), certificate_length hx hΓ, ?_⟩
      rw [verify_decode hx (bitDecode_bitEncode _)]
      exact check_complete hΓ hp
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨L, D⟩ := c
        rw [verify_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor
