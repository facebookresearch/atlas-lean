/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedKDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MINIMUM BROADCAST TIME for fixed K belongs to NP

After a sparse GRAPH COLORING certificate for `(n, E, n)` to check the graph, the witness
lists the senders and receivers of each round in parallel. The verifier appends the receivers
to the informed list. Checking that the final list has `n` distinct entries below `n` checks
coverage, the base set, and freshness of all receivers at once. In particular the verifier
never enumerates `Fin n` from a binary vertex count.

Each round uses at most twice as many vertex pairs as there are input edges, since its distinct
senders occur among the listed endpoints. The time proof composes one polynomial-time check per
round, using that the number of rounds is fixed independently of the input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK

open MinimumBroadcastTime
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap FrameCount
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The combinatorics of one round -/

private def informed (n : ℕ) (A : List ℕ) : Set (Fin n) := {v | v.val ∈ A}

private def Valid (n : ℕ) (A : List ℕ) : Prop := A.Nodup ∧ ∀ a ∈ A, a < n

private theorem full_iff {n : ℕ} {A : List ℕ} (h : Valid n A) :
    informed n A = Set.univ ↔ A.length = n := by
  have hs : A.toFinset ⊆ Finset.range n := fun a ha =>
    Finset.mem_range.mpr (h.2 a (List.mem_toFinset.mp ha))
  have hc := List.toFinset_card_of_nodup h.1
  constructor
  · intro he
    have hr : Finset.range n ⊆ A.toFinset := by
      intro a ha
      have hv : (⟨a, Finset.mem_range.mp ha⟩ : Fin n) ∈ informed n A := by rw [he]; trivial
      exact List.mem_toFinset.mpr hv
    rw [← hc, Finset.Subset.antisymm hs hr, Finset.card_range]
  · intro hl
    have he := Finset.eq_of_subset_of_card_le hs (by rw [hc, hl, Finset.card_range])
    refine Set.eq_univ_of_forall fun v => List.mem_toFinset.mp ?_
    rw [he]
    exact Finset.mem_range.mpr v.isLt

/-- Both columns have the same length; senders are distinct and informed. Freshness
and distinctness of receivers are checked by `Valid` on the extended list. -/
private def Calls (E : List (ℕ × ℕ)) (A U W : List ℕ) : Prop :=
  U.Nodup ∧ U ⊆ A ∧ U.length = W.length ∧
    ∀ p ∈ U.zip W, p ∈ E ∨ (p.2, p.1) ∈ E

private theorem calls_sound {i : MinimumBroadcastTimeInstance} {A U W : List ℕ}
    (h : Calls i.2.1 A U W) (hv : Valid i.1 (A ++ W)) :
    ∃ F, BroadcastStep i (informed i.1 A) F (informed i.1 (A ++ W)) := by
  obtain ⟨hu, hs, hl, he⟩ := h
  obtain ⟨-, hw, hd⟩ := List.nodup_append.mp hv.1
  have left : ((U.zip W).map Prod.fst).Nodup := (List.map_fst_zip hl.le).symm ▸ hu
  have right : ((U.zip W).map Prod.snd).Nodup := (List.map_snd_zip hl.ge).symm ▸ hw
  let F : Set (Sym2 (Fin i.1)) := {e | ∃ a b : Fin i.1, (a.val, b.val) ∈ U.zip W ∧ e = s(a, b)}
  have ends {a b : Fin i.1} (hp : (a.val, b.val) ∈ U.zip W) :
      a ∈ informed i.1 A ∧ b ∉ informed i.1 A := by
    obtain ⟨ha, hb⟩ := List.of_mem_zip hp
    exact ⟨hs ha, fun hba => hd _ hba _ hb rfl⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, b, hp, rfl⟩
    exact ⟨fun hab : a = b => (ends hp).2 (hab ▸ (ends hp).1), he _ hp⟩
  · rintro _ ⟨a, b, hp, rfl⟩
    exact ⟨a, b, rfl, ends hp⟩
  · rintro _ ⟨a, b, hp, rfl⟩ _ ⟨c, d, hq, rfl⟩ hne x hx hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · have eq := List.inj_on_of_nodup_map left hp hq rfl
      exact hne (Sym2.eq_iff.mpr (.inl ⟨rfl, Fin.ext (congrArg Prod.snd eq)⟩))
    · exact (ends hq).2 (ends hp).1
    · exact (ends hp).2 (ends hq).1
    · have eq := List.inj_on_of_nodup_map right hp hq rfl
      exact hne (Sym2.eq_iff.mpr (.inl ⟨Fin.ext (congrArg Prod.fst eq), rfl⟩))
  · ext v
    change v.val ∈ A ++ W ↔ v.val ∈ A ∨ ∃ u, s(u, v) ∈ F
    rw [List.mem_append]
    constructor
    · rintro (ha | hw')
      · exact Or.inl ha
      · rw [← List.map_snd_zip hl.ge] at hw'
        obtain ⟨⟨a, b⟩, hp, hb⟩ := List.mem_map.mp hw'
        change b = v.val at hb
        subst b
        have ha := hv.2 a (List.mem_append_left _ (hs (List.of_mem_zip hp).1))
        exact Or.inr ⟨⟨a, ha⟩, ⟨a, ha⟩, v, hp, rfl⟩
    · rintro (ha | ⟨u, a, b, hp, eq⟩)
      · exact Or.inl ha
      rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (List.of_mem_zip hp).2
      · exact Or.inl (ends hp).1

private theorem calls_complete {i : MinimumBroadcastTimeInstance} {A : List ℕ}
    {F : Set (Sym2 (Fin i.1))} {B : Set (Fin i.1)} (ha : Valid i.1 A)
    (h : BroadcastStep i (informed i.1 A) F B) :
    ∃ U W, Calls i.2.1 A U W ∧ Valid i.1 (A ++ W) ∧ informed i.1 (A ++ W) = B := by
  classical
  obtain ⟨hsub, hone, hdis, rfl⟩ := h
  let D : Set (Fin i.1 × Fin i.1) := {p | s(p.1, p.2) ∈ F ∧ p.1.val ∈ A ∧ p.2.val ∉ A}
  let L := D.toFinset.toList
  have mem (p) : p ∈ L ↔ s(p.1, p.2) ∈ F ∧ p.1.val ∈ A ∧ p.2.val ∉ A := by
    simp [L, D]
  have uniq {p q} (hp : p ∈ L) (hq : q ∈ L) (he : p.1 = q.1 ∨ p.2 = q.2) : p = q := by
    obtain ⟨hp', hi, -⟩ := (mem p).mp hp
    obtain ⟨hq', -, hj⟩ := (mem q).mp hq
    have eq : s(p.1, p.2) = s(q.1, q.2) := by
      by_contra hn
      rcases he with e | e
      · exact hdis _ hp' _ hq' hn _ (Sym2.mem_mk_left _ _) (Sym2.mem_iff.mpr (.inl e))
      · exact hdis _ hp' _ hq' hn _ (Sym2.mem_mk_right _ _) (Sym2.mem_iff.mpr (.inr e))
    rcases Sym2.eq_iff.mp eq with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    · exact Prod.ext h₁ h₂
    · exact absurd (h₁ ▸ hi) hj
  let U := L.map fun p => p.1.val
  let W := L.map fun p => p.2.val
  have nd : L.Nodup := Finset.nodup_toList _
  have hu : U.Nodup := nd.map_on fun _ hp _ hq e => uniq hp hq (.inl (Fin.ext e))
  have hw : W.Nodup := nd.map_on fun _ hp _ hq e => uniq hp hq (.inr (Fin.ext e))
  refine ⟨U, W, ⟨hu, ?_, by simp [U, W], ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro a h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact ((mem p).mp hp).2.1
  · unfold U W
    rw [List.zip_map']
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    exact (SimpleGraph.mem_edgeSet _ |>.mp (hsub ((mem p).mp hp).1)).2
  · refine List.nodup_append.mpr ⟨ha.1, hw, fun a h b hb => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    exact fun e => ((mem p).mp hp).2.2 (e ▸ h)
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact ha.2 _ h
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    exact p.2.isLt
  · ext v
    change v.val ∈ A ++ W ↔ v.val ∈ A ∨ ∃ u, s(u, v) ∈ F
    rw [List.mem_append]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      obtain ⟨p, hp, he⟩ := List.mem_map.mp h
      exact Or.inr ⟨p.1, by rw [← Fin.ext he]; exact ((mem p).mp hp).1⟩
    · rintro (h | ⟨u, hu⟩)
      · exact Or.inl h
      obtain ⟨a, b, he, hi, hj⟩ := hone _ hu
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (List.mem_map.mpr ⟨(u, v), (mem _).mpr ⟨hu, hi, hj⟩, rfl⟩)
      · exact Or.inl hi

/-! ### Suffixes of a broadcast -/

private def Rounds (i : MinimumBroadcastTimeInstance) (k : ℕ) (S : Set (Fin i.1)) : Prop :=
  ∃ (V : ℕ → Set (Fin i.1)) (E : ℕ → Set (Sym2 (Fin i.1))),
    V 0 = S ∧ V k = Set.univ ∧ ∀ j, 1 ≤ j → j ≤ k → BroadcastStep i (V (j - 1)) (E j) (V j)

private theorem rounds_zero {i : MinimumBroadcastTimeInstance} {S : Set (Fin i.1)} :
    Rounds i 0 S ↔ S = Set.univ := by
  constructor
  · rintro ⟨_, _, h, h', -⟩
    exact h.symm.trans h'
  · exact fun h => ⟨fun _ => S, fun _ => ∅, rfl, h, fun _ hj hk => by omega⟩

private theorem rounds_succ {i : MinimumBroadcastTimeInstance} {k : ℕ} {S : Set (Fin i.1)} :
    Rounds i (k + 1) S ↔ ∃ F B, BroadcastStep i S F B ∧ Rounds i k B := by
  constructor
  · rintro ⟨V, E, rfl, hv, h⟩
    refine ⟨E 1, V 1, h 1 le_rfl (by omega), fun j => V (j + 1), fun j => E (j + 1),
      rfl, hv, fun j hj hk => ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hj]
    exact h (j + 1) (by omega) (by omega)
  · rintro ⟨F, B, hs, V, E, rfl, hv, h⟩
    refine ⟨fun j => Nat.casesOn j S V, fun j => if j = 1 then F else E (j - 1),
      rfl, hv, fun j hj hk => ?_⟩
    match j with
    | 0 => omega
    | 1 => exact hs
    | j + 2 => exact h (j + 1) (by omega) (by omega)

/-! ### Reading lists on the raw input -/

private theorem decode_join {a w : List Bool} {A W : List ℕ}
    (ha : bitDecode a = some A) (hw : bitDecode w = some W) :
    bitDecode (a ++ w) = some (A ++ W) := by
  rw [decode_list_nat] at ha hw ⊢
  obtain ⟨as, h₁, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨ws, h₂, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [blocks_decode_sound h₁, blocks_decode_sound h₂, ← List.flatten_append, ← List.map_append,
    undelimitBlocks_flatten_delimit, Option.map_some, List.map_append]

-- One bit of state records whether the most recent bit was zero. A noncanonical
-- payload ending in zero needs one more bit before comparing multiplicities.
private def canonical := frameMap (fun (_ : Bool) b => (!b, [b]))
  (fun lastZero => if lastZero then [true] else []) false

private theorem canonical_eq {a : List Bool} {A : List ℕ} (ha : bitDecode a = some A) :
    canonical a = bitEncode A := by
  rw [decode_list_nat] at ha
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [canonical, blocks_decode_sound hp, frameMap_frames, encode_decoded_nat_blocks]
  congr 2
  funext p
  congr 1
  have aux (l : List Bool) (z : Bool) :
      scan (fun (_ : Bool) b => (!b, [b])) (fun q => if q then [true] else []) z l =
        if l.getLast?.getD (!z) = false then l ++ [true] else l := by
    induction l generalizing z with
    | nil => cases z <;> rfl
    | cons b l ih =>
      rw [scan, ih]
      cases l <;> simp [List.getLast?_cons, apply_ite (List.cons b)]
  rw [aux, normalizeNat]
  cases p.getLast? <;> simp

private def distinct (a : List Bool) : Bool := countCheck false (canonical a) [false, false]

private theorem distinct_iff {a : List Bool} {A : List ℕ} (ha : bitDecode a = some A) :
    distinct a = true ↔ A.Nodup := by
  rw [distinct, canonical_eq ha, countCheck]
  change (match undelimitBlocks ((A.map encodeNat).map delimit).flatten with
    | none => false
    | some ss => ss.all fun s => decide (2 ≤ ss.count s) == false) = true ↔ _
  have inj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [undelimitBlocks_flatten_delimit, ← List.nodup_map_iff inj, List.nodup_iff_count_eq_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not]
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  have := List.count_pos_iff.mpr hv
  omega

private def fromInformed (a u : List Bool) : Bool :=
  anyF (fun x y => decide (decodeNat x = decodeNat y)) u a

private def sameEdge (p e : List Bool) : Bool :=
  let u := decodeNat (firstFrame p)
  let v := decodeNat (afterFrame p)
  let x := decodeNat (firstFrame e)
  let y := decodeNat (afterFrame e)
  decide (u = x ∧ v = y ∨ v = x ∧ u = y)

private def linked (e u w : List Bool) : Bool := anyF sameEdge (delimit u ++ w) e

private def checkCalls (e a u w : List Bool) : Bool :=
  distinct u && allF fromInformed a u && all2 linked e u w

private theorem checkCalls_iff {e a u w : List Bool} {E : List (ℕ × ℕ)} {A U W : List ℕ}
    (he : bitDecode e = some E) (ha : bitDecode a = some A)
    (hu : bitDecode u = some U) (hw : bitDecode w = some W) :
    checkCalls e a u w = true ↔ Calls E A U W := by
  have hs : allF fromInformed a u = U.all fun x => A.any fun y => decide (x = y) := by
    refine allF_decode hu fun b x hb => ?_
    exact anyF_decode ha fun c y hc => by
      rw [(Option.some.inj hb : decodeNat b = x), (Option.some.inj hc : decodeNat c = y)]
  have hl : all2 linked e u w = (decide (U.length = W.length) &&
      (U.zip W).all fun p => E.any fun q => decide (p = q ∨ (p.2, p.1) = q)) := by
    refine all2_decode (Q := fun x y => E.any fun q => decide ((x, y) = q ∨ (y, x) = q))
      hu hw fun b c x y hb hc => ?_
    refine anyF_decode he fun d q hd => ?_
    obtain ⟨m, n⟩ := q
    obtain ⟨hm, hn⟩ := decode_pair_fields hd
    simp only [sameEdge, firstFrame_delimit, afterFrame_delimit, Option.some.inj hb,
      Option.some.inj hc, Option.some.inj hm, Option.some.inj hn, Prod.mk.injEq]
  simp only [checkCalls, hs, hl, Bool.and_eq_true, distinct_iff hu, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, Calls, List.subset_def, and_assoc]
  simp [and_or_left, exists_or]

/-! ### Checking a fixed number of rounds -/

private def finish (n a : List Bool) : Bool :=
  distinct a && allF (fun m x => decide (decodeNat x < decodeNat m)) n a && frameCountEq n a

private def check (n e : List Bool) : ℕ → List Bool → List Bool → Bool
  | 0, a, _ => finish n a
  | k + 1, a, c =>
    let u := firstFrame c
    let w := firstFrame (afterFrame c)
    (bitDecode (α := List ℕ) u).isSome && (bitDecode (α := List ℕ) w).isSome &&
      checkCalls e a u w && check n e k (a ++ w) (afterFrame (afterFrame c))

private theorem finish_iff {n a : List Bool} {A : List ℕ} (ha : bitDecode a = some A) :
    finish n a = true ↔ Valid (decodeNat n) A ∧ A.length = decodeNat n := by
  rw [finish, allF_decode ha (Q := fun v => decide (v < decodeNat n))
    (fun b v hb => by rw [(Option.some.inj hb : decodeNat b = v)]), frameCountEq_decode ha]
  simp only [Bool.and_eq_true, distinct_iff ha, List.all_eq_true, decide_eq_true_eq, Valid]

private theorem check_sound {i : MinimumBroadcastTimeInstance} {n e a c : List Bool}
    {k : ℕ} {A : List ℕ} (hn : decodeNat n = i.1) (he : bitDecode e = some i.2.1)
    (ha : bitDecode a = some A) (hc : check n e k a c = true) :
    Valid i.1 A ∧ Rounds i k (informed i.1 A) := by
  induction k generalizing a A c with
  | zero =>
    rw [check, finish_iff ha, hn] at hc
    exact ⟨hc.1, rounds_zero.mpr ((full_iff hc.1).mpr hc.2)⟩
  | succ k ih =>
    simp only [check, Bool.and_eq_true, Option.isSome_iff_exists] at hc
    obtain ⟨⟨⟨⟨U, hu⟩, ⟨W, hw⟩⟩, hcalls⟩, ht⟩ := hc
    obtain ⟨hv, hr⟩ := ih (decode_join ha hw) ht
    obtain ⟨F, hf⟩ := calls_sound (i := i) ((checkCalls_iff he ha hu hw).mp hcalls) hv
    exact ⟨⟨(List.nodup_append.mp hv.1).1, fun v h => hv.2 v (List.mem_append_left _ h)⟩,
      rounds_succ.mpr ⟨F, _, hf, hr⟩⟩

private theorem calls_length {E : List (ℕ × ℕ)} {n : ℕ} {A U W : List ℕ}
    (hc : Calls E A U W) (hv : Valid n (A ++ W)) :
    (delimit (bitEncode U)).length + (delimit (bitEncode W)).length ≤
      8 * E.length * (2 * n.size + 1) + 2 := by
  obtain ⟨hu, hs, hl, he⟩ := hc
  have hsub : U ⊆ E.map Prod.fst ++ E.map Prod.snd := by
    intro v h
    rw [← List.map_fst_zip hl.le] at h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    rcases he p hp with h | h
    · exact List.mem_append_left _ (List.mem_map_of_mem h)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)
  have hlen := (hu.subperm hsub).length_le
  rw [List.length_append, List.length_map, List.length_map] at hlen
  have bound := Nat.mul_le_mul_right (2 * n.size + 1) hlen
  have h₁ := list_nat_encode_length_le U n.size fun v h =>
    Nat.size_le_size (hv.2 v (List.mem_append_left _ (hs h))).le
  have h₂ := list_nat_encode_length_le W n.size fun v h =>
    Nat.size_le_size (hv.2 v (List.mem_append_right _ h)).le
  rw [← hl] at h₂
  rw [length_delimit, length_delimit]
  linarith

private theorem check_complete {i : MinimumBroadcastTimeInstance} {n e a : List Bool}
    {k : ℕ} {A : List ℕ} (hn : decodeNat n = i.1) (he : bitDecode e = some i.2.1)
    (ha : bitDecode a = some A) (hv : Valid i.1 A) (hr : Rounds i k (informed i.1 A)) :
    ∃ c, c.length ≤ k * (8 * i.2.1.length * (2 * i.1.size + 1) + 2) ∧ check n e k a c = true := by
  induction k generalizing a A with
  | zero =>
    refine ⟨[], Nat.zero_le _, ?_⟩
    rw [check, finish_iff ha, hn]
    exact ⟨hv, (full_iff hv).mp (rounds_zero.mp hr)⟩
  | succ k ih =>
    obtain ⟨F, B, hstep, hrest⟩ := rounds_succ.mp hr
    obtain ⟨U, W, hcalls, hv', rfl⟩ := calls_complete hv hstep
    have hu := bitDecode_bitEncode U
    have hw := bitDecode_bitEncode W
    obtain ⟨c, hlen, hc⟩ := ih (decode_join ha hw) hv' hrest
    refine ⟨delimit (bitEncode U) ++ (delimit (bitEncode W) ++ c), ?_, ?_⟩
    · rw [List.length_append, List.length_append, Nat.succ_mul]
      have := calls_length hcalls hv'
      omega
    · simp only [check, firstFrame_delimit, afterFrame_delimit, hu, hw, Option.isSome_some,
        (checkCalls_iff he ha hu hw).mpr hcalls, hc, Bool.and_true]

/-! ### Polynomial time -/

private theorem polyDistinct {a : List Bool → List Bool} (ha : IsPolyTime a) :
    IsPolyTime fun s => distinct (a s) :=
  (polyPair (ha.comp (polyFrameMap _ _ _)) (polyConst [false, false])).comp
    (isPolyTime_countCheck false)

private theorem polyCheckCalls {e a u w : List Bool → List Bool} (he : IsPolyTime e)
    (ha : IsPolyTime a) (hu : IsPolyTime u) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkCalls (e s) (a s) (u s) (w s) := by
  have hf := polyFirstFrame
  have ht := polyAfterFrame
  have hfrom : IsPolyTime fun s => fromInformed (firstFrame s) (afterFrame s) :=
    polyAnyF (P := fun x y => decide (decodeNat x = decodeNat y)) (polyNatEq hf ht) ht hf
  have hsame : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) := by
    simp only [sameEdge, Bool.decide_or, Bool.decide_and]
    exact combine Bool.or
      (combine Bool.and (polyNatEq (hf.comp hf) (ht.comp hf)) (polyNatEq (hf.comp ht) (ht.comp ht)))
      (combine Bool.and (polyNatEq (hf.comp ht) (ht.comp hf)) (polyNatEq (hf.comp hf) (ht.comp ht)))
  have hlink : IsPolyTime fun s =>
      linked (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAnyF hsame (polyPack (ht.comp hf) (ht.comp ht)) hf
  exact combine Bool.and (combine Bool.and (polyDistinct hu) (polyAllF hfrom ha hu))
    (polyAll2 hlink he hu hw)

private theorem polyCheck (k : ℕ) {n e a c : List Bool → List Bool} (hn : IsPolyTime n)
    (he : IsPolyTime e) (ha : IsPolyTime a) (hc : IsPolyTime c) :
    IsPolyTime fun s => check (n s) (e s) k (a s) (c s) := by
  induction k generalizing a c with
  | zero =>
    exact combine Bool.and (combine Bool.and (polyDistinct ha)
      (polyAllF (P := fun m v => decide (decodeNat v < decodeNat m))
        (polyNatLt polyAfterFrame polyFirstFrame) hn ha)) (polyFrameCountEq hn ha)
  | succ k ih =>
    have hu := hc.comp polyFirstFrame
    have hw := (hc.comp polyAfterFrame).comp polyFirstFrame
    have hd := polyDecodable_list polyDecodable_nat
    exact combine Bool.and (combine Bool.and (combine Bool.and (hd _ hu) (hd _ hw))
      (polyCheckCalls he ha hu hw))
      (ih (polyAppend ha hw) ((hc.comp polyAfterFrame).comp polyAfterFrame))

/-! ### Combining with the graph check -/

open GraphColoring.Verification (gcCheck)

private def verify (k : ℕ) (q : List Bool × List Bool) : Bool :=
  let n := firstFrame q.1
  let e := firstFrame (afterFrame q.1)
  (bitDecode (α := MinimumBroadcastTimeFixedKInstance) q.1).isSome &&
    gcCheck (delimit n ++ (delimit e ++ n)) (firstFrame q.2) &&
    check n e k (afterFrame (afterFrame q.1)) (afterFrame q.2)

private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  have hd : PolyDecodable MinimumBroadcastTimeFixedKInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_list polyDecodable_nat))
  have hb : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hb
  have hy := polyAfterFrame.comp hb
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hg := (polyPair (polyPack hn (polyPack he hn)) (hy.comp polyFirstFrame)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hc := polyCheck k hn he ((hx.comp polyAfterFrame).comp polyAfterFrame)
    (hy.comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hd _ hx) hg) hc) ?_
  rintro ⟨x, y⟩
  have hxy : bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [hxy, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem short_certificate {x : List Bool} {n k : ℕ} {E : List (ℕ × ℕ)} {A : List ℕ}
    (hx : bitDecode x = some (n, E, A)) {g : List (ℕ × ℕ)} {c : List Bool}
    (hg : g.length = E.length) (hb : ∀ p ∈ g, p.1 < 2 * E.length ∧ p.2 < 2 * E.length)
    (hc : c.length ≤ k * (8 * E.length * (2 * n.size + 1) + 2)) :
    (delimit (bitEncode g) ++ c).length ≤
      (Polynomial.C (32 * (k + 1)) * (Polynomial.X + 1) ^ 2).eval x.length := by
  have hm := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have hs := length_normalizeNat_le p
    rw [normalizeNat_eq_encode_decode, (Option.some.inj hp : decodeNat p = n),
      BinaryNatEncoding.length_encodeNat] at hs
    simp only [List.length_append, length_delimit]
    omega
  have h₁ := GraphColoring.Verification.witness_length_le g _ hb
  rw [hg] at h₁
  have h₂ : 8 * E.length * (2 * n.size + 1) + 2 ≤ 32 * (x.length + 1) ^ 2 := by
    have h := Nat.mul_le_mul (show 8 * E.length ≤ 8 * x.length by omega)
      (show 2 * n.size + 1 ≤ 2 * (x.length + 1) + 1 by omega)
    nlinarith
  have h₃ := hc.trans (Nat.mul_le_mul_left k h₂)
  have h₄ : 2 * (bitEncode g).length + 1 ≤ 32 * (x.length + 1) ^ 2 := by
    have h := Nat.mul_le_mul hm (show 6 * (2 * E.length) + 3 ≤ 6 * (2 * x.length) + 3 by omega)
    nlinarith
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  linarith

/-- **MINIMUM BROADCAST TIME belongs to NP for every fixed `K ≥ 4`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumBroadcastTimeFixedK_mem_NP (K : ℕ) (hK : 4 ≤ K) :
    minimumBroadcastTimeFixedKDec K ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C (32 * (K + 1)) * (Polynomial.X + 1) ^ 2, verify K, polyVerify K, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumBroadcastTimeFixedKInstance) x with
  | none => simp [minimumBroadcastTimeFixedKDec, verify, hx]
  | some i =>
    obtain ⟨n, E, A⟩ := i
    obtain ⟨hn, hr⟩ := decode_pair_fields hx
    obtain ⟨he, ha⟩ := decode_pair_fields hr
    have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
        (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
          some (n, E, n) := by
      simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
        undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
    simp only [minimumBroadcastTimeFixedKDec, hx, decide_eq_true_eq, verify, Option.isSome_some,
      Bool.true_and, Bool.and_eq_true, gcCheck, hg]
    constructor
    · rintro ⟨hw, hf⟩
      have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
        simpa [GraphColoring.GraphColoringFeasible] using
          (GraphColoring.Graph (n, E, n)).colorable_of_fintype
      obtain ⟨g, hpass, hlen, hb⟩ := GraphColoring.Verification.complete hw.1 hcol
      obtain ⟨c, hc, hcheck⟩ := check_complete (i := withBound K (n, E, A)) (k := K)
        (Option.some.inj hn) he ha ⟨hw.2.1, hw.2.2.1⟩ hf
      refine ⟨delimit (bitEncode g) ++ c, short_certificate hx hlen hb hc, ?_⟩
      rw [firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode]
      exact ⟨hpass, hcheck⟩
    · rintro ⟨w, -, hgok, hcheck⟩
      obtain ⟨hv, hf⟩ := check_sound (i := withBound K (n, E, A)) (Option.some.inj hn) he ha hcheck
      refine ⟨⟨?_, hv.1, hv.2, show 0 < K by omega⟩, hf⟩
      cases h : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
      | none => simp [h] at hgok
      | some g =>
        rw [h] at hgok
        exact (GraphColoring.Verification.sound hgok).1

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK
