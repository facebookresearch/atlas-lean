/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.F3UnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# FLOW SHOP `F3|p_ij=1;chains|ΣU_i` belongs to NP

The certificate gives a column of start times per machine, two columns for the endpoints
of the arcs and a list covering the last-machine starts of late jobs. Distinctness in each
machine column prevents collisions and makes the last starts unique job identifiers. The two
endpoint columns must agree with the input and have no repetitions. Precedence itself rules
out cycles, so the verifier does not need a reachability algorithm.

Ranking the occupied start times removes idle slots without delaying any job and bounds all
starts by three times the job count. The verifier works on frames of the original bit strings,
normalizing binary numbers before checking multiplicities. It never enumerates a time horizon.
-/

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Certificate := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

/-- Two columns have equal length and satisfy `P` row by row. -/
private def Rows {α : Type} [Inhabited α] (xs : List α) (ys : List ℕ) (P : α → ℕ → Prop) : Prop :=
  xs.length = ys.length ∧ ∀ j < xs.length, P (xs.getD j default) (ys.getD j 0)

/-- `A`, `B`, `C` are machine columns, `L` lists allowed late starts, and `U`, `V` are the
source and target columns of the precedence relation. -/
private def Pass (d : List ℕ) (E : List (ℕ × ℕ)) (K : ℕ) (A B C L U V : List ℕ) : Prop :=
  A.Nodup ∧ B.Nodup ∧ C.Nodup ∧ U.Nodup ∧ V.Nodup ∧
  E.map Prod.fst = U ∧ E.map Prod.snd = V ∧
  Rows A B (· < ·) ∧ Rows B C (· < ·) ∧ Rows C d (fun c t => c < t ∨ c ∈ L) ∧
  L.length ≤ K ∧ ∀ e ∈ E, e.1 < C.length ∧ e.2 < A.length ∧ C.getD e.1 0 < A.getD e.2 0

private theorem pass_sound {d : List ℕ} {E : List (ℕ × ℕ)} {K : ℕ} {A B C L U V : List ℕ}
    (h : Pass d E K A B C L U V) :
    WellFormed (d, E, K) ∧ F3UnitChainsLateJobsFeasible (d, E, K) := by
  obtain ⟨ha, hb, hc, hu, hv, rfl, rfl, ⟨hab, ab⟩, ⟨hbc, bc⟩, ⟨hcd, cd⟩, hl, he⟩ := h
  have inc (i j : ℕ) (hij : (i, j) ∈ E) : A.getD i 0 < A.getD j 0 := by
    obtain ⟨hi, _, hlt⟩ := he (i, j) hij
    change i < C.length at hi
    exact lt_trans (lt_trans (ab i (by omega)) (bc i (by omega))) hlt
  constructor
  · refine ⟨hu.of_map _, fun e hmem => ?_, fun _ hx _ hy => List.inj_on_of_nodup_map hu hx hy,
      fun _ hx _ hy => List.inj_on_of_nodup_map hv hx hy, fun i cycle => ?_⟩
    · obtain ⟨hi, hj, _⟩ := he e hmem
      dsimp only
      omega
    · have path {x y : ℕ} (hp : Relation.TransGen (fun i j => (i, j) ∈ E) x y) :
          A.getD x 0 < A.getD y 0 := by
        induction hp with
        | single h => exact inc _ _ h
        | tail _ h ih => exact lt_trans ih (inc _ _ h)
      exact lt_irrefl _ (path cycle)
  · let S (i : Fin d.length) : Fin 3 → ℕ := ![A.getD i 0, B.getD i 0, C.getD i 0]
    have inj (xs : List ℕ) (hn : xs.Nodup) (hx : xs.length = d.length) :
        Function.Injective (fun i : Fin d.length => xs.getD i 0) := by
      intro i j hij
      have hi : i.val < xs.length := by omega
      have hj : j.val < xs.length := by omega
      change xs.getD i 0 = xs.getD j 0 at hij
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
      have heq := List.nodup_iff_injective_get.mp hn
        (show xs.get ⟨i, hi⟩ = xs.get ⟨j, hj⟩ from hij)
      have hval := congrArg Fin.val heq
      exact Fin.ext hval
    have uniq (k : Fin 3) : Function.Injective (fun i => S i k) := by
      fin_cases k
      · exact inj A ha (by omega)
      · exact inj B hb (by omega)
      · exact inj C hc hcd
    simp only [F3UnitChainsLateJobsFeasible]
    refine ⟨S, ⟨fun i => ⟨ab i (by omega), bc i (by omega)⟩, ?_, fun i j hij =>
      (he (i, j) hij).2.2⟩, ?_⟩
    · intro k i j hij
      exact lt_or_gt_of_ne (show S i k ≠ S j k from fun h => hij (uniq k h))
    · refine le_trans (Finset.card_le_card_of_injOn (fun i => S i 2) ?_ (uniq 2).injOn)
        ((List.toFinset_card_le L).trans hl)
      intro i hi
      have hlate : d.get i < S i 2 + 1 := (Finset.mem_filter.mp hi).2
      have ht := cd i (by omega)
      change C.getD i 0 < d.getD i 0 ∨ C.getD i 0 ∈ L at ht
      rw [List.getD_eq_getElem _ _ i.isLt] at ht
      exact List.mem_toFinset.mpr (ht.resolve_left (not_lt_of_ge (Nat.le_of_lt_succ hlate)))

/-- Compress starts by counting the occupied times strictly below each one. -/
private theorem compact_schedule {d : List ℕ} {E : List (ℕ × ℕ)} {K : ℕ}
    (h : F3UnitChainsLateJobsFeasible (d, E, K)) :
    ∃ S : Fin d.length → Fin 3 → ℕ, IsSchedule d.length E S ∧
      (Finset.univ.filter fun j => d.get j < S j 2 + 1).card ≤ K ∧
      ∀ i k, S i k ≤ d.length * 3 := by
  obtain ⟨S, ⟨ho, hm, he⟩, hl⟩ := h
  let times := Finset.univ.image fun p : Fin d.length × Fin 3 => S p.1 p.2
  let rank (t : ℕ) := (times.filter (· < t)).card
  have strict {i j : Fin d.length} {k l : Fin 3} (hlt : S i k < S j l) :
      rank (S i k) < rank (S j l) := by
    apply Finset.card_lt_card
    constructor
    · intro t ht
      obtain ⟨ht, h⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht, lt_trans h hlt⟩
    · intro hsub
      have hi : S i k ∈ times := Finset.mem_image_of_mem _ (Finset.mem_univ (i, k))
      exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hi, hlt⟩))).2
  have early (t : ℕ) : rank t ≤ t := by
    refine (Finset.card_le_card (t := Finset.range t) fun a ha => ?_).trans_eq (Finset.card_range t)
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
  refine ⟨fun i k => rank (S i k), ⟨fun i => ⟨strict (ho i).1, strict (ho i).2⟩,
    fun k i j hij => (hm k i j hij).imp strict strict, fun i j hij => strict (he i j hij)⟩,
    le_trans (Finset.card_le_card ?_) hl, fun i k => ?_⟩
  · intro i hi
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, lt_of_lt_of_le hi' (Nat.succ_le_succ (early _))⟩
  · refine (Finset.card_filter_le times _).trans (Finset.card_image_le.trans ?_)
    simp

private theorem column_get {n : ℕ} (f : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

/-- Six columns of bounded entries suffice even for noncanonical instance encodings. -/
private theorem pass_complete {x : List Bool} {d : List ℕ} {E : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (d, E, K)) (hw : WellFormed (d, E, K))
    (hf : F3UnitChainsLateJobsFeasible (d, E, K)) :
    ∃ A B C L U V, Pass d E K A B C L U V ∧
      (bitEncode (A, B, C, L, U, V)).length ≤ 256 * (x.length + 1) ^ 2 := by
  obtain ⟨S, ⟨ho, hm, he⟩, hl, ht⟩ := compact_schedule hf
  obtain ⟨hn, hr, hu, hv, _⟩ := hw
  let col (k : Fin 3) := List.ofFn fun i => S i k
  let late := Finset.univ.filter fun i => d.get i < S i 2 + 1
  let L := (late.image fun i => S i 2).toList
  have hcol (k) : (col k).length = d.length := List.length_ofFn
  have distinct (k) : (col k).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j hij
    by_contra hne
    have h := hm k i j hne
    change S i k = S j k at hij
    omega
  have llen : L.length ≤ late.card := by
    unfold L
    rw [Finset.length_toList]
    exact Finset.card_image_le
  refine ⟨col 0, col 1, col 2, L, E.map Prod.fst, E.map Prod.snd, ?_, ?_⟩
  · refine ⟨distinct 0, distinct 1, distinct 2, hn.map_on hu, hn.map_on hv, rfl, rfl,
      ⟨(hcol 0).trans (hcol 1).symm, ?_⟩, ⟨(hcol 1).trans (hcol 2).symm, ?_⟩,
      ⟨hcol 2, ?_⟩, llen.trans hl, ?_⟩
    · intro i hi
      rw [hcol] at hi
      simp only [col, show (default : ℕ) = 0 from rfl, column_get _ i hi]
      exact (ho ⟨i, hi⟩).1
    · intro i hi
      rw [hcol] at hi
      simp only [col, show (default : ℕ) = 0 from rfl, column_get _ i hi]
      exact (ho ⟨i, hi⟩).2
    · intro i hi
      rw [hcol] at hi
      change (col 2).getD i 0 < d.getD i 0 ∨ (col 2).getD i 0 ∈ L
      rw [List.getD_eq_getElem _ _ hi, column_get _ i hi]
      apply or_iff_not_imp_left.mpr
      intro h
      exact Finset.mem_toList.mpr (Finset.mem_image_of_mem (fun j => S j 2)
        (show (⟨i, hi⟩ : Fin d.length) ∈ late from Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_succ_of_le (le_of_not_gt h)⟩))
    · rintro ⟨i, j⟩ hij
      obtain ⟨hi, hj⟩ := hr (i, j) hij
      simp only [hcol, col, column_get _ i hi, column_get _ j hj]
      exact ⟨hi, hj, he ⟨i, hi⟩ ⟨j, hj⟩ hij⟩
  · have hd := decoded_fst_list_length_le hx
    have hE := decoded_middle_list_length_le hx
    let n := 3 * (x.length + 1)
    have hbound (k) : (bitEncode (col k)).length ≤ n * (2 * n + 1) := by
      apply bounded_nat_list_encode_length_le _ _ (by rw [hcol]; unfold n; omega)
      intro t h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      have := ht j k
      unfold n
      omega
    have hlb : (bitEncode L).length ≤ n * (2 * n + 1) := by
      have hlate : late.card ≤ d.length := by simpa using Finset.card_le_univ late
      apply bounded_nat_list_encode_length_le _ _ (by unfold n; omega)
      intro t h
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp h)
      have := ht j 2
      unfold n
      omega
    have hend (f : ℕ × ℕ → ℕ) (h : ∀ a ∈ E, f a < d.length) :
        (bitEncode (E.map f)).length ≤ n * (2 * n + 1) := by
      apply bounded_nat_list_encode_length_le _ _ (by rw [List.length_map]; unfold n; omega)
      intro t hm
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      have := h a ha
      unfold n
      omega
    have h₁ := hend Prod.fst fun a ha => (hr a ha).1
    have h₂ := hend Prod.snd fun a ha => (hr a ha).2
    have h₃ := hbound 0
    have h₄ := hbound 1
    have h₅ := hbound 2
    have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
        (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
      change (delimit (bitEncode a) ++ bitEncode b).length = _
      rw [List.length_append, length_delimit]
    simp only [pair]
    have : 11 * (n * (2 * n + 1)) + 5 ≤ 256 * (x.length + 1) ^ 2 := by
      unfold n
      nlinarith
    omega

/-! ### Reading the certificate on raw frames -/

private abbrev Bits := List Bool

/-- A single framed scan restores the implicit high bit of a noncanonical binary payload. -/
private def canonicalColumns : Bits → Bits :=
  blocks [] (fun b => [true, b]) (fun q => delimit (if q = some false then [true] else []))

private theorem canonicalColumns_eq {x : Bits} {xs : List ℕ} (h : bitDecode x = some xs) :
    canonicalColumns x = bitEncode xs := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hp, encode_decoded_nat_blocks]
  clear hp h
  induction ps with
  | nil => simp [canonicalColumns]
  | cons p ps ih =>
    have he : Cslib.Complexity.FramedCNF.normalizeNat p =
        p ++ (if p.getLast? = some false then [true] else []) := by
      unfold Cslib.Complexity.FramedCNF.normalizeNat
      split <;> simp
    unfold canonicalColumns at ih ⊢
    simp only [List.map_cons, List.flatten_cons, blocks_frame, List.nil_append, he,
      FrameMap.delimit_append, ih]

private def uniqueColumn (x : Bits) : Bool :=
  FrameCount.countCheck false (canonicalColumns x) [true, true]

private theorem uniqueColumn_iff {x : Bits} {xs : List ℕ} (h : bitDecode x = some xs) :
    uniqueColumn x = true ↔ xs.Nodup := by
  rw [uniqueColumn, canonicalColumns_eq h]
  have inj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [← List.nodup_map_iff (l := xs) inj, List.nodup_iff_count_eq_one]
  change FrameCount.countCheck false ((xs.map encodeNat).map delimit).flatten [true, true] = _ ↔ _
  rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  have := List.count_pos_iff.mpr hp
  omega

private theorem rows_iff {α : Type} [Inhabited α] [BitstringEncoding α] {x y c : Bits}
    {xs : List α} {ys : List ℕ} {test : Bits → Bits → Bits → Bool} {P : α → ℕ → Prop}
    (hx : bitDecode x = some xs) (hy : bitDecode y = some ys)
    (ht : ∀ p q a b, bitDecode p = some a → decodeNat q = b → (test c p q = true ↔ P a b)) :
    all2 test c x y = true ↔ Rows xs ys P := by
  classical
  rw [all2_decode hx hy (Q := fun a b => decide (P a b)) (fun p q a b ha hb =>
    Bool.eq_iff_iff.mpr ((ht p q a b ha (Option.some.inj hb)).trans decide_eq_true_iff.symm))]
  simp only [Rows, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.forall_mem_iff_getElem, List.getElem_zip]
  refine and_congr_right fun h => ⟨fun hrow i hi => ?_, fun hrow i hi => ?_⟩
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h ▸ hi)]
    exact hrow i (by simp [h, h ▸ hi])
  · have hi' : i < xs.length := by simpa [← h] using hi
    simpa only [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (h ▸ hi' : i < ys.length)]
      using hrow i hi'

private theorem endpoint_iff {E : List (ℕ × ℕ)} {U : List ℕ} (f : ℕ × ℕ → ℕ) :
    Rows E U (fun e u => f e = u) ↔ E.map f = U := by
  constructor
  · rintro ⟨hl, h⟩
    refine List.ext_getElem (by simpa using hl) fun i hi hj => ?_
    have hi' : i < E.length := by simpa using hi
    simpa only [List.getElem_map, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj]
      using h i hi'
  · rintro rfl
    refine ⟨by simp, fun i hi => ?_⟩
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_map]

private def inColumn (p q : Bits) : Bool := decide (decodeNat q = decodeNat p)

private def dueTest (l c d : Bits) : Bool := decide (decodeNat c < decodeNat d) || anyF inColumn c l

private theorem dueTest_iff {l : Bits} {L : List ℕ} (hl : bitDecode l = some L) (c d : Bits) :
    dueTest l c d = true ↔ decodeNat c < decodeNat d ∨ decodeNat c ∈ L := by
  rw [dueTest, anyF_decode hl (Q := fun t => decide (t = decodeNat c))
    (fun p a h => by rw [inColumn, (Option.some.inj h : decodeNat p = a)])]
  simp [List.any_eq_true]

private def arcTest (ca e : Bits) : Bool :=
  frameLt (firstFrame e) (firstFrame ca) && frameLt (afterFrame e) (afterFrame ca) &&
    decide (decodeNat (frameAt (firstFrame e) (firstFrame ca)) <
      decodeNat (frameAt (afterFrame e) (afterFrame ca)))

private theorem arcTest_eq {c a e : Bits} {C A : List ℕ} {p : ℕ × ℕ}
    (hc : bitDecode c = some C) (ha : bitDecode a = some A) (he : bitDecode e = some p) :
    arcTest (delimit c ++ a) e = decide (p.1 < C.length ∧ p.2 < A.length ∧
      C.getD p.1 0 < A.getD p.2 0) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨hi, hj⟩ := decode_pair_fields he
  have hi' : decodeNat (firstFrame e) = i := Option.some.inj hi
  have hj' : decodeNat (afterFrame e) = j := Option.some.inj hj
  rw [Bool.eq_iff_iff]
  simp only [arcTest, firstFrame_delimit, afterFrame_delimit, frameLt_decode hc, frameLt_decode ha,
    ← hi', ← hj', Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun h₁ => and_congr_right fun h₂ => ?_
  rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂,
    (Option.some.inj (frameAt_decode hc h₁) : decodeNat _ = _),
    (Option.some.inj (frameAt_decode ha h₂) : decodeNat _ = _)]

private def beforeTest (_ a b : Bits) : Bool := decide (decodeNat a < decodeNat b)

private def sourceTest (_ e u : Bits) : Bool := decide (decodeNat (firstFrame e) = decodeNat u)

private def targetTest (_ e v : Bits) : Bool := decide (decodeNat (afterFrame e) = decodeNat v)

private def checkColumns (d e k a b c l u v : Bits) : Bool :=
  uniqueColumn a && uniqueColumn b && uniqueColumn c && uniqueColumn u && uniqueColumn v &&
  all2 sourceTest [] e u && all2 targetTest [] e v && all2 beforeTest [] a b &&
  all2 beforeTest [] b c && all2 dueTest l c d && !frameLt k l &&
  allF arcTest (delimit c ++ a) e

private def raw (x w : Bits) : Bool :=
  let r := afterFrame w
  let s := afterFrame r
  let t := afterFrame s
  let z := afterFrame t
  checkColumns (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame r) (firstFrame s) (firstFrame t) (firstFrame z) (afterFrame z)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := F3UnitChainsLateJobsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

private theorem before_iff {a b : Bits} {A B : List ℕ}
    (ha : bitDecode a = some A) (hb : bitDecode b = some B) :
    all2 beforeTest [] a b = true ↔ Rows A B (· < ·) := by
  apply rows_iff ha hb
  intro p q i j hi hj
  simp only [beforeTest, decide_eq_true_eq, (Option.some.inj hi : decodeNat p = i), hj]

private theorem columns_iff {d e k a b c l u v : Bits} {D A B C L U V : List ℕ}
    {E : List (ℕ × ℕ)} {K : ℕ} (hd : bitDecode d = some D) (he : bitDecode e = some E)
    (hk : decodeNat k = K) (ha : bitDecode a = some A) (hb : bitDecode b = some B)
    (hc : bitDecode c = some C) (hl : bitDecode l = some L) (hu : bitDecode u = some U)
    (hv : bitDecode v = some V) :
    checkColumns d e k a b c l u v = true ↔ Pass D E K A B C L U V := by
  have src : all2 sourceTest [] e u = true ↔ E.map Prod.fst = U := by
    rw [← endpoint_iff]
    apply rows_iff he hu
    rintro p q ⟨i, j⟩ m hp hq
    simp only [sourceTest, decide_eq_true_eq, hq,
      (Option.some.inj (decode_pair_fields hp).1 : decodeNat (firstFrame p) = i)]
  have dst : all2 targetTest [] e v = true ↔ E.map Prod.snd = V := by
    rw [← endpoint_iff]
    apply rows_iff he hv
    rintro p q ⟨i, j⟩ m hp hq
    simp only [targetTest, decide_eq_true_eq, hq,
      (Option.some.inj (decode_pair_fields hp).2 : decodeNat (afterFrame p) = j)]
  have due : all2 dueTest l c d = true ↔ Rows C D (fun t r => t < r ∨ t ∈ L) := by
    apply rows_iff hc hd
    intro p q i j hp hq
    rw [dueTest_iff hl, (Option.some.inj hp : decodeNat p = i), hq]
  simp only [checkColumns, Bool.and_eq_true, uniqueColumn_iff ha, uniqueColumn_iff hb,
    uniqueColumn_iff hc, uniqueColumn_iff hu, uniqueColumn_iff hv, src, dst, before_iff ha hb,
    before_iff hb hc, due, frameLt_decode hl, hk, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, allF_decode he (fun p z h => arcTest_eq hc ha h), List.all_eq_true,
    decide_eq_true_eq, and_assoc, Pass]

private theorem verify_iff {x w : Bits} {d A B C L U V : List ℕ} {E : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (d, E, K)) (hw : bitDecode w = some (A, B, C, L, U, V)) :
    verify (x, w) = true ↔ Pass d E K A B C L U V := by
  obtain ⟨hd, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨ha, h₁⟩ := decode_pair_fields hw
  obtain ⟨hb, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hc, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hl, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hu, hv⟩ := decode_pair_fields h₄
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, raw]
  exact columns_iff hd he (Option.some.inj hk) ha hb hc hl hu hv

/-! ### Polynomial time on all input strings -/

private theorem polyUnique {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => uniqueColumn (x s) := by
  have hcanon : IsPolyTime canonicalColumns := polyBlocks _ _ _
  exact (polyPair (hx.comp hcanon) (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)

private theorem polyColumns {d e k a b c l u v : Bits → Bits}
    (hd : IsPolyTime d) (he : IsPolyTime e) (hk : IsPolyTime k) (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hl : IsPolyTime l) (hu : IsPolyTime u)
    (hv : IsPolyTime v) :
    IsPolyTime fun s => checkColumns (d s) (e s) (k s) (a s) (b s) (c s) (l s) (u s) (v s) := by
  have fst := polyFirstFrame
  have snd := polyAfterFrame
  have p := snd.comp fst
  have q := snd.comp snd
  have src := polyAll2 (P := sourceTest) (polyNatEq (p.comp fst) q) (polyConst []) he hu
  have dst := polyAll2 (P := targetTest) (polyNatEq (p.comp snd) q) (polyConst []) he hv
  have ab := polyAll2 (P := beforeTest) (polyNatLt p q) (polyConst []) ha hb
  have bc := polyAll2 (P := beforeTest) (polyNatLt p q) (polyConst []) hb hc
  have due := polyAll2 (P := dueTest) (combine Bool.or (polyNatLt p q)
    (polyAnyF (P := inColumn) (polyNatEq snd fst) p fst)) hl hc hd
  have arcs := polyAllF (P := arcTest) (combine Bool.and
    (combine Bool.and (polyFrameLt p (fst.comp fst)) (polyFrameLt q (fst.comp snd)))
    (polyNatLt (polyFrameAt p (fst.comp fst)) (polyFrameAt q (fst.comp snd)))) (polyPack hc ha) he
  have times := combine Bool.and (combine Bool.and (polyUnique ha) (polyUnique hb)) (polyUnique hc)
  have nodup := combine Bool.and (combine Bool.and times (polyUnique hu)) (polyUnique hv)
  have ends := combine Bool.and (combine Bool.and nodup src) dst
  have order := combine Bool.and (combine Bool.and ends ab) bc
  exact combine Bool.and (combine Bool.and (combine Bool.and order due)
    (polyNotB (polyFrameLt hk hl))) arcs

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  have r := w.comp polyAfterFrame
  have s := r.comp polyAfterFrame
  have t := s.comp polyAfterFrame
  have z := t.comp polyAfterFrame
  have hraw := polyColumns (x.comp polyFirstFrame) ((x.comp polyAfterFrame).comp polyFirstFrame)
    ((x.comp polyAfterFrame).comp polyAfterFrame) (w.comp polyFirstFrame) (r.comp polyFirstFrame)
    (s.comp polyFirstFrame) (t.comp polyFirstFrame) (z.comp polyFirstFrame) (z.comp polyAfterFrame)
  have ns := polyDecodable_list polyDecodable_nat
  have arcs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable F3UnitChainsLateJobsInstance :=
    polyDecodable_prod ns (polyDecodable_prod arcs polyDecodable_nat)
  have cert : PolyDecodable Certificate := polyDecodable_prod ns (polyDecodable_prod ns
    (polyDecodable_prod ns (polyDecodable_prod ns (polyDecodable_prod ns ns))))
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) hraw) ?_
  rintro ⟨i, j⟩
  have pair : bitEncode (i, j) = delimit (bitEncode i) ++ bitEncode j := rfl
  simp only [Function.comp_apply, pair, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, raw]

/-- **FLOW SHOP `F3|p_ij=1;chains|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem f3UnitChainsLateJobs_mem_NP :
    f3UnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 256 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x with
  | none => simp [f3UnitChainsLateJobsDec, hx, verify]
  | some i =>
    obtain ⟨d, E, K⟩ := i
    simp only [f3UnitChainsLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨A, B, C, L, U, V, hpass, hlen⟩ := pass_complete hx hw hf
      exact ⟨bitEncode (A, B, C, L, U, V), by simpa using hlen,
        (verify_iff hx (bitDecode_bitEncode _)).mpr hpass⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some cert =>
        obtain ⟨A, B, C, L, U, V⟩ := cert
        exact pass_sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs
