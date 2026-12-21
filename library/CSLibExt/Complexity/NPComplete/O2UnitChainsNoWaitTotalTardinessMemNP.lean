/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# NP membership for the two-machine no-wait open shop with chains and total tardiness

The certificate lists both start-time columns and an allowance for each job's tardiness.
A fourth list supplies loop indices. Closure under successor up to both input list lengths
ensures that all positions are checked, even if the index list is unordered or has repeats.
Comparing positions, rather than values, also detects duplicate arcs. Precedence on just the
first machine already excludes directed cycles.

The target field of the PARTITION reduction gives a binary sum on arbitrary decodable frames.
This handles both the total allowance and the local tests, without subtracting binary numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed ChainsWellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open IsPolyTime (combine)

private abbrev Word := List Bool
private abbrev Columns := List ℕ × List ℕ × List ℕ
private abbrev Certificate := List ℕ × Columns

private def total (xs : Word) := firstFrame (Partition.reduceToSubsetSum xs)

private theorem total_spec {x : Word} {xs : List ℕ} (h : bitDecode x = some xs) :
    decodeNat (total x) = xs.sum := by
  simp [total, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS, decode_encodeNat]

private def plus (a b : Word) := total (delimit a ++ delimit b)

private theorem plus_spec (a b : Word) : decodeNat (plus a b) = decodeNat a + decodeNat b := by
  have h : bitDecode (α := List ℕ) (delimit a ++ delimit b) = some [decodeNat a, decodeNat b] := by
    rw [decode_list_nat]
    have hb := undelimitBlocks_flatten_delimit [a, b]
    simpa using congrArg (Option.map (List.map decodeNat)) hb
  simpa [plus] using total_spec h

private theorem polyTotal : IsPolyTime total :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem polyPlus {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => plus (a s) (b s) :=
  (polyPack ha (hb.comp polyDelimit)).comp polyTotal

/-! ### Certifying a complete set of indices -/

private def covers (r xs : Word) : Bool :=
  anyF (fun _ i => i.isEmpty) [] r &&
    allF (fun c i => !frameLt i (firstFrame c) ||
      anyF (fun p q => decide (decodeNat (plus p [true]) = decodeNat q)) i (afterFrame c))
      (delimit xs ++ r) r

private def Spans (r : Word) (n : ℕ) : Prop :=
  ∃ bs, undelimitBlocks r = some bs ∧ ∀ j : Fin n, ∃ i ∈ bs, decodeNat i = j.val

private theorem spans_of_covers {α : Type} [BitstringEncoding α] {xs r : Word} {l : List α}
    (hx : bitDecode xs = some l) (h : covers r xs) : Spans r l.length := by
  cases hr : undelimitBlocks r with
  | none => simp [covers, anyF, hr] at h
  | some bs =>
    simp only [covers, anyF, allF, hr, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
      firstFrame_delimit, afterFrame_delimit, frameLt_decode hx, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, plus_spec] at h
    refine ⟨bs, hr, ?_⟩
    rintro ⟨j, hj⟩
    induction j with
    | zero =>
      obtain ⟨i, hi, he⟩ := h.1
      exact ⟨i, hi, (decodeNat_eq_zero_iff _).mpr (List.isEmpty_iff.mp he)⟩
    | succ j ih =>
      obtain ⟨i, hi, he⟩ := ih (by omega)
      obtain ⟨q, hq, eq⟩ := (h.2 i hi).resolve_left (by omega)
      rw [he, show decodeNat [true] = 1 from rfl] at eq
      exact ⟨q, hq, eq.symm⟩

private theorem covers_range {α : Type} [BitstringEncoding α] {xs : Word} {l : List α}
    (hx : bitDecode xs = some l) {m : ℕ} (hm : l.length ≤ m) :
    covers (bitEncode (List.range (m + 1))) xs := by
  have hr : undelimitBlocks (bitEncode (List.range (m + 1))) =
      some ((List.range (m + 1)).map encodeNat) := undelimitBlocks_flatten_delimit _
  simp only [covers, anyF, allF, hr, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    firstFrame_delimit, afterFrame_delimit, frameLt_decode hx, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, plus_spec]
  refine ⟨⟨encodeNat 0, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩, rfl⟩, ?_⟩
  intro i hi
  by_cases h : decodeNat i < l.length
  · right
    refine ⟨encodeNat (decodeNat i + 1), List.mem_map.mpr ⟨_, List.mem_range.mpr ?_, rfl⟩, ?_⟩
    · omega
    · rw [decode_encodeNat]; rfl
  · exact Or.inl h

private theorem polyCovers {r xs : Word → Word} (hr : IsPolyTime r) (hx : IsPolyTime xs) :
    IsPolyTime fun s => covers (r s) (xs s) := by
  have h := polyFirstFrame
  have t := polyAfterFrame
  have hz := polyAnyF (P := fun _ i => i.isEmpty) (t.comp polyIsEmpty) (polyConst []) hr
  have hs := polyAnyF (P := fun p q => decide (decodeNat (plus p [true]) = decodeNat q))
    (polyNatEq (polyPlus h (polyConst [true])) t) t (h.comp t)
  unfold covers
  refine combine Bool.and hz (polyAllF ?_ (polyPack hx hr) hr)
  exact combine Bool.or (polyNotB (polyFrameLt t (h.comp h))) hs

/-! ### Distinct columns and distinct endpoints -/

private def distinct (key : Word → Word) (r xs : Word) : Bool :=
  allF (fun c i => allF (fun p j =>
    let x := firstFrame p
    let k := afterFrame p
    !(frameLt k x && frameLt j x &&
      decide (decodeNat (key (frameAt k x)) = decodeNat (key (frameAt j x)))) ||
      decide (decodeNat k = decodeNat j)) (delimit (firstFrame c) ++ i) (afterFrame c))
    (delimit xs ++ r) r

private theorem distinct_spec {α : Type} [BitstringEncoding α] {xs r : Word} {l : List α}
    (hx : bitDecode xs = some l) (hr : Spans r l.length) {key : Word → Word} (f : α → ℕ)
    (hk : ∀ p a, bitDecode p = some a → decodeNat (key p) = f a) :
    distinct key r xs ↔ Function.Injective (fun i => f (l.get i)) := by
  obtain ⟨bs, hb, hs⟩ := hr
  simp only [distinct, allF, hb, List.all_eq_true, firstFrame_delimit, afterFrame_delimit,
    frameLt_decode hx, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h i j eq
    obtain ⟨p, hp, ep⟩ := hs i
    obtain ⟨q, hq, eq'⟩ := hs j
    have hi : decodeNat p < l.length := ep.symm ▸ i.isLt
    have hj : decodeNat q < l.length := eq'.symm ▸ j.isLt
    have e := h p hp q hq
    rw [hk _ _ (frameAt_decode hx hi), hk _ _ (frameAt_decode hx hj)] at e
    apply Fin.ext
    simp only [List.get_eq_getElem] at eq
    simp only [ep, eq'] at e
    exact e.resolve_left (not_not.mpr ⟨⟨i.isLt, j.isLt⟩, eq⟩)
  · intro h i _ j _
    by_cases he : (frameLt i xs && frameLt j xs &&
        decide (decodeNat (key (frameAt i xs)) = decodeNat (key (frameAt j xs)))) = true
    · simp only [frameLt_decode hx, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨hi, hj⟩, he⟩ := he
      rw [hk _ _ (frameAt_decode hx hi), hk _ _ (frameAt_decode hx hj)] at he
      exact Or.inr (congrArg Fin.val (h (a₁ := ⟨_, hi⟩) (a₂ := ⟨_, hj⟩) he))
    · simp only [frameLt_decode hx, Bool.and_eq_true, decide_eq_true_eq] at he
      exact Or.inl he

private theorem polyDistinct {key : Word → Word} (hk : IsPolyTime key)
    {r xs : Word → Word} (hr : IsPolyTime r) (hx : IsPolyTime xs) :
    IsPolyTime fun s => distinct key (r s) (xs s) := by
  have h := polyFirstFrame
  have t := polyAfterFrame
  have x := h.comp h
  have k := h.comp t
  unfold distinct
  refine polyAllF ?_ (polyPack hx hr) hr
  refine polyAllF ?_ (polyPack x t) k
  exact combine Bool.or (polyNotB (combine Bool.and
    (combine Bool.and (polyFrameLt k x) (polyFrameLt t x))
    (polyNatEq ((polyFrameAt k x).comp hk) ((polyFrameAt t x).comp hk)))) (polyNatEq k t)

/-! ### Local tests on jobs and arcs -/

private theorem nat_field {p : Word} {a : ℕ} (h : bitDecode p = some a) : decodeNat p = a :=
  Option.some.inj h

private theorem column_at {n : ℕ} {a : Fin n → ℕ} {p i : Word}
    (h : bitDecode p = some (List.ofFn a)) (hi : decodeNat i < n) :
    decodeNat (frameAt i p) = a ⟨_, hi⟩ := by
  have hl : decodeNat i < (List.ofFn a).length := by simpa
  exact (nat_field (frameAt_decode h hl)).trans (List.getElem_ofFn hl)

private def jobs (r d w : Word) : Bool :=
  allF (fun c i =>
    let z := afterFrame c
    let a := frameAt i (firstFrame z)
    let b := frameAt i (firstFrame (afterFrame z))
    let budget := plus (frameAt i (firstFrame c)) (frameAt i (afterFrame (afterFrame z)))
    !frameLt i (firstFrame c) ||
      ((decide (decodeNat (plus a [true]) = decodeNat b) ||
        decide (decodeNat (plus b [true]) = decodeNat a)) &&
        decide (decodeNat a < decodeNat budget) && decide (decodeNat b < decodeNat budget)))
    (delimit d ++ w) r

private theorem jobs_spec {r d w : Word} {ds : List ℕ} {a b t : Fin ds.length → ℕ}
    (hr : Spans r ds.length) (hd : bitDecode d = some ds)
    (hw : bitDecode w = some (List.ofFn a, List.ofFn b, List.ofFn t)) :
    jobs r d w ↔ ∀ j, (a j + 1 = b j ∨ b j + 1 = a j) ∧
      max (a j) (b j) + 1 - ds.get j ≤ t j := by
  obtain ⟨bs, hb, hs⟩ := hr
  obtain ⟨ha, hw'⟩ := decode_pair_fields hw
  obtain ⟨hb', ht⟩ := decode_pair_fields hw'
  simp only [jobs, allF, hb, List.all_eq_true, firstFrame_delimit, afterFrame_delimit,
    frameLt_decode hd, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_true, decide_eq_true_eq, plus_spec, show decodeNat [true] = 1 from rfl]
  constructor
  · intro h j
    obtain ⟨p, hp, he⟩ := hs j
    have hi : decodeNat p < ds.length := by omega
    have e := (h p hp).resolve_left (not_not.mpr hi)
    rw [column_at ha hi, column_at hb' hi, column_at ht hi, nat_field (frameAt_decode hd hi)] at e
    simp only [he, Fin.eta] at e
    rw [List.get_eq_getElem]
    omega
  · intro h p _
    by_cases hi : decodeNat p < ds.length
    · right
      rw [column_at ha hi, column_at hb' hi, column_at ht hi, nat_field (frameAt_decode hd hi)]
      have e := h ⟨_, hi⟩
      simp only [List.get_eq_getElem] at e
      omega
    · exact Or.inl hi

private def arcs (es w : Word) : Bool :=
  allF (fun c e =>
    let a := firstFrame c
    let b := firstFrame (afterFrame c)
    let i := firstFrame e
    let j := afterFrame e
    frameLt i a && frameLt j a &&
      decide (decodeNat (frameAt i a) < decodeNat (frameAt j a)) &&
      decide (decodeNat (frameAt i a) < decodeNat (frameAt j b)) &&
      decide (decodeNat (frameAt i b) < decodeNat (frameAt j a)) &&
      decide (decodeNat (frameAt i b) < decodeNat (frameAt j b))) w es

private def Ordered {n : ℕ} (a b : Fin n → ℕ) (e : ℕ × ℕ) : Prop :=
  ∃ (hi : e.1 < n) (hj : e.2 < n),
    let i : Fin n := ⟨_, hi⟩
    let j : Fin n := ⟨_, hj⟩
    a i < a j ∧ a i < b j ∧ b i < a j ∧ b i < b j

private theorem arcs_spec {es w : Word} {edges : List (ℕ × ℕ)} {n : ℕ} {a b t : Fin n → ℕ}
    (he : bitDecode es = some edges)
    (hw : bitDecode w = some (List.ofFn a, List.ofFn b, List.ofFn t)) :
    arcs es w ↔ ∀ e ∈ edges, Ordered a b e := by
  classical
  obtain ⟨ha, hw'⟩ := decode_pair_fields hw
  have hb := (decode_pair_fields hw').1
  unfold arcs
  rw [allF_decode (Q := fun e => decide (Ordered a b e)) he]
  · simp
  intro p e hp
  obtain ⟨hi, hj⟩ := decode_pair_fields hp
  rw [Bool.eq_iff_iff]
  simp only [frameLt_decode ha, List.length_ofFn, Bool.and_eq_true, decide_eq_true_eq, Ordered]
  rw [← nat_field hi, ← nat_field hj]
  by_cases h : decodeNat (firstFrame p) < n
  · by_cases k : decodeNat (afterFrame p) < n
    · simp only [column_at ha h, column_at ha k, column_at hb h, column_at hb k, h, k,
        true_and, and_assoc]
      exact ⟨fun e => ⟨trivial, trivial, e⟩, fun ⟨_, _, e⟩ => e⟩
    · simp [k]
  · simp [h]

private theorem polyJobs {r d w : Word → Word} (hr : IsPolyTime r) (hd : IsPolyTime d)
    (hw : IsPolyTime w) : IsPolyTime fun s => jobs (r s) (d s) (w s) := by
  have h := polyFirstFrame
  have i := polyAfterFrame
  have z := h.comp i
  have a := polyFrameAt i (z.comp h)
  have b := polyFrameAt i ((z.comp i).comp h)
  have u := polyPlus (polyFrameAt i (h.comp h)) (polyFrameAt i ((z.comp i).comp i))
  have one := polyConst [true]
  unfold jobs
  refine polyAllF ?_ (polyPack hd hw) hr
  exact combine Bool.or (polyNotB (polyFrameLt i (h.comp h))) (combine Bool.and
    (combine Bool.and (combine Bool.or (polyNatEq (polyPlus a one) b)
      (polyNatEq (polyPlus b one) a)) (polyNatLt a u)) (polyNatLt b u))

private theorem polyArcs {es w : Word → Word} (he : IsPolyTime es) (hw : IsPolyTime w) :
    IsPolyTime fun s => arcs (es s) (w s) := by
  have h := polyFirstFrame
  have t := polyAfterFrame
  have a := h.comp h
  have b := (h.comp t).comp h
  have i := t.comp h
  have j := t.comp t
  unfold arcs
  refine polyAllF ?_ hw he
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyFrameLt i a) (polyFrameLt j a))
    (polyNatLt (polyFrameAt i a) (polyFrameAt j a)))
    (polyNatLt (polyFrameAt i a) (polyFrameAt j b)))
    (polyNatLt (polyFrameAt i b) (polyFrameAt j a)))
    (polyNatLt (polyFrameAt i b) (polyFrameAt j b))

/-! ### The verifier and its interpretation -/

private def sameLength (x y : Word) := all2 (fun _ _ _ => true) [] x y

private theorem sameLength_spec {x y : Word} {a b : List ℕ} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : sameLength x y ↔ a.length = b.length := by
  unfold sameLength
  rw [all2_decode (Q := fun _ _ => true) hx hy (by intros; rfl)]
  simp

private def shape (d es r w : Word) : Bool :=
  covers r d && covers r es && sameLength d (firstFrame w) &&
    sameLength d (firstFrame (afterFrame w)) && sameLength d (afterFrame (afterFrame w))

private def check (d es k r w : Word) : Bool :=
  distinct firstFrame r es && distinct afterFrame r es && distinct id r (firstFrame w) &&
    distinct id r (firstFrame (afterFrame w)) && arcs es w && jobs r d w &&
    !decide (decodeNat k < decodeNat (total (afterFrame (afterFrame w))))

private def verify (q : Word × Word) : Bool :=
  let d := firstFrame q.1
  let es := firstFrame (afterFrame q.1)
  let k := afterFrame (afterFrame q.1)
  let r := firstFrame q.2
  let w := afterFrame q.2
  (bitDecode (α := F3UnitChainsLateJobsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && shape d es r w && check d es k r w

private theorem polyVerify : IsPolyTime verify := by
  have h := polyFirstFrame
  have t := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := h.comp hu
  have y := t.comp hu
  have d := x.comp h
  have es := (x.comp t).comp h
  have k := (x.comp t).comp t
  have r := y.comp h
  have w := y.comp t
  have a := w.comp h
  have b := (w.comp t).comp h
  have z := (w.comp t).comp t
  have hn := polyDecodable_list polyDecodable_nat
  have he := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hx := polyDecodable_prod hn (polyDecodable_prod he polyDecodable_nat) _ x
  have hy := polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn)) _ y
  have hid : IsPolyTime (id : Word → Word) :=
    KeyTheorems.PHCollapse.polyDecode KeyTheorems.PHCollapse.polyEncode
  have hl {v : Word → Word} (hv : IsPolyTime v) :
      IsPolyTime fun s => sameLength (firstFrame (unframeBits (firstFrame s))) (v s) :=
    polyAll2 (P := fun _ _ _ => true) ((polyConst []).comp polyIsEmpty) (polyConst []) d hv
  have hs := combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyCovers r d) (polyCovers r es)) (hl a)) (hl b)) (hl z)
  have hc := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyDistinct h r es) (polyDistinct t r es))
      (polyDistinct hid r a)) (polyDistinct hid r b)) (polyArcs es w)) (polyJobs r d w))
      (polyNotB (polyNatLt k (z.comp polyTotal)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and hx hy) hs) hc) ?_
  rintro ⟨u, v⟩
  simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem injective_column {p r : Word} {n : ℕ} {a : Fin n → ℕ}
    (h : bitDecode p = some (List.ofFn a)) (hr : Spans r n) :
    distinct id r p ↔ Function.Injective a := by
  rw [distinct_spec (r := r) (key := id) h (by simpa using hr) id (fun _ _ h' => nat_field h')]
  change Function.Injective (List.ofFn a).get ↔ _
  rw [← List.nodup_iff_injective_get, List.nodup_ofFn]

private def Pass (ds : List ℕ) (edges : List (ℕ × ℕ)) (k : ℕ)
    (a b t : Fin ds.length → ℕ) : Prop :=
  Function.Injective (fun i => (edges.get i).1) ∧
  Function.Injective (fun i => (edges.get i).2) ∧ Function.Injective a ∧ Function.Injective b ∧
  (∀ e ∈ edges, Ordered a b e) ∧
  (∀ j, (a j + 1 = b j ∨ b j + 1 = a j) ∧ max (a j) (b j) + 1 - ds.get j ≤ t j) ∧
  ∑ j, t j ≤ k

private theorem check_spec {d es k r w : Word} {ds : List ℕ} {edges : List (ℕ × ℕ)} {K : ℕ}
    {a b t : Fin ds.length → ℕ} (hd : bitDecode d = some ds) (he : bitDecode es = some edges)
    (hk : bitDecode k = some K) (hw : bitDecode w = some (List.ofFn a, List.ofFn b, List.ofFn t))
    (hr : Spans r ds.length) (hr' : Spans r edges.length) :
    check d es k r w ↔ Pass ds edges K a b t := by
  obtain ⟨ha, hw'⟩ := decode_pair_fields hw
  obtain ⟨hb, ht⟩ := decode_pair_fields hw'
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    distinct_spec (key := firstFrame) he hr' Prod.fst (fun _ _ h =>
      nat_field (decode_pair_fields h).1),
    distinct_spec (key := afterFrame) he hr' Prod.snd (fun _ _ h =>
      nat_field (decode_pair_fields h).2), injective_column ha hr, injective_column hb hr,
    arcs_spec he hw, jobs_spec hr hd hw, total_spec ht, nat_field hk, Fin.sum_ofFn, not_lt,
    Pass, and_assoc]

/-! ### From the checks to a schedule -/

private theorem pass_sound {ds : List ℕ} {edges : List (ℕ × ℕ)} {K : ℕ}
    {a b t : Fin ds.length → ℕ} (h : Pass ds edges K a b t) :
    WellFormed (ds, edges, K) ∧ O2UnitChainsNoWaitTotalTardinessFeasible (ds, edges, K) := by
  obtain ⟨hf, hs, ha, hb, ho, hj, ht⟩ := h
  have unique (f : ℕ × ℕ → ℕ) (hinj : Function.Injective (fun i => f (edges.get i))) :
      ∀ e ∈ edges, ∀ e' ∈ edges, f e = f e' → e = e' := by
    intro e he e' he'
    obtain ⟨i, rfl⟩ := List.get_of_mem he
    obtain ⟨j, rfl⟩ := List.get_of_mem he'
    exact fun eq => congrArg edges.get (hinj eq)
  constructor
  · refine ⟨List.nodup_iff_injective_get.mpr (fun _ _ eq => hf (congrArg Prod.fst eq)),
      ?_, unique Prod.fst hf, unique Prod.snd hs, ?_⟩
    · intro e he
      obtain ⟨hi, hj, _⟩ := ho e he
      exact ⟨hi, hj⟩
    · let stamp (i : ℕ) := if h : i < ds.length then a ⟨i, h⟩ else 0
      have inc {i j : ℕ} (path : Relation.TransGen (fun u v => (u, v) ∈ edges) i j) :
          stamp i < stamp j := by
        induction path using Relation.TransGen.trans_induction_on with
        | single he =>
          obtain ⟨hi, hj, hlt, _⟩ := ho _ he
          simpa only [stamp, dite_eq_left hi, dite_eq_left hj] using hlt
        | trans _ _ h₁ h₂ => exact lt_trans h₁ h₂
      exact fun i path => (lt_irrefl (stamp i)) (inc path)
  · let σ (k : Fin 2) := if k = 0 then a else b
    refine ⟨σ, ⟨?_, ?_, ?_⟩, fun j => (hj j).1, ?_⟩
    · intro k
      exact if h : k = 0 then by simpa [σ, h] using ha else by simpa [σ, h] using hb
    · intro j k l e
      have h := (hj j).1
      change (if k = 0 then a else b) j = (if l = 0 then a else b) j at e
      split at e <;> split at e <;> omega
    · intro i j he k l
      obtain ⟨_, _, h₁, h₂, h₃, h₄⟩ := ho (i.val, j.val) he
      change (if k = 0 then a else b) i + 1 ≤ (if l = 0 then a else b) j
      split <;> split
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
    · exact (Finset.sum_le_sum (fun j _ => (hj j).2)).trans ht

private theorem as_column {n : ℕ} {l : List ℕ} (h : n = l.length) :
    ∃ a : Fin n → ℕ, l = List.ofFn a := by
  subst n
  exact ⟨l.get, (List.ofFn_get l).symm⟩

private theorem verify_sound {x y : Word} {ds : List ℕ} {edges : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (ds, edges, K)) (h : verify (x, y)) :
    WellFormed (ds, edges, K) ∧ O2UnitChainsNoWaitTotalTardinessFeasible (ds, edges, K) := by
  obtain ⟨hd, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  cases hy : bitDecode (α := Certificate) y with
  | none => simp [verify, hy] at h
  | some cert =>
    obtain ⟨rs, as, bs, ts⟩ := cert
    have hw := (decode_pair_fields hy).2
    obtain ⟨ha, hw'⟩ := decode_pair_fields hw
    obtain ⟨hb, ht⟩ := decode_pair_fields hw'
    simp only [verify, hx, hy, Option.isSome_some, Bool.and_eq_true, true_and, shape,
      sameLength_spec hd ha, sameLength_spec hd hb, sameLength_spec hd ht, and_assoc] at h
    obtain ⟨hr, hr', la, lb, lt, hc⟩ := h
    obtain ⟨a, rfl⟩ := as_column la
    obtain ⟨b, rfl⟩ := as_column lb
    obtain ⟨t, rfl⟩ := as_column lt
    exact pass_sound ((check_spec hd he hk hw (spans_of_covers hd hr)
      (spans_of_covers he hr')).mp hc)

/-! ### Constructing a certificate -/

private def certificate {n : ℕ} (m : ℕ) (a b t : Fin n → ℕ) : Certificate :=
  (List.range (m + 1), List.ofFn a, List.ofFn b, List.ofFn t)

private theorem verify_complete {x : Word} {ds : List ℕ} {edges : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (ds, edges, K)) {a b t : Fin ds.length → ℕ}
    (h : Pass ds edges K a b t) : verify (x, bitEncode (certificate x.length a b t)) := by
  obtain ⟨hd, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  have hr := covers_range hd (decoded_fst_list_length_le hx)
  have hr' := covers_range he (decoded_middle_list_length_le hx)
  have hw := bitDecode_bitEncode (List.ofFn a, List.ofFn b, List.ofFn t)
  obtain ⟨ha, hw'⟩ := decode_pair_fields hw
  obtain ⟨hb, ht⟩ := decode_pair_fields hw'
  have hc := (check_spec hd he hk hw (spans_of_covers hd hr) (spans_of_covers he hr')).mpr h
  simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.and_eq_true, true_and]
  have enc : bitEncode (certificate x.length a b t) =
      delimit (bitEncode (List.range (x.length + 1))) ++
        bitEncode (List.ofFn a, List.ofFn b, List.ofFn t) := rfl
  simp only [enc, firstFrame_delimit, afterFrame_delimit, shape, Bool.and_eq_true,
    sameLength_spec hd ha, sameLength_spec hd hb, sameLength_spec hd ht, List.length_ofFn]
  exact ⟨⟨⟨⟨⟨hr, hr'⟩, trivial⟩, trivial⟩, trivial⟩, hc⟩

-- Removing idle slots preserves order and, crucially, consecutive occupied times.
private theorem compact {ds : List ℕ} {edges : List (ℕ × ℕ)} {K : ℕ}
    (hw : WellFormed (ds, edges, K))
    (hf : O2UnitChainsNoWaitTotalTardinessFeasible (ds, edges, K)) :
    ∃ a b t, Pass ds edges K a b t ∧ ∀ j,
      a j ≤ 2 * ds.length ∧ b j ≤ 2 * ds.length ∧ t j ≤ 2 * ds.length + 1 := by
  change ChainsWellFormed ds.length edges at hw
  obtain ⟨hn, he, hu, hv, _⟩ := hw
  obtain ⟨σ, ⟨hinj, _, hp⟩, hnow, hsum⟩ := hf
  let S := Finset.univ.image (σ 0) ∪ Finset.univ.image (σ 1)
  have hm₀ (j) : σ 0 j ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hm₁ (j) : σ 1 j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let rank (u : ℕ) := (S.filter (· < u)).card
  have small (u) : rank u ≤ 2 * ds.length := by
    refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
    rw [two_mul]
    exact Nat.add_le_add (Finset.card_image_le.trans (by simp))
      (Finset.card_image_le.trans (by simp))
  have early (u) : rank u ≤ u := by
    exact (Finset.card_le_card (t := Finset.range u)
      (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)).trans_eq (Finset.card_range u)
  have strict {u v} (hu : u ∈ S) (h : u < v) : rank u < rank v := by
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right S (fun _ _ e => lt_trans e h), ?_⟩
    intro sub
    exact (lt_irrefl u) (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hu, h⟩))).2
  have step {u v} (hu : u ∈ S) (h : u + 1 = v) : rank u + 1 = rank v := by
    subst v
    refine Nat.le_antisymm (strict hu (Nat.lt_succ_self u))
      ((Finset.card_le_card ?_).trans (Finset.card_insert_le u (S.filter (· < u))))
    intro x hx
    obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun hne =>
      Finset.mem_filter.mpr ⟨hm, by omega⟩)
  have inj (k : Fin 2) (hm : ∀ j, σ k j ∈ S) : Function.Injective (fun j => rank (σ k j)) := by
    intro i j eq
    apply hinj k
    exact le_antisymm (le_of_not_gt (fun h => (strict (hm j) h).ne eq.symm))
      (le_of_not_gt (fun h => (strict (hm i) h).ne eq))
  let a := fun j => rank (σ 0 j)
  let b := fun j => rank (σ 1 j)
  let t := fun j => max (a j) (b j) + 1 - ds.get j
  refine ⟨a, b, t, ⟨?_, ?_, inj 0 hm₀, inj 1 hm₁, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i j h => List.nodup_iff_injective_get.mp hn
      (hu _ (List.get_mem _ _) _ (List.get_mem _ _) h)
  · exact fun i j h => List.nodup_iff_injective_get.mp hn
      (hv _ (List.get_mem _ _) _ (List.get_mem _ _) h)
  · rintro ⟨u, v⟩ h
    obtain ⟨hi, hj⟩ := he _ h
    have e := hp ⟨u, hi⟩ ⟨v, hj⟩ h
    exact ⟨hi, hj, strict (hm₀ _) (e 0 0), strict (hm₀ _) (e 0 1),
      strict (hm₁ _) (e 1 0), strict (hm₁ _) (e 1 1)⟩
  · exact fun j => ⟨(hnow j).imp (step (hm₀ j)) (step (hm₁ j)), le_rfl⟩
  · refine le_trans (Finset.sum_le_sum ?_) hsum
    exact fun j _ => Nat.sub_le_sub_right (Nat.succ_le_succ (max_le_max (early _) (early _))) _
  · intro j
    exact ⟨small _, small _, (Nat.sub_le _ _).trans (Nat.succ_le_succ (max_le (small _) (small _)))⟩

private theorem short {n m : ℕ} (hn : n ≤ m) {a b t : Fin n → ℕ}
    (h : ∀ j, a j ≤ 2 * n ∧ b j ≤ 2 * n ∧ t j ≤ 2 * n + 1) :
    (bitEncode (certificate m a b t)).length ≤ 100 * (m + 1) ^ 2 := by
  let L := 2 * m + 2
  have col (f : Fin n → ℕ) (hf : ∀ i, f i ≤ 2 * n + 1) :
      (bitEncode (List.ofFn f)).length ≤ L * (2 * L + 1) := by
    apply bounded_nat_list_encode_length_le
    · rw [List.length_ofFn]; omega
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      have := hf i
      omega
  have ha := col a (fun i => (h i).1.trans (Nat.le_succ _))
  have hb := col b (fun i => (h i).2.1.trans (Nat.le_succ _))
  have ht := col t (fun i => (h i).2.2)
  have hr := bounded_nat_list_encode_length_le (List.range (m + 1)) L
    (by rw [List.length_range]; omega) (fun x hx => (List.mem_range.mp hx).trans_le (by omega))
  change (delimit (bitEncode (List.range (m + 1))) ++ (delimit (bitEncode (List.ofFn a)) ++
    (delimit (bitEncode (List.ofFn b)) ++ bitEncode (List.ofFn t)))).length ≤ _
  simp only [List.length_append, length_delimit]
  have : 7 * (L * (2 * L + 1)) + 3 ≤ 100 * (m + 1) ^ 2 := by unfold L; nlinarith
  omega

/-- **NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|ΣT_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem o2UnitChainsNoWaitTotalTardiness_mem_NP :
    o2UnitChainsNoWaitTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x with
  | none => simp [o2UnitChainsNoWaitTotalTardinessDec, hx, verify]
  | some i =>
    obtain ⟨ds, edges, K⟩ := i
    simp only [o2UnitChainsNoWaitTotalTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨a, b, t, h, hb⟩ := compact hw hf
      exact ⟨_, by simpa using short (decoded_fst_list_length_le hx) hb, verify_complete hx h⟩
    · exact fun ⟨_, _, h⟩ => verify_sound hx h

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness
