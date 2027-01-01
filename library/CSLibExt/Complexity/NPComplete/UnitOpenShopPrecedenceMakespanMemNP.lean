/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn
import Mathlib.Order.Preorder.Finite

/-!
# OPEN SHOP O|p_ij=1;prec|Cmax belongs to NP

The certificate lists one row per job and one start time per machine within each row.
A row starts with a framed job index, followed by a list of cells. A cell starts with a
framed machine index and ends with the binary start time. We run the checks on the canonical
encodings of the decoded instance and certificate. `Table` records how the checks read the tags.
Binary position tags let the verifier compare operations in nested frame loops. An adjacent
comparison and a range check certify all tags at once. The verifier compares every pair of
operations sharing a job or machine, and every pair of operations across a precedence arc.
The latter check already excludes cycles, since there is at least one machine.

Only listed jobs contribute rows: if there are none, even an exponentially large machine
count needs no certificate bits. Otherwise the input lists every operation explicitly.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
  (UnitFlowShopPrecedenceMakespanInstance UnitJobs WellFormed Prec)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.PolyTimeKit (Decodable length_bitEncode_list_le length_bitEncode_prod
  size_le_self)

private abbrev Word := List Bool
private abbrev Certificate := List (ℕ × List (ℕ × ℕ))

private def tag (b : Word) : ℕ := decodeNat (firstFrame b)

private def time (b : Word) : ℕ := decodeNat (afterFrame b)

/-! ### Checking the numbering of a list of records -/

-- Empty frames pad the two ends; actual records must be nonempty.
private def step (_c a b : Word) : Bool :=
  a.isEmpty || b.isEmpty || decide (tag a < tag b)

private def numbered (x : Word) : Bool :=
  allF (fun xs a => !a.isEmpty && frameLt (firstFrame a) xs) x x &&
    all2 step [] (delimit [] ++ x) (x ++ delimit [])

private structure Table {n : ℕ} (x : Word) (r : Fin n → Word) : Prop where
  split : undelimitBlocks x = some (List.ofFn r)
  index : ∀ i, tag (r i) = i.val

private theorem adjacent_iff {bs : List Word} (hne : ∀ a ∈ bs, a ≠ []) :
    all2 step [] (delimit [] ++ (bs.map delimit).flatten)
      ((bs.map delimit).flatten ++ delimit []) = true ↔ bs.IsChain (fun a b => tag a < tag b) := by
  have h₁ : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := by simp
  have h₂ : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by simp
  let R (a b : Word) := step [] a b = true
  have hpad : all2 step [] (delimit [] ++ (bs.map delimit).flatten)
      ((bs.map delimit).flatten ++ delimit []) = true ↔ ([] :: bs ++ [[]]).IsChain R := by
    rw [h₁, h₂, all2_frames, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    exact and_congr_right fun _ => ⟨fun h _ _ hp => h _ hp, fun h ⟨_, _⟩ hp => h hp⟩
  rw [hpad, List.cons_append, List.isChain_cons, List.isChain_append]
  constructor
  · rintro ⟨_, h, _⟩
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at h ⊢
    intro a b l₁ l₂ he
    have ha := hne a (by simp [he])
    have hb := hne b (by simp [he])
    simpa [R, step, ha, hb] using h he
  · intro h
    refine ⟨fun _ _ => rfl, h.imp (fun _ _ hab => by simp [R, step, hab]), by simp,
      fun a _ b hb => ?_⟩
    simp only [List.head?_cons, Option.mem_some_iff] at hb
    simp [R, step, hb]

private theorem numbering {n : ℕ} {x : Word} {r : Fin n → Word}
    (hx : undelimitBlocks x = some (List.ofFn r)) :
    numbered x = true ↔ (∀ i, r i ≠ []) ∧ ∀ i, tag (r i) = i.val := by
  have ht : Trans (fun a b => tag a < tag b) (fun a b => tag a < tag b)
      (fun a b => tag a < tag b) := ⟨fun h k => lt_trans h k⟩
  unfold numbered
  rw [Bool.and_eq_true]
  simp only [allF, frameLt, hx, List.all_eq_true, List.forall_mem_ofFn_iff, Bool.and_eq_true,
    Bool.not_eq_true', List.length_ofFn, decide_eq_true_eq]
  rw [blocks_decode_sound hx]
  constructor
  · rintro ⟨hb, hs⟩
    have hn (i) : r i ≠ [] := by simpa using (hb i).1
    rw [adjacent_iff (List.forall_mem_ofFn_iff.mpr hn), List.isChain_iff_pairwise,
      List.pairwise_ofFn] at hs
    let f : Fin n → Fin n := fun i => ⟨tag (r i), (hb i).2⟩
    have hf : StrictMono f := fun _ _ h => hs h
    exact ⟨hn, fun i => congrArg Fin.val (congrFun hf.eq_id i)⟩
  · rintro ⟨hn, hi⟩
    rw [adjacent_iff (List.forall_mem_ofFn_iff.mpr hn), List.isChain_iff_pairwise,
      List.pairwise_ofFn]
    exact ⟨fun i => ⟨by simpa using hn i, lt_of_eq_of_lt (hi i) i.isLt⟩,
      fun i j h => by rw [hi, hi]; exact h⟩

private theorem readTable {x : Word} {bs : List Word} {n : ℕ}
    (hx : undelimitBlocks x = some bs) (hlen : bs.length = n) (hn : numbered x = true) :
    ∃ r : Fin n → Word, Table x r := by
  subst n
  have hs : undelimitBlocks x = some (List.ofFn bs.get) := by rw [List.ofFn_get, hx]
  exact ⟨bs.get, hs, ((numbering hs).mp hn).2⟩

private def record (i : ℕ) (b : Word) := delimit (encodeNat i) ++ b

private def writeTable {α : Type} {n : ℕ} (f : Fin n → α) :=
  List.ofFn fun i => (i.val, f i)

private theorem writeTable_spec {α : Type} [inst : BitstringEncoding α] {n : ℕ} (f : Fin n → α) :
    Table (bitEncode (writeTable f)) (fun i => record i.val (bitEncode (f i))) ∧
      numbered (bitEncode (writeTable f)) = true := by
  have hi (i : Fin n) : tag (record i.val (bitEncode (f i))) = i.val := by
    simp only [tag, record, firstFrame_delimit, decode_encodeNat]
  have hs : undelimitBlocks (bitEncode (writeTable f)) =
      some (List.ofFn fun i => record i.val (bitEncode (f i))) := by
    rw [writeTable, PolyRaw.encode_list, List.map_ofFn]
    exact undelimitBlocks_flatten_delimit _
  refine ⟨⟨hs, hi⟩, (numbering hs).mpr ⟨fun i he => ?_, hi⟩⟩
  have := congrArg List.length he
  simp [record, length_delimit] at this

private def cross (P : Word → Word → Bool) (x y : Word) :=
  allF (fun ys a => allF P a ys) y x

private theorem Table.all_iff {n : ℕ} {x : Word} {r : Fin n → Word} (h : Table x r)
    (P : Word → Word → Bool) (c : Word) : allF P c x = true ↔ ∀ i, P c (r i) = true := by
  simp only [allF, h.split, List.all_eq_true, List.forall_mem_ofFn_iff]

private theorem Table.cross_iff {n m : ℕ} {x y : Word} {r : Fin n → Word} {s : Fin m → Word}
    (h : Table x r) (k : Table y s) (P : Word → Word → Bool) :
    cross P x y = true ↔ ∀ i j, P (r i) (s j) = true := by
  simp only [cross, h.all_iff, k.all_iff]

private theorem Table.at_index {n : ℕ} {x : Word} {r : Fin n → Word} (h : Table x r)
    (a : ℕ) (ha : a < n) : frameAt (encodeNat a) x = r ⟨a, ha⟩ := by
  simp only [frameAt, h.split, decode_encodeNat]
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn]

/-! ### The verifier -/

private def unitRows (m p : Word) : Bool :=
  decide (decodeNat [] < decodeNat m) && allF (fun d row => frameCountEq d row &&
    allF (fun _ a => decide (decodeNat a = decodeNat [true])) [] row) m p

private def shape (m p w : Word) : Bool :=
  all2 (fun _ _ _ => true) [] p w && numbered w &&
    allF (fun d r => frameCountEq d (afterFrame r) && numbered (afterFrame r)) m w

private def rowCheck (d r : Word) : Bool :=
  allF (fun b a => decide (time a < decodeNat b)) d (afterFrame r) &&
    cross (fun a b => !decide (time a = time b) || decide (tag a = tag b))
      (afterFrame r) (afterFrame r)

private def machineCheck (r s : Word) : Bool :=
  decide (tag r = tag s) || cross (fun a b => !decide (tag a = tag b) ||
    !decide (time a = time b)) (afterFrame r) (afterFrame s)

private def arcCheck (w e : Word) : Bool :=
  frameLt (firstFrame e) w && frameLt (afterFrame e) w &&
    cross (fun a b => decide (time a < time b)) (afterFrame (frameAt (firstFrame e) w))
      (afterFrame (frameAt (afterFrame e) w))

private def constraints (a d w : Word) : Bool :=
  allF rowCheck d w && cross machineCheck w w && allF arcCheck w a

private def check (m p a d w : Word) : Bool :=
  unitRows m p && shape m p w && constraints a d w

private def verify (q : Word × Word) : Bool :=
  (bitDecode (α := UnitFlowShopPrecedenceMakespanInstance) q.1).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1))
      (firstFrame (afterFrame (afterFrame q.1))) (afterFrame (afterFrame (afterFrame q.1))) q.2

private theorem unitRows_iff {M : ℕ} {P : List (List ℕ)} :
    unitRows (bitEncode M) (bitEncode P) = true ↔ 0 < M ∧ UnitJobs M P := by
  simp only [unitRows, UnitJobs, allF, frameCountEq, PolyRaw.encode_list,
    undelimitBlocks_flatten_delimit, List.length_map, List.all_eq_true, List.forall_mem_map,
    Bool.and_eq_true, decide_eq_true_eq, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
  rfl

private theorem counts_iff {w : Word} {P : List (List ℕ)} :
    all2 (fun _ _ _ => true) [] (bitEncode P) w = true ↔
      ∃ bs, undelimitBlocks w = some bs ∧ bs.length = P.length := by
  rw [PolyRaw.encode_list, all2, undelimitBlocks_flatten_delimit]
  cases undelimitBlocks w with
  | none => simp
  | some bs =>
    simp only [List.length_map, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      implies_true, and_true, Option.some.injEq, exists_eq_left']
    exact eq_comm

private theorem shape_read {w : Word} {M : ℕ} {P : List (List ℕ)}
    (hs : shape (bitEncode M) (bitEncode P) w = true) :
    ∃ (r : Fin P.length → Word) (c : Fin P.length → Fin M → Word),
      Table w r ∧ ∀ j, Table (afterFrame (r j)) (c j) := by
  rw [shape, Bool.and_eq_true, Bool.and_eq_true, counts_iff] at hs
  obtain ⟨⟨⟨bs, hbs, hl⟩, hn⟩, hrows⟩ := hs
  obtain ⟨r, hr⟩ := readTable hbs hl hn
  rw [hr.all_iff] at hrows
  have hc (j) : ∃ f : Fin M → Word, Table (afterFrame (r j)) f := by
    obtain ⟨hcnt, hnum⟩ := Bool.and_eq_true_iff.mp (hrows j)
    cases he : undelimitBlocks (afterFrame (r j)) with
    | none => simp [frameCountEq, he] at hcnt
    | some cs =>
      simp only [frameCountEq, he, decide_eq_true_eq, BinaryNatEncoding.bitEncode_nat,
        decode_encodeNat] at hcnt
      exact readTable he hcnt hnum
  choose c h using hc
  exact ⟨r, c, hr, h⟩

private theorem arcs_iff {n m : ℕ} {w : Word} {A : List (ℕ × ℕ)}
    {r : Fin n → Word} {c : Fin n → Fin m → Word}
    (hr : Table w r) (hc : ∀ j, Table (afterFrame (r j)) (c j)) :
    allF arcCheck w (bitEncode A) = true ↔ (∀ e ∈ A, e.1 < n ∧ e.2 < n) ∧
      ∀ i j : Fin n, Prec A i j → ∀ k l, time (c i k) < time (c j l) := by
  simp only [allF, PolyRaw.encode_list, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.forall_mem_map, arcCheck, PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit,
    BinaryNatEncoding.bitEncode_nat, Bool.and_eq_true, frameLt, hr.split, List.length_ofFn,
    decode_encodeNat, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun e he => (h e he).1, fun i j hij => ?_⟩
    have ht := (h (i.val, j.val) hij).2
    rw [hr.at_index _ i.isLt, hr.at_index _ j.isLt, (hc i).cross_iff (hc j)] at ht
    exact fun k l => of_decide_eq_true (ht k l)
  · rintro ⟨hb, ht⟩ e he
    obtain ⟨hi, hj⟩ := hb e he
    refine ⟨⟨hi, hj⟩, ?_⟩
    rw [hr.at_index _ hi, hr.at_index _ hj, (hc _).cross_iff (hc _)]
    exact fun k l => decide_eq_true (ht ⟨_, hi⟩ ⟨_, hj⟩ he k l)

private theorem constraints_iff {n m D : ℕ} {w : Word} {A : List (ℕ × ℕ)}
    {r : Fin n → Word} {c : Fin n → Fin m → Word}
    (hr : Table w r) (hc : ∀ j, Table (afterFrame (r j)) (c j)) :
    constraints (bitEncode A) (bitEncode D) w = true ↔ (∀ e ∈ A, e.1 < n ∧ e.2 < n) ∧
      UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule m n A (fun k j => time (c j k)) ∧
      ∀ k j, time (c j k) + 1 ≤ D := by
  rw [constraints, Bool.and_eq_true, Bool.and_eq_true, hr.all_iff, hr.cross_iff hr,
    arcs_iff hr hc]
  simp only [rowCheck, Bool.and_eq_true, Table.all_iff (hc _), Table.cross_iff (hc _) (hc _),
    BinaryNatEncoding.bitEncode_nat, decode_encodeNat, machineCheck, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, hr.index, Table.index (hc _),
    Fin.val_inj]
  constructor
  · rintro ⟨⟨hj, hm⟩, hb, ha'⟩
    refine ⟨hb, ⟨fun k i j he => ?_, fun j k l he => ?_, ha'⟩, fun k j => (hj j).1 k⟩
    · exact (hm i j).resolve_right fun h => ((h k k).resolve_left (not_not_intro rfl)) he
    · exact ((hj j).2 k l).resolve_left (not_not_intro he)
  · rintro ⟨hb, ⟨hm, hj, ha'⟩, ht⟩
    refine ⟨⟨fun j => ⟨fun k => ht k j, fun k l => ?_⟩, fun i j => ?_⟩, hb, ha'⟩
    · exact or_iff_not_imp_left.mpr fun h => hj j (not_not.mp h)
    · by_cases he : i = j
      · exact Or.inl he
      refine Or.inr fun k l => or_iff_not_imp_left.mpr fun h => ?_
      obtain rfl := not_not.mp h
      exact fun eq => he (hm k eq)

private def certificate {m n : ℕ} (σ : Fin m → Fin n → ℕ) :=
  bitEncode (writeTable fun j => writeTable fun k => σ k j)

private theorem check_sound {w : Word} {M D : ℕ} {P : List (List ℕ)} {A : List (ℕ × ℕ)}
    (h : verify (bitEncode (M, P, A, D), w) = true) :
    WellFormed (M, P, A, D) ∧ UnitOpenShopPrecedenceMakespanFeasible (M, P, A, D) := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and] at h
  simp only [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit, check, Bool.and_eq_true,
    unitRows_iff] at h
  obtain ⟨⟨⟨hM, hj⟩, hs⟩, ht⟩ := h
  obtain ⟨r, c, hr, hc⟩ := shape_read hs
  obtain ⟨hb, hσ, hD⟩ := (constraints_iff hr hc).mp ht
  refine ⟨⟨hM, hj, hb, ?_⟩, ⟨fun k j => time (c j k), hσ, hD⟩⟩
  let k : Fin M := ⟨0, hM⟩
  have inc {i j : Fin P.length} (hij : Relation.TransGen (Prec A) i j) :
      time (c i k) < time (c j k) := by
    induction hij with
    | single he => exact hσ.2.2 _ _ he k k
    | tail _ he ih => exact lt_trans ih (hσ.2.2 _ _ he k k)
  exact fun j hcycle => lt_irrefl _ (inc hcycle)

private theorem check_complete {M D : ℕ} {P : List (List ℕ)} {A : List (ℕ × ℕ)}
    (hw : WellFormed (M, P, A, D))
    {σ : Fin M → Fin P.length → ℕ}
    (hσ : UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule M P.length A σ)
    (ht : ∀ k j, σ k j + 1 ≤ D) : verify (bitEncode (M, P, A, D), certificate σ) = true := by
  let cells (j : Fin P.length) (k : Fin M) := σ k j
  let rows (j : Fin P.length) := writeTable (cells j)
  let r (j : Fin P.length) := record j.val (bitEncode (rows j))
  let c (j : Fin P.length) (k : Fin M) := record k.val (bitEncode (cells j k))
  have hr : Table (certificate σ) r := (writeTable_spec rows).1
  have he (j) : afterFrame (r j) = bitEncode (rows j) := afterFrame_delimit _ _
  have hc (j) : Table (afterFrame (r j)) (c j) := by
    rw [he]
    exact (writeTable_spec (cells j)).1
  have htime (j k) : time (c j k) = σ k j := by
    simp [time, c, record, cells]
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  simp only [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit, check, Bool.and_eq_true,
    unitRows_iff, constraints_iff hr hc]
  refine ⟨⟨⟨hw.1, hw.2.1⟩, ?_⟩, hw.2.2.1, ?_⟩
  · rw [shape, Bool.and_eq_true, Bool.and_eq_true, counts_iff, hr.all_iff]
    refine ⟨⟨⟨_, hr.split, List.length_ofFn⟩, (writeTable_spec rows).2⟩, fun j => ?_⟩
    rw [Bool.and_eq_true, frameCountEq, (hc j).split, decide_eq_true_eq, List.length_ofFn,
      BinaryNatEncoding.bitEncode_nat, decode_encodeNat, he]
    exact ⟨rfl, (writeTable_spec (cells j)).2⟩
  · simp only [htime]
    exact ⟨hσ, ht⟩

/-! ### Polynomial running time on raw input and certificate bits -/

private theorem polyCross {P : Word → Word → Bool}
    (h : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {x y : Word → Word} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => cross P (x s) (y s) :=
  polyAllF (P := fun ys a => allF P a ys) (polyAllF h polyAfterFrame polyFirstFrame) hy hx

private theorem polyNumbered {x : Word → Word} (hx : IsPolyTime x) :
    IsPolyTime fun s => numbered (x s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hstep : IsPolyTime fun s => step (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or ((g.comp f).comp polyIsEmpty) ((g.comp g).comp polyIsEmpty))
      (polyNatLt ((g.comp f).comp f) ((g.comp g).comp f))
  exact combine Bool.and
    (polyAllF (P := fun xs a => !a.isEmpty && frameLt (firstFrame a) xs)
      (combine Bool.and (polyNotB (g.comp polyIsEmpty)) (polyFrameLt (g.comp f) f)) hx hx)
    (polyAll2 hstep (polyConst []) (polyPack (polyConst []) hx) (polyAppend hx (polyConst _)))

private theorem polyCheck {m p a d w : Word → Word} (hm : IsPolyTime m) (hp : IsPolyTime p)
    (ha : IsPolyTime a) (hd : IsPolyTime d) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (m s) (p s) (a s) (d s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have nil := polyConst []
  have heq := polyNatEq (f.comp f) (g.comp f)
  have ht := polyNatEq (f.comp g) (g.comp g)
  have hu : IsPolyTime fun s => unitRows (m s) (p s) :=
    combine Bool.and (polyNatLt nil hm)
      (polyAllF (P := fun b row => frameCountEq b row &&
        allF (fun _ x => decide (decodeNat x = decodeNat [true])) [] row)
        (combine Bool.and (polyFrameCountEq f g)
          (polyAllF (P := fun _ x => decide (decodeNat x = decodeNat [true]))
            (polyNatEq g (polyConst [true])) nil g)) hm hp)
  have hs : IsPolyTime fun s => shape (m s) (p s) (w s) :=
    combine Bool.and (combine Bool.and
      (polyAll2 (P := fun _ _ _ => true) (nil.comp polyIsEmpty) nil hp hw) (polyNumbered hw))
      (polyAllF (P := fun b r => frameCountEq b (afterFrame r) && numbered (afterFrame r))
        (combine Bool.and (polyFrameCountEq f (g.comp g)) (polyNumbered (g.comp g))) hm hw)
  have hr : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAllF (P := fun b x => decide (time x < decodeNat b))
      (polyNatLt (g.comp g) f) f (g.comp g))
      (polyCross (P := fun x y => !decide (time x = time y) || decide (tag x = tag y))
        (combine Bool.or (polyNotB ht) heq) (g.comp g) (g.comp g))
  have hmch : IsPolyTime fun s => machineCheck (firstFrame s) (afterFrame s) :=
    combine Bool.or heq (polyCross (P := fun x y => !decide (tag x = tag y) ||
      !decide (time x = time y)) (combine Bool.or (polyNotB heq) (polyNotB ht))
        (f.comp g) (g.comp g))
  have harc : IsPolyTime fun s => arcCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (g.comp f) f) (polyFrameLt (g.comp g) f))
      (polyCross (P := fun x y => decide (time x < time y)) (polyNatLt (f.comp g) (g.comp g))
        ((polyFrameAt (g.comp f) f).comp g) ((polyFrameAt (g.comp g) f).comp g))
  exact combine Bool.and (combine Bool.and hu hs)
    (combine Bool.and (combine Bool.and (polyAllF hr hd hw) (polyCross hmch hw hw))
      (polyAllF harc hw ha))

private theorem checks_verify : DecodedInputTests.Checks
    (fun z : UnitFlowShopPrecedenceMakespanInstance × Certificate =>
      verify (bitEncode z.1, bitEncode z.2) = true) := by
  obtain ⟨C, hC, he⟩ := Decodable.canon (α := UnitFlowShopPrecedenceMakespanInstance × Certificate)
  have x := hC.comp polyFirstFrame
  have w := hC.comp polyAfterFrame
  have rest := x.comp polyAfterFrame
  have last := rest.comp polyAfterFrame
  refine ⟨_, polyCheck (x.comp polyFirstFrame) (rest.comp polyFirstFrame)
    (last.comp polyFirstFrame) (last.comp polyAfterFrame) w, ?_⟩
  rintro s ⟨i, c⟩ hs
  simp only [Function.comp_apply, he _ _ hs, PolyRaw.encode_pair, firstFrame_delimit,
    afterFrame_delimit, verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]

/-! ### Certificate length -/

private theorem table_length {α : Type} [inst : BitstringEncoding α] {n L B : ℕ} {f : Fin n → α}
    (hn : n ≤ L) (hf : ∀ i, (bitEncode (f i)).length ≤ B) :
    (bitEncode (writeTable f)).length ≤ L * (4 * L + 2 * B + 3) := by
  refine (length_bitEncode_list_le (m := 2 * L + 1 + B) ?_).trans ?_
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _
      ((size_le_self i.val).trans (i.isLt.le.trans hn)))) (hf i)
  · rw [writeTable, List.length_ofFn]
    exact Nat.mul_le_mul hn (by omega)

private theorem certificate_length {x : Word} {m D : ℕ} {P : List (List ℕ)} {A : List (ℕ × ℕ)}
    (hx : bitDecode x = some (m, P, A, D)) (hj : UnitJobs m P)
    {σ : Fin m → Fin P.length → ℕ} (ht : ∀ k j, σ k j + 1 ≤ D) :
    (certificate σ).length ≤ 25 * (x.length + 1) ^ 3 := by
  obtain ⟨mw, rest, rfl, _, hrest⟩ := decoded_pair_parts hx
  obtain ⟨pw, last, rfl, hp, he⟩ := decoded_pair_parts hrest
  obtain ⟨aw, dw, rfl, _, hd⟩ := decoded_pair_parts he
  let L := (delimit mw ++ (delimit pw ++ (delimit aw ++ dw))).length + 1
  have hpL : pw.length ≤ L := by simp only [L, List.length_append, length_delimit]; omega
  have hdL : D.size ≤ L := by
    have hD : decodeNat dw = D := Option.some.inj hd
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le dw
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hD,
      BinaryNatEncoding.length_encodeNat] at h
    simp only [L, List.length_append, length_delimit]
    omega
  have hn := (decoded_list_length_le hp).trans hpL
  have hrow (j : Fin P.length) : (bitEncode (writeTable fun k => σ k j)).length ≤
      L * (4 * L + 2 * L + 3) := by
    have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hp
    have hj' := List.get_mem P j
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hj')
    rw [(hj _ hj').1] at hle
    refine table_length (hle.trans (hsum.trans hpL)) fun k => ?_
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Nat.le_of_succ_le (ht k j))).trans hdL
  have hpos : 1 ≤ L := Nat.succ_pos _
  have h₁ : L ≤ L * L := Nat.le_mul_of_pos_left _ hpos
  have h₂ : L * L ≤ L * L * L := Nat.le_mul_of_pos_right _ hpos
  exact (table_length hn hrow).trans (show L * (4 * L + 2 * (L * (4 * L + 2 * L + 3)) + 3)
    ≤ 25 * L ^ 3 from by nlinarith)

/-- **OPEN SHOP O|p_ij=1;prec|Cmax belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem unitOpenShopPrecedenceMakespan_mem_NP :
    unitOpenShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable UnitFlowShopPrecedenceMakespanInstance :=
    fun _ h => h.comp (Decodable.isSome (α := UnitFlowShopPrecedenceMakespanInstance))
  have hc : PolyDecodable Certificate := fun _ h => h.comp (Decodable.isSome (α := Certificate))
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ UnitOpenShopPrecedenceMakespanFeasible i)
    (check := fun i c => verify (bitEncode i, bitEncode c) = true) hi hc
    (Polynomial.C 25 * (Polynomial.X + 1) ^ 3) (fun x => ?_) checks_verify ?_ ?_
  · cases hx : bitDecode (α := UnitFlowShopPrecedenceMakespanInstance) x <;>
      simp [unitOpenShopPrecedenceMakespanDec, hx]
  · rintro ⟨m, P, A, D⟩ c h
    exact check_sound h
  · rintro x ⟨m, P, A, D⟩ hx ⟨hw, σ, hσ, ht⟩
    exact ⟨writeTable fun j => writeTable fun k => σ k j, check_complete hw hσ ht,
      by simpa [certificate] using certificate_length hx hw.2.1 ht⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan
