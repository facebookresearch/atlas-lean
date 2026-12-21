/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClusteringDefs
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# CLUSTERING with a bound on the sum of diameters belongs to NP

The certificate gives a permutation of the point indices, a list of labels in point order,
and a list consisting of the unused budget followed by a diameter bound for each label.
The permutation supplies the loop indices for checking all ordered pairs of points. Since
`K ≤ n`, it also supplies every label for checking surjectivity. The SUBSET-SUM verifier
checks the budget in binary. In particular the loops do not run up to the values of the
numbers in the input. For completeness we use the actual diameters as the bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters

open MetaMathlibExt.Complexity.NPComplete.Clustering (ClusteringInstance)

/-- The diameter `max {d(x, y) : x, y ∈ S}` of a set `S` of elements (`0` for `S = ∅`). -/
def diameter (i : ClusteringInstance) (S : Finset (Fin i.1.length)) : ℕ :=
  S.sup fun x => S.sup fun y => Clustering.distance i x y

/-- Some surjective assignment `c` of the `n` elements to `K` parts makes the sum, over the
parts `Xⱼ = {x : c x = j}`, of the diameters at most `B`. -/
def ClusteringSumOfDiametersFeasible (i : ClusteringInstance) : Prop :=
  ∃ c : Fin i.1.length → Fin i.2.1, Function.Surjective c ∧
    ∑ j : Fin i.2.1, diameter i (Finset.univ.filter fun x => c x = j) ≤ i.2.2

open Classical in
/-- CLUSTERING with the sum of cluster diameters as a decision problem over bitstrings. -/
noncomputable def clusteringSumOfDiametersDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ClusteringInstance) x with
  | some i => decide (Clustering.WellFormed i ∧ ClusteringSumOfDiametersFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameCount StreamScan
open Cslib.Complexity.Karp SSVerify
open Cslib.Complexity.FramedCNF

/-! ### The certificate on decoded data -/

private def Valid (i : ClusteringInstance) (a l d : List ℕ) : Prop :=
  0 < i.2.1 ∧ 0 < i.2.2 ∧ i.2.1 ≤ i.1.length ∧ d.length = i.2.1 ∧
  a.Nodup ∧ a.length = i.1.length ∧ l.length = i.1.length ∧
  (∀ x ∈ a, x < i.1.length) ∧ (∀ row ∈ i.1, row.length = i.1.length) ∧
  (∀ j ∈ l, j < i.2.1) ∧ (∀ j ∈ a, j < i.2.1 → j ∈ l) ∧
  ∀ x ∈ a, ∀ y ∈ a, Clustering.distance i x y = Clustering.distance i y x ∧
    (x = y → Clustering.distance i x y = 0) ∧
    (l.getD x 0 = l.getD y 0 → Clustering.distance i x y ≤ d.getD (l.getD x 0) 0)

private theorem sum_bounds (d : List ℕ) {k : ℕ} (h : d.length = k) :
    ∑ j : Fin k, d.getD j 0 = d.sum := by
  subst k
  rw [← List.sum_ofFn]
  have he : (fun j : Fin d.length => d.getD j 0) = d.get := by
    funext j
    exact List.getD_eq_getElem _ _ j.isLt
  rw [he, List.ofFn_get]

private theorem Valid.sound {i : ClusteringInstance} {a l d : List ℕ} (h : Valid i a l d)
    (hs : d.sum ≤ i.2.2) : Clustering.WellFormed i ∧ ClusteringSumOfDiametersFeasible i := by
  obtain ⟨hk, hb, hkn, hd, hnd, ha, hl, hidx, hrows, hlabel, hcover, hp⟩ := h
  have he : a.toFinset = Finset.range i.1.length := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun x hx => Finset.mem_range.2 (hidx x (List.mem_toFinset.1 hx))
    · rw [List.toFinset_card_of_nodup hnd, Finset.card_range, ha]
  have hi (x : ℕ) (hx : x < i.1.length) : x ∈ a :=
    List.mem_toFinset.1 (he.symm ▸ Finset.mem_range.2 hx)
  have hm (x : Fin i.1.length) : l.getD x 0 ∈ l := by
    have hxl := x.isLt.trans_eq hl.symm
    rw [List.getD_eq_getElem _ _ hxl]
    exact List.getElem_mem hxl
  let c : Fin i.1.length → Fin i.2.1 := fun x => ⟨_, hlabel _ (hm x)⟩
  refine ⟨⟨hrows, fun x hx y hy => (hp x (hi x hx) y (hi y hy)).1,
    fun x hx => (hp x (hi x hx) x (hi x hx)).2.1 rfl, hk, hb⟩, c, ?_, ?_⟩
  · intro j
    obtain ⟨x, hx, hxj⟩ := List.getElem_of_mem (hcover j (hi j (j.isLt.trans_le hkn)) j.isLt)
    refine ⟨⟨x, hx.trans_eq hl⟩, Fin.ext ?_⟩
    exact (List.getD_eq_getElem _ 0 hx).trans hxj
  · refine le_trans ?_ ((sum_bounds d hd).le.trans hs)
    refine Finset.sum_le_sum fun j _ => Finset.sup_le_iff.2 fun x hx =>
      Finset.sup_le_iff.2 fun y hy => ?_
    have hxj := (Finset.mem_filter.1 hx).2
    have hyj := (Finset.mem_filter.1 hy).2
    have hxy := (hp x (hi x x.isLt) y (hi y y.isLt)).2.2
      (congrArg Fin.val (hxj.trans hyj.symm))
    exact (congrArg Fin.val hxj : l.getD x 0 = j.val) ▸ hxy

private theorem valid_of_partition {i : ClusteringInstance} (hw : Clustering.WellFormed i)
    {c : Fin i.1.length → Fin i.2.1} (hc : Function.Surjective c) :
    Valid i (List.range i.1.length) (List.ofFn fun x => (c x).val)
      (List.ofFn fun j => diameter i (Finset.univ.filter fun x => c x = j)) := by
  have hkn : i.2.1 ≤ i.1.length := by simpa using Fintype.card_le_of_surjective c hc
  refine ⟨hw.2.2.2.1, hw.2.2.2.2, hkn, List.length_ofFn, List.nodup_range, List.length_range,
    List.length_ofFn, fun _ h => List.mem_range.1 h, hw.1, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨x, rfl⟩ := List.mem_ofFn.1 hj
    exact (c x).isLt
  · intro j _ hj
    obtain ⟨x, hx⟩ := hc ⟨j, hj⟩
    exact List.mem_ofFn.2 ⟨x, congrArg Fin.val hx⟩
  · intro x hx y hy
    have ix := List.mem_range.1 hx
    have iy := List.mem_range.1 hy
    refine ⟨hw.2.1 x ix y iy, fun h => h ▸ hw.2.2.1 x ix, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using ix), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simpa using iy), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    intro hxy
    exact le_trans (Finset.le_sup (f := fun z : Fin i.1.length => Clustering.distance i x z)
      (Finset.mem_filter.2 ⟨Finset.mem_univ ⟨y, iy⟩, (Fin.ext hxy).symm⟩))
      (Finset.le_sup (Finset.mem_filter.2 ⟨Finset.mem_univ ⟨x, ix⟩, rfl⟩))

/-! ### Checking canonical lists and their sums -/

private abbrev Bits := List Bool

private theorem ss_lists (t w m : Bits) :
    ssCheck (delimit (normalizeNat t) ++ w) m = true ↔
      ∃ ns : List ℕ, w = bitEncode ns ∧ (pick ns m).sum = decodeNat t := by
  have enc (ns : List ℕ) (b : ℕ) : encodeSS ns b = delimit (encodeNat b) ++ bitEncode ns := by
    change delimit (encodeNat b) ++ ns.flatMap (fun a => delimit (encodeNat a)) =
      delimit (encodeNat b) ++ ((ns.map bitEncode).map delimit).flatten
    simp [List.flatMap_def, Function.comp_def]
  rw [normalizeNat_eq_encode_decode]
  constructor
  · intro h
    unfold ssCheck at h
    split at h
    · rename_i ns b he
      have he' := decodeSS_eq_some.1 he
      rw [enc] at he'
      have hb := congrArg firstFrame he'
      have hw := congrArg afterFrame he'
      simp only [firstFrame_delimit, afterFrame_delimit] at hb hw
      have hb' : b = decodeNat t := Cslib.Complexity.SatVerifier.encodeNat_inj.1 hb
      exact ⟨ns, hw.symm, (beq_iff_eq.1 h).trans hb'⟩
    · contradiction
  · rintro ⟨ns, rfl, h⟩
    rw [← enc, ssCheck_encode]
    exact h

/-- The empty selection checks canonical framing without constraining the sum. -/
private def canonical (w : Bits) : Bool := ssCheck (delimit [] ++ w) []

private theorem canonical_iff (w : Bits) :
    canonical w = true ↔ ∃ ns : List ℕ, w = bitEncode ns := by
  have hp (ns : List ℕ) : pick ns [] = [] := by induction ns <;> simp_all [pick]
  change ssCheck (delimit (normalizeNat []) ++ w) [] = true ↔ _
  simp [ss_lists, hp, show decodeNat [] = 0 from rfl]

private def budget (b w : Bits) : Bool :=
  ssCheck (delimit (normalizeNat b) ++ w) (marks [true] w)

private theorem budget_iff (b w : Bits) : budget b w = true ↔
    ∃ ns : List ℕ, w = bitEncode ns ∧ ns.sum = decodeNat b := by
  rw [budget, ss_lists]
  refine exists_congr fun ns => and_congr_right fun he => ?_
  rw [he]
  have hm : marks [true] (bitEncode ns) = List.replicate ns.length true := by
    change marks [true] ((ns.map bitEncode).map delimit).flatten = _
    rw [marks_frames, List.length_map, List.flatten_replicate_singleton]
  rw [hm, Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl]

private theorem indices_distinct (a : List ℕ) :
    countCheck false (bitEncode a) [true, true] = true ↔ a.Nodup := by
  have hinj : Function.Injective (bitEncode : ℕ → Bits) :=
    fun _ _ h => Cslib.Complexity.SatVerifier.encodeNat_inj.1 h
  change countCheck false ((a.map bitEncode).map delimit).flatten _ = true ↔ _
  rw [countCheck, undelimitBlocks_flatten_delimit, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
    List.length_nil, not_le]
  constructor
  · intro h s
    by_cases hs : s ∈ a.map bitEncode
    · exact Nat.le_of_lt_succ (h s hs)
    · simp [List.count_eq_zero_of_not_mem hs]
  · exact fun h s _ => Nat.lt_succ_of_le (h s)

/-! ### The verifier on bit strings -/

private def sameLength (u v : Bits) : Bool := all2 (fun _ _ _ => true) [] u v

private def covers (z j : Bits) : Bool :=
  !decide (decodeNat j < decodeNat (firstFrame z)) ||
    anyF (fun p q => decide (decodeNat q = decodeNat p)) j (afterFrame z)

/-- The context holds a point index, the matrix, the labels and the bounds, in that order. -/
private def pairOK (z y : Bits) : Bool :=
  let x := firstFrame z
  let r := firstFrame (afterFrame z)
  let l := firstFrame (afterFrame (afterFrame z))
  let d := afterFrame (afterFrame (afterFrame z))
  let xy := frameAt y (frameAt x r)
  let yx := frameAt x (frameAt y r)
  let lx := frameAt x l
  let ly := frameAt y l
  decide (decodeNat xy = decodeNat yx) &&
    (!decide (decodeNat x = decodeNat y) || decide (decodeNat xy = 0)) &&
    (!decide (decodeNat lx = decodeNat ly) || !decide (decodeNat (frameAt lx d) < decodeNat xy))

private def checkPairs (z x : Bits) : Bool :=
  allF pairOK (delimit x ++ afterFrame z) (firstFrame z)

private def check (r k b a l d : Bits) : Bool :=
  decide (0 < decodeNat k) && decide (0 < decodeNat b) &&
  (frameLt k r || frameCountEq k r) && frameCountEq k d &&
  countCheck false a [true, true] && sameLength a r && sameLength l r &&
  allF (fun rows x => frameLt x rows) r a && allF (fun rows row => sameLength row rows) r r &&
  allF (fun count j => decide (decodeNat j < decodeNat count)) k l &&
  allF covers (delimit k ++ l) a &&
  allF checkPairs (delimit a ++ (delimit r ++ (delimit l ++ d))) a

private def verifyFields (x a l costs : Bits) : Bool :=
  let b := afterFrame (afterFrame x)
  canonical a && canonical l && budget b costs &&
    check (firstFrame x) (firstFrame (afterFrame x)) b a l (afterFrame costs)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := ClusteringInstance) q.1).isSome &&
    verifyFields q.1 (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

private theorem sameLength_decode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {u v : Bits} {s : List α} {t : List β} (hu : bitDecode u = some s) (hv : bitDecode v = some t) :
    sameLength u v = decide (s.length = t.length) := by
  rw [sameLength, all2_decode (Q := fun _ _ => true) hu hv (by intros; rfl)]
  simp

private theorem at_default {α : Type} [BitstringEncoding α] {s : List α} {u : Bits}
    (hu : bitDecode u = some s) (j : Bits) (a : α) (ha : bitDecode [] = some a) :
    bitDecode (frameAt j u) = some (s.getD (decodeNat j) a) := by
  by_cases hj : decodeNat j < s.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode hu hj
  · change (undelimitBlocks u).bind (List.mapM bitDecode) = some s at hu
    obtain ⟨bs, hb, hs⟩ := Option.bind_eq_some_iff.mp hu
    have hl := (List.mapM_eq_some_iff_forall₂.mp hs).length_eq
    rw [frameAt, hb]
    simpa only [List.getD_eq_default _ _ (show bs.length ≤ decodeNat j by omega),
      List.getD_eq_default _ _ (not_lt.1 hj)] using ha

private theorem nat_at {s : List ℕ} {u : Bits} (hu : bitDecode u = some s) (j : Bits) :
    decodeNat (frameAt j u) = s.getD (decodeNat j) 0 :=
  Option.some.inj (at_default hu j 0 rfl)

private theorem all_indices (p : Bits → Bits → Bool) (z : Bits) (a : List ℕ) :
    allF p z (bitEncode a) = true ↔ ∀ j ∈ a, p z (bitEncode j) = true := by
  change allF p z ((a.map bitEncode).map delimit).flatten = true ↔ _
  rw [allF, undelimitBlocks_flatten_delimit]
  simp

private theorem value_encode (j : ℕ) : decodeNat (bitEncode j) = j :=
  Option.some.inj (bitDecode_bitEncode j)

private theorem covers_iff (k : Bits) (l : List ℕ) (j : ℕ) :
    covers (delimit k ++ bitEncode l) (bitEncode j) = true ↔ (j < decodeNat k → j ∈ l) := by
  have he : anyF (fun p q => decide (decodeNat q = decodeNat p)) (bitEncode j) (bitEncode l) =
      l.any (fun x => decide (x = j)) := by
    refine anyF_decode (bitDecode_bitEncode _) fun b n h => ?_
    rw [value_encode, show decodeNat b = n from Option.some.inj h]
  rw [covers, firstFrame_delimit, afterFrame_delimit, he, value_encode, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or]
  simp

private theorem pairs_iff {i : ClusteringInstance} {r : Bits} (hr : bitDecode r = some i.1)
    (a l d : List ℕ) :
    allF checkPairs (delimit (bitEncode a) ++ (delimit r ++ (delimit (bitEncode l) ++
      bitEncode d))) (bitEncode a) = true ↔
      ∀ x ∈ a, ∀ y ∈ a, Clustering.distance i x y = Clustering.distance i y x ∧
        (x = y → Clustering.distance i x y = 0) ∧
        (l.getD x 0 = l.getD y 0 → Clustering.distance i x y ≤ d.getD (l.getD x 0) 0) := by
  have dist (x y : ℕ) : decodeNat (frameAt (bitEncode y) (frameAt (bitEncode x) r)) =
      Clustering.distance i x y := by
    rw [nat_at (at_default hr _ [] rfl), value_encode, value_encode]
    rfl
  simp only [all_indices, checkPairs, firstFrame_delimit, afterFrame_delimit, pairOK, dist,
    nat_at (bitDecode_bitEncode d), nat_at (bitDecode_bitEncode l), value_encode,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, ← imp_iff_not_or, and_assoc]

private theorem check_iff {i : ClusteringInstance} {r k b : Bits} (hr : bitDecode r = some i.1)
    (hk : decodeNat k = i.2.1) (hb : decodeNat b = i.2.2) (a l d : List ℕ) :
    check r k b (bitEncode a) (bitEncode l) (bitEncode d) = true ↔ Valid i a l d := by
  have rows : allF (fun rows row => sameLength row rows) r r =
      i.1.all (fun row => decide (row.length = i.1.length)) :=
    allF_decode hr fun _ _ h => sameLength_decode h hr
  have kn : (frameLt k r || frameCountEq k r) = true ↔ i.2.1 ≤ i.1.length := by
    rw [frameLt_decode hr, frameCountEq_decode hr, hk, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_true_eq]
    omega
  simp only [check, Bool.and_eq_true, kn]
  simp only [frameCountEq_decode (bitDecode_bitEncode d),
    indices_distinct, sameLength_decode (bitDecode_bitEncode a) hr,
    sameLength_decode (bitDecode_bitEncode l) hr, rows, pairs_iff hr, all_indices,
    covers_iff, frameLt_decode hr, value_encode, hk, hb, List.all_eq_true, decide_eq_true_eq,
    and_assoc, Valid]

private theorem verify_sound {x w : Bits} {i : ClusteringInstance} (hx : bitDecode x = some i)
    (hv : verify (x, w) = true) : Clustering.WellFormed i ∧ ClusteringSumOfDiametersFeasible i := by
  obtain ⟨hr, hkb⟩ := decode_pair_fields hx
  obtain ⟨hk, hb⟩ := decode_pair_fields hkb
  simp only [verify, hx, Option.isSome_some, Bool.true_and] at hv
  have h := hv
  simp only [verifyFields, Bool.and_eq_true, canonical_iff, budget_iff] at h
  obtain ⟨⟨⟨⟨a, ha⟩, ⟨l, hl⟩⟩, ⟨costs, hc, hs⟩⟩, hcheck⟩ := h
  have he : afterFrame (bitEncode costs) = bitEncode costs.tail := by
    cases costs with
    | nil => rfl
    | cons c cs => exact afterFrame_delimit (bitEncode c) (bitEncode cs)
  rw [ha, hl, hc, he] at hcheck
  have hvalid := (check_iff (i := i) hr (Option.some.inj hk) (Option.some.inj hb) a l
    costs.tail).1 hcheck
  refine hvalid.sound ?_
  rw [← (Option.some.inj hb : decodeNat (afterFrame (afterFrame x)) = i.2.2), ← hs]
  cases costs <;> simp

/-- First the loop indices and labels as two framed fields, then the slack and all the bounds. -/
private def witness (i : ClusteringInstance) (a l d : List ℕ) : Bits :=
  delimit (bitEncode a) ++ (delimit (bitEncode l) ++ bitEncode ((i.2.2 - d.sum) :: d))

private theorem verify_complete {x : Bits} {i : ClusteringInstance} (hx : bitDecode x = some i)
    {a l d : List ℕ} (h : Valid i a l d) (hs : d.sum ≤ i.2.2) :
    verify (x, witness i a l d) = true := by
  obtain ⟨hr, hkb⟩ := decode_pair_fields hx
  obtain ⟨hk, hb⟩ := decode_pair_fields hkb
  simp only [verify, hx, Option.isSome_some, Bool.true_and, witness, firstFrame_delimit,
    afterFrame_delimit, verifyFields, Bool.and_eq_true, canonical_iff, budget_iff]
  refine ⟨⟨⟨⟨a, rfl⟩, ⟨l, rfl⟩⟩, ⟨_, rfl, ?_⟩⟩, ?_⟩
  · rw [List.sum_cons, Nat.sub_add_cancel hs]
    exact (Option.some.inj hb).symm
  · rw [show afterFrame (bitEncode ((i.2.2 - d.sum) :: d)) = bitEncode d from
      afterFrame_delimit (bitEncode (i.2.2 - d.sum)) (bitEncode d)]
    exact (check_iff (i := i) hr (Option.some.inj hk) (Option.some.inj hb) a l d).2 h

/-! ### Polynomial running time -/

private theorem polySameLength {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => sameLength (u s) (v s) :=
  polyAll2 (P := fun _ _ _ => true) ((polyConst []).comp polyIsEmpty) (polyConst []) hu hv

private theorem polyPairs : IsPolyTime fun s => checkPairs (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hx := hF.comp hF
  have hr := (hF.comp hA).comp hF
  have hl := ((hF.comp hA).comp hA).comp hF
  have hd := ((hF.comp hA).comp hA).comp hA
  have hxy := polyFrameAt hA (polyFrameAt hx hr)
  have hyx := polyFrameAt hx (polyFrameAt hA hr)
  have hlx := polyFrameAt hx hl
  have hly := polyFrameAt hA hl
  have hp : IsPolyTime fun s => pairOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq hxy hyx)
      (combine Bool.or (polyNotB (polyNatEq hx hA)) (polyNatEq hxy (polyConst []))))
      (combine Bool.or (polyNotB (polyNatEq hlx hly))
        (polyNotB (polyNatLt (polyFrameAt hlx hd) hxy)))
  exact polyAllF hp (polyPack hA (hF.comp hA)) (hF.comp hF)

private theorem polyCheck {r k b a l d : Bits → Bits} (hr : IsPolyTime r) (hk : IsPolyTime k)
    (hb : IsPolyTime b) (ha : IsPolyTime a) (hl : IsPolyTime l) (hd : IsPolyTime d) :
    IsPolyTime fun s => check (r s) (k s) (b s) (a s) (l s) (d s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hzero := polyConst []
  have hc : IsPolyTime fun s => covers (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatLt hA (hF.comp hF)))
      (polyAnyF (P := fun p q => decide (decodeNat q = decodeNat p))
        (polyNatEq hA hF) hA (hF.comp hA))
  have hidx := polyAllF (P := fun rows x => frameLt x rows) (polyFrameLt hA hF) hr ha
  have hrows := polyAllF (P := fun rows row => sameLength row rows) (polySameLength hA hF) hr hr
  have hlabels := polyAllF (P := fun count j => decide (decodeNat j < decodeNat count))
    (polyNatLt hA hF) hk hl
  have hcounts := combine Bool.and (combine Bool.and (polyNatLt hzero hk) (polyNatLt hzero hb))
    (combine Bool.or (polyFrameLt hk hr) (polyFrameCountEq hk hr))
  have distinct := (polyPair ha (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have hlen := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hcounts
    (polyFrameCountEq hk hd)) distinct) (polySameLength ha hr)) (polySameLength hl hr)
  have hlocal := combine Bool.and (combine Bool.and (combine Bool.and hlen hidx) hrows) hlabels
  exact combine Bool.and (combine Bool.and hlocal (polyAllF hc (polyPack hk hl) ha))
    (polyAllF polyPairs (polyPack ha (polyPack hr (polyPack hl hd))) ha)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have ha := hw.comp polyFirstFrame
  have hl := (hw.comp polyAfterFrame).comp polyFirstFrame
  have hcost := (hw.comp polyAfterFrame).comp polyAfterFrame
  have hr := hx.comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hb := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hcan {u : Bits → Bits} (h : IsPolyTime u) : IsPolyTime fun s => canonical (u s) :=
    (polyPair (polyPack (polyConst []) h) (polyConst [])).comp isPolyTime_ssCheck
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  have hbudget := (polyPair (polyPack (hb.comp NormalizeMachine.isPolyTime_normalizeNat) hcost)
    (hcost.comp hm)).comp isPolyTime_ssCheck
  have hinst : PolyDecodable ClusteringInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := combine Bool.and (hinst _ hx) (combine Bool.and
    (combine Bool.and (combine Bool.and (hcan ha) (hcan hl)) hbudget)
    (polyCheck hr hk hb ha hl (hcost.comp polyAfterFrame)))
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, verifyFields, budget]

/-! ### Polynomial certificate length -/

private theorem length_witness {x : Bits} {i : ClusteringInstance} (hx : bitDecode x = some i)
    {a l d : List ℕ} (h : Valid i a l d) (hs : d.sum ≤ i.2.2) :
    (witness i a l d).length ≤ 17 * (x.length + 1) ^ 2 := by
  obtain ⟨_, _, hk, hd, _, ha, hl, hi, _, hj, _⟩ := h
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hsize : i.2.2.size ≤ x.length + 1 := by
    have hb : decodeNat (afterFrame (afterFrame x)) = i.2.2 :=
      Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
    rw [← hb, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
    exact (length_normalizeNat_le _).trans (Nat.add_le_add_right
      ((length_afterFrame_le _).trans (length_afterFrame_le _)) _)
  have hidx := bounded_nat_list_encode_length_le a x.length (ha.le.trans hn)
    (fun j h => (hi j h).trans_le hn)
  have hlab := bounded_nat_list_encode_length_le l x.length (hl.le.trans hn)
    (fun j h => (hj j h).trans_le (hk.trans hn))
  let costs := (i.2.2 - d.sum) :: d
  have hsum : costs.sum = i.2.2 := Nat.sub_add_cancel hs
  have hcost := list_nat_encode_length_le costs (x.length + 1) fun c hc =>
    (Nat.size_le_size ((List.le_sum_of_mem hc).trans hsum.le)).trans hsize
  have hlen : costs.length ≤ x.length + 1 := Nat.succ_le_succ (hd.le.trans (hk.trans hn))
  have hc := hcost.trans (Nat.mul_le_mul_right _ hlen)
  change (delimit (bitEncode a) ++ (delimit (bitEncode l) ++ bitEncode costs)).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **CLUSTERING with the sum of cluster diameters belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem clusteringSumOfDiameters_mem_NP :
    clusteringSumOfDiametersDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 17 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ClusteringInstance) x with
  | none => simp [clusteringSumOfDiametersDec, hx, verify]
  | some i =>
    simp only [clusteringSumOfDiametersDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, c, hc, hs⟩
      have hv := valid_of_partition hw hc
      rw [← List.sum_ofFn] at hs
      exact ⟨_, by simpa using length_witness hx hv hs, verify_complete hx hv hs⟩
    · rintro ⟨w, _, h⟩
      exact verify_sound hx h

end MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters
