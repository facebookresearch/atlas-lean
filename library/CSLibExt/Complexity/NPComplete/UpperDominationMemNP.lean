/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpperDominationDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize

/-!
# UPPER DOMINATION belongs to NP

A graph with a binary vertex count can have exponentially many isolated vertices. Rather
than list a dominating set `S`, list the vertices **outside** it. Every such vertex is an
edge endpoint. Repetitions in this list only make the size test stricter.

To test minimality, try deleting each selected edge endpoint `d`. Either `d` itself or
some vertex on the list must then lack a neighbour in the remaining set. Isolated vertices
are indispensable without a test. All loops therefore range over just edges or list entries.

Two existing machines supply the other checks: GRAPH COLORING with each vertex as its own
colour checks the edge list, and the target of the PARTITION reduction sums the threshold
and one unit per omitted vertex.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UpperDomination

open DominatingSet (DominatingSetInstance Graph)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The test on decoded data -/

open GraphColoring.Verification in
private theorem identity_coloring (i : DominatingSetInstance) :
    ok i.1 i.1 i.2.1 i.2.1 = true ↔ DominatingSet.WellFormed i := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, he⟩
  have hr : recs i.2.1 i.2.1 = i.2.1.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map i.2.1 id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, true_and,
    List.all_eq_true, allPairs_iff, List.pairwise_map]
  refine ⟨⟨eq_or_ne _ _, ?_⟩, ?_⟩
  · intro r h
    obtain ⟨e, hmem, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, hne, -⟩ := he e hmem
    exact (single_iff ..).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hnd.imp_of_mem fun {e f} hem hfm hne => (pairOk_iff ..).mpr ?_
    exact ⟨fun h => hne (Prod.ext h.1 h.2), fun h => (he e hem).2.2.2
      ((show f = (e.2, e.1) from Prod.ext h.2.symm h.1.symm) ▸ hfm), id, id, id, id⟩

-- With `D` omitted and `d` deleted, does `x` still have a selected neighbour?
-- Setting `d = x` tests ordinary domination of an omitted vertex.
private def reaches (E : List (ℕ × ℕ)) (D : List ℕ) (d x : ℕ) : Bool :=
  E.any fun e =>
    (decide (e.1 = x) && !decide (e.2 = d) && !decide (e.2 ∈ D)) ||
    (decide (e.2 = x) && !decide (e.1 = d) && !decide (e.1 ∈ D))

private def essential (E : List (ℕ × ℕ)) (D : List ℕ) (d : ℕ) : Bool :=
  decide (d ∈ D) || !reaches E D d d || D.any fun x => !reaches E D d x

private def check (i : DominatingSetInstance) (D : List ℕ) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 i.2.1 && decide (0 < i.2.2) &&
    !decide (i.1 < i.2.2 + D.length) &&
    D.all (fun x => decide (x < i.1) && reaches i.2.1 D x x) &&
    i.2.1.all fun e => essential i.2.1 D e.1 && essential i.2.1 D e.2

private theorem reaches_iff {i : DominatingSetInstance} (hw : DominatingSet.WellFormed i)
    {D : List ℕ} {S : Finset (Fin i.1)} (hs : ∀ v : Fin i.1, v ∈ S ↔ v.val ∉ D)
    (d x : Fin i.1) : reaches i.2.1 D d x = true ↔ ∃ u ∈ S, u ≠ d ∧ (Graph i).Adj u x := by
  simp only [reaches, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨a, b⟩, he, ⟨⟨ha, hd⟩, hD⟩ | ⟨⟨hb, hd⟩, hD⟩⟩
    · change a = x.val at ha
      subst a
      exact ⟨⟨b, (hw.2 _ he).2.1⟩, (hs _).mpr hD, fun h => hd (congrArg Fin.val h),
        fun h => (hw.2 _ he).2.2.1 (congrArg Fin.val h.symm), Or.inr he⟩
    · change b = x.val at hb
      subst b
      exact ⟨⟨a, (hw.2 _ he).1⟩, (hs _).mpr hD, fun h => hd (congrArg Fin.val h),
        fun h => (hw.2 _ he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
  · rintro ⟨u, hu, hd, -, he | he⟩
    · exact ⟨_, he, Or.inr ⟨⟨rfl, fun h => hd (Fin.ext h)⟩, (hs u).mp hu⟩⟩
    · exact ⟨_, he, Or.inl ⟨⟨rfl, fun h => hd (Fin.ext h)⟩, (hs u).mp hu⟩⟩

private theorem check_sound {i : DominatingSetInstance} {D : List ℕ} (h : check i D = true) :
    WellFormed i ∧ UpperDominationFeasible i := by
  simp only [check, Bool.and_eq_true, identity_coloring, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hw, hpos⟩, hsize⟩, hdom⟩, hmin⟩ := h
  let S := Finset.univ.filter fun v : Fin i.1 => v.val ∉ D
  have hs : ∀ v : Fin i.1, v ∈ S ↔ v.val ∉ D := by simp [S]
  refine ⟨⟨hw, hpos, by omega⟩, S, ?_, ?_, ?_⟩
  · have hle : Sᶜ.card ≤ D.toFinset.card := by
      refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
      intro v hv
      simpa only [Finset.mem_coe, List.mem_toFinset] using
        (show v.val ∈ D by simpa [hs] using hv)
    have hc := S.card_compl_add_card
    rw [Fintype.card_fin] at hc
    have := List.toFinset_card_le D
    omega
  · intro v
    by_cases hv : v.val ∈ D
    · obtain ⟨u, hu, -, huv⟩ := (reaches_iff hw hs v v).mp (hdom _ hv).2
      exact Or.inr ⟨u, hu, huv⟩
    · exact Or.inl ((hs v).mpr hv)
  · intro T ht hsub d hd
    by_contra hdt
    have cover (x : Fin i.1) (hx : x ∉ T) : reaches i.2.1 D d x = true := by
      obtain ⟨u, hu, hux⟩ := (ht x).resolve_left hx
      exact (reaches_iff hw hs d x).mpr ⟨u, hsub hu, fun h => hdt (h ▸ hu), hux⟩
    obtain ⟨u, _, _, hadj⟩ := (reaches_iff hw hs d d).mp (cover d hdt)
    have he : essential i.2.1 D d = true := by
      rcases hadj.2 with h | h
      · exact (hmin _ h).2
      · exact (hmin _ h).1
    simp only [essential, (hs d).mp hd, decide_false, cover d hdt, Bool.not_true,
      Bool.false_or, List.any_eq_true, Bool.not_eq_true'] at he
    obtain ⟨x, hx, he⟩ := he
    have hc := cover ⟨x, (hdom x hx).1⟩ (fun h => (hs _).mp (hsub h) hx)
    exact Bool.noConfusion (he.symm.trans hc)

private theorem check_complete {i : DominatingSetInstance} (hw : WellFormed i)
    {S : Finset (Fin i.1)} (hk : i.2.2 ≤ S.card)
    (hm : Minimal (Graph i).IsDominating (S : Set (Fin i.1))) :
    check i (Sᶜ.image Fin.val).toList = true := by
  let D := (Sᶜ.image Fin.val).toList
  have hs : ∀ v : Fin i.1, v ∈ S ↔ v.val ∉ D := by
    simp [D, ← Fin.ext_iff]
  change check i D = true
  simp only [check, Bool.and_eq_true, identity_coloring, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true]
  refine ⟨⟨⟨⟨hw.1, hw.2.1⟩, ?_⟩, ?_⟩, ?_⟩
  · have hc := S.card_compl_add_card
    rw [Fintype.card_fin] at hc
    rw [show D.length = Sᶜ.card by simp [D, Finset.card_image_of_injective _ Fin.val_injective]]
    omega
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hx)
    obtain ⟨u, hu, huv⟩ := (hm.1 v).resolve_left (Finset.mem_compl.mp hv)
    exact ⟨v.isLt, (reaches_iff hw.1 hs v v).mpr ⟨u, hu, huv.ne, huv⟩⟩
  · have need (d : Fin i.1) : essential i.2.1 D d = true := by
      by_contra hn
      simp only [essential, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        List.any_eq_true, not_or, not_exists, not_and, Bool.not_eq_false] at hn
      have hd := (hs d).mpr hn.1.1
      have ht : (Graph i).IsDominating {v | v ∈ S ∧ v ≠ d} := by
        intro v
        by_cases hv : v ∈ S ∧ v ≠ d
        · exact Or.inl hv
        have hr : reaches i.2.1 D d v = true := by
          by_cases he : v = d
          · subst v; exact hn.1.2
          · exact hn.2 _ (by_contra fun h => hv ⟨(hs v).mpr h, he⟩)
        obtain ⟨u, hu, hud, huv⟩ := (reaches_iff hw.1 hs d v).mp hr
        exact Or.inr ⟨u, ⟨hu, hud⟩, huv⟩
      exact (hm.2 ht (fun _ h => h.1) hd).2 rfl
    exact fun e he => ⟨need ⟨e.1, (hw.1.2 _ he).1⟩, need ⟨e.2, (hw.1.2 _ he).2.1⟩⟩

/-! ### Reading the test on raw frames -/

private def listed (w v : List Bool) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) v w

-- `c` carries the queried vertex, the deleted vertex, and the list of omissions.
private def points (c a b : List Bool) : Bool :=
  decide (decodeNat a = decodeNat (firstFrame c)) &&
    !decide (decodeNat b = decodeNat (firstFrame (afterFrame c))) &&
    !listed (afterFrame (afterFrame c)) b

private def reachesRaw (es w d x : List Bool) : Bool :=
  anyF (fun c e => points c (firstFrame e) (afterFrame e) || points c (afterFrame e) (firstFrame e))
    (delimit x ++ (delimit d ++ w)) es

private def essentialRaw (es w d : List Bool) : Bool :=
  listed w d || !reachesRaw es w d d ||
    anyF (fun c x => !reachesRaw (firstFrame c) (firstFrame (afterFrame c))
      (afterFrame (afterFrame c)) x) (delimit es ++ (delimit w ++ d)) w

-- Emit one framed unit at each terminator, irrespective of the payload.
private def units : List Bool → List Bool :=
  blocks [] (fun _ => []) (fun _ => delimit (encodeNat 1))

private def required (k w : List Bool) : List Bool :=
  firstFrame (Partition.reduceToSubsetSum (delimit k ++ units w))

private def raw (n es k w : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (delimit n ++ (delimit es ++ n)) es &&
    decide (decodeNat [] < decodeNat k) && !decide (decodeNat n < decodeNat (required k w)) &&
    allF (fun c x => decide (decodeNat x < decodeNat (firstFrame c)) &&
      reachesRaw (firstFrame (afterFrame c)) (afterFrame (afterFrame c)) x x)
      (delimit n ++ (delimit es ++ w)) w &&
    allF (fun c e => essentialRaw (firstFrame c) (afterFrame c) (firstFrame e) &&
      essentialRaw (firstFrame c) (afterFrame c) (afterFrame e)) (delimit es ++ w) es

private theorem listed_eq {w : List Bool} {D : List ℕ} (hw : bitDecode w = some D)
    (v : List Bool) : listed w v = decide (decodeNat v ∈ D) := by
  rw [listed, anyF_decode hw (Q := fun a => decide (decodeNat v = a)) fun b a hb => by
    rw [(Option.some.inj hb : decodeNat b = a)]]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp

private theorem reachesRaw_eq {es w : List Bool} {E : List (ℕ × ℕ)} {D : List ℕ}
    (he : bitDecode es = some E) (hw : bitDecode w = some D) (d x : List Bool) :
    reachesRaw es w d x = reaches E D (decodeNat d) (decodeNat x) := by
  unfold reachesRaw reaches
  apply anyF_decode he
  rintro e ⟨a, b⟩ h
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  simp only [points, firstFrame_delimit, afterFrame_delimit, listed_eq hw,
    (Option.some.inj ha : decodeNat (firstFrame e) = a),
    (Option.some.inj hb : decodeNat (afterFrame e) = b)]

private theorem essentialRaw_eq {es w : List Bool} {E : List (ℕ × ℕ)} {D : List ℕ}
    (he : bitDecode es = some E) (hw : bitDecode w = some D) (d : List Bool) :
    essentialRaw es w d = essential E D (decodeNat d) := by
  rw [essentialRaw, essential, listed_eq hw, reachesRaw_eq he hw]
  congr 1
  apply anyF_decode hw
  intro x a h
  simp only [firstFrame_delimit, afterFrame_delimit, reachesRaw_eq he hw,
    (Option.some.inj h : decodeNat x = a)]

private theorem required_eq {w : List Bool} {D : List ℕ} (hw : bitDecode w = some D)
    (k : List Bool) : decodeNat (required k w) = decodeNat k + D.length := by
  rw [decode_list_nat] at hw
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [blocks_decode_sound hp, List.length_map]
  have hu : units (ps.map delimit).flatten =
      ((List.replicate ps.length (encodeNat 1)).map delimit).flatten := by
    clear hp hw
    unfold units
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hempty : p.flatMap (fun _ => ([] : List Bool)) = [] := by
        induction p <;> simp_all only [List.flatMap_nil, List.flatMap_cons, List.nil_append]
      simp [blocks_frame, hempty, ih, List.replicate_succ]
  have h : bitDecode (α := List ℕ) (delimit k ++ units (ps.map delimit).flatten) =
      some (decodeNat k :: List.replicate ps.length 1) := by
    rw [hu, decode_list_nat, ← List.flatten_cons, ← List.map_cons,
      undelimitBlocks_flatten_delimit]
    simp [decode_encodeNat]
  rw [required, Partition.reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, decode_encodeNat, List.sum_replicate]

private theorem raw_eq {x w : List Bool} {i : DominatingSetInstance} {D : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some D) :
    raw (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) w = check i D := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hg : bitDecode (α := DominatingSetInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  have en : decodeNat (firstFrame x) = n := Option.some.inj hn
  have ek : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  have ez : decodeNat [] = 0 := (decodeNat_eq_zero_iff _).mpr rfl
  simp only [raw, check, GraphColoring.Verification.gcCheck, hg, he, required_eq hw, ez, en, ek]
  congr 1
  · congr 1
    apply allF_decode hw
    intro y v hy
    simp only [firstFrame_delimit, afterFrame_delimit, en, reachesRaw_eq he hw,
      (Option.some.inj hy : decodeNat y = v)]
  · apply allF_decode he
    rintro e ⟨u, v⟩ h
    obtain ⟨hu, hv⟩ := decode_pair_fields h
    simp only [firstFrame_delimit, afterFrame_delimit, essentialRaw_eq he hw,
      (Option.some.inj hu : decodeNat (firstFrame e) = u),
      (Option.some.inj hv : decodeNat (afterFrame e) = v)]

/-! ### Polynomial running time -/

private theorem polyListed {w v : List Bool → List Bool} (hw : IsPolyTime w) (hv : IsPolyTime v) :
    IsPolyTime fun s => listed (w s) (v s) :=
  polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
    (polyNatEq polyFirstFrame polyAfterFrame) hv hw

private theorem polyPoints {c a b : List Bool → List Bool} (hc : IsPolyTime c)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => points (c s) (a s) (b s) :=
  combine Bool.and (combine Bool.and (polyNatEq ha (hc.comp polyFirstFrame))
    (polyNotB (polyNatEq hb ((hc.comp polyAfterFrame).comp polyFirstFrame))))
    (polyNotB (polyListed ((hc.comp polyAfterFrame).comp polyAfterFrame) hb))

private theorem polyReaches {es w d x : List Bool → List Bool} (he : IsPolyTime es)
    (hw : IsPolyTime w) (hd : IsPolyTime d) (hx : IsPolyTime x) :
    IsPolyTime fun s => reachesRaw (es s) (w s) (d s) (x s) := by
  have ha := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  unfold reachesRaw
  apply polyAnyF _ (polyPack hx (polyPack hd hw)) he
  exact combine Bool.or (polyPoints polyFirstFrame ha hb) (polyPoints polyFirstFrame hb ha)

private theorem polyEssential {es w d : List Bool → List Bool} (he : IsPolyTime es)
    (hw : IsPolyTime w) (hd : IsPolyTime d) :
    IsPolyTime fun s => essentialRaw (es s) (w s) (d s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  unfold essentialRaw
  refine combine Bool.or (combine Bool.or (polyListed hw hd)
    (polyNotB (polyReaches he hw hd hd))) ?_
  apply polyAnyF _ (polyPack he (polyPack hw hd)) hw
  exact polyNotB (polyReaches (hf.comp hf) ((hf.comp ha).comp hf) ((hf.comp ha).comp ha) ha)

private theorem polyRaw {n es k w : List Bool → List Bool} (hn : IsPolyTime n)
    (he : IsPolyTime es) (hk : IsPolyTime k) (hw : IsPolyTime w) :
    IsPolyTime fun s => raw (n s) (es s) (k s) (w s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hg := (polyPair (polyPack hn (polyPack he hn)) he).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hu : IsPolyTime units := polyBlocks _ _ _
  have hr := ((polyPack hk (hw.comp hu)).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp hf
  unfold raw
  refine combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hg (polyNatLt (polyConst []) hk)) (polyNotB (polyNatLt hn hr))) ?_) ?_
  · apply polyAllF _ (polyPack hn (polyPack he hw)) hw
    exact combine Bool.and (polyNatLt ha (hf.comp hf))
      (polyReaches ((hf.comp ha).comp hf) ((hf.comp ha).comp ha) ha ha)
  · apply polyAllF _ (polyPack he hw) he
    exact combine Bool.and (polyEssential (hf.comp hf) (hf.comp ha) (ha.comp hf))
      (polyEssential (hf.comp hf) (hf.comp ha) (ha.comp ha))

private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode (α := DominatingSetInstance) q.1, bitDecode (α := List ℕ) q.2 with
  | some i, some D => check i D
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi : PolyDecodable DominatingSetInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat)
  have hr := hx.comp polyAfterFrame
  have valid := combine Bool.and (hi _ hx) (polyDecodable_list polyDecodable_nat _ hw)
  have h := combine Bool.and valid
    (polyRaw (hx.comp polyFirstFrame) (hr.comp polyFirstFrame) (hr.comp polyAfterFrame) hw)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]
  cases hi' : bitDecode (α := DominatingSetInstance) x with
  | none => simp
  | some i =>
    cases hw' : bitDecode (α := List ℕ) w with
    | none => simp
    | some D => simp [raw_eq hi' hw']

/-! ### Certificate size and NP membership -/

private theorem short_omissions {x : List Bool} {i : DominatingSetInstance}
    (hx : bitDecode x = some i) {S : Finset (Fin i.1)} (hd : (Graph i).IsDominating ↑S) :
    (bitEncode (Sᶜ.image Fin.val).toList).length ≤
      (Polynomial.C 2 * Polynomial.X * (Polynomial.X + Polynomial.C 3)).eval x.length := by
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have sub : Sᶜ.image Fin.val ⊆ ends.toFinset := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u, _, huv⟩ := (hd v).resolve_left (Finset.mem_compl.mp hv)
    apply List.mem_toFinset.mpr
    rcases huv.2 with h | h
    · exact List.mem_append_right _ (List.mem_map_of_mem h)
    · exact List.mem_append_left _ (List.mem_map_of_mem h)
  have hlen := (Finset.card_le_card sub).trans (List.toFinset_card_le ends)
  simp only [ends, List.length_append, List.length_map] at hlen
  have hn : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
  have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn,
    BinaryNatEncoding.length_encodeNat] at hb
  have hbits : ∀ a ∈ (Sᶜ.image Fin.val).toList, a.size ≤ i.1.size := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
    exact Nat.size_le_size v.isLt.le
  refine (list_nat_encode_length_le _ _ hbits).trans ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
    Finset.length_toList]
  have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have := length_frames x
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **UPPER DOMINATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem upperDomination_mem_NP :
    upperDominationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 2 * Polynomial.X * (Polynomial.X + Polynomial.C 3), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none => simp [upperDominationDec, hx, verify]
  | some i =>
    simp only [upperDominationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hk, hm⟩
      refine ⟨bitEncode (Sᶜ.image Fin.val).toList, short_omissions hx hm.1, ?_⟩
      simpa only [verify, hx, bitDecode_bitEncode] using check_complete hw hk hm
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hx, hw] at hv
      | some D => exact check_sound (D := D) (by simpa only [verify, hx, hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.UpperDomination
