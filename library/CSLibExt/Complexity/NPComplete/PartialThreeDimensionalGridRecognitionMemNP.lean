/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# PARTIAL 3D GRID GRAPH RECOGNITION belongs to NP

Only endpoints need records. Rank the occupied levels separately along each axis: this
preserves distinct sites and unit steps, and bounds even unary coordinates by twice the
edge count. In the other direction, isolated vertices can use fresh negative sites.

A record has a binary vertex label and three strings whose lengths are its coordinates.
The verifier tests well-formedness using the graph coloring verifier with each vertex as
its own color. It checks that labels coincide exactly when sites coincide and that every
edge has witnesses at adjacent sites. It never enumerates the binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition

open UnitLengthTreeGridEmbedding (UnitLengthTreeGridEmbeddingInstance)
open PartialGridRecognition (WellFormed)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory StatMech.Lattice
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring.Verification

private abbrev Word := List Bool

private def label (r : Word) : ℕ := decodeNat (firstFrame r)

private def axes (r : Word) : Fin 3 → Word :=
  ![firstFrame (afterFrame r), firstFrame (afterFrame (afterFrame r)),
    afterFrame (afterFrame (afterFrame r))]

private def point (r : Word) : Site 3 := fun j => (axes r j).length

private def near (r s : Word) : Bool :=
  decide ((∑ j, (point r j - point s j).natAbs) = 1)

private def consistent (r s : Word) : Bool :=
  decide (label r = label s) == decide (point r = point s)

-- Inner loop: the context contains the desired second label and the first record.
private def finishEdge (c s : Word) : Bool :=
  decide (decodeNat (firstFrame c) = label s) && near (afterFrame c) s

-- Outer loop: the context contains the edge and the table of records.
private def startEdge (c r : Word) : Bool :=
  decide (decodeNat (firstFrame (firstFrame c)) = label r) &&
    anyF finishEdge (delimit (afterFrame (firstFrame c)) ++ r) (afterFrame c)

private def covers (w e : Word) : Bool := anyF startEdge (delimit e ++ w) w

private def tableCheck (es w : Word) : Bool :=
  allF (fun t r => allF consistent r t) w w && allF covers w es

private def verify (q : Word × Word) : Bool :=
  let n := firstFrame q.1
  let es := afterFrame q.1
  (bitDecode (α := UnitLengthTreeGridEmbeddingInstance) q.1).isSome &&
    gcCheck (delimit n ++ (delimit es ++ n)) es && tableCheck es q.2

private theorem identityColoring (n : ℕ) (es : List (ℕ × ℕ)) :
    ok n n es es = true ↔ WellFormed (n, es) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hd, hw⟩
  have hr := recs_map es id
  simp only [List.map_id_fun, id_eq] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_self_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, List.all_eq_true, allPairs_iff, List.pairwise_map, true_and]
  refine ⟨⟨em _, ?_⟩, ?_⟩
  · intro r h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, hne, -⟩ := hw e he
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hd.imp_of_mem fun {e f} he hf hne => (pairOk_iff _ _).mpr ?_
    exact ⟨fun h => hne (Prod.ext h.1 h.2),
      fun h => (hw f hf).2.2.2 ((Prod.ext h.1 h.2 : e = (f.2, f.1)) ▸ he), id, id, id, id⟩

private theorem verify_iff {x w : Word} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) :
    verify (x, w) = true ↔ WellFormed (n, es) ∧ tableCheck (afterFrame x) w = true := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)) = some (n, es, n) := by
    simp only [GraphColoring.GraphColoringInstance,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, Option.isSome_some, gcCheck, hg, he, Bool.true_and, Bool.and_eq_true,
    identityColoring]

private def Placement (es : List (ℕ × ℕ)) (rs : List Word) : Prop :=
  (∀ r ∈ rs, ∀ s ∈ rs, label r = label s ↔ point r = point s) ∧
    ∀ e ∈ es, ∃ r ∈ rs, e.1 = label r ∧ ∃ s ∈ rs, e.2 = label s ∧
      (hypercubicLattice 3).Adj (point r) (point s)

private theorem table_iff {E w : Word} {es : List (ℕ × ℕ)} {rs : List Word}
    (he : bitDecode E = some es) (hw : undelimitBlocks w = some rs) :
    tableCheck E w = true ↔ Placement es rs := by
  let Q := fun e : ℕ × ℕ => rs.any fun r => decide (e.1 = label r) &&
    rs.any fun s => decide (e.2 = label s) && near r s
  have h : allF covers w E = es.all Q := by
    refine allF_decode he fun b e hb => ?_
    obtain ⟨ha, hd⟩ := decode_pair_fields hb
    unfold covers startEdge finishEdge
    simp only [anyF, hw, firstFrame_delimit, afterFrame_delimit,
      show decodeNat (firstFrame b) = e.1 from Option.some.inj ha,
      show decodeNat (afterFrame b) = e.2 from Option.some.inj hd, Q]
  have hc (r s : Word) : consistent r s = true ↔ (label r = label s ↔ point r = point s) := by
    rw [consistent, beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  rw [tableCheck, h]
  simp only [allF, hw, hc, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Q, List.any_eq_true, near, Placement, hypercubicLattice_adj]

private theorem placement_sound {n : ℕ} {es : List (ℕ × ℕ)} {rs : List Word}
    (h : Placement es rs) : PartialThreeDimensionalGridFeasible (n, es) := by
  classical
  let absent (v : Fin n) : Site 3 := fun _ => -(v.val : ℤ) - 1
  have hex (v : Fin n) : ∃ p : Site 3, (∀ r ∈ rs, v.val = label r → p = point r) ∧
      (p = absent v ∨ ∃ r ∈ rs, v.val = label r ∧ p = point r) := by
    by_cases hv : ∃ r ∈ rs, v.val = label r
    · obtain ⟨r, hr, hv⟩ := hv
      exact ⟨point r, fun s hs hs' => (h.1 r hr s hs).mp (hv.symm.trans hs'),
        Or.inr ⟨r, hr, hv, rfl⟩⟩
    · exact ⟨absent v, fun r hr he => (hv ⟨r, hr, he⟩).elim, Or.inl rfl⟩
  choose f hf using hex
  have hmap (u v : Fin n) (he : (u.val, v.val) ∈ es) :
      (hypercubicLattice 3).Adj (f u) (f v) := by
    obtain ⟨r, hr, hu, s, hs, hv, hadj⟩ := h.2 _ he
    rwa [(hf u).1 r hr hu, (hf v).1 s hs hv]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro u v huv
    rcases huv.2 with he | he
    · exact hmap u v he
    · exact (hmap v u he).symm
  · intro u v huv
    change f u = f v at huv
    apply Fin.ext
    rcases (hf u).2 with hu | ⟨r, hr, hu, hru⟩ <;>
      rcases (hf v).2 with hv | ⟨s, hs, hv, hsv⟩
    · have := congrFun (hu.symm.trans (huv.trans hv)) 0
      dsimp [absent] at this
      omega
    · have := congrFun (hu.symm.trans (huv.trans hsv)) 0
      dsimp [absent, point] at this
      omega
    · have := congrFun (hru.symm.trans (huv.trans hv)) 0
      dsimp [absent, point] at this
      omega
    · exact hu.trans (((h.1 r hr s hs).mpr (hru.symm.trans (huv.trans hsv))).trans hv.symm)

/-! ### Compressing the occupied levels -/

private def level (S : Finset ℤ) (a : ℤ) : ℕ := (S.filter (· < a)).card

private theorem level_step {S : Finset ℤ} {a : ℤ} (ha : a ∈ S) :
    level S (a + 1) = level S a + 1 := by
  have h : S.filter (· < a + 1) = insert a (S.filter (· < a)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases h : b = a
    · simp [h, ha]
    · simp only [h, false_or, and_congr_right_iff]
      intro _
      omega
  rw [level, h, Finset.card_insert_of_notMem (by simp), level]

private theorem level_inj {S : Finset ℤ} {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (he : level S a = level S b) : a = b := by
  have strict {x y : ℤ} (hx : x ∈ S) (h : x < y) : level S x < level S y := by
    rw [Nat.lt_iff_add_one_le, ← level_step hx]
    apply Finset.card_le_card
    exact Finset.monotone_filter_right _ (fun _ _ h' => by omega)
  exact le_antisymm (not_lt.mp fun h => (strict hb h).ne he.symm)
    (not_lt.mp fun h => (strict ha h).ne he)

private theorem level_adj (S : Fin 3 → Finset ℤ) {p q : Site 3}
    (hp : ∀ j, p j ∈ S j) (hq : ∀ j, q j ∈ S j) (h : (hypercubicLattice 3).Adj p q) :
    (hypercubicLattice 3).Adj (fun j => level (S j) (p j)) (fun j => level (S j) (q j)) := by
  rw [hypercubicLattice_adj] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : (p j - q j).natAbs ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun i => (p i - q i).natAbs) (fun _ _ => Nat.zero_le _) hj
  rcases show p j = q j ∨ p j = q j + 1 ∨ q j = p j + 1 by omega with he | he | he
  · simp [he]
  · rw [he, level_step (hq j)]
    omega
  · rw [he, level_step (hp j)]
    omega

private def record (v : ℕ) (p : Fin 3 → ℕ) : Word :=
  delimit (encodeNat v) ++ (delimit (List.replicate (p 0) false) ++
    (delimit (List.replicate (p 1) false) ++ List.replicate (p 2) false))

private theorem record_point (v : ℕ) (p : Fin 3 → ℕ) :
    point (record v p) = fun j => (p j : ℤ) := by
  funext j
  fin_cases j <;> simp [point, axes, record]

private theorem placement_complete {x : Word} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (hw : WellFormed (n, es))
    (hf : PartialThreeDimensionalGridFeasible (n, es)) :
    ∃ rs, Placement es rs ∧ ((rs.map delimit).flatten).length ≤ 50 * (x.length + 1) ^ 2 := by
  obtain ⟨f⟩ := hf
  let vs := es.map Prod.fst ++ es.map Prod.snd
  let F (v : ℕ) : Site 3 := if h : v < n then f.toHom ⟨v, h⟩ else 0
  let S (j : Fin 3) := (vs.map fun v => F v j).toFinset
  let P (v : ℕ) (j : Fin 3) := level (S j) (F v j)
  let R (v : ℕ) := record v (P v)
  have hv (v : ℕ) (h : v ∈ vs) : v < n := by
    rcases List.mem_append.mp h with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  have hm (v : ℕ) (h : v ∈ vs) (j : Fin 3) : F v j ∈ S j :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, h, rfl⟩)
  have hlabel (v : ℕ) : label (R v) = v := by simp [R, record, label, decode_encodeNat]
  refine ⟨vs.map R, ⟨?_, ?_⟩, ?_⟩
  · intro r hr s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hs
    rw [hlabel, hlabel]
    refine ⟨fun h => congrArg (point ∘ R) h, fun h => ?_⟩
    have he : F u = F v := by
      funext j
      apply level_inj (hm u hu j) (hm v hv' j)
      simp only [R, record_point] at h
      exact_mod_cast congrFun h j
    simp only [F, hv u hu, hv v hv', ↓reduceDIte] at he
    exact congrArg Fin.val (f.injective he)
  · intro e he
    have hu : e.1 ∈ vs := List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hv' : e.2 ∈ vs := List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    refine ⟨R e.1, List.mem_map_of_mem hu, (hlabel _).symm, R e.2, List.mem_map_of_mem hv',
      (hlabel _).symm, ?_⟩
    simp only [R, record_point]
    apply level_adj S (hm _ hu) (hm _ hv')
    simp only [F, hv _ hu, hv _ hv', ↓reduceDIte]
    exact f.toHom.map_rel' ⟨fun h => (hw.2 e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
  · have hvs : vs.length ≤ 2 * x.length := by
      simp only [vs, List.length_append, List.length_map]
      have := decoded_snd_list_length_le hx
      omega
    have hn : n.size ≤ x.length + 1 := by
      obtain ⟨a, b, hx', ha, -⟩ := decoded_pair_parts hx
      have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le a
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        BinaryNatEncoding.length_encodeNat, show decodeNat a = n from Option.some.inj ha] at h
      rw [hx', List.length_append, length_delimit]
      omega
    have hp (v : ℕ) (j : Fin 3) : P v j ≤ 2 * x.length := by
      apply (Finset.card_filter_le _ _).trans
      exact (List.toFinset_card_le _).trans (by simpa using hvs)
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (24 * x.length + 11) ?_).trans ?_
    · intro k hk
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hr
      have := (Nat.size_le_size (hv v hv').le).trans hn
      simp only [R, record, length_delimit, List.length_append, List.length_replicate,
        BinaryNatEncoding.length_encodeNat]
      have h₀ := hp v 0
      have h₁ := hp v 1
      have h₂ := hp v 2
      omega
    · simp only [List.length_map, smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hvs).trans (by nlinarith)

/-! ### Running time on arbitrary strings -/

-- A lockstep loop with a constant test compares lengths. Prefixing one bit then
-- compares a length to the successor of the other length.
private theorem polyLengths {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun t => decide ((a t).length = (b t).length) := by
  have he (x y : Word) : decide (x.length = y.length) =
      all2 (fun _ _ _ => true) [] (bitEncode x) (bitEncode y) := by
    rw [all2_decode (Q := fun _ _ => true) (bitDecode_bitEncode x) (bitDecode_bitEncode y)
      (fun _ _ _ _ _ _ => rfl)]
    simp
  simp_rw [he]
  exact polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true]))
    (polyConst []) (ha.comp polyEncode) (hb.comp polyEncode)

private theorem polyAxes {r : Word → Word} (hr : IsPolyTime r) (j : Fin 3) :
    IsPolyTime fun t => axes (r t) j := by
  have h := hr.comp polyAfterFrame
  fin_cases j
  · exact h.comp polyFirstFrame
  · exact (h.comp polyAfterFrame).comp polyFirstFrame
  · exact (h.comp polyAfterFrame).comp polyAfterFrame

private theorem polySame {r s : Word → Word} (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime fun t => decide (point (r t) = point (s t)) := by
  have he (a b : Word) : decide (point a = point b) =
      (decide ((axes a 0).length = (axes b 0).length) &&
       decide ((axes a 1).length = (axes b 1).length) &&
       decide ((axes a 2).length = (axes b 2).length)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, funext_iff, point, Nat.cast_inj]
    exact ⟨fun h => ⟨⟨h 0, h 1⟩, h 2⟩, fun h j => by
      fin_cases j
      · exact h.1.1
      · exact h.1.2
      · exact h.2⟩
  simp_rw [he]
  have eq (j : Fin 3) := polyLengths (polyAxes hr j) (polyAxes hs j)
  exact combine Bool.and (combine Bool.and (eq 0) (eq 1)) (eq 2)

private theorem polyNear {r s : Word → Word} (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime fun t => near (r t) (s t) := by
  let eq := fun (j : Fin 3) (a b : Word) => decide ((axes a j).length = (axes b j).length)
  let step := fun (j : Fin 3) (a b : Word) =>
    decide (([false] ++ axes a j).length = (axes b j).length) ||
      decide (([false] ++ axes b j).length = (axes a j).length)
  have he (a b : Word) : near a b =
      ((step 0 a b && eq 1 a b && eq 2 a b) || (eq 0 a b && step 1 a b && eq 2 a b) ||
       (eq 0 a b && eq 1 a b && step 2 a b)) := by
    rw [Bool.eq_iff_iff]
    simp only [near, Fin.sum_univ_three, point, eq, step, List.length_append, List.length_cons,
      List.length_nil, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    omega
  have h (j : Fin 3) : IsPolyTime fun t => eq j (r t) (s t) :=
    polyLengths (polyAxes hr j) (polyAxes hs j)
  have k (j : Fin 3) : IsPolyTime fun t => step j (r t) (s t) :=
    combine Bool.or (polyLengths (polyAppend (polyConst [false]) (polyAxes hr j)) (polyAxes hs j))
      (polyLengths (polyAppend (polyConst [false]) (polyAxes hs j)) (polyAxes hr j))
  simp_rw [he]
  exact combine Bool.or (combine Bool.or (combine Bool.and (combine Bool.and (k 0) (h 1)) (h 2))
    (combine Bool.and (combine Bool.and (h 0) (k 1)) (h 2)))
    (combine Bool.and (combine Bool.and (h 0) (h 1)) (k 2))

private theorem polyTable {es w : Word → Word} (he : IsPolyTime es) (hw : IsPolyTime w) :
    IsPolyTime fun t => tableCheck (es t) (w t) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have c : IsPolyTime fun t => consistent (firstFrame t) (afterFrame t) :=
    combine (· == ·) (polyNatEq (f.comp f) (a.comp f)) (polySame f a)
  have d : IsPolyTime fun t => finishEdge (firstFrame t) (afterFrame t) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNear (f.comp a) a)
  have v : IsPolyTime fun t => startEdge (firstFrame t) (afterFrame t) :=
    combine Bool.and (polyNatEq ((f.comp f).comp f) (a.comp f))
      (polyAnyF d (polyPack ((f.comp f).comp a) a) (f.comp a))
  have e : IsPolyTime fun t => covers (firstFrame t) (afterFrame t) := polyAnyF v (polyPack a f) f
  exact combine Bool.and (polyAllF (P := fun t r => allF consistent r t)
    (polyAllF c a f) hw hw) (polyAllF e hw he)

private theorem polyVerify : IsPolyTime verify := by
  have readBits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp readBits
  have w := polyAfterFrame.comp readBits
  have n := x.comp polyFirstFrame
  have es := x.comp polyAfterFrame
  have dec := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have color := (polyPair (polyPack n (polyPack es n)) es).comp isPolyTime_gcCheck
  apply polyFromRaw (combine Bool.and (combine Bool.and (dec _ x) color) (polyTable es w))
  rintro ⟨i, c⟩
  rw [show bitEncode (i, c) = delimit (bitEncode i) ++ bitEncode c from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **PARTIAL 3D GRID GRAPH RECOGNITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partialThreeDimensionalGridRecognition_mem_NP :
    partialThreeDimensionalGridRecognitionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) x with
  | none => simp [partialThreeDimensionalGridRecognitionDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [partialThreeDimensionalGridRecognitionDec, hx, decide_eq_true_eq, verify_iff hx]
    have he := (decode_pair_fields hx).2
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hp, hb⟩ := placement_complete hx hw hf
      exact ⟨(rs.map delimit).flatten, by simpa using hb, hw,
        (table_iff he (undelimitBlocks_flatten_delimit rs)).mpr hp⟩
    · rintro ⟨w, -, hw, ht⟩
      cases h : undelimitBlocks w with
      | none => simp [tableCheck, allF, h] at ht
      | some rs => exact ⟨hw, placement_sound ((table_iff he h).mp ht)⟩

end MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition
