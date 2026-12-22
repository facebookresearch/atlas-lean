/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LocatingDominatingSetDefs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# LOCATING-DOMINATING SET belongs to NP

The vertex count `n` is binary, so even a minimum dominating set may be too large to list:
it must include every isolated vertex. Instead list the complement `T` in increasing order.
Every entry is an endpoint of a listed edge. Two binary counts certify `|T| + |S| = n`
and `|S| ≤ d`, and a coloring with `n` colors lets the GRAPH COLORING verifier check the
edge list for well-formedness.

For every pair `u, v` in `T`, scan the edges for a neighbor outside `T` of one but not the
other. On the diagonal ask only for a neighbor outside `T`, which checks domination.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumLeafSpanningTree (ascending ascending_iff decode_shift gcInst gcCheck_eq natLtRaw
  inListRaw pairEqRaw)

/-! ### A sparse description of the complement -/

private def Joined (E : List (ℕ × ℕ)) (u z : ℕ) : Prop := (u, z) ∈ E ∨ (z, u) ∈ E

private def Mark (E : List (ℕ × ℕ)) (T : List ℕ) (u v : ℕ) : Prop :=
  ∃ z, Joined E u z ∧ z ∉ T ∧ (u = v ∨ ¬Joined E v z)

private def Located (E : List (ℕ × ℕ)) (T : List ℕ) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, Mark E T u v ∨ Mark E T v u

private theorem mark_iff {n d : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, d))
    {S : Finset (Fin n)} {T : List ℕ} (ht : ∀ a : Fin n, a.val ∈ T ↔ a ∉ S) (u v : Fin n) :
    Mark E T u.val v.val ↔ ∃ z ∈ S, (Graph (n, E, d)).Adj u z ∧
      (u = v ∨ ¬(Graph (n, E, d)).Adj v z) := by
  have adj (a z : Fin n) : (Graph (n, E, d)).Adj a z ↔ Joined E a.val z.val := by
    change a ≠ z ∧ Joined E a.val z.val ↔ _
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rintro rfl
    exact (hw.2 _ (Or.elim h id id)).2.2.1 rfl
  simp only [adj, ← Fin.val_inj]
  constructor
  · rintro ⟨z, hz, hn, hv⟩
    have hz' : z < n := hz.elim (fun h => (hw.2 _ h).2.1) (fun h => (hw.2 _ h).1)
    exact ⟨⟨z, hz'⟩, not_not.mp (mt (ht _).mpr hn), hz, hv⟩
  · rintro ⟨z, hz, h, hv⟩
    exact ⟨z.val, h, fun he => (ht z).mp he hz, hv⟩

private theorem located_iff {n d : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, d))
    {S : Finset (Fin n)} {T : List ℕ} (ht : ∀ a : Fin n, a.val ∈ T ↔ a ∉ S)
    (hb : ∀ a ∈ T, a < n) : Located E T ↔ IsLocatingDominating (Graph (n, E, d)) S := by
  constructor
  · intro h
    constructor
    · intro u
      by_cases hu : u ∈ S
      · exact Or.inl hu
      have hm := h u.val ((ht u).mpr hu) u.val ((ht u).mpr hu)
      obtain ⟨z, hz, haz, -⟩ := (mark_iff hw ht u u).mp (hm.elim id id)
      exact Or.inr ⟨z, hz, haz.symm⟩
    · intro u v hu hv hne he
      have sub (a b : Fin n) (hab : a ≠ b)
          (hs : (Graph (n, E, d)).neighborSet a ∩ ↑S = (Graph (n, E, d)).neighborSet b ∩ ↑S) :
          ¬Mark E T a.val b.val := by
        intro hm
        obtain ⟨z, hz, ha, hnot⟩ := (mark_iff hw ht a b).mp hm
        have hz' : z ∈ (Graph (n, E, d)).neighborSet a ∩ ↑S := ⟨ha, hz⟩
        rw [hs] at hz'
        exact (hnot.resolve_left hab) hz'.1
      exact (h _ ((ht u).mpr hu) _ ((ht v).mpr hv)).elim (sub u v hne he) (sub v u hne.symm he.symm)
  · rintro ⟨dom, loc⟩ a ha b hb'
    let u : Fin n := ⟨a, hb a ha⟩
    let v : Fin n := ⟨b, hb b hb'⟩
    have hu := (ht u).mp ha
    have hv := (ht v).mp hb'
    rw [show a = u.val from rfl, show b = v.val from rfl, mark_iff hw ht, mark_iff hw ht]
    by_cases he : u = v
    · obtain ⟨z, hz, h⟩ := (dom u).resolve_left hu
      exact Or.inl ⟨z, hz, h.symm, Or.inl he⟩
    by_contra! h
    apply loc u v hu hv he
    ext z
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe]
    grind

private theorem length_of_located {E : List (ℕ × ℕ)} {T : List ℕ} (h : Located E T)
    (hnd : T.Nodup) : T.length ≤ 2 * E.length := by
  have sub : T ⊆ E.map Prod.fst ++ E.map Prod.snd := by
    intro u hu
    obtain ⟨z, he, -⟩ := (h u hu u hu).elim id id
    exact List.mem_append.mpr (he.imp (fun h => List.mem_map_of_mem (f := Prod.fst) h)
      fun h => List.mem_map_of_mem (f := Prod.snd) h)
  simpa [two_mul] using (List.subperm_of_subset hnd sub).length_le

/-! ### Reading a distinguishing edge from the raw input -/

-- The context `c` holds the vertices `u, v`, the edge list and the complement list, in order.
private def oriented (c a z : List Bool) : Bool :=
  let v := firstFrame (afterFrame c)
  let rest := afterFrame (afterFrame c)
  let edges := firstFrame rest
  decide (decodeNat (firstFrame c) = decodeNat a) &&
    !(anyF (fun p q => decide (decodeNat p = decodeNat q)) z (afterFrame rest)) &&
    (decide (decodeNat (firstFrame c) = decodeNat v) ||
      !(inListRaw edges (delimit v ++ z) || inListRaw edges (delimit z ++ v)))

private def seesEdge (c e : List Bool) : Bool :=
  oriented c (firstFrame e) (afterFrame e) || oriented c (afterFrame e) (firstFrame e)

private def markRaw (r u v : List Bool) : Bool :=
  anyF seesEdge (delimit u ++ (delimit v ++ r)) (firstFrame r)

private def bothWays (c v : List Bool) : Bool :=
  markRaw (afterFrame c) (firstFrame c) v || markRaw (afterFrame c) v (firstFrame c)

private def row (r u : List Bool) : Bool := allF bothWays (delimit u ++ r) (afterFrame r)

private theorem someFrame_iff {α : Type} [BitstringEncoding α] {x c : List Bool} {xs : List α}
    (hx : bitDecode x = some xs) {P : List Bool → List Bool → Bool} (Q : α → Prop)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ xs, Q a := by
  classical
  rw [anyF_decode hx (Q := fun a => decide (Q a)) fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, h b a hb]]
  simp only [List.any_eq_true, decide_eq_true_eq]

private theorem everyFrame_iff {α : Type} [BitstringEncoding α] {x c : List Bool} {xs : List α}
    (hx : bitDecode x = some xs) {P : List Bool → List Bool → Bool} (Q : α → Prop)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ xs, Q a := by
  classical
  rw [allF_decode hx (Q := fun a => decide (Q a)) fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, h b a hb]]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem edge_mem_iff {e : List Bool} {E : List (ℕ × ℕ)} (he : bitDecode e = some E)
    (v z : List Bool) :
    inListRaw e (delimit v ++ z) = true ↔ (decodeNat v, decodeNat z) ∈ E := by
  rw [inListRaw, someFrame_iff he (fun p => (decodeNat v, decodeNat z) = p)
    (P := pairEqRaw) (c := delimit v ++ z) (by
      rintro b ⟨i, j⟩ hb
      obtain ⟨hi, hj⟩ := decode_pair_fields hb
      simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hi,
        Option.some.inj hj, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq])]
  simp

private theorem oriented_iff {e t : List Bool} {E : List (ℕ × ℕ)} {T : List ℕ}
    (he : bitDecode e = some E) (ht : bitDecode t = some T) (u v a z : List Bool) :
    oriented (delimit u ++ (delimit v ++ (delimit e ++ t))) a z = true ↔
      decodeNat u = decodeNat a ∧ decodeNat z ∉ T ∧
      (decodeNat u = decodeNat v ∨ ¬Joined E (decodeNat v) (decodeNat z)) := by
  have hmem : anyF (fun p q => decide (decodeNat p = decodeNat q)) z t = true ↔
      decodeNat z ∈ T := by
    rw [someFrame_iff ht (fun i => decodeNat z = i)
      (P := fun p q => decide (decodeNat p = decodeNat q))
      (c := z) fun b i hb => by rw [decide_eq_true_iff, Option.some.inj hb]]
    simp
  simp only [oriented, afterFrame_delimit, firstFrame_delimit, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, edge_mem_iff he,
    hmem, Joined, and_assoc]

private theorem markRaw_iff {e t : List Bool} {E : List (ℕ × ℕ)} {T : List ℕ}
    (he : bitDecode e = some E) (ht : bitDecode t = some T) (u v : List Bool) :
    markRaw (delimit e ++ t) u v = true ↔ Mark E T (decodeNat u) (decodeNat v) := by
  let side := fun a z => decodeNat u = a ∧ z ∉ T ∧
    (decodeNat u = decodeNat v ∨ ¬Joined E (decodeNat v) z)
  rw [markRaw, firstFrame_delimit]
  refine (someFrame_iff he (fun p => side p.1 p.2 ∨ side p.2 p.1) ?_).trans ?_
  · rintro b ⟨i, j⟩ hb
    obtain ⟨hi, hj⟩ := decode_pair_fields hb
    simp only [seesEdge, Bool.or_eq_true, oriented_iff he ht, Option.some.inj hi,
      Option.some.inj hj, side]
  · constructor
    · rintro ⟨⟨i, j⟩, hij, ⟨hu, hz⟩ | ⟨hu, hz⟩⟩
      · exact ⟨j, Or.inl (by rw [hu]; exact hij), hz⟩
      · exact ⟨i, Or.inr (by rw [hu]; exact hij), hz⟩
    · rintro ⟨z, h | h, hz⟩
      · exact ⟨_, h, Or.inl ⟨rfl, hz⟩⟩
      · exact ⟨_, h, Or.inr ⟨rfl, hz⟩⟩

private theorem rows_iff {e t : List Bool} {E : List (ℕ × ℕ)} {T : List ℕ}
    (he : bitDecode e = some E) (ht : bitDecode t = some T) :
    allF row (delimit e ++ t) t = true ↔ Located E T := by
  refine everyFrame_iff ht (fun u => ∀ v ∈ T, Mark E T u v ∨ Mark E T v u) ?_
  intro b u hu
  rw [row, afterFrame_delimit]
  refine everyFrame_iff ht (fun v => Mark E T u v ∨ Mark E T v u) ?_
  intro c v hv
  simp only [bothWays, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    markRaw_iff he ht, Option.some.inj hu, Option.some.inj hv]

/-! ### The complete verifier -/

private abbrev Certificate := List (ℕ × ℕ) × ℕ × ℕ × List ℕ

-- `k` counts the omitted vertices and `b` counts the chosen vertices.
private def checkComplement (x w : List Bool) : Bool :=
  let n := firstFrame x
  let e := firstFrame (afterFrame x)
  let d := afterFrame (afterFrame x)
  let colors := firstFrame w
  let k := firstFrame (afterFrame w)
  let remaining := afterFrame (afterFrame w)
  let b := firstFrame remaining
  let t := afterFrame remaining
  GraphColoring.Verification.gcCheck (gcInst n e) colors &&
    frameCountEq k t && decide (decodeNat k + decodeNat b = decodeNat n) &&
    !decide (decodeNat d < decodeNat b) &&
    (frameCountEq [] t || all2 natLtRaw [] t (afterFrame t ++ delimit n)) &&
    allF row (delimit e ++ t) t

private def verifyComplement (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := LocatingDominatingSetInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkComplement q.1 q.2

private theorem order_iff {n t : List Bool} {N : ℕ} {T : List ℕ}
    (hn : bitDecode n = some N) (ht : bitDecode t = some T) :
    (frameCountEq [] t || all2 natLtRaw [] t (afterFrame t ++ delimit n)) = true ↔
      T.Pairwise (· < ·) ∧ ∀ a ∈ T, a < N := by
  have ha : all2 natLtRaw [] t (afterFrame t ++ delimit n) = ascending id T N := by
    refine all2_decode ht (decode_shift ht hn) (Q := fun a b => decide (a < b)) ?_
    intro p q a b hp hq
    rw [natLtRaw, Option.some.inj hp, Option.some.inj hq]
  rw [Bool.or_eq_true, frameCountEq_decode ht, decide_eq_true_eq, ha, ascending_iff]
  change T.length = 0 ∨ _ ↔ _
  by_cases h : T = [] <;> simp [h]

private theorem checkComplement_iff {x w : List Bool} {n d k b : ℕ}
    {E C : List (ℕ × ℕ)} {T : List ℕ}
    (hx : bitDecode x = some (n, E, d)) (hw : bitDecode w = some (C, k, b, T)) :
    checkComplement x w = true ↔ GraphColoring.Verification.ok n n E C = true ∧ T.length = k ∧
      k + b = n ∧ b ≤ d ∧ T.Pairwise (· < ·) ∧ (∀ a ∈ T, a < n) ∧ Located E T := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hd⟩ := decode_pair_fields hr
  obtain ⟨hc, hs⟩ := decode_pair_fields hw
  obtain ⟨hk, hs'⟩ := decode_pair_fields hs
  obtain ⟨hb, ht⟩ := decode_pair_fields hs'
  simp only [checkComplement, Bool.and_eq_true, order_iff hn ht]
  simp only [gcCheck_eq hn he hc, frameCountEq_decode ht, rows_iff he ht,
    Option.some.inj hn, Option.some.inj hd, Option.some.inj hk,
    Option.some.inj hb, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, and_assoc]

private theorem polyOriented {c a z : List Bool → List Bool}
    (hc : IsPolyTime c) (ha : IsPolyTime a) (hz : IsPolyTime z) :
    IsPolyTime fun s => oriented (c s) (a s) (z s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have cmp : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (g.comp f)) (polyNatEq (f.comp g) (g.comp g))
  have hu := hc.comp f
  have hv := (hc.comp g).comp f
  have hr := (hc.comp g).comp g
  exact combine Bool.and
    (combine Bool.and (polyNatEq hu ha) (polyNotB (polyAnyF
      (P := fun p q => decide (decodeNat p = decodeNat q)) (polyNatEq f g) hz (hr.comp g))))
    (combine Bool.or (polyNatEq hu hv) (polyNotB (combine Bool.or
      (polyAnyF cmp (polyPack hv hz) (hr.comp f)) (polyAnyF cmp (polyPack hz hv) (hr.comp f)))))

private theorem polyMark {r u v : List Bool → List Bool}
    (hr : IsPolyTime r) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => markRaw (r s) (u s) (v s) := by
  have ha := polyAfterFrame.comp polyFirstFrame
  have hz := polyAfterFrame.comp polyAfterFrame
  have hs : IsPolyTime fun s => seesEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyOriented polyFirstFrame ha hz) (polyOriented polyFirstFrame hz ha)
  exact polyAnyF hs (polyPack hu (polyPack hv hr)) (hr.comp polyFirstFrame)

private theorem polyCheckComplement {x w : List Bool → List Bool}
    (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkComplement (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hr := f.comp g
  have hu := f.comp f
  have hBoth : IsPolyTime fun s => bothWays (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyMark hr hu g) (polyMark hr g hu)
  have hRow : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    polyAllF hBoth (polyPack g f) hr
  have hn := hx.comp f
  have he := (hx.comp g).comp f
  have hd := (hx.comp g).comp g
  have hk := (hw.comp g).comp f
  have hb := ((hw.comp g).comp g).comp f
  have ht := ((hw.comp g).comp g).comp g
  have hgc : IsPolyTime fun s => gcInst (firstFrame (x s)) (firstFrame (afterFrame (x s))) := by
    simp only [gcInst, List.append_assoc]
    exact polyPack hn (polyPack he hn)
  have hlt : IsPolyTime fun s => natLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatLt (g.comp f) (g.comp g)
  have horder := combine Bool.or (polyFrameCountEq (polyConst []) ht)
    (polyAll2 hlt (polyConst []) ht
      (StreamScan.polyAppend (ht.comp g) (hn.comp StreamScan.polyDelimit)))
  have hcolor := (StreamScan.polyPair hgc (hw.comp f)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  simp only [checkComplement, Bool.and_assoc]
  exact combine Bool.and hcolor (combine Bool.and (polyFrameCountEq hk ht)
    (combine Bool.and (ResourceConstrainedScheduling.polyAddEq hk hb hn)
      (combine Bool.and (polyNotB (polyNatLt hd hb))
        (combine Bool.and horder (polyAllF hRow (polyPack he ht) ht)))))

private theorem polyVerifyComplement : IsPolyTime verifyComplement := by
  have hNat := polyDecodable_nat
  have hEdges := polyDecodable_list (polyDecodable_prod hNat hNat)
  have hi : PolyDecodable LocatingDominatingSetInstance :=
    polyDecodable_prod hNat (polyDecodable_prod hEdges hNat)
  have hc : PolyDecodable Certificate := polyDecodable_prod hEdges
    (polyDecodable_prod hNat (polyDecodable_prod hNat (polyDecodable_list hNat)))
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  refine polyFromRaw
    (combine Bool.and (combine Bool.and (hi _ x) (hc _ w)) (polyCheckComplement x w)) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verifyComplement]

/-! ### Soundness and short certificates -/

private theorem sound {x w : List Bool} {n d : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, d)) (hv : verifyComplement (x, w) = true) :
    WellFormed (n, E, d) ∧ LocatingDominatingSetFeasible (n, E, d) := by
  simp only [verifyComplement, Bool.and_eq_true] at hv
  obtain ⟨⟨C, k, b, T⟩, hw⟩ := Option.isSome_iff_exists.mp hv.1.2
  obtain ⟨hc, hk, hsum, hd, hsort, hb, hl⟩ := (checkComplement_iff hx hw).mp hv.2
  have hE : WellFormed (n, E, d) := (GraphColoring.Verification.sound hc).1
  let S := Finset.univ.filter fun a : Fin n => a.val ∉ T
  have ht : ∀ a : Fin n, a.val ∈ T ↔ a ∉ S := by simp [S]
  have himage : Sᶜ.image Fin.val = T.toFinset := by
    ext a
    simp only [Finset.mem_image, Finset.mem_compl, List.mem_toFinset, ← ht]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun ha => ⟨⟨a, hb a ha⟩, ha, rfl⟩⟩
  have hcard := congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ Fin.val_injective,
    List.toFinset_card_of_nodup (hsort.imp ne_of_lt)] at hcard
  have hn := Finset.card_compl_add_card S
  rw [Fintype.card_fin] at hn
  exact ⟨hE, S, show S.card ≤ d by omega, (located_iff hE ht hb).mp hl⟩

private theorem short {x : List Bool} {n b d : ℕ} {E C : List (ℕ × ℕ)} {T : List ℕ}
    (hx : bitDecode x = some (n, E, d)) (hc : C.length = E.length)
    (hcol : ∀ c ∈ C, c.1 < 2 * E.length ∧ c.2 < 2 * E.length)
    (ht : T.length ≤ 2 * E.length) (hb : ∀ a ∈ T, a < n) (hs : T.length + b = n) :
    (bitEncode (C, T.length, b, T)).length ≤
      (Polynomial.C 32 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have he := decoded_middle_list_length_le hx
  have hsize : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← (Option.some.inj hp : decodeNat p = n)]
    apply (ResourceConstrainedScheduling.size_decodeNat_le p).trans
    simp only [List.length_append, length_delimit]
    omega
  have hT := list_nat_encode_length_le T (x.length + 1) fun a ha =>
    (Nat.size_le_size (hb a ha).le).trans hsize
  have hC := GraphColoring.Verification.witness_length_le C _ hcol
  have hK := (Nat.size_le_size (show T.length ≤ n by omega)).trans hsize
  have hB := (Nat.size_le_size (show b ≤ n by omega)).trans hsize
  change (delimit (bitEncode C) ++ (delimit (bitEncode T.length) ++
    (delimit (bitEncode b) ++ bitEncode T))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  have hm := Nat.mul_le_mul (ht.trans (Nat.mul_le_mul_left 2 he))
    (le_refl (2 * (x.length + 1) + 1))
  have hm' := Nat.mul_le_mul (hc.le.trans he)
    (show 6 * (2 * E.length) + 3 ≤ 6 * (2 * x.length) + 3 by omega)
  nlinarith

/-- **LOCATING-DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem locatingDominatingSet_mem_NP :
    locatingDominatingSetDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 2, verifyComplement, polyVerifyComplement,
    fun x => ?_⟩
  cases hx : bitDecode (α := LocatingDominatingSetInstance) x with
  | none => simp [locatingDominatingSetDec, hx, verifyComplement]
  | some i =>
    obtain ⟨n, E, d⟩ := i
    simp only [locatingDominatingSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hd, hS⟩
      have hcolor : GraphColoring.GraphColoringFeasible (n, E, n) := by
        simpa [GraphColoring.GraphColoringFeasible] using
          (GraphColoring.Graph (n, E, n)).colorable_of_fintype
      obtain ⟨C, hc, hlen, hcol⟩ := GraphColoring.Verification.complete (K := n) hw hcolor
      change Finset (Fin n) at S
      let T := (Sᶜ.image Fin.val).sort
      have ht : ∀ a : Fin n, a.val ∈ T ↔ a ∉ S := by simp [T, Fin.val_inj]
      have hb : ∀ a ∈ T, a < n := by
        intro a ha
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp ha)
        exact z.isLt
      have hsort : T.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
      have hsum : T.length + S.card = n := by
        simp only [T, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective,
          Finset.card_compl_add_card, Fintype.card_fin]
      have hl := (located_iff hw ht hb).mpr hS
      have hbound := length_of_located hl (hsort.imp ne_of_lt)
      refine ⟨bitEncode (C, T.length, S.card, T), short hx hlen hcol hbound hb hsum, ?_⟩
      simp only [verifyComplement, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkComplement_iff hx (bitDecode_bitEncode _)).mpr ⟨hc, rfl, hsum, hd, hsort, hb, hl⟩
    · rintro ⟨w, -, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet
