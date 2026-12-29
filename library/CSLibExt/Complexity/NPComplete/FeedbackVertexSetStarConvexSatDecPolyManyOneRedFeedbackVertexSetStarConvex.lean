/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Star
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetStarConvexDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Preimage

/-!
# SAT reduces to FEEDBACK VERTEX SET on star convex bipartite graphs

`satDec_polyManyOneRed_feedbackVertexSetStarConvex` factors through vertex cover.
Each edge gets two common neighbours of its endpoints. A centre adjacent to all
these neighbours also belongs to a separate square. Deleting the centre and
a cover leaves a forest. Conversely each square requires a deletion, and a
deleted common neighbour can be charged to the first endpoint of its edge.
-/
@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
  (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)

section Helpers

open BitstringEncoding Computability ComplexityTheory BinaryNatEncoding
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev E := ℕ × ℕ
private abbrev Bits := List Bool

private def key (e : E) := decodeNat (bitEncode e ++ [true])

private theorem key_code (e : E) : encodeNat (key e) = bitEncode e ++ [true] :=
  (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).mpr (Or.inr (by simp))

private theorem key_pos (e : E) : 0 < key e := by
  by_contra! h
  have := key_code e
  rw [Nat.eq_zero_of_le_zero h, show encodeNat 0 = [] from rfl] at this
  simp at this

private theorem key_inj : Function.Injective key := by
  intro e f h
  have he := congrArg encodeNat h
  rw [key_code, key_code, List.append_cancel_right_eq] at he
  have hdec := congrArg (bitDecode (α := E)) he
  simpa only [bitDecode_bitEncode, Option.some.injEq] using hdec

private def orig (v : ℕ) := 4 * v + 3
private def left (i : ℕ) := 4 * i + 1
private def right (i : ℕ) := 4 * i + 2
private def row (i x : ℕ) : List E := [(x, left i), (x, right i)]
private def block (e : E) :=
  row (key e) 0 ++ row (key e) (orig e.1) ++ row (key e) (orig e.2)
private def base := row 0 0 ++ row 0 4
private def edges (es : List E) := base ++ es.flatMap block
private def bound (ps : List E) := 2 ^ ((bitEncode ps).length + 4)
private def target (es : List E) (k : ℕ) : FeedbackVertexSetInstance :=
  (bound (edges es), edges es, k + 1)

private theorem bounded {ps : List E} {a b : ℕ} (h : (a, b) ∈ ps) :
    a < bound ps ∧ b < bound ps := by
  have hs : (bitEncode (a, b)).length ≤ (bitEncode ps).length := by
    induction ps with
    | nil => contradiction
    | cons p ps ih =>
      rw [bitEncode_cons, List.length_append, length_delimit]
      rcases List.mem_cons.mp h with rfl | hm
      · omega
      · have := ih hm
        omega
  simp only [bitEncode_pair_nat_length] at hs
  exact ⟨Nat.size_le.mp (by omega), Nat.size_le.mp (by omega)⟩

private def side (x : ℕ) := x % 4 = 0 ∨ x % 4 = 3
private def twin (i y : ℕ) := y = left i ∨ y = right i

private theorem shape {es : List E} {a b : ℕ} :
    (a, b) ∈ edges es ↔ ((a = 0 ∨ a = 4) ∧ twin 0 b) ∨
      ∃ e ∈ es, (a = 0 ∨ a = orig e.1 ∨ a = orig e.2) ∧ twin (key e) b := by
  simp only [edges, base, block, row, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, Prod.mk.injEq, twin]
  apply or_congr
  · tauto
  · exact exists_congr fun e => and_congr_right fun _ => by tauto

private theorem sides {es : List E} {a b : ℕ} (h : (a, b) ∈ edges es) :
    side a ∧ ¬side b ∧ (0, b) ∈ edges es := by
  rw [shape]
  rcases shape.mp h with h | ⟨e, he, ha, hb⟩
  · exact ⟨by unfold side; omega, by unfold side; unfold twin left right at h; omega,
      .inl ⟨.inl rfl, h.2⟩⟩
  · refine ⟨?_, ?_, .inr ⟨e, he, .inl rfl, hb⟩⟩
    · unfold side
      unfold orig at ha
      omega
    · unfold side
      unfold twin left right at hb
      omega

private theorem distinct {es : List E} (hd : es.Nodup) (ho : ∀ e ∈ es, e.1 < e.2) :
    (edges es).Nodup := by
  have tag {e p : E} (h : p ∈ block e) : p.2 / 4 = key e := by
    simp only [block, row, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((h | h) | h | h) | h | h <;> rw [h] <;> simp only [left, right] <;> omega
  rw [edges, List.nodup_append, List.nodup_flatMap]
  refine ⟨by decide, ⟨?_, List.Pairwise.imp_of_mem ?_ hd⟩, ?_⟩
  · intro e he
    have := ho e he
    simp [block, row, orig, left, right]
    omega
  · intro e f _ _ hef
    exact List.disjoint_left.mpr fun _ h g => hef (key_inj ((tag h).symm.trans (tag g)))
  · rintro p hp _ h rfl
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp h
    have ht := tag he
    have := key_pos e
    obtain rfl | rfl | rfl | rfl : p = (0, left 0) ∨ p = (0, right 0) ∨ p = (4, left 0) ∨
        p = (4, right 0) := by
      simpa only [base, row, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        or_assoc] using hp
    all_goals simp only [left, right] at ht; omega

private theorem adj {es : List E} {k : ℕ} {a b : Fin (bound (edges es))} :
    (Graph (target es k)).Adj a b ↔
      (a.val, b.val) ∈ edges es ∨ (b.val, a.val) ∈ edges es := by
  change (a ≠ b ∧ _) ↔ _
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  have hs := sides (or_self_iff.mp h)
  exact hs.2.1 hs.1

private theorem valid {es : List E} (k : ℕ) (hd : es.Nodup) (ho : ∀ e ∈ es, e.1 < e.2) :
    WellFormed (target es k) := by
  refine ⟨⟨distinct hd ho, ?_⟩, ?_, Nat.succ_pos _⟩
  · rintro ⟨a,b⟩ h
    have hs := sides (es := es) h
    exact ⟨(bounded h).1, (bounded h).2, fun he => hs.2.1 (Eq.mp (congrArg side he) hs.1),
      fun g => hs.2.1 (sides g).1⟩
  · let X : Set (Fin (bound (edges es))) := {v | side v.val}
    let c : X := ⟨⟨0, by unfold bound; positivity⟩, Or.inl rfl⟩
    refine ⟨X, ?_, c, ?_⟩
    · intro u v h
      rcases adj.mp h with g | g
      · exact iff_of_true (sides g).1 (sides g).2.1
      · exact iff_of_false (sides g).2.1 (not_not.mpr (sides g).1)
    · intro y hy u v
      have h : (Graph (target es k)).Adj y c.val := by
        rcases adj.mp u.property with g | g
        · exact (hy (sides g).1).elim
        · exact adj.mpr (.inr (sides g).2.2)
      let z : {x : X // (Graph (target es k)).Adj y x.val} := ⟨c, h⟩
      have reach (w : {x : X // (Graph (target es k)).Adj y x.val}) :
          ((SimpleGraph.starGraph c).induce {x : X | (Graph (target es k)).Adj y x.val}).Reachable
            z w := by
        by_cases hw : z = w
        · subst w
          exact SimpleGraph.Reachable.rfl
        · apply SimpleGraph.Adj.reachable
          exact SimpleGraph.starGraph_adj_center_iff.mpr (fun e => hw (Subtype.ext e))
      exact (reach u).symm.trans (reach v)

private def Covers (es : List E) (S : Finset ℕ) := ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S

private theorem unique {es : List E} {S : Finset ℕ} (hc : Covers es S)
    {a b y : ℕ} (ha : (a, y) ∈ edges es) (hb : (b, y) ∈ edges es)
    (hna : a ∉ insert 0 (S.image orig)) (hnb : b ∉ insert 0 (S.image orig)) : a = b := by
  have tag {i : ℕ} (h : twin i y) : y / 4 = i := by unfold twin left right at h; omega
  simp only [Finset.mem_insert, not_or] at hna hnb
  rcases shape.mp ha with ⟨ha, h⟩ | ⟨e, he, ha, h⟩ <;>
    rcases shape.mp hb with ⟨hb, g⟩ | ⟨f, hf, hb, g⟩
  · exact (ha.resolve_left hna.1).trans (hb.resolve_left hnb.1).symm
  · exact absurd ((tag g).symm.trans (tag h)) (key_pos f).ne'
  · exact absurd ((tag h).symm.trans (tag g)) (key_pos e).ne'
  · obtain rfl := key_inj ((tag h).symm.trans (tag g))
    rcases hc e he with hm | hm
    · have := Finset.mem_image_of_mem orig hm
      grind
    · have := Finset.mem_image_of_mem orig hm
      grind

private theorem forest {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (cross : ∀ x y, G.Adj x y → P x ∨ P y)
    (leaf : ∀ x, P x → ∀ a b, G.Adj x a → G.Adj x b → a = b) : G.IsAcyclic := by
  classical
  intro x p hp
  obtain ⟨y, hy, h⟩ : ∃ y ∈ p.support, P y := by
    rcases cross _ _ (p.adj_snd hp.not_nil) with h | h
    · exact ⟨x, p.start_mem_support, h⟩
    · exact ⟨p.snd, p.getVert_mem_support _, h⟩
  have hq := hp.rotate hy
  exact hq.snd_ne_penultimate (leaf y h _ _ ((p.rotate y hy).adj_snd hq.not_nil)
    ((p.rotate y hy).adj_penultimate hq.not_nil).symm)

private theorem forward {es : List E} {k : ℕ} {S : Finset ℕ} (hs : S.card ≤ k)
    (hc : Covers es S) : FeedbackVertexSetFeasible (target es k) := by
  let D := insert 0 (S.image orig)
  let T := D.preimage (Fin.val : Fin (bound (edges es)) → ℕ) Fin.val_injective.injOn
  have ht : T.card ≤ k + 1 := by
    unfold T
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans hs) 1))
  refine ⟨T, ht, forest (fun v => ¬side v.val.val) ?_ ?_⟩
  · intro a b h
    rcases adj.mp h with g | g
    · exact .inr (sides g).2.1
    · exact .inl (sides g).2.1
  · intro y hy a b ha hb
    have edge (x : Fin (bound (edges es))) (h : (Graph (target es k)).Adj y.val x) :
        (x.val, y.val.val) ∈ edges es :=
      (adj.mp h).resolve_left fun g => hy (sides g).1
    apply Subtype.ext
    apply Fin.ext
    apply unique hc (edge _ ha) (edge _ hb)
    · exact fun h => Finset.mem_compl.mp a.property (Finset.mem_preimage.mpr h)
    · exact fun h => Finset.mem_compl.mp b.property (Finset.mem_preimage.mpr h)

private theorem noSquare {V : Type} {G : SimpleGraph V} (hg : G.IsAcyclic)
    {a b u v : V} (hab : a ≠ b) (huv : u ≠ v)
    (hau : G.Adj a u) (hbu : G.Adj b u) (hav : G.Adj a v) (hbv : G.Adj b v) : False := by
  let p : G.Path a b := ⟨.cons hau (.cons hbu.symm .nil),
    SimpleGraph.Walk.IsPath.mk' (by simp [hau.ne, hab, hbu.ne'])⟩
  let q : G.Path a b := ⟨.cons hav (.cons hbv.symm .nil),
    SimpleGraph.Walk.IsPath.mk' (by simp [hav.ne, hab, hbv.ne'])⟩
  exact huv (congrArg (fun r : G.Path a b => r.val.snd) ((hg.subsingleton_path a b).elim p q))

private theorem hit {es : List E} {k : ℕ} {D : Finset (Fin (bound (edges es)))}
    (hg : ((Graph (target es k)).induce (↑Dᶜ : Set (Fin (bound (edges es))))).IsAcyclic)
    {a b i : ℕ} (hab : a ≠ b)
    (h : ∀ x, x = a ∨ x = b → ∀ y, twin i y → (x, y) ∈ edges es) :
    a ∈ D.image Fin.val ∨ b ∈ D.image Fin.val ∨
      left i ∈ D.image Fin.val ∨ right i ∈ D.image Fin.val := by
  by_contra! hn
  let V := {x : Fin (bound (edges es)) // x ∈ Dᶜ}
  let lift (x : ℕ) (hx : x < bound (edges es)) (hn : x ∉ D.image Fin.val) : V :=
    ⟨⟨x, hx⟩, Finset.mem_compl.mpr fun g => hn (Finset.mem_image.mpr ⟨_, g, rfl⟩)⟩
  have ha := bounded (h a (.inl rfl) _ (.inl rfl))
  have hb := bounded (h b (.inr rfl) _ (.inr rfl))
  apply noSquare hg (a := lift a ha.1 hn.1) (b := lift b hb.1 hn.2.1)
    (u := lift (left i) ha.2 hn.2.2.1) (v := lift (right i) hb.2 hn.2.2.2)
  · exact fun g => hab (congrArg (fun x : V => x.val.val) g)
  · intro g
    have : left i = right i := congrArg (fun x : V => x.val.val) g
    unfold left right at this
    omega
  · exact adj.mpr (.inl (h a (.inl rfl) _ (.inl rfl)))
  · exact adj.mpr (.inl (h b (.inr rfl) _ (.inl rfl)))
  · exact adj.mpr (.inl (h a (.inl rfl) _ (.inr rfl)))
  · exact adj.mpr (.inl (h b (.inr rfl) _ (.inr rfl)))

private noncomputable def charge (x : ℕ) :=
  if x % 4 = 3 then x / 4 else (Function.invFun key (x / 4)).1

private theorem backward {es : List E} {k : ℕ} (ho : ∀ e ∈ es, e.1 < e.2)
    (h : FeedbackVertexSetFeasible (target es k)) : ∃ S : Finset ℕ, S.card ≤ k ∧ Covers es S := by
  obtain ⟨D, hd, hg⟩ := h
  let A := D.image Fin.val
  have h0 : ∃ z ∈ A, z = 0 ∨ z = 4 ∨ z = 1 ∨ z = 2 := by
    rcases hit hg (i := 0) (show 0 ≠ 4 by decide)
      (fun _ hx _ hy => shape.mpr (.inl ⟨hx, hy⟩)) with g | g | g | g
    · exact ⟨0, g, by simp⟩
    · exact ⟨4, g, by simp⟩
    · exact ⟨1, g, by simp⟩
    · exact ⟨2, g, by simp⟩
  obtain ⟨z, hz, hz'⟩ := h0
  refine ⟨(A.erase z).image charge, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hz]
    have : A.card ≤ k + 1 := Finset.card_image_le.trans hd
    omega
  intro e he
  have hp := key_pos e
  have take (x : ℕ) (hx : orig x ∈ A) : x ∈ (A.erase z).image charge := by
    refine Finset.mem_image.mpr ⟨orig x, Finset.mem_erase.mpr ⟨by unfold orig; omega, hx⟩, ?_⟩
    unfold charge orig
    split <;> omega
  have aux (y : ℕ) (hy : twin (key e) y) (hm : y ∈ A) :
      e.1 ∈ (A.erase z).image charge := by
    unfold twin left right at hy
    refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨by omega, hm⟩, ?_⟩
    rw [charge, ite_eq_right (by omega), show y / 4 = key e by omega,
      Function.leftInverse_invFun key_inj e]
  have hne : orig e.1 ≠ orig e.2 := by have := ho e he; unfold orig; omega
  rcases hit hg (i := key e) hne (fun _ hx _ hy =>
    shape.mpr (.inr ⟨e, he, .inr hx, hy⟩)) with g | g | g | g
  · exact .inl (take _ g)
  · exact .inr (take _ g)
  · exact .inl (aux _ (.inl rfl) g)
  · exact .inl (aux _ (.inr rfl) g)

private theorem accepts {k n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) : vertexCoverDec (encodeKG k n bits) =
      feedbackVertexSetStarConvexDec (bitEncode (target (edgesOfBits n bits) k)) := by
  classical
  let es := edgesOfBits n bits
  have ho : ∀ e ∈ es, e.1 < e.2 := fun _ h => (edge_increasing h).1
  have hw := valid k ((pairs_nodup n).sublist (edges_sublist n bits)) ho
  have bridge (s : Finset (Fin n)) (S : Finset ℕ) (hs : ∀ v : Fin n, v ∈ s ↔ v.val ∈ S) :
      (toGraph n bits).IsVertexCover (s : Set (Fin n)) ↔ Covers es S := by
    have sel : es = (((pairs n).zip bits).filter Prod.snd).map Prod.fst := by
      unfold es edgesOfBits markedEdges
      rw [← List.filterMap_eq_filter, List.map_filterMap]
      congr 1
      funext x
      cases x with | mk p b => cases b <;> rfl
    rw [isVertexCover_toGraph_iff hb hs, Covers, sel, List.forall_mem_map,
      List.forall_mem_filter, List.forall_mem_iff_getElem]
    simp only [List.length_zip, hb, min_self, List.getElem_zip]
    refine forall_congr' fun q => forall_congr' fun hq => ?_
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show q < bits.length by omega), Option.getD_some]
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [feedbackVertexSetStarConvexDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right hw]
  constructor
  · rintro ⟨s, rfl, h⟩
    exact forward (S := s.image Fin.val) Finset.card_image_le
      ((bridge s _ (by simp [Fin.val_inj])).mp h)
  · intro h
    obtain ⟨S, hs, hc⟩ := backward ho h
    let s := S.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    have hsk : s.card ≤ k := by
      unfold s
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hs
    obtain ⟨t, st, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hsk
      (by simpa using hk)
    have cover := (bridge s S (fun _ => Finset.mem_preimage)).mpr hc
    exact ⟨t, ht, fun _ _ g => (cover g).imp (@st _) (@st _)⟩

-- Write two edges for one vertex, using the pair payload as a shared identifier.
private def writeRow (p x : Bits) :=
  delimit (delimit x ++ [true, false] ++ p ++ [true]) ++
    delimit (delimit x ++ [false, true] ++ p ++ [true])

private def emit (p : Bits) :=
  writeRow p [] ++ writeRow p ([true, true] ++ firstFrame p) ++
    writeRow p ([true, true] ++ afterFrame p)

private theorem polySelf : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyEmit : IsPolyTime emit := by
  have wr {x : Bits → Bits} (hx : IsPolyTime x) : IsPolyTime (fun p => writeRow p (x p)) := by
    have part (b : Bits) := (polyAppend (polyAppend
      (polyAppend (hx.comp polyDelimit) (polyConst b)) polySelf) (polyConst [true])).comp
        polyDelimit
    exact polyAppend (part [true, false]) (part [false, true])
  exact polyAppend (polyAppend (wr (polyConst []))
    (wr (polyAppend (polyConst [true, true]) polyFirstFrame)))
    (wr (polyAppend (polyConst [true, true]) polyAfterFrame))

private theorem emit_eq (e : E) (ps : List E) :
    emit (bitEncode e) ++ bitEncode ps = bitEncode (block e ++ ps) := by
  have origCode (v : ℕ) : encodeNat (orig v) = true :: true :: encodeNat v := by
    rw [show orig v = 2 * (2 * v + 1) + 1 by unfold orig; omega,
      Emit3.encodeNat_bit1, Emit3.encodeNat_bit1]
  have l : encodeNat (left (key e)) = true :: false :: (bitEncode e ++ [true]) := by
    rw [show left (key e) = 2 * (2 * key e) + 1 by unfold left; omega,
      Emit3.encodeNat_bit1, Emit3.encodeNat_bit0 _ (key_pos e), key_code]
  have r : encodeNat (right (key e)) = false :: true :: (bitEncode e ++ [true]) := by
    rw [show right (key e) = 2 * (2 * key e + 1) by unfold right; omega,
      Emit3.encodeNat_bit0 _ (by omega), Emit3.encodeNat_bit1, key_code]
  have pair (a b : ℕ) : bitEncode (a,b) = delimit (encodeNat a) ++ encodeNat b := rfl
  simp [emit, writeRow, block, row, bitEncode_cons, pair, l, r, origCode,
    show encodeNat 0 = [] from rfl, List.append_assoc]

-- Copies of an endpoint occur several times in the output. Reserve space for
-- them by framing the unread suffix repeatedly, so one step has bounded growth.
private def pad : ℕ → Bits → Bits
  | 0, x => x
  | n + 1, x => delimit (pad n x)

private def strip : ℕ → Bits → Bits
  | 0, x => x
  | n + 1, x => strip n (firstFrame x)

private theorem strip_pad (n : ℕ) (x : Bits) : strip n (pad n x) = x := by
  have h (y : Bits) : firstFrame (delimit y) = y := by simpa using firstFrame_delimit y []
  induction n <;> simp_all [strip, pad]

private theorem pad_size (n : ℕ) (x : Bits) :
    (pad n x).length + 1 = 2 ^ n * (x.length + 1) := by
  induction n with
  | zero => simp [pad]
  | succ n ih => rw [pad, length_delimit, pow_succ, mul_right_comm]; omega

private theorem strip_size (n : ℕ) (x : Bits) : 2 ^ n * (strip n x).length ≤ x.length := by
  induction n generalizing x with
  | zero => simp [strip]
  | succ n ih =>
    rw [strip, pow_succ, mul_right_comm]
    have := ih (firstFrame x)
    have := length_frames x
    omega

private def state (r a : Bits) := delimit (pad 5 r) ++ a
private def advance (s : Bits) :=
  let r := strip 5 (firstFrame s)
  state (afterFrame r) (afterFrame s ++ if r.isEmpty then [] else emit (firstFrame r))

private theorem polyAdvance : IsPolyTime advance := by
  have hp (n : ℕ) : IsPolyTime (pad n) := by
    induction n with
    | zero => exact polySelf
    | succ _ ih => exact ih.comp polyDelimit
  have hu (n : ℕ) : IsPolyTime (strip n) := by
    induction n with
    | zero => exact polySelf
    | succ _ ih => exact polyFirstFrame.comp ih
  have hr := polyFirstFrame.comp (hu 5)
  exact polyPack ((hr.comp polyAfterFrame).comp (hp 5))
    (polyAppend polyAfterFrame (polyIte (hr.comp polyIsEmpty) (polyConst [])
      ((hr.comp polyFirstFrame).comp polyEmit)))

private theorem growth (s : Bits) : (advance s).length ≤ s.length + 200 := by
  have size (p : Bits) : (emit p).length ≤ 40 * p.length + 100 := by
    have := length_frames p
    simp only [emit, writeRow, List.length_append, length_delimit, List.length_cons,
      List.length_nil]
    omega
  let r := strip 5 (firstFrame s)
  have := size (firstFrame r)
  have := length_frames r
  have := length_frames s
  have hs : 32 * r.length ≤ (firstFrame s).length := strip_size 5 _
  have := pad_size 5 (afterFrame r)
  change (state (afterFrame r)
    (afterFrame s ++ if r.isEmpty then [] else emit (firstFrame r))).length ≤ _
  unfold state
  split <;> simp only [List.length_append, length_delimit, List.length_nil] <;> omega

private def expand (x : Bits) :=
  let s := state x (bitEncode base)
  afterFrame (advance^[(bitEncode s).length + 1] s)

private theorem polyExpand : IsPolyTime expand := by
  have hp (n : ℕ) : IsPolyTime (pad n) := by
    induction n with
    | zero => exact polySelf
    | succ _ ih => exact ih.comp polyDelimit
  have hi : IsPolyTime (fun x => state x (bitEncode base)) :=
    polyPack (hp 5) (polyConst _)
  have h := polyAdvance.iterate 600 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := growth s
    omega)
  exact (hi.comp h).comp polyAfterFrame

private theorem expand_eq (es : List E) : expand (bitEncode es) = bitEncode (edges es) := by
  have run (xs : List E) (a : Bits) (t : ℕ) (ht : (bitEncode xs).length ≤ t) :
      advance^[t] (state (bitEncode xs) a) = state [] (a ++ bitEncode (xs.flatMap block)) := by
    induction xs generalizing t a with
    | nil =>
      have h : advance (state [] a) = state [] a := by simp [advance, state, strip_pad]
      exact Function.iterate_fixed h t |>.trans (by
        change state [] a = state [] (a ++ [])
        rw [List.append_nil])
    | cons e xs ih =>
      rw [bitEncode_cons, List.length_append, length_delimit] at ht
      cases t with
      | zero => omega
      | succ t =>
        have step : advance (state (bitEncode (e :: xs)) a) =
            state (bitEncode xs) (a ++ emit (bitEncode e)) := by
          simp [advance, state, strip_pad, bitEncode_cons, List.isEmpty_iff,
            SSVerify.delimit_ne_nil]
        rw [Function.iterate_succ_apply, step, ih _ t (by omega), List.append_assoc,
          emit_eq, List.flatMap_cons]
  unfold expand
  dsimp only
  rw [run es _ _ (by
    simp only [length_bitEncode_bits, state, List.length_append, length_delimit]
    have := pad_size 5 (bitEncode es)
    omega), state, afterFrame_delimit]
  simp only [edges, base, row, List.cons_append, List.nil_append, bitEncode_cons,
    List.append_assoc, show bitEncode ([] : List E) = [] from rfl]

private def carry := scan (fun c b : Bool => (c && b, [b ^^ c]))
  (fun c => if c then [true] else [])

private theorem carry_eq (n : ℕ) : carry true (encodeNat n) = encodeNat (n + 1) := by
  have off (x : Bits) : carry false x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => cases b <;> exact congrArg (_ :: ·) ih
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      rfl
    rcases Nat.mod_two_eq_zero_or_one n with h' | h'
    · let m := n / 2
      rw [show n = 2 * m by unfold m; omega, Emit3.encodeNat_bit0 _ (by omega),
        Emit3.encodeNat_bit1]
      exact congrArg (true :: ·) (off _)
    · let m := n / 2
      rw [show n = 2 * m + 1 by unfold m; omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        Emit3.encodeNat_bit1, Emit3.encodeNat_bit0 _ (by omega)]
      exact congrArg (false :: ·) (ih m (by unfold m; omega))

private def countCode := scan (fun (_ : Unit) (_ : Bool) => ((), [false]))
  (fun _ => [false, false, false, false, true]) ()

private theorem count_eq (ps : List E) : countCode (bitEncode ps) = encodeNat (bound ps) := by
  rw [bound, Emit3.encodeNat_two_pow]
  generalize bitEncode ps = x
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons, Nat.succ_add, List.replicate_succ]
    exact congrArg (false :: ·) ih

private def convert (s : Bits) :=
  let k := firstFrame (afterFrame (afterFrame s))
  let ps := expand (firstFrame (afterFrame s))
  if decide (decodeNat (firstFrame s) < decodeNat k) then []
  else delimit (countCode ps) ++ (delimit ps ++ carry true k)

private theorem polyConvert : IsPolyTime convert := by
  have hk := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have he := (polyAfterFrame.comp polyFirstFrame).comp polyExpand
  have hc : IsPolyTime countCode := polyScan _ _ _
  have hi : IsPolyTime (carry true) := polyScan _ _ _
  exact polyIte (polyNatLt polyFirstFrame hk) (polyConst [])
    (polyPack (he.comp hc) (polyPack he (hk.comp hi)))

private def project (s : Bits) := if s.isEmpty then [] else convert s

private theorem polyProject : IsPolyTime project :=
  polyIte polyIsEmpty (polyConst []) polyConvert

private theorem target_code (es : List E) (k : ℕ) :
    delimit (encodeNat (bound (edges es))) ++ (delimit (bitEncode (edges es)) ++
      encodeNat (k + 1)) = bitEncode (target es k) := by
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  rw [target, pair, pair, bitEncode_nat, bitEncode_nat]

private theorem correct (k n : ℕ) (bits : Bits) : vertexCoverDec (encodeKG k n bits) =
    feedbackVertexSetStarConvexDec (project (cliqueToDensest (encodeKG k n bits))) := by
  rw [cliqueToDensest, decodeKG_encodeKG]
  dsimp only
  by_cases hb : bits.length = (pairs n).length
  · rw [ite_eq_left hb]
    change _ = feedbackVertexSetStarConvexDec (project (delimit (encodeNat n) ++
      (delimit (bitEncode (edgesOfBits n bits)) ++
        (delimit (encodeNat k) ++ encodeNat (k.choose 2)))))
    rw [project, ite_eq_right (by simp [List.isEmpty_iff, SSVerify.delimit_ne_nil])]
    simp only [convert, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      decide_eq_true_eq]
    by_cases hk : n < k
    · rw [ite_eq_left hk, show feedbackVertexSetStarConvexDec [] = false from rfl,
        Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      rintro ⟨_, s, rfl, _⟩
      exact hk.not_ge (by simpa using Finset.card_le_univ s)
    · rw [ite_eq_right hk, expand_eq, count_eq, carry_eq, target_code]
      exact accepts hb (le_of_not_gt hk)
  · rw [ite_eq_right hb]
    have bad : vertexCoverDec (encodeKG k n bits) = false := by
      rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
      exact fun h => hb h.1
    rw [bad]
    -- The empty converter output has no vertex-count frame.
    rfl

end Helpers

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal in
/-- **SAT reduces to FEEDBACK VERTEX SET on star convex bipartite graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Jiang, Liu, Ren and Xu (2011); Garey and Johnson (1979),
[GT7]; ISGCI, class `gc_1151`. -/
public theorem satDec_polyManyOneRed_feedbackVertexSetStarConvex :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetStarConvexDec
    := by
    refine ⟨project ∘ CliqueCorrect.cliqueToDensest ∘ isToVc ∘ flipKG ∘ reduceClique,
      isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp (isPolyTime_isToVc.comp
        (CliqueReduction.isPolyTime_cliqueToDensest.comp polyProject))), fun x => ?_⟩
    simp only [Function.comp_apply, satDec_eq_cliqueDec_reduceClique,
      cliqueDec_eq_indSetDec_flipKG, indSetDec_eq_vertexCoverDec_isToVc]
    unfold isToVc
    split
    · split <;> exact correct _ _ _
    · exact correct 1 0 []

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex
