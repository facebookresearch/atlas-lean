/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ClusterDeletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# CLUSTER DELETION belongs to NP

The certificate lists deleted edges `D` in input orientation and retained edges `F` in both
orientations. The verifier checks coverage, the deletion budget and closure of `F` under reversing
an edge and shortening two consecutive edges with distinct outer endpoints. The latter local test
suffices for arbitrary walks by induction. No loop ranges over all `n` vertices: the input can
specify exponentially many isolated vertices in binary.

The input edge list doubles as an identity coloring in the GRAPH COLORING verifier, which checks
well-formedness. All edge comparisons use decoded numbers, even on noncanonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClusterDeletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Edges := List (ℕ × ℕ)

/-- Every input edge is covered; only listed edges may be retained. `D` need not be minimal. -/
private def Valid (i : ClusterDeletionInstance) (D F : Edges) : Prop :=
  WellFormed i ∧ D.length ≤ i.2.2 ∧ (∀ e ∈ i.2.1, e ∈ D ∨ e ∈ F) ∧
    ∀ e ∈ F, (e ∈ i.2.1 ∨ (e.2, e.1) ∈ i.2.1) ∧ (e.2, e.1) ∈ F ∧
      ∀ f ∈ F, e.2 = f.1 → e.1 ≠ f.2 → (e.1, f.2) ∈ F

private theorem sound {n K : ℕ} {E D F : Edges} (h : Valid (n, E, K) D F) :
    WellFormed (n, E, K) ∧ ClusterDeletionFeasible (n, E, K) := by
  obtain ⟨hw, hK, hcover, hF⟩ := h
  let H := Cslib.Complexity.Karp.edgeGraph n F
  have forward {u v : Fin n} (huv : H.Adj u v) : (u.val, v.val) ∈ F :=
    huv.2.elim id fun h' => (hF _ h').2.1
  refine ⟨hw, H, fun {u v} huv => ⟨huv.ne, (hF _ (forward huv)).1⟩, ?_, ?_⟩
  · let S := (Graph (n, E, K)).edgeSet \ H.edgeSet
    let keys := (D.map fun e => s(e.1, e.2)).toFinset
    have hsub : Sym2.map Fin.val '' S ⊆ (keys : Set (Sym2 ℕ)) := by
      rintro _ ⟨z, hz, rfl⟩
      induction z using Sym2.ind with
      | mk a b =>
        have hab := (SimpleGraph.mem_edgeSet _).mp hz.1
        have hno : ¬ H.Adj a b := fun he => hz.2 ((SimpleGraph.mem_edgeSet _).mpr he)
        simp only [keys, Finset.mem_coe, List.mem_toFinset, List.mem_map, Sym2.map_mk]
        rcases hab.2 with he | he
        · exact ⟨(a.val, b.val), (hcover _ he).resolve_right fun hf =>
            hno ⟨hab.ne, Or.inl hf⟩, rfl⟩
        · exact ⟨(b.val, a.val), (hcover _ he).resolve_right fun hf =>
            hno ⟨hab.ne, Or.inr hf⟩, Sym2.eq_swap⟩
    calc S.ncard = (Sym2.map Fin.val '' S).ncard :=
            (Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)).symm
      _ ≤ (keys : Set (Sym2 ℕ)).ncard := Set.ncard_le_ncard hsub keys.finite_toSet
      _ = keys.card := Set.ncard_coe_finset _
      _ ≤ D.length := (List.toFinset_card_le _).trans_eq (List.length_map _)
      _ ≤ K := hK
  · intro u v hne hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact (hne rfl).elim
    | @tail a b _ hab ih =>
      by_cases ha : u = a
      · exact ha.symm ▸ hab
      · have hf := (hF _ (forward (ih ha))).2.2 _ (forward hab) rfl
          (fun he => hne (Fin.ext he))
        exact ⟨hne, Or.inl hf⟩

/-- The encoding bound uses the bit size of `n`, not its value. -/
private theorem edges_bound {n : ℕ} (L : Edges) (h : ∀ e ∈ L, e.1 < n ∧ e.2 < n) :
    (bitEncode L).length ≤ L.length * (6 * n.size + 3) := by
  rw [GraphColoring.Verification.encoded_pairs_length]
  refine (List.sum_le_length_nsmul _ (6 * n.size + 3) ?_).trans_eq (by simp)
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have := Nat.size_le_size (h e he).1.le
  have := Nat.size_le_size (h e he).2.le
  omega

private theorem complete {x : List Bool} {n K : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : ClusterDeletionFeasible (n, E, K)) :
    ∃ D F : Edges, Valid (n, E, K) D F ∧ (bitEncode (D, F)).length ≤ 40 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨H, hsub, hK, hc⟩ := hf
  let F := (E ++ E.map Prod.swap).filter fun e =>
    decide (∃ a b : Fin n, (a.val, b.val) = e ∧ H.Adj a b)
  have mem {e : ℕ × ℕ} : e ∈ F ↔ ∃ a b : Fin n, (a.val, b.val) = e ∧ H.Adj a b := by
    simp only [F, List.mem_filter, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    rintro ⟨a, b, rfl, hab⟩
    rcases (hsub hab).2 with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(b.val, a.val), h, rfl⟩)
  let D := E.filter fun e => decide (e ∉ F)
  have del {e} : e ∈ D ↔ e ∈ E ∧ e ∉ F := by simp [D]
  refine ⟨D, F, ⟨hw, ?_, ?_, ?_⟩, ?_⟩
  · let S := (Graph (n, E, K)).edgeSet \ H.edgeSet
    let key : ℕ × ℕ → Sym2 ℕ := fun e => s(e.1, e.2)
    have hnd : (D.map key).Nodup := by
      refine (hw.1.filter _).map_on fun e he f hf hef => ?_
      rcases Sym2.eq_iff.mp hef with h | h
      · exact Prod.ext h.1 h.2
      · have heq : (f.2, f.1) = e := Prod.ext h.1.symm h.2.symm
        exact ((hw.2 f (del.mp hf).1).2.2.2 (heq.symm ▸ (del.mp he).1)).elim
    have hinc : (↑(D.map key).toFinset : Set (Sym2 ℕ)) ⊆ Sym2.map Fin.val '' S := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      obtain ⟨hin, hout⟩ := del.mp he
      obtain ⟨hu, hv, hne, -⟩ := hw.2 e hin
      let a : Fin n := ⟨e.1, hu⟩
      let b : Fin n := ⟨e.2, hv⟩
      refine ⟨s(a, b), ⟨(SimpleGraph.mem_edgeSet _).mpr ⟨?_, Or.inl hin⟩, ?_⟩, rfl⟩
      · exact fun h => hne (congrArg Fin.val h)
      · exact fun h => hout (mem.mpr ⟨a, b, rfl, (SimpleGraph.mem_edgeSet _).mp h⟩)
    calc D.length = (↑(D.map key).toFinset : Set (Sym2 ℕ)).ncard := by
            rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map]
      _ ≤ (Sym2.map Fin.val '' S).ncard := Set.ncard_le_ncard hinc (Set.toFinite _)
      _ = S.ncard := Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)
      _ ≤ K := hK
  · intro e he
    exact or_iff_not_imp_right.mpr fun hn => del.mpr ⟨he, hn⟩
  · intro e he
    obtain ⟨a, b, rfl, hab⟩ := mem.mp he
    refine ⟨(hsub hab).2, mem.mpr ⟨b, a, rfl, hab.symm⟩, ?_⟩
    intro f h fwd ne
    obtain ⟨c, d, rfl, hcd⟩ := mem.mp h
    obtain rfl : b = c := Fin.ext fwd
    exact mem.mpr ⟨a, d, rfl, hc a d (fun h => ne (congrArg Fin.val h))
      (hab.reachable.trans hcd.reachable)⟩
  · have hE := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have hn : n.size ≤ x.length + 1 := by
      have eq : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
      rw [← eq, ← BinaryNatEncoding.length_encodeNat,
        ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by
        have := length_frames x
        omega)
    have hd : D.length ≤ x.length := (List.filter_sublist.length_le).trans hE
    have hl : F.length ≤ 2 * x.length := by
      refine List.filter_sublist.length_le.trans ?_
      rw [List.length_append, List.length_map]
      omega
    have bd := edges_bound (n := n) D fun e he =>
      ⟨(hw.2 e (del.mp he).1).1, (hw.2 e (del.mp he).1).2.1⟩
    have bf := edges_bound (n := n) F fun e he => by
      obtain ⟨a, b, rfl, -⟩ := mem.mp he
      exact ⟨a.isLt, b.isLt⟩
    have d := bd.trans (Nat.mul_le_mul hd (show 6 * n.size + 3 ≤ 6 * (x.length + 1) + 3 by omega))
    have f := bf.trans (Nat.mul_le_mul hl (show 6 * n.size + 3 ≤ 6 * (x.length + 1) + 3 by omega))
    change (delimit (bitEncode D) ++ bitEncode F).length ≤ _
    rw [List.length_append, length_delimit]
    nlinarith

/-! ### Checking sparse lists on the actual input bits -/

private theorem identity_ok {n K : ℕ} {E : Edges} :
    GraphColoring.Verification.ok n n E E = true ↔ WellFormed (n, E, K) := by
  refine ⟨fun h => (GraphColoring.Verification.sound h).1, fun hw => ?_⟩
  open GraphColoring.Verification in
    have hr : recs E E = E.map (fun e => (e.1, e.2, e.1, e.2)) := by
      simpa using recs_map E id
    simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, hr,
      List.all_eq_true, allPairs_iff, List.pairwise_map]
    refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, ?_⟩, hw.1.imp_of_mem ?_⟩
    · intro r hr'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨ha, hb, hn, -⟩ := hw.2 e he
      exact (single_iff ..).mpr ⟨ha, hb, ha, hb, hn, hn⟩
    · intro e f he hf hne
      refine (pairOk_iff ..).mpr ⟨fun h => hne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
      rintro ⟨h₁, h₂⟩
      have eq : (f.2, f.1) = e := Prod.ext h₁.symm h₂.symm
      exact (hw.2 f hf).2.2.2 (eq.symm ▸ he)

private abbrev Bits := List Bool

/-- Look up an ordered pair given its two raw fields. -/
private def listed (L a b : Bits) : Bool :=
  anyF (fun p e => decide (decodeNat (firstFrame e) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame p))) (delimit a ++ b) L

private theorem listed_iff {L : Bits} {E : Edges} (h : bitDecode L = some E) (a b : Bits) :
    listed L a b = true ↔ (decodeNat a, decodeNat b) ∈ E := by
  unfold listed
  rw [anyF_decode (Q := fun e => decide (e = (decodeNat a, decodeNat b))) h ?_]
  · simp [List.any_eq_true]
  · intro r e he
    obtain ⟨h₁, h₂⟩ := decode_pair_fields he
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁, Option.some.inj h₂,
      Prod.ext_iff, Bool.decide_and]

private theorem all_edges {L c : Bits} {E : Edges} {p : Bits → Bits → Bool} {P : ℕ × ℕ → Prop}
    (h : bitDecode L = some E) (hp : ∀ r e, bitDecode r = some e → (p c r = true ↔ P e)) :
    allF p c L = true ↔ ∀ e ∈ E, P e := by
  classical
  rw [allF_decode (Q := fun e => decide (P e)) h fun r e he =>
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hp r e he)]
  simp only [List.all_eq_true, decide_eq_true_eq]

private def covered (w e : Bits) : Bool :=
  listed (firstFrame w) (firstFrame e) (afterFrame e) ||
    listed (afterFrame w) (firstFrame e) (afterFrame e)

/-- The context packs the retained list and the first edge of a potential two-step walk. -/
private def shortcut (c f : Bits) : Bool :=
  !decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (firstFrame f)) ||
    decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (afterFrame f)) ||
    listed (firstFrame c) (firstFrame (afterFrame c)) (afterFrame f)

private def retained (c e : Bits) : Bool :=
  (listed (firstFrame c) (firstFrame e) (afterFrame e) ||
    listed (firstFrame c) (afterFrame e) (firstFrame e)) &&
    listed (afterFrame c) (afterFrame e) (firstFrame e) &&
    allF shortcut (delimit (afterFrame c) ++ e) (afterFrame c)

private def check (x w : Bits) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E &&
    (!frameLt K (firstFrame w) && (allF covered w E &&
      allF retained (delimit E ++ afterFrame w) (afterFrame w)))

private theorem check_iff {x w : Bits} {n K : ℕ} {E D F : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (D, F)) :
    check x w = true ↔ Valid (n, E, K) D F := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hd, hf⟩ := decode_pair_fields hw
  simp only [check, Bool.and_eq_true, Valid, frameLt_decode hd, Option.some.inj hk,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  refine and_congr ?_ (and_congr_right' (and_congr (all_edges he ?_) (all_edges hf ?_)))
  · simp only [GraphColoring.Verification.gcCheck,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
    exact identity_ok
  · intro r e h
    obtain ⟨ha, hb⟩ := decode_pair_fields h
    simp only [covered, Bool.or_eq_true, listed_iff hd, listed_iff hf, Option.some.inj ha,
      Option.some.inj hb, Prod.mk.eta]
  · intro r e h
    obtain ⟨ha, hb⟩ := decode_pair_fields h
    simp only [retained, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, Bool.or_eq_true,
      listed_iff he, listed_iff hf, Option.some.inj ha, Option.some.inj hb, Prod.mk.eta, and_assoc]
    refine and_congr_right' (and_congr_right' (all_edges hf ?_))
    intro s f hs
    obtain ⟨hu, hv⟩ := decode_pair_fields hs
    simp only [shortcut, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, listed_iff hf, Option.some.inj ha,
      Option.some.inj hb, Option.some.inj hu, Option.some.inj hv]
    tauto

/-! ### Polynomial-time verification -/

private theorem polyListed {L a b : Bits → Bits} (hL : IsPolyTime L) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => listed (L s) (a s) (b s) := by
  have u := polyFirstFrame
  have v := polyAfterFrame
  unfold listed
  refine polyAnyF ?_ (polyPack ha hb) hL
  exact combine Bool.and (polyNatEq (v.comp u) (u.comp u)) (polyNatEq (v.comp v) (u.comp v))

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => check (X s) (W s) := by
  have u := polyFirstFrame
  have v := polyAfterFrame
  have hcov : IsPolyTime fun s => covered (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyListed (u.comp u) (v.comp u) (v.comp v))
      (polyListed (u.comp v) (v.comp u) (v.comp v))
  have hcut : IsPolyTime fun s => shortcut (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNotB (polyNatEq ((u.comp v).comp v) (v.comp u)))
      (polyNatEq ((u.comp v).comp u) (v.comp v)))
      (polyListed (u.comp u) ((u.comp v).comp u) (v.comp v))
  have hkeep : IsPolyTime fun s => retained (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.or
      (polyListed (u.comp u) (v.comp u) (v.comp v)) (polyListed (u.comp u) (v.comp v) (v.comp u)))
      (polyListed (u.comp v) (v.comp v) (v.comp u)))
      (polyAllF hcut (polyPack (u.comp v) v) (u.comp v))
  have hn := hx.comp u
  have he := (hx.comp v).comp u
  have hk := (hx.comp v).comp v
  have hf := hw.comp v
  have hg := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (polyPack hn (polyPack he hn)) he).comp GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and hg (combine Bool.and (polyNotB (polyFrameLt hk (hw.comp u)))
    (combine Bool.and (polyAllF hcov hw he) (polyAllF hkeep (polyPack he hf) hf)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := ClusterDeletionInstance) q.1).isSome &&
    (bitDecode (α := Edges × Edges) q.2).isSome && check q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  open Cslib.Complexity.PolynomialEncoding.StreamScan in
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have he := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod he polyDecodable_nat)
    have hc := polyDecodable_prod he he
    have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheck hx hw)
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
    rintro ⟨x, w⟩
    have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, verify]

/-- **CLUSTER DELETION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem clusterDeletion_mem_NP :
    clusterDeletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ClusterDeletionInstance) x with
  | none => simp [clusterDeletionDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [clusterDeletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨D, F, hv, hl⟩ := complete hx hw hf
      refine ⟨bitEncode (D, F), by simpa using hl, ?_⟩
      simpa only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and] using
        (check_iff hx (bitDecode_bitEncode (D, F))).mpr hv
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Edges × Edges) w with
      | none => simp [verify, hw] at hv
      | some p =>
        obtain ⟨D, F⟩ := p
        exact sound ((check_iff hx hw).mp (Bool.and_eq_true_iff.mp hv).2)

end MetaMathlibExt.Complexity.NPComplete.ClusterDeletion
