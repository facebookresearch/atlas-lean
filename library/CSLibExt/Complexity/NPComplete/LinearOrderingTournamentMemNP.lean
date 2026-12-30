/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LinearOrderingTournamentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# LINEAR ORDERING (TOURNAMENTS) belongs to NP

The certificate lists the rank of each vertex, in vertex order, followed by exactly $K$ distinct
arcs of the input that go forward for those ranks. The certificate length bound is
$16 (m + 1)^2$ for an input of length $m$. See `LinearOrderingTournamentDefs` for the problem and
its references.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Certificate := List ℕ × List (ℕ × ℕ)

-- Inverting a permutation interchanges the order list and the table of ranks.
private def inverseOrder (n : ℕ) (L : List ℕ) := (List.range n).map fun a => L.idxOf a

private theorem inverseOrder_perm {n : ℕ} {L : List ℕ} (hp : L.Perm (List.range n)) :
    (inverseOrder n L).Perm (List.range n) := by
  have hd : (inverseOrder n L).Nodup := List.nodup_range.map_on fun _ ha _ _ h =>
    (List.idxOf_inj (hp.mem_iff.mpr ha)).mp h
  refine (List.subperm_of_subset hd ?_).perm_of_length_le (by simp [inverseOrder])
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  have h := List.idxOf_lt_length_iff.mpr (hp.mem_iff.mpr ha)
  exact List.mem_range.mpr (h.trans_eq (hp.length_eq.trans List.length_range))

private def rank (R : List ℕ) (a : ℕ) : ℕ := R[a]?.getD 0

private theorem rank_inverseOrder {n a : ℕ} (L : List ℕ) (ha : a < n) :
    rank (inverseOrder n L) a = L.idxOf a := by
  have h : a < (inverseOrder n L).length := by simpa [inverseOrder]
  simp only [rank, List.getElem?_eq_getElem h, Option.getD_some]
  simp only [inverseOrder, List.getElem_map, List.getElem_range]

private theorem idxOf_inverseOrder {n a : ℕ} {R : List ℕ} (hp : R.Perm (List.range n))
    (ha : a < n) : (inverseOrder n R).idxOf a = rank R a := by
  have h : a < R.length := by rwa [hp.length_eq, List.length_range]
  have hv := List.mem_range.mp (hp.subset (List.getElem_mem h))
  have hi : R[a] < (inverseOrder n R).length := by simpa [inverseOrder]
  have he : (inverseOrder n R)[R[a]] = a := by
    simp only [inverseOrder, List.getElem_map, List.getElem_range,
      (hp.nodup_iff.mpr List.nodup_range).idxOf_getElem a h]
  have hd := (inverseOrder_perm hp).nodup_iff.mpr List.nodup_range
  simpa only [he, rank, List.getElem?_eq_getElem h, Option.getD_some] using hd.idxOf_getElem _ hi

private def Valid (i : LinearOrderingTournamentInstance) (R : List ℕ) (F : List (ℕ × ℕ)) : Prop :=
  WellFormed i ∧ R.Perm (List.range i.1) ∧ F.Nodup ∧ F.length = i.2.2 ∧
    ∀ e ∈ F, e ∈ i.2.1 ∧ rank R e.1 < rank R e.2

private theorem valid_sound {i : LinearOrderingTournamentInstance} {R : List ℕ}
    {F : List (ℕ × ℕ)} (h : Valid i R F) : WellFormed i ∧ LinearOrderingTournamentFeasible i := by
  obtain ⟨hw, hp, hd, hl, hf⟩ := h
  obtain ⟨G, hg, hs⟩ := List.subperm_of_subset hd (show F ⊆ i.2.1 from fun _ he => (hf _ he).1)
  refine ⟨hw, inverseOrder i.1 R, inverseOrder_perm hp, G, hs, (hg.length_eq.trans hl).ge, ?_⟩
  intro e he
  obtain ⟨ha, hb, -⟩ := hw.2.2.1 e (hs.subset he)
  rw [idxOf_inverseOrder hp ha, idxOf_inverseOrder hp hb]
  exact (hf _ (hg.subset he)).2

private theorem valid_complete {i : LinearOrderingTournamentInstance} (hw : WellFormed i)
    (hf : LinearOrderingTournamentFeasible i) : ∃ R F, Valid i R F := by
  obtain ⟨L, hp, G, hs, hl, hforward⟩ := hf
  have ht := List.take_sublist i.2.2 G
  refine ⟨inverseOrder i.1 L, G.take i.2.2, hw, inverseOrder_perm hp,
    (ht.trans hs).nodup hw.2.1, by rw [List.length_take, min_eq_left hl], ?_⟩
  intro e he
  have hm := hs.subset (ht.subset he)
  obtain ⟨ha, hb, -⟩ := hw.2.2.1 e hm
  refine ⟨hm, ?_⟩
  rw [rank_inverseOrder L ha, rank_inverseOrder L hb]
  exact hforward e (ht.subset he)

/-! ### Size of the certificate -/

-- Every nonzero vertex is the sum of the endpoints of some arc incident to zero.
private theorem vertex_bound {n k : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, k)) :
    n ≤ E.length + 1 := by
  have hs : List.range n ⊆ 0 :: E.map (fun e => e.1 + e.2) := by
    intro a ha
    by_cases h : 0 = a
    · exact List.mem_cons.mpr (.inl h.symm)
    refine List.mem_cons.mpr (.inr (List.mem_map.mpr ?_))
    rcases hw.2.2.2 0 hw.1 a (List.mem_range.mp ha) h with hm | hm
    · exact ⟨(0, a), hm, Nat.zero_add _⟩
    · exact ⟨(a, 0), hm, Nat.add_zero _⟩
  simpa using (List.subperm_of_subset List.nodup_range hs).length_le

private theorem certificate_bound {x : List Bool} {i : LinearOrderingTournamentInstance}
    {R : List ℕ} {F : List (ℕ × ℕ)} (hx : bitDecode x = some i) (hv : Valid i R F) :
    (bitEncode (R, F)).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hw, hp, hd, -, hf⟩ := hv
  have hm : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n ≤ x.length + 1 := (vertex_bound hw).trans (Nat.add_le_add_right hm 1)
  have hR := bounded_nat_list_encode_length_le R n (hp.length_eq.trans List.length_range).le
    (fun _ ha => List.mem_range.mp (hp.subset ha))
  have hF := GraphColoring.Verification.witness_length_le F n fun e he => by
    obtain ⟨ha, hb, -⟩ := hw.2.2.1 e (hf e he).1
    exact ⟨ha, hb⟩
  have hl : F.length ≤ x.length := (List.subperm_of_subset hd
    (show F ⊆ E from fun _ he => (hf _ he).1)).length_le.trans hm
  have hR' := hR.trans (Nat.mul_le_mul hn (show 2 * n + 1 ≤ 2 * (x.length + 1) + 1 by omega))
  have hF' := hF.trans (Nat.mul_le_mul hl (show 6 * n + 3 ≤ 6 * (x.length + 1) + 3 by omega))
  change (delimit (bitEncode R) ++ bitEncode F).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-! ### Verification on bit strings -/

open MaximumLeafSpanningTree (inListRaw pairEqRaw)
open MinimumEquivalentDigraph (arcOkRaw arcOk arcOkRaw_eq polyArcOkRaw)
open BanksWinner (nodupRaw nodupRaw_nat nodupRaw_pair polyNodupRaw)

private theorem inListRaw_pack {Er : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E)
    (a b : List Bool) : inListRaw Er (delimit a ++ b) = E.contains (decodeNat a, decodeNat b) := by
  rw [inListRaw, anyF_decode (Q := fun e => decide ((decodeNat a, decodeNat b) = e)) hE]
  · rw [Bool.eq_iff_iff]
    simp
  intro q e hq
  obtain ⟨hx, hy⟩ := decode_pair_fields hq
  simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hx,
    Option.some.inj hy, Prod.ext_iff, Bool.decide_and]

-- With E and a in the context, check both directions at once by exclusive disjunction.
private def orientation (ctx b : List Bool) : Bool :=
  let a := afterFrame ctx
  let E := firstFrame ctx
  decide (decodeNat a = decodeNat b) ||
    (inListRaw E (delimit a ++ b) != inListRaw E (delimit b ++ a))

private def row (ctx a : List Bool) : Bool :=
  allF orientation (delimit (firstFrame ctx) ++ a) (afterFrame ctx)

private theorem rows_iff {Er Rr : List Bool} {E : List (ℕ × ℕ)} {R : List ℕ}
    (hE : bitDecode Er = some E) (hR : bitDecode Rr = some R) :
    allF row (delimit Er ++ Rr) Rr = true ↔
      ∀ a ∈ R, ∀ b ∈ R, a = b ∨ ¬ ((a, b) ∈ E ↔ (b, a) ∈ E) := by
  let test := fun a b => decide (a = b) || (E.contains (a, b) != E.contains (b, a))
  rw [allF_decode (Q := fun a => R.all (test a)) hR]
  · have diff (u v : ℕ × ℕ) : (E.contains u != E.contains v) = true ↔ ¬ (u ∈ E ↔ v ∈ E) := by
      rw [bne_iff_ne, ne_eq, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    simp only [test, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, diff]
  intro ar a ha
  simp only [row, firstFrame_delimit, afterFrame_delimit]
  apply allF_decode hR
  intro br b hb
  simp only [orientation, firstFrame_delimit, afterFrame_delimit, inListRaw_pack hE,
    Option.some.inj ha, Option.some.inj hb, test]

private def tournament (N E R : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat N) && nodupRaw false E && allF arcOkRaw N E &&
    nodupRaw true R && frameCountEq N R &&
    allF (fun n a => decide (decodeNat a < decodeNat n)) N R && allF row (delimit E ++ R) R

private theorem tournament_iff {N Er Rr : List Bool} {n : ℕ} {E : List (ℕ × ℕ)} {R : List ℕ}
    (hN : bitDecode N = some n) (hE : bitDecode Er = some E) (hR : bitDecode Rr = some R) (k : ℕ) :
    tournament N Er Rr = true ↔ WellFormed (n, E, k) ∧ R.Perm (List.range n) := by
  have hlt : allF (fun m a => decide (decodeNat a < decodeNat m)) N Rr =
      R.all (fun a => decide (a < n)) := by
    apply allF_decode hR
    intro a v ha
    rw [Option.some.inj ha, Option.some.inj hN]
  have hzero : decodeNat [] = 0 := rfl
  rw [tournament, hlt, allF_decode hE (fun q _ hq => arcOkRaw_eq N hq), nodupRaw_pair hE,
    nodupRaw_nat hR, frameCountEq_decode hR, Option.some.inj hN, hzero]
  simp only [Bool.and_eq_true, rows_iff hE hR, List.all_eq_true, arcOk, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hn, hd, he, hr, hl, hb, rows⟩
    have hp : R.Perm (List.range n) := (List.subperm_of_subset hr fun a ha =>
      List.mem_range.mpr (hb a ha)).perm_of_length_le (by simp [hl])
    have one (a b : ℕ) (ha : a < n) (hb : b < n) (hne : a ≠ b) :
        ¬ ((a, b) ∈ E ↔ (b, a) ∈ E) :=
      (rows a (hp.mem_iff.mpr (List.mem_range.mpr ha)) b
        (hp.mem_iff.mpr (List.mem_range.mpr hb))).resolve_left hne
    refine ⟨⟨hn, hd, ?_, ?_⟩, hp⟩
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb, hne⟩ := he _ hab
      exact ⟨ha, hb, hne, fun hba => one a b ha hb hne ⟨fun _ => hba, fun _ => hab⟩⟩
    · intro a ha b hb hne
      by_contra! h
      exact one a b ha hb hne (iff_of_false h.1 h.2)
  · rintro ⟨⟨hn, hd, he, hc⟩, hp⟩
    have hb : ∀ a ∈ R, a < n := fun _ ha => List.mem_range.mp (hp.subset ha)
    refine ⟨hn, hd, fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2.1⟩,
      hp.nodup_iff.mpr List.nodup_range, hp.length_eq.trans List.length_range, hb, ?_⟩
    intro a ha b hbr
    refine or_iff_not_imp_left.mpr fun hne hiff => ?_
    have hab := (hc a (hb a ha) b (hb b hbr) hne).elim id hiff.mpr
    exact (he _ hab).2.2.2 (hiff.mp hab)

-- The context holds the input arcs and the table of ranks. Each endpoint indexes the table.
private def forwardRaw (ctx e : List Bool) : Bool :=
  inListRaw (firstFrame ctx) (delimit (firstFrame e) ++ afterFrame e) &&
    decide (decodeNat (frameAt (firstFrame e) (afterFrame ctx)) <
      decodeNat (frameAt (afterFrame e) (afterFrame ctx)))

private def checkRaw (x w : List Bool) : Bool :=
  let E := firstFrame (afterFrame x)
  let R := firstFrame w
  let F := afterFrame w
  tournament (firstFrame x) E R && nodupRaw false F &&
    frameCountEq (afterFrame (afterFrame x)) F && allF forwardRaw (delimit E ++ R) F

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := LinearOrderingTournamentInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem forwardRaw_iff {Er Rr Fr : List Bool} {E F : List (ℕ × ℕ)} {R : List ℕ}
    (hE : bitDecode Er = some E) (hR : bitDecode Rr = some R) (hF : bitDecode Fr = some F)
    (hb : ∀ e ∈ E, e.1 < R.length ∧ e.2 < R.length) :
    allF forwardRaw (delimit Er ++ Rr) Fr = true ↔
      ∀ e ∈ F, e ∈ E ∧ rank R e.1 < rank R e.2 := by
  have hget (p : List Bool) (h : decodeNat p < R.length) :
      decodeNat (frameAt p Rr) = rank R (decodeNat p) := by
    rw [rank, List.getElem?_eq_getElem h]
    exact Option.some.inj (frameAt_decode hR h)
  rw [allF_decode (Q := fun e => E.contains e && decide (rank R e.1 < rank R e.2)) hF]
  · simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq]
  rintro q ⟨a, b⟩ hq
  obtain ⟨ha, hb'⟩ := decode_pair_fields hq
  have ea := Option.some.inj ha
  have eb := Option.some.inj hb'
  simp only [forwardRaw, firstFrame_delimit, afterFrame_delimit, inListRaw_pack hE, ea, eb]
  by_cases hm : (a, b) ∈ E
  · obtain ⟨h₁, h₂⟩ := hb _ hm
    rw [hget (firstFrame q) (by rwa [ea]), hget (afterFrame q) (by rwa [eb]), ea, eb]
  · simp [hm]

private theorem verify_iff {x w : List Bool} {i : LinearOrderingTournamentInstance}
    {R : List ℕ} {F : List (ℕ × ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some (R, F)) :
    verify (x, w) = true ↔ Valid i R F := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hN, hr⟩ := decode_pair_fields hx
  obtain ⟨hE, hk⟩ := decode_pair_fields hr
  obtain ⟨hR, hF⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, Bool.and_eq_true,
    tournament_iff hN hE hR k, nodupRaw_pair hF,
    frameCountEq_decode hF, Option.some.inj hk, decide_eq_true_eq, Valid, and_assoc]
  refine and_congr_right fun h => and_congr_right fun hp => and_congr_right fun _ =>
    and_congr_right fun _ => forwardRaw_iff hE hR hF ?_
  intro e he
  rw [hp.length_eq, List.length_range]
  obtain ⟨ha, hb, -⟩ := h.2.2.1 e he
  exact ⟨ha, hb⟩

private theorem polyMember {E p : List Bool → List Bool} (he : IsPolyTime E) (hp : IsPolyTime p) :
    IsPolyTime fun s => inListRaw (E s) (p s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have eq : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  exact polyAnyF eq hp he

private theorem polyTournament {N E R : List Bool → List Bool} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hr : IsPolyTime R) : IsPolyTime fun s => tournament (N s) (E s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have ho : IsPolyTime fun s => orientation (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (f.comp a) a) (combine (fun x y => x != y)
      (polyMember (f.comp f) (polyPack (f.comp a) a))
      (polyMember (f.comp f) (polyPack a (f.comp a))))
  have hrow : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    polyAllF ho (polyPack (f.comp f) a) (f.comp a)
  have hedges := combine Bool.and (combine Bool.and (polyNatLt (polyConst []) hn)
    (polyNodupRaw false he)) (polyAllF polyArcOkRaw hn he)
  have hl := combine Bool.and (combine Bool.and hedges (polyNodupRaw true hr))
    (polyFrameCountEq hn hr)
  have hbelow : IsPolyTime fun s => decide (decodeNat (afterFrame s) < decodeNat (firstFrame s)) :=
    polyNatLt a f
  exact combine Bool.and (combine Bool.and hl (polyAllF (P := fun m b =>
    decide (decodeNat b < decodeNat m)) hbelow hn hr)) (polyAllF hrow (polyPack he hr) hr)

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hforward : IsPolyTime fun s => forwardRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyMember (f.comp f) (polyPack (a.comp f) (a.comp a)))
      (polyNatLt (polyFrameAt (a.comp f) (f.comp a)) (polyFrameAt (a.comp a) (f.comp a)))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have e := (x.comp a).comp f
  have r := w.comp f
  have g := w.comp a
  have ht := polyTournament (x.comp f) e r
  have hd := combine Bool.and ht (polyNodupRaw false g)
  have hc := combine Bool.and (combine Bool.and hd (polyFrameCountEq ((x.comp a).comp a) g))
    (polyAllF hforward (polyPack e r) g)
  have arcs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable LinearOrderingTournamentInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod arcs polyDecodable_nat)
  have hw : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) arcs
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hw _ w)) hc) ?_
  rintro ⟨s, t⟩
  have he : bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, checkRaw]

/-- **LINEAR ORDERING (TOURNAMENTS) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem linearOrderingTournament_mem_NP :
    linearOrderingTournamentDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := LinearOrderingTournamentInstance) x with
  | none => simp [linearOrderingTournamentDec, hx, verify]
  | some i =>
    simp only [linearOrderingTournamentDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨R, F, hv⟩ := valid_complete hw hf
      exact ⟨bitEncode (R, F), by simpa using certificate_bound hx hv,
        (verify_iff hx (bitDecode_bitEncode (R, F))).mpr hv⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some t => exact valid_sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament
