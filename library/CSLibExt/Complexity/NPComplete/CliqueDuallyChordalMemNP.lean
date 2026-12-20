/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueDuallyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CliqueHamiltonianMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.InducedPathMemNP
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fin.Tuple.Sort

-- Unfold the graph predicates only in the proof.
import all CSLibExt.Complexity.NPComplete.DuallyChordalDefs

/-!
# CLIQUE on dually chordal graphs belongs to NP

The vertex count is binary. Rather than listing a permutation of all vertices, give ranks
only for edge endpoints. In the suffix starting at each listed vertex, check that a maximum
neighbour exists. It must be the vertex itself or have strictly larger rank, but the test
for the vertices it must dominate includes ties. Thus sorting by rank in any tie order works.
Unlisted vertices are isolated and can go anywhere. The other part of the certificate is a
clique of the requested size; even on an edgeless graph a singleton takes only one label.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open CliqueClawFree (CliqueClawFreeInstance Graph CliqueClawFreeFeasible)
open IndependentSetDuallyChordal (DuallyChordal)
open CliqueHamiltonian (edge edge_iff_decoded polyEdge cliqueCertificate cliqueCertificate_iff
  polyCliqueCertificate)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)

private abbrev Pairs := List (ℕ × ℕ)

/-! ### A sparse ordering certificate -/

private def Near (es : Pairs) (u v : ℕ) : Prop :=
  v = u ∨ (u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es))

private def Ranks (n : ℕ) (es rs : Pairs) : Prop :=
  (∀ e ∈ es, (∃ r, (e.1, r) ∈ rs) ∧ ∃ r, (e.2, r) ∈ rs) ∧
  ∀ a ∈ rs, a.1 < n ∧ (∀ b ∈ rs, a.1 = b.1 → a.2 = b.2) ∧
    ∃ b ∈ rs, (b.1 = a.1 ∨ a.2 < b.2) ∧ Near es a.1 b.1 ∧
      ∀ c ∈ rs, a.2 ≤ c.2 → Near es a.1 c.1 →
        ∀ d ∈ rs, a.2 ≤ d.2 → Near es c.1 d.1 → Near es b.1 d.1

variable {i : CliqueClawFreeInstance}

private theorem near_iff (σ : Equiv.Perm (Fin i.1)) (p q : Fin i.1) :
    Near i.2.1 (σ p).val (σ q).val ↔ q = p ∨ (Graph i).Adj (σ p) (σ q) := by
  simp only [Near, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    ne_eq, Fin.val_inj, σ.injective.eq_iff]

private theorem ranks_sound {rs : Pairs} (h : Ranks i.1 i.2.1 rs) : DuallyChordal (Graph i) := by
  classical
  let rank (v : Fin i.1) := if hv : ∃ r, (v.val, r) ∈ rs then hv.choose else 0
  have unique (v : Fin i.1) {r : ℕ} (hr : (v.val, r) ∈ rs) : rank v = r := by
    have hv : ∃ r, (v.val, r) ∈ rs := ⟨_, hr⟩
    rw [show rank v = hv.choose by simp [rank, hv]]
    exact (h.2 _ hv.choose_spec).2.1 _ hr rfl
  have covered {u v : Fin i.1} (huv : (Graph i).Adj u v) : (v.val, rank v) ∈ rs := by
    obtain ⟨r, hr⟩ : ∃ r, (v.val, r) ∈ rs := by
      rcases huv.2 with he | he
      · exact (h.1 _ he).2
      · exact (h.1 _ he).1
    rwa [unique v hr]
  let σ := Tuple.sort rank
  have mono : Monotone (rank ∘ σ) := Tuple.monotone_sort rank
  refine ⟨σ, fun p => ?_⟩
  by_cases hp : ((σ p).val, rank (σ p)) ∈ rs
  · obtain ⟨b, hb, hlt, hab, hmax⟩ := (h.2 _ hp).2.2
    let q := σ.symm ⟨b.1, (h.2 b hb).1⟩
    have hq : (σ q).val = b.1 := by simp [q]
    have hr : rank (σ q) = b.2 := unique _ (by rw [hq]; exact hb)
    refine ⟨q, ?_, (near_iff (i := i) σ p q).mp (by rwa [hq]), ?_⟩
    · rcases hlt with he | ht
      · exact le_of_eq (σ.injective (Fin.ext (hq.trans he))).symm
      · exact le_of_not_gt fun hqp => (not_lt_of_ge (mono hqp.le)) (lt_of_lt_of_eq ht hr.symm)
    · intro k hpk hk l hpl hl
      have hkm : ((σ k).val, rank (σ k)) ∈ rs := hk.elim (fun e => e.symm ▸ hp) covered
      have hlm : ((σ l).val, rank (σ l)) ∈ rs := hl.elim (fun e => e.symm ▸ hkm) covered
      apply (near_iff (i := i) σ q l).mp
      rw [hq]
      exact hmax _ hkm (mono hpk) ((near_iff (i := i) σ p k).mpr hk)
        _ hlm (mono hpl) ((near_iff (i := i) σ k l).mpr hl)
  · refine ⟨p, le_rfl, Or.inl rfl, ?_⟩
    rintro k _ (rfl | hk) l _ hl
    · exact hl
    · exact (hp (covered hk.symm)).elim

private def Covers (i : CliqueClawFreeInstance) (s : Finset (Fin i.1)) : Prop :=
  ∀ e ∈ i.2.1, (∃ u ∈ s, e.1 = u.val) ∧ ∃ v ∈ s, e.2 = v.val

private theorem mem_of_adj {s : Finset (Fin i.1)} (hs : Covers i s) {u v : Fin i.1}
    (h : (Graph i).Adj u v) : v ∈ s := by
  obtain ⟨w, hw, he⟩ : ∃ w ∈ s, v.val = w.val := by
    rcases h.2 with he | he
    · exact (hs _ he).2
    · exact (hs _ he).1
  exact Fin.ext he ▸ hw

private theorem ranks_complete {s : Finset (Fin i.1)} (hs : Covers i s)
    (hd : DuallyChordal (Graph i)) : ∃ rs : Pairs, Ranks i.1 i.2.1 rs ∧ rs.length = s.card ∧
      ∀ a ∈ rs, a.1 < i.1 ∧ a.2 < i.1 := by
  obtain ⟨σ, hσ⟩ := hd
  let row (v : Fin i.1) := (v.val, (σ.symm v).val)
  let rs := s.toList.map row
  have listed {v} (hv : v ∈ s) : row v ∈ rs := List.mem_map_of_mem (Finset.mem_toList.mpr hv)
  refine ⟨rs, ⟨?_, ?_⟩, by simp [rs], ?_⟩
  · intro e he
    obtain ⟨⟨u, hu, h₁⟩, v, hv, h₂⟩ := hs e he
    rw [h₁, h₂]
    exact ⟨⟨_, listed hu⟩, ⟨_, listed hv⟩⟩
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    refine ⟨u.isLt, ?_, ?_⟩
    · intro b hb he
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
      rw [show u = v from Fin.ext he]
    · obtain ⟨q, hq, hn, hm⟩ := hσ (σ.symm u)
      have hqs : σ q ∈ s := by
        rcases hn with he | he
        · simpa [he] using Finset.mem_toList.mp hu
        · exact mem_of_adj hs he
      refine ⟨row (σ q), listed hqs, ?_, ?_, ?_⟩
      · rcases hq.eq_or_lt with he | he
        · left; simp [row, ← he]
        · right; simpa [row] using he
      · simpa [row] using (near_iff (i := i) σ _ _).mpr hn
      · intro c hc huc hnc d hd hud hnd
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hd
        have h₁ := (near_iff (i := i) σ (σ.symm u) (σ.symm v)).mp (by simpa using hnc)
        have h₂ := (near_iff (i := i) σ (σ.symm v) (σ.symm w)).mp (by simpa using hnd)
        have h₃ := hm (σ.symm v) huc h₁ (σ.symm w) hud h₂
        simpa using (near_iff (i := i) σ q (σ.symm w)).mpr h₃
  · intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨v.isLt, (σ.symm v).isLt⟩

/-! ### Frame scans for the ordering certificate -/

private def readRow (a : Bits) : ℕ × ℕ := (decodeNat (firstFrame a), decodeNat (afterFrame a))

private def near (E a b : Bits) : Bool :=
  decide ((readRow b).1 = (readRow a).1) || edge E (firstFrame a) (firstFrame b)

private theorem near_spec {E : Bits} {es : Pairs} (he : bitDecode E = some es) (a b : Bits) :
    near E a b = true ↔ Near es (readRow a).1 (readRow b).1 := by
  rw [near, Bool.or_eq_true, decide_eq_true_eq, edge_iff_decoded he]
  rfl

private def hasRank (R u : Bits) : Bool :=
  anyF (fun v a => decide ((readRow a).1 = decodeNat v)) u R

private def coversEdge (R e : Bits) : Bool :=
  hasRank R (firstFrame e) && hasRank R (afterFrame e)

private def consistent (a b : Bits) : Bool :=
  !decide ((readRow a).1 = (readRow b).1) || decide ((readRow a).2 = (readRow b).2)

-- Each inner scan receives the earlier choices as well as the edge list. At both levels
-- the suffix is determined by the rank of a, not that of its neighbour c.
private def dominates (t d : Bits) : Bool :=
  let E := firstFrame t
  let a := firstFrame (afterFrame t)
  let b := firstFrame (afterFrame (afterFrame t))
  let c := afterFrame (afterFrame (afterFrame t))
  decide ((readRow d).2 < (readRow a).2) || (!near E c d || near E b d)

private def neighbourhood (t c : Bits) : Bool :=
  let E := firstFrame t
  let R := firstFrame (afterFrame t)
  let a := firstFrame (afterFrame (afterFrame t))
  let b := afterFrame (afterFrame (afterFrame t))
  decide ((readRow c).2 < (readRow a).2) || (!near E a c ||
    allF dominates (delimit E ++ (delimit a ++ (delimit b ++ c))) R)

private def maximum (t b : Bits) : Bool :=
  let E := firstFrame t
  let R := firstFrame (afterFrame t)
  let a := afterFrame (afterFrame t)
  (decide ((readRow b).1 = (readRow a).1) || decide ((readRow a).2 < (readRow b).2)) &&
    (near E a b && allF neighbourhood (delimit E ++ (delimit R ++ (delimit a ++ b))) R)

private def rankRow (t a : Bits) : Bool :=
  let N := firstFrame t
  let E := firstFrame (afterFrame t)
  let R := afterFrame (afterFrame t)
  decide ((readRow a).1 < decodeNat N) &&
    (allF consistent a R && anyF maximum (delimit E ++ (delimit R ++ a)) R)

private def checkRanks (N E R : Bits) : Bool :=
  allF coversEdge R E && allF rankRow (delimit N ++ (delimit E ++ R)) R

private theorem hasRank_iff {R : Bits} {rows : List Bits} (hr : undelimitBlocks R = some rows)
    (u : Bits) : hasRank R u = true ↔ ∃ r, (decodeNat u, r) ∈ rows.map readRow := by
  simp only [hasRank, anyF, hr, List.any_eq_true, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨_, a, ha, Prod.ext he rfl⟩
  · rintro ⟨_, a, ha, he⟩
    exact ⟨a, ha, congrArg Prod.fst he⟩

private theorem covers_iff {R E : Bits} {rows : List Bits} {es : Pairs}
    (he : bitDecode E = some es) (hr : undelimitBlocks R = some rows) :
    allF coversEdge R E = true ↔ ∀ e ∈ es, (∃ r, (e.1, r) ∈ rows.map readRow) ∧
      ∃ r, (e.2, r) ∈ rows.map readRow := by
  classical
  rw [allF_decode he (Q := fun e => decide ((∃ r, (e.1, r) ∈ rows.map readRow) ∧
    ∃ r, (e.2, r) ∈ rows.map readRow))]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  · intro p e hp
    obtain ⟨hu, hv⟩ := decode_pair_fields hp
    rw [Bool.eq_iff_iff, coversEdge, Bool.and_eq_true, hasRank_iff hr, hasRank_iff hr,
      Option.some.inj hu, Option.some.inj hv, decide_eq_true_eq]

private theorem checkRanks_iff {N E R : Bits} {rows : List Bits} {n : ℕ} {es : Pairs}
    (hn : decodeNat N = n) (he : bitDecode E = some es) (hr : undelimitBlocks R = some rows) :
    checkRanks N E R = true ↔ Ranks n es (rows.map readRow) := by
  have mapped (P : ℕ × ℕ → Prop) : (∃ b ∈ rows.map readRow, P b) ↔ ∃ b ∈ rows, P (readRow b) := by
    simp [List.mem_map]
  rw [checkRanks, Bool.and_eq_true, covers_iff he hr, Ranks]
  simp only [allF, anyF, hr, List.all_eq_true, List.any_eq_true, rankRow, consistent, maximum,
    neighbourhood, dominates, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, hn, near_spec he,
    List.forall_mem_map, mapped, or_iff_not_imp_left, not_lt, not_not]

/-! ### Polynomial running time of the scans -/

private theorem polyNear {E A B : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime A)
    (hb : IsPolyTime B) : IsPolyTime fun s => near (E s) (A s) (B s) :=
  combine Bool.or (polyNatEq (hb.comp polyFirstFrame) (ha.comp polyFirstFrame))
    (polyEdge he (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))

private theorem polyHasRank {R U : Bits → Bits} (hr : IsPolyTime R) (hu : IsPolyTime U) :
    IsPolyTime fun s => hasRank (R s) (U s) :=
  polyAnyF (P := fun v a => decide ((readRow a).1 = decodeNat v))
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame) hu hr

private theorem polyDominates : IsPolyTime fun s => dominates (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have e := f.comp f
  have a := (f.comp g).comp f
  have bc := (f.comp g).comp g
  exact combine Bool.or (polyNatLt (g.comp g) (a.comp g))
    (combine Bool.or (polyNotB (polyNear e (bc.comp g) g)) (polyNear e (bc.comp f) g))

private theorem polyNeighbourhood :
    IsPolyTime fun s => neighbourhood (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have e := f.comp f
  have r := (f.comp g).comp f
  have ab := (f.comp g).comp g
  have a := ab.comp f
  exact combine Bool.or (polyNatLt (g.comp g) (a.comp g))
    (combine Bool.or (polyNotB (polyNear e a g))
      (polyAllF polyDominates (polyPack e (polyPack a (polyPack (ab.comp g) g))) r))

private theorem polyMaximum : IsPolyTime fun s => maximum (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have e := f.comp f
  have r := (f.comp g).comp f
  have a := (f.comp g).comp g
  exact combine Bool.and
    (combine Bool.or (polyNatEq (g.comp f) (a.comp f)) (polyNatLt (a.comp g) (g.comp g)))
    (combine Bool.and (polyNear e a g)
      (polyAllF polyNeighbourhood (polyPack e (polyPack r (polyPack a g))) r))

private theorem polyRankRow : IsPolyTime fun s => rankRow (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have e := (f.comp g).comp f
  have r := (f.comp g).comp g
  have hc : IsPolyTime fun s => consistent (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (f.comp f) (g.comp f))) (polyNatEq (f.comp g) (g.comp g))
  exact combine Bool.and (polyNatLt (g.comp f) (f.comp f))
    (combine Bool.and (polyAllF hc g r) (polyAnyF polyMaximum (polyPack e (polyPack r g)) r))

private theorem polyCheckRanks {N E R : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hr : IsPolyTime R) : IsPolyTime fun s => checkRanks (N s) (E s) (R s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hc : IsPolyTime fun s => coversEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyHasRank f (g.comp f)) (polyHasRank f (g.comp g))
  exact combine Bool.and (polyAllF hc hr he)
    (polyAllF polyRankRow (polyPack hn (polyPack he hr)) hr)

/-! ### The verifier and its correctness -/

-- Validate the edge list by colouring vertices with their own labels. The two witness
-- fields are the rank table R and the list S of clique vertices.
private def verify (q : Bits × Bits) : Bool :=
  let N := firstFrame q.1
  let E := firstFrame (afterFrame q.1)
  let K := afterFrame (afterFrame q.1)
  let R := firstFrame q.2
  let S := afterFrame q.2
  (bitDecode (α := CliqueClawFreeInstance) q.1).isSome &&
    (GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) E &&
    (decide (decodeNat [] < decodeNat K) && (cliqueCertificate N E K S && checkRanks N E R)))

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have strip : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp strip
  have w := g.comp strip
  have n := x.comp f
  have e := (x.comp g).comp f
  have k := (x.comp g).comp g
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have dec := polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have graph := (polyPair (polyPack n (polyPack e n)) e).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have cert := combine Bool.and (polyCliqueCertificate n e k (w.comp g))
    (polyCheckRanks n e (w.comp f))
  refine polyFromRaw (combine Bool.and (dec _ x)
    (combine Bool.and graph (combine Bool.and (polyNatLt (polyConst []) k) cert))) ?_
  rintro ⟨a, b⟩
  simp only [verify, Function.comp_apply,
    show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

private theorem verify_iff {x : Bits} (hx : bitDecode x = some i) (w : Bits) :
    verify (x, w) = true ↔ GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧
      (∃ l : List (Fin i.1), afterFrame w = bitEncode (l.map Fin.val) ∧ l.Nodup ∧
        l.length = i.2.2 ∧ (Graph i).IsClique (l.toFinset : Set (Fin i.1))) ∧
      ∃ rows, undelimitBlocks (firstFrame w) = some rows ∧ Ranks i.1 i.2.1 (rows.map readRow) := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hn' : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have hk' : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  have order : checkRanks (firstFrame x) (firstFrame (afterFrame x)) (firstFrame w) = true ↔
      ∃ rows, undelimitBlocks (firstFrame w) = some rows ∧ Ranks i.1 i.2.1 (rows.map readRow) := by
    cases h : undelimitBlocks (firstFrame w) with
    | none => simp [checkRanks, allF, h]
    | some rows => simpa using checkRanks_iff hn' he h
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    InducedPath.selfColoring_iff hx, decide_eq_true_eq, hk', show decodeNat [] = 0 from rfl,
    cliqueCertificate_iff (i := i) hn' he hk', order]
  rfl

private theorem sound {x w : Bits} (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    WellFormed i ∧ CliqueClawFreeFeasible i := by
  obtain ⟨hg, hk, ⟨l, _, hd, hl, hc⟩, _, _, hr⟩ := (verify_iff hx w).mp hv
  have hcard := (List.toFinset_card_of_nodup hd).trans hl
  have hkn := Finset.card_le_univ l.toFinset
  rw [hcard, Fintype.card_fin] at hkn
  exact ⟨⟨hg, ranks_sound hr, hk, hkn⟩, l.toFinset, hcard.ge, hc⟩

-- If the clique is not a singleton or empty, all its vertices occur in the support.
private theorem clique_bound {s t : Finset (Fin i.1)} (hs : Covers i s)
    (ht : (Graph i).IsClique (t : Set (Fin i.1))) : t.card ≤ s.card + 1 := by
  by_cases h : 1 < t.card
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
    have ht' : t ⊆ s := by
      intro v hv
      by_cases e : a = v
      · subst v
        exact mem_of_adj hs (ht hb ha (Ne.symm hab))
      · exact mem_of_adj hs (ht ha hv e)
    exact (Finset.card_le_card ht').trans (Nat.le_succ _)
  · omega

private theorem table_length (rs : Pairs) (n : ℕ) (hb : ∀ a ∈ rs, a.1 < n ∧ a.2 < n) :
    (bitEncode rs).length ≤ rs.length * (6 * n.size + 3) := by
  rw [GraphColoring.Verification.encoded_pairs_length]
  refine (List.sum_le_length_nsmul _ (6 * n.size + 3) ?_).trans (by simp)
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  have h₁ := Nat.size_le_size (hb a ha).1.le
  have h₂ := Nat.size_le_size (hb a ha).2.le
  omega

private theorem complete {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : CliqueClawFreeFeasible i) :
    ∃ w : Bits, w.length ≤ 64 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  classical
  obtain ⟨s, hs, hcov⟩ := IntervalGraphCompletionLineGraphs.support
    (n := i.1) (E := i.2.1) hw.1
  obtain ⟨rs, hr, hlen, hb⟩ := ranks_complete (i := i) hcov hw.2.1
  obtain ⟨t, ht, hc⟩ := hf
  obtain ⟨u, hu, hk⟩ := Finset.exists_subset_card_eq ht
  have hcu : (Graph i).IsClique (u : Set (Fin i.1)) := fun _ ha _ hb h => hc (hu ha) (hu hb) h
  refine ⟨delimit (bitEncode rs) ++ bitEncode (u.toList.map Fin.val), ?_, ?_⟩
  · have hm : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
    have hn : i.1.size ≤ x.length + 1 := by
      have hn' : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
      have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hn',
        BinaryNatEncoding.length_encodeNat] at h
      have := length_frames x
      omega
    have h₁ := table_length rs i.1 hb
    have h₂ := list_nat_encode_length_le (u.toList.map Fin.val) i.1.size (by
      intro a ha
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
      exact Nat.size_le_size v.isLt.le)
    rw [List.length_map, Finset.length_toList] at h₂
    have h₃ := clique_bound (i := i) hcov hcu
    have h₄ := Nat.mul_le_mul (show rs.length ≤ 2 * x.length by omega)
      (show 6 * i.1.size + 3 ≤ 6 * (x.length + 1) + 3 by omega)
    have h₅ := Nat.mul_le_mul (show u.card ≤ 2 * x.length + 1 by omega)
      (show 2 * i.1.size + 1 ≤ 2 * (x.length + 1) + 1 by omega)
    rw [List.length_append, length_delimit]
    nlinarith
  · rw [verify_iff hx, firstFrame_delimit, afterFrame_delimit]
    refine ⟨hw.1, hw.2.2.1, ⟨u.toList, rfl, u.nodup_toList, u.length_toList.trans hk, ?_⟩,
      rs.map bitEncode, undelimitBlocks_flatten_delimit _, ?_⟩
    · rwa [Finset.toList_toFinset]
    · have hrow : readRow ∘ (bitEncode (α := ℕ × ℕ)) = id := by
        funext p
        change readRow (delimit (encodeNat p.1) ++ encodeNat p.2) = p
        simp [readRow]
      rwa [List.map_map, hrow, List.map_id]

/-- **CLIQUE on dually chordal graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cliqueDuallyChordal_mem_NP :
    cliqueDuallyChordalDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CliqueClawFreeInstance) x with
  | none => simp [cliqueDuallyChordalDec, verify, hx]
  | some i =>
    simp only [cliqueDuallyChordalDec, hx, decide_eq_true_eq]
    exact ⟨fun h => by simpa using complete hx h.1 h.2, fun ⟨_, _, hv⟩ => sound hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueDuallyChordal
