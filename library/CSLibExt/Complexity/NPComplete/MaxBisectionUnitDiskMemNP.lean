/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxBisectionUnitDiskDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# MAXIMUM BISECTION on unit disk graphs belongs to NP

This module proves `maxBisectionUnitDisk_mem_NP`: a certificate is a bisection with `K` crossing
edges, and the check compares squared distances between rational centres as natural numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk

open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet (unitDiskGraph)
open MetaMathlibExt.Complexity.NPComplete.MaxCutUnitDiskGraphs

/-! ### Rational centres -/

-- The value of `a` minus the value of `b` is `(hi a b - lo a b) / (a.2 * b.2)`.
private def hi (a b : RatCode) : ℕ := a.1.1 * b.2 + b.1.2 * a.2

private def lo (a b : RatCode) : ℕ := a.1.2 * b.2 + b.1.1 * a.2

private theorem val_sub {a b : RatCode} (ha : 0 < a.2) (hb : 0 < b.2) :
    ((a.val : ℚ) : ℝ) - (b.val : ℝ) = ((hi a b : ℝ) - lo a b) / ((a.2 : ℝ) * b.2) := by
  have ha' : (a.2 : ℝ) ≠ 0 := by positivity
  have hb' : (b.2 : ℝ) ≠ 0 := by positivity
  simp only [RatCode.val, hi, lo]
  push_cast
  field_simp
  ring

private theorem val_eq_iff {a b : RatCode} (ha : 0 < a.2) (hb : 0 < b.2) :
    a.val = b.val ↔ hi a b = lo a b := by
  have hd : (a.2 : ℝ) * b.2 ≠ 0 := by positivity
  rw [← @Rat.cast_inj ℝ, ← sub_eq_zero, val_sub ha hb, div_eq_zero_iff, or_iff_left hd,
    sub_eq_zero, Nat.cast_inj]

-- Two centres are at distance at most `1`: with `u - v` and `u' - v'` the numerators of the
-- coordinate differences over `w` and `w'`, `(u - v)² w'² + (u' - v')² w² ≤ w² w'²`.
private def nearB (p q : RatCode × RatCode) : Bool :=
  let u := hi p.1 q.1
  let v := lo p.1 q.1
  let w := p.1.2 * q.1.2
  let u' := hi p.2 q.2
  let v' := lo p.2 q.2
  let w' := p.2.2 * q.2.2
  !decide (w * w * (w' * w') + (u * v + u * v) * (w' * w') + (u' * v' + u' * v') * (w * w) <
    (u * u + v * v) * (w' * w') + (u' * u' + v' * v') * (w * w))

-- Two centres coincide.
private def sameB (p q : RatCode × RatCode) : Bool :=
  decide (hi p.1 q.1 = lo p.1 q.1) && decide (hi p.2 q.2 = lo p.2 q.2)

private theorem nearB_iff {p q : RatCode × RatCode} (hp : 0 < p.1.2 ∧ 0 < p.2.2)
    (hq : 0 < q.1.2 ∧ 0 < q.2.2) : nearB p q = true ↔ dist (point p) (point q) ≤ 1 := by
  have h₁ := val_sub hp.1 hq.1
  have h₂ := val_sub hp.2 hq.2
  have hw : (0 : ℝ) < (p.1.2 : ℝ) * q.1.2 := by have := hp.1; have := hq.1; positivity
  have hw' : (0 : ℝ) < (p.2.2 : ℝ) * q.2.2 := by have := hp.2; have := hq.2; positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left zero_le_one, one_pow]
  simp only [Fin.sum_univ_two, point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]
  rw [h₁, h₂, div_pow, div_pow, div_add_div _ _ (by positivity) (by positivity),
    div_le_one (by positivity)]
  simp only [nearB, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  rw [← @Nat.cast_le ℝ]
  push_cast
  constructor <;> intro h <;> nlinarith [h]

private theorem sameB_iff {p q : RatCode × RatCode} (hp : 0 < p.1.2 ∧ 0 < p.2.2)
    (hq : 0 < q.1.2 ∧ 0 < q.2.2) :
    sameB p q = true ↔ (p.1.val, p.2.val) = (q.1.val, q.2.val) := by
  rw [Prod.ext_iff, val_eq_iff hp.1 hq.1, val_eq_iff hp.2 hq.2]
  simp only [sameB, Bool.and_eq_true, decide_eq_true_eq]

/-! ### Certificates -/

-- A certificate `(h, S, X, N)`: the side `S` of `h` vertices, the positions in the edge list of
-- `K` edges crossing it, and a list `N` of all vertices.
private abbrev Cert : Type := ℕ × List ℕ × List ℕ × List ℕ

-- The point read at a position outside the list.
private abbrev origin : RatCode × RatCode := (((0, 0), 0), ((0, 0), 0))

-- The decoded check.
private def Valid (i : MaxCutUnitDiskGraphsInstance) (q : Cert) : Prop :=
  (∀ p ∈ i.1, 0 < p.1.2 ∧ 0 < p.2.2) ∧ i.2.1.Nodup ∧
    (∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2 ∧ q.2.2.2.Nodup ∧ (∀ a ∈ q.2.2.2, a < i.1.length) ∧
    q.2.2.2.length = i.1.length ∧
    (∀ e ∈ i.2.1, nearB (i.1.getD e.1 origin) (i.1.getD e.2 origin) = true) ∧
    (∀ a ∈ q.2.2.2, ∀ b ∈ q.2.2.2, a = b ∨ (sameB (i.1.getD a origin) (i.1.getD b origin) = false ∧
      (nearB (i.1.getD a origin) (i.1.getD b origin) = false ∨ (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1))) ∧
    q.2.1.Nodup ∧ (∀ v ∈ q.2.1, v < i.1.length) ∧ q.2.1.length = q.1 ∧
    (i.1.length = q.1 + q.1 ∨ i.1.length = q.1 + q.1 + 1) ∧
    q.2.2.1.Nodup ∧ q.2.2.1.length = i.2.2 ∧
    ∀ j ∈ q.2.2.1, j < i.2.1.length ∧
      ((i.2.1.getD j (0, 0)).1 ∈ q.2.1 ↔ (i.2.1.getD j (0, 0)).2 ∉ q.2.1)

-- Size bounds on a certificate, for the length of its encoding.
private def Small (i : MaxCutUnitDiskGraphsInstance) (q : Cert) : Prop :=
  q.1 ≤ i.1.length ∧ q.2.1.length ≤ i.1.length ∧ (∀ v ∈ q.2.1, v < i.1.length) ∧
    q.2.2.1.length ≤ i.2.1.length ∧ (∀ j ∈ q.2.2.1, j < i.2.1.length) ∧
    q.2.2.2.length = i.1.length ∧ ∀ a ∈ q.2.2.2, a < i.1.length

-- A list of distinct numbers below `n` with `n` entries lists every number below `n`.
private theorem mem_of_cover {N : List ℕ} {n : ℕ} (hnd : N.Nodup) (hlt : ∀ a ∈ N, a < n)
    (hlen : N.length = n) {a : ℕ} (ha : a < n) : a ∈ N := by
  have hsub : N.toFinset ⊆ Finset.range n := fun b hb =>
    Finset.mem_range.mpr (hlt b (List.mem_toFinset.mp hb))
  have hcard : (Finset.range n).card ≤ N.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hlen]
  exact List.mem_toFinset.mp (Finset.eq_of_subset_of_card_le hsub hcard ▸ Finset.mem_range.mpr ha)

private theorem sound_of_valid {i : MaxCutUnitDiskGraphsInstance} {q : Cert} (h : Valid i q) :
    MaxCutUnitDiskGraphs.WellFormed i ∧ MaxBisectionUnitDiskFeasible i := by
  classical
  obtain ⟨P, E, K⟩ := i
  obtain ⟨c, S, X, N⟩ := q
  dsimp only [Valid] at h
  obtain ⟨hpos, hnd, hes, hK, hNnd, hNlt, hNlen, hnear, hpair, hSnd, hSlt, hSlen, hc, hXnd,
    hXlen, hX⟩ := h
  dsimp only [MaxCutUnitDiskGraphs.WellFormed, MaxBisectionUnitDiskFeasible,
    MaxBisectionPlanar.MaxBisectionFeasible, toMaxCut, MaxCut.WellFormed]
  have hpos' : ∀ p ∈ P, 0 < p.1.2 ∧ 0 < p.2.2 := hpos
  have hcov {a : ℕ} (ha : a < P.length) : a ∈ N := mem_of_cover hNnd hNlt hNlen ha
  have hget {a : ℕ} (ha : a < P.length) : P.getD a origin = P[a] := List.getD_eq_getElem _ _ ha
  refine ⟨⟨hpos, ?_, ⟨hnd, hes⟩, ?_, hK⟩, ?_⟩
  · rw [List.nodup_iff_injective_get]
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [List.length_map] at ha hb
    simp only [List.get_eq_getElem, List.getElem_map] at hab
    by_contra hne
    have hne' : a ≠ b := fun h' => hne (Fin.ext h')
    rcases hpair a (hcov ha) b (hcov hb) with h' | ⟨h', -⟩
    · exact hne' h'
    · rw [hget ha, hget hb] at h'
      rw [← Bool.not_eq_true, sameB_iff (hpos' _ (List.getElem_mem _))
        (hpos' _ (List.getElem_mem _))] at h'
      exact h' hab
  · ext a b
    simp only [Cslib.Complexity.Karp.edgeGraph, unitDiskGraph, SimpleGraph.fromRel_adj,
      Fin.getElem_fin]
    refine and_congr_right fun hab => ?_
    have hpa := hpos' _ (List.getElem_mem a.isLt)
    have hpb := hpos' _ (List.getElem_mem b.isLt)
    have hab' : (a : ℕ) ≠ b := fun h' => hab (Fin.ext h')
    constructor
    · rintro (h' | h')
      · have := hnear _ h'
        rw [hget a.isLt, hget b.isLt, nearB_iff hpa hpb] at this
        exact Or.inl this
      · have := hnear _ h'
        rw [hget a.isLt, hget b.isLt, nearB_iff hpb hpa] at this
        exact Or.inr this
    · intro h'
      have hd : dist (point P[(a : ℕ)]) (point P[(b : ℕ)]) ≤ 1 :=
        h'.elim id (fun h'' => dist_comm (point P[(b : ℕ)]) (point P[(a : ℕ)]) ▸ h'')
      rcases hpair a (hcov a.isLt) b (hcov b.isLt) with h'' | ⟨-, h''⟩
      · exact absurd h'' hab'
      · rw [hget a.isLt, hget b.isLt] at h''
        rcases h'' with h'' | h''
        · rw [← Bool.not_eq_true, nearB_iff hpa hpb] at h''
          exact absurd hd h''
        · exact h''
  · refine ⟨S.toFinset, fun v hv => hSlt v (List.mem_toFinset.mp hv), ?_,
      E.filter fun e => decide ((e.1 ∈ S.toFinset ∧ e.2 ∉ S.toFinset) ∨
        (e.1 ∉ S.toFinset ∧ e.2 ∈ S.toFinset)), List.filter_sublist, ?_, fun e he => ?_⟩
    · rw [List.toFinset_card_of_nodup hSnd, hSlen]
      omega
    · have hinj : ∀ j ∈ X, ∀ j' ∈ X, E.getD j (0, 0) = E.getD j' (0, 0) → j = j' := by
        intro j hj j' hj' hjj
        rw [List.getD_eq_getElem _ _ (hX j hj).1, List.getD_eq_getElem _ _ (hX j' hj').1] at hjj
        exact (List.Nodup.getElem_inj_iff hnd).mp hjj
      have hsub : X.map (fun j => E.getD j (0, 0)) ⊆ E.filter fun e => decide
          ((e.1 ∈ S.toFinset ∧ e.2 ∉ S.toFinset) ∨ (e.1 ∉ S.toFinset ∧ e.2 ∈ S.toFinset)) := by
        intro e he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
        obtain ⟨hjl, hjs⟩ := hX j hj
        refine List.mem_filter.mpr ⟨by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem _,
          ?_⟩
        simp only [List.mem_toFinset, decide_eq_true_eq]
        tauto
      have := (hXnd.map_on hinj).length_le_of_subset hsub
      rw [List.length_map, hXlen] at this
      exact this
    · simpa using (List.mem_filter.mp he).2

-- A side of `⌊|P| / 2⌋` vertices, the positions of the first `K` edges of a cut crossing it, and
-- the list `0, …, |P| - 1`.
private theorem valid_of_feasible {i : MaxCutUnitDiskGraphsInstance}
    (hw : MaxCutUnitDiskGraphs.WellFormed i) (hf : MaxBisectionUnitDiskFeasible i) :
    ∃ q, Valid i q ∧ Small i q := by
  classical
  obtain ⟨P, E, K⟩ := i
  dsimp only [MaxCutUnitDiskGraphs.WellFormed, MaxBisectionUnitDiskFeasible,
    MaxBisectionPlanar.MaxBisectionFeasible, toMaxCut, MaxCut.WellFormed] at hw hf
  obtain ⟨hpos, hmap, ⟨hnd, hes⟩, hgraph, hK⟩ := hw
  obtain ⟨S₀, hS₀, hcard, cut, hsub, hKc, hcross⟩ := hf
  have hget {a : ℕ} (ha : a < P.length) : P.getD a origin = P[a] := List.getD_eq_getElem _ _ ha
  have hadj {a b : ℕ} (ha : a < P.length) (hb : b < P.length) (hab : a ≠ b) :
      ((a, b) ∈ E ∨ (b, a) ∈ E) ↔ dist (point P[a]) (point P[b]) ≤ 1 := by
    have h := congrArg (fun G : SimpleGraph (Fin P.length) => G.Adj ⟨a, ha⟩ ⟨b, hb⟩) hgraph
    simp only [Cslib.Complexity.Karp.edgeGraph, unitDiskGraph, SimpleGraph.fromRel_adj,
      Fin.getElem_fin, ne_eq, Fin.mk.injEq, hab, not_false_eq_true, true_and] at h
    rw [h]
    exact ⟨fun h' => h'.elim id fun h'' => dist_comm (point P[b]) (point P[a]) ▸ h'', Or.inl⟩
  have hcsub : (cut.take K).Sublist E := (List.take_sublist _ _).trans hsub
  let X := (cut.take K).map E.idxOf
  refine ⟨(P.length / 2, S₀.toList, X, List.range P.length), ?_, ?_⟩
  · refine ⟨hpos, hnd, hes, hK, List.nodup_range, fun a ha => List.mem_range.mp ha,
      List.length_range, fun e he => ?_, fun a ha b hb => ?_, S₀.nodup_toList,
      fun v hv => hS₀ v (Finset.mem_toList.mp hv), by rw [Finset.length_toList, hcard],
      by dsimp only; omega,
      ?_, ?_, fun j hj => ?_⟩
    · obtain ⟨h₁, h₂, h₃, -⟩ := hes e he
      rw [hget h₁, hget h₂, nearB_iff (hpos _ (List.getElem_mem _)) (hpos _ (List.getElem_mem _)),
        ← hadj h₁ h₂ h₃]
      exact Or.inl he
    · rw [List.mem_range] at ha hb
      by_cases hab : a = b
      · exact Or.inl hab
      · right
        rw [hget ha, hget hb]
        have hpa := hpos _ (List.getElem_mem ha)
        have hpb := hpos _ (List.getElem_mem hb)
        refine ⟨?_, ?_⟩
        · rw [← Bool.not_eq_true, sameB_iff hpa hpb]
          intro hs
          have := (List.Nodup.getElem_inj_iff hmap (i := a) (j := b) (hi := by simpa using ha)
            (hj := by simpa using hb)).mp (by simpa using hs)
          exact hab this
        · cases hn : nearB P[a] P[b]
          · exact Or.inl rfl
          · exact Or.inr ((hadj ha hb hab).mpr ((nearB_iff hpa hpb).mp hn))
    · exact (hcsub.nodup hnd).map_on fun e he e' he' h =>
        (List.idxOf_inj (hcsub.subset he)).mp h
    · rw [List.length_map, List.length_take]
      exact Nat.min_eq_left hKc
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
      have heE := hcsub.subset he
      have hlt : E.idxOf e < E.length := List.idxOf_lt_length_of_mem heE
      refine ⟨hlt, ?_⟩
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
      have := hcross e ((List.take_sublist _ _).subset he)
      simp only [Finset.mem_toList]
      tauto
  · refine ⟨by dsimp only; omega, by dsimp only; rw [Finset.length_toList, hcard]; omega,
      fun v hv => hS₀ v (Finset.mem_toList.mp hv), ?_, fun j hj => ?_, List.length_range,
      fun a ha => List.mem_range.mp ha⟩
    · rw [List.length_map]
      exact hcsub.length_le
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
      exact List.idxOf_lt_length_of_mem (hcsub.subset he)

/-! ### The check on raw bit strings -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open BanksWinner (natEqRaw arcRaw arcRaw_eq nodupRaw nodupRaw_nat nodupRaw_pair polyNodupRaw)

-- A raw rational code `δ(δ(a) b) d`, and a raw centre `δ(x) y`, read field by field.
private def ratOf (r : List Bool) : RatCode :=
  let num := firstFrame r
  ((decodeNat (firstFrame num), decodeNat (afterFrame num)), decodeNat (afterFrame r))

private def ptOf (p : List Bool) : RatCode × RatCode :=
  (ratOf (firstFrame p), ratOf (afterFrame p))

-- In the context `δ(a) δ(P) E`, the vertex `b` is `a`, or its centre differs from that of `a`
-- and is joined to `a` when near it.
private def pairRaw (c b : List Bool) : Bool :=
  let a := firstFrame c
  let A := ptOf (frameAt a (firstFrame (afterFrame c)))
  let B := ptOf (frameAt b (firstFrame (afterFrame c)))
  let E := afterFrame (afterFrame c)
  natEqRaw a b || (!sameB A B && (!nearB A B || arcRaw E a b || arcRaw E b a))

-- The raw instance `x = δ(P) δ(E) K` against the raw certificate `w = δ(h) δ(S) δ(X) N`.
private def checkRaw (x w : List Bool) : Bool :=
  let P := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  let h := firstFrame w
  let S := firstFrame (afterFrame w)
  let X := firstFrame (afterFrame (afterFrame w))
  let N := afterFrame (afterFrame (afterFrame w))
  allF (fun _ p => !(afterFrame (firstFrame p)).isEmpty && !(afterFrame (afterFrame p)).isEmpty)
      [] P &&
    nodupRaw false E &&
    allF (fun c e => frameLt (firstFrame e) (firstFrame c) &&
      frameLt (afterFrame e) (firstFrame c) && !natEqRaw (firstFrame e) (afterFrame e) &&
      !arcRaw (afterFrame c) (afterFrame e) (firstFrame e)) (delimit P ++ E) E &&
    !K.isEmpty && nodupRaw true N && allF (fun P a => frameLt a P) P N &&
    all2 (fun _ _ _ => true) [] N P &&
    allF (fun P e => nearB (ptOf (frameAt (firstFrame e) P)) (ptOf (frameAt (afterFrame e) P)))
      P E &&
    allF (fun c a => allF pairRaw
      (delimit a ++ (delimit (firstFrame c) ++ firstFrame (afterFrame c)))
      (afterFrame (afterFrame c))) (delimit P ++ (delimit E ++ N)) N &&
    nodupRaw true S && allF (fun P v => frameLt v P) P S && frameCountEq h S &&
    (frameCountEq (encodeNat (decodeNat h + decodeNat h)) P ||
      frameCountEq (encodeNat (decodeNat h + decodeNat h + 1)) P) &&
    nodupRaw true X && frameCountEq K X &&
    allF (fun c j => frameLt j (firstFrame c) &&
      xor (anyF (fun u v => natEqRaw v u) (firstFrame (frameAt j (firstFrame c))) (afterFrame c))
        (anyF (fun u v => natEqRaw v u) (afterFrame (frameAt j (firstFrame c))) (afterFrame c)))
      (delimit E ++ S) X

-- A frame read past the end of a list is empty.
private theorem frameAt_of_le {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  have h' := frameLt_decode h j
  unfold frameLt at h'
  unfold frameAt
  cases hb : undelimitBlocks x with
  | none => rfl
  | some bs =>
    rw [hb] at h'
    simp only [decide_eq_decide] at h'
    exact List.getD_eq_default _ _ (not_lt.mp fun hlt => absurd (h'.mp hlt) (not_lt.mpr hj))

private theorem ratOf_of {r : List Bool} {a : RatCode} (h : bitDecode r = some a) :
    ratOf r = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₁
  simp only [ratOf, Option.some.inj h₂, Option.some.inj h₃, Option.some.inj h₄]

-- The centre at a position read from a raw list of centres.
private theorem ptOf_frameAt {Pr : List Bool} {P : List (RatCode × RatCode)}
    (hP : bitDecode Pr = some P) (j : List Bool) :
    ptOf (frameAt j Pr) = P.getD (decodeNat j) origin := by
  by_cases hj : decodeNat j < P.length
  · obtain ⟨h₁, h₂⟩ := decode_pair_fields (frameAt_decode hP hj)
    rw [List.getD_eq_getElem _ _ hj]
    exact Prod.ext (ratOf_of h₁) (ratOf_of h₂)
  · rw [frameAt_of_le hP (not_lt.mp hj), List.getD_eq_default _ _ (not_lt.mp hj)]
    rfl

-- The endpoints of the edge at a position read from a raw edge list.
private theorem edge_frameAt {Er : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E)
    (j : List Bool) : decodeNat (firstFrame (frameAt j Er)) = (E.getD (decodeNat j) (0, 0)).1 ∧
      decodeNat (afterFrame (frameAt j Er)) = (E.getD (decodeNat j) (0, 0)).2 := by
  by_cases hj : decodeNat j < E.length
  · obtain ⟨h₁, h₂⟩ := decode_pair_fields (frameAt_decode hE hj)
    rw [Option.some.inj h₁, Option.some.inj h₂, List.getD_eq_getElem _ _ hj]
    exact ⟨rfl, rfl⟩
  · rw [frameAt_of_le hE (not_lt.mp hj), List.getD_eq_default _ _ (not_lt.mp hj)]
    exact ⟨rfl, rfl⟩

private theorem checkRaw_eq {x w : List Bool} {i : MaxCutUnitDiskGraphsInstance} {q : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some q) : checkRaw x w = true ↔ Valid i q := by
  classical
  obtain ⟨P, E, K⟩ := i
  obtain ⟨c, S, X, N⟩ := q
  have dn {p : List Bool} {k : ℕ} (h : bitDecode p = some k) : decodeNat p = k :=
    Option.some.inj h
  have d1 {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
      decodeNat (firstFrame p) = a.1 := dn (decode_pair_fields h).1
  have d2 {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
      decodeNat (afterFrame p) = a.2 := dn (decode_pair_fields h).2
  obtain ⟨hP, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  obtain ⟨hc, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hS, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hX, hN⟩ := decode_pair_fields hw₂
  have hpos : allF (fun _ p => !(afterFrame (firstFrame p)).isEmpty &&
      !(afterFrame (afterFrame p)).isEmpty) [] (firstFrame x) =
      P.all fun p => decide (0 < p.1.2 ∧ 0 < p.2.2) := by
    refine allF_decode hP fun b p hb => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    rw [← dn (decode_pair_fields h₁).2, ← dn (decode_pair_fields h₂).2, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
      decide_eq_true_eq, Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  have hedges : allF (fun c e => frameLt (firstFrame e) (firstFrame c) &&
      frameLt (afterFrame e) (firstFrame c) && !natEqRaw (firstFrame e) (afterFrame e) &&
      !arcRaw (afterFrame c) (afterFrame e) (firstFrame e))
      (delimit (firstFrame x) ++ firstFrame (afterFrame x)) (firstFrame (afterFrame x)) =
      E.all fun e => decide (e.1 < P.length ∧ e.2 < P.length ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) := by
    refine allF_decode hE fun b e hb => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    rw [frameLt_decode hP, frameLt_decode hP, natEqRaw, arcRaw_eq hE, d1 hb, d2 hb,
      Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      List.contains_eq_mem, and_assoc]
    exact ⟨fun h => ⟨h.1, h.2.1, fun h' => h.2.2.1 h'.symm, h.2.2.2⟩,
      fun h => ⟨h.1, h.2.1, fun h' => h.2.2.1 h'.symm, h.2.2.2⟩⟩
  have hNlt : allF (fun P a => frameLt a P) (firstFrame x) (afterFrame (afterFrame
      (afterFrame w))) = N.all fun a => decide (a < P.length) :=
    allF_decode hN fun b a hb => by rw [frameLt_decode hP, dn hb]
  have hNlen : all2 (fun _ _ _ => true) [] (afterFrame (afterFrame (afterFrame w))) (firstFrame x)
      = decide (N.length = P.length) := by
    rw [all2_decode (Q := fun _ _ => true) hN hP fun _ _ _ _ _ _ => rfl]
    simp
  have hnear : allF (fun P e => nearB (ptOf (frameAt (firstFrame e) P))
      (ptOf (frameAt (afterFrame e) P))) (firstFrame x) (firstFrame (afterFrame x)) =
      E.all fun e => nearB (P.getD e.1 origin) (P.getD e.2 origin) :=
    allF_decode hE fun b e hb => by rw [ptOf_frameAt hP, ptOf_frameAt hP, d1 hb, d2 hb]
  have hpair : allF (fun c a => allF pairRaw
      (delimit a ++ (delimit (firstFrame c) ++ firstFrame (afterFrame c)))
      (afterFrame (afterFrame c)))
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
        afterFrame (afterFrame (afterFrame w)))) (afterFrame (afterFrame (afterFrame w))) =
      N.all fun a => N.all fun b => decide (a = b ∨
        (sameB (P.getD a origin) (P.getD b origin) = false ∧
          (nearB (P.getD a origin) (P.getD b origin) = false ∨ (a, b) ∈ E ∨ (b, a) ∈ E))) := by
    refine allF_decode hN fun r a hr => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hN fun r' b hr' => ?_
    simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, ptOf_frameAt hP, natEqRaw,
      arcRaw_eq hE, dn hr, dn hr', List.contains_eq_mem]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, or_assoc]
    rw [@eq_comm _ b a]
  have hSlt : allF (fun P v => frameLt v P) (firstFrame x) (firstFrame (afterFrame w)) =
      S.all fun v => decide (v < P.length) :=
    allF_decode hS fun b v hb => by rw [frameLt_decode hP, dn hb]
  have hcross : allF (fun c j => frameLt j (firstFrame c) &&
      xor (anyF (fun u v => natEqRaw v u) (firstFrame (frameAt j (firstFrame c))) (afterFrame c))
        (anyF (fun u v => natEqRaw v u) (afterFrame (frameAt j (firstFrame c))) (afterFrame c)))
      (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame w))) =
      X.all fun j => decide (j < E.length ∧
        ((E.getD j (0, 0)).1 ∈ S ↔ (E.getD j (0, 0)).2 ∉ S)) := by
    refine allF_decode hX fun b j hb => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    have hmem (u : List Bool) : anyF (fun u v => natEqRaw v u) u (firstFrame (afterFrame w)) =
        decide (decodeNat u ∈ S) := by
      rw [anyF_decode (Q := fun v => decide (decodeNat u = v)) hS fun t v ht => by
        rw [natEqRaw, dn ht], Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq, exists_eq_right']
    rw [hmem, hmem, frameLt_decode hE, (edge_frameAt hE b).1, (edge_frameAt hE b).2, dn hb,
      Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr_right fun _ => ?_
    generalize E.getD j (0, 0) = e
    by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;> simp [h₁, h₂]
  simp only [checkRaw]
  rw [hpos, nodupRaw_pair hE, hedges, nodupRaw_nat hN, hNlt, hNlen, hnear, hpair,
    nodupRaw_nat hS, hSlt, frameCountEq_decode hS, frameCountEq_decode hP,
    frameCountEq_decode hP, nodupRaw_nat hX, frameCountEq_decode hX, hcross, dn hc, dn hK,
    decode_encodeNat, decode_encodeNat]
  have hKe : (afterFrame (afterFrame x)).isEmpty = decide (K = 0) := by
    rw [← dn hK, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]
  rw [hKe]
  simp only [Valid, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, Nat.pos_iff_ne_zero, and_assoc]

/-! ### The raw check takes polynomial time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- The numerator parts and the denominator of the difference of two raw rational codes.
private theorem pDiff {A B : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B) :
    (IsPolyTime fun s => encodeNat (hi (ratOf (A s)) (ratOf (B s)))) ∧
      (IsPolyTime fun s => encodeNat (lo (ratOf (A s)) (ratOf (B s)))) ∧
      IsPolyTime fun s => encodeNat ((ratOf (A s)).2 * (ratOf (B s)).2) := by
  have a₁ := (hA.comp polyFirstFrame).comp polyFirstFrame
  have a₂ := (hA.comp polyFirstFrame).comp polyAfterFrame
  have a₃ := hA.comp polyAfterFrame
  have b₁ := (hB.comp polyFirstFrame).comp polyFirstFrame
  have b₂ := (hB.comp polyFirstFrame).comp polyAfterFrame
  have b₃ := hB.comp polyAfterFrame
  have h₁ := polyEncodeAdd (polyEncodeMul a₁ b₃) (polyEncodeMul b₂ a₃)
  have h₂ := polyEncodeAdd (polyEncodeMul a₂ b₃) (polyEncodeMul b₁ a₃)
  simp only [decode_encodeNat, Function.comp_apply] at h₁ h₂
  exact ⟨h₁, h₂, polyEncodeMul a₃ b₃⟩

private theorem pNear {A B : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B) :
    IsPolyTime fun s => nearB (ptOf (A s)) (ptOf (B s)) := by
  obtain ⟨u, v, w⟩ := pDiff (hA.comp polyFirstFrame) (hB.comp polyFirstFrame)
  obtain ⟨u', v', w'⟩ := pDiff (hA.comp polyAfterFrame) (hB.comp polyAfterFrame)
  have hR := polyEncodeAdd (polyEncodeAdd (polyEncodeMul (polyEncodeMul w w) (polyEncodeMul w' w'))
      (polyEncodeMul (polyEncodeAdd (polyEncodeMul u v) (polyEncodeMul u v)) (polyEncodeMul w' w')))
    (polyEncodeMul (polyEncodeAdd (polyEncodeMul u' v') (polyEncodeMul u' v')) (polyEncodeMul w w))
  have hL := polyEncodeAdd
    (polyEncodeMul (polyEncodeAdd (polyEncodeMul u u) (polyEncodeMul v v)) (polyEncodeMul w' w'))
    (polyEncodeMul (polyEncodeAdd (polyEncodeMul u' u') (polyEncodeMul v' v')) (polyEncodeMul w w))
  have h := polyNotB (polyNatLt hR hL)
  simp only [decode_encodeNat, Function.comp_apply] at h
  exact h

private theorem pSame {A B : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B) :
    IsPolyTime fun s => sameB (ptOf (A s)) (ptOf (B s)) := by
  obtain ⟨u, v, -⟩ := pDiff (hA.comp polyFirstFrame) (hB.comp polyFirstFrame)
  obtain ⟨u', v', -⟩ := pDiff (hA.comp polyAfterFrame) (hB.comp polyAfterFrame)
  have h := combine Bool.and (polyNatEq u v) (polyNatEq u' v')
  simp only [decode_encodeNat, Function.comp_apply] at h
  exact h

private theorem polyCheckRaw : IsPolyTime fun s => checkRaw (firstFrame s) (afterFrame s) := by
  have pF {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => firstFrame (a s) :=
    ha.comp polyFirstFrame
  have pA {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => afterFrame (a s) :=
    ha.comp polyAfterFrame
  have f1 : IsPolyTime fun s => firstFrame s := polyFirstFrame
  have a1 : IsPolyTime fun s => afterFrame s := polyAfterFrame
  have pE {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => (a s).isEmpty :=
    ha.comp polyIsEmpty
  have pEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => natEqRaw (a s) (b s) :=
    polyNatEq hb ha
  have pArc {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
      (hc : IsPolyTime c) : IsPolyTime fun s => arcRaw (a s) (b s) (c s) :=
    polyAnyF (P := BanksWinner.arcEqRaw)
      (combine Bool.and (polyNatEq (pF a1) (pF f1)) (polyNatEq (pA a1) (pA f1)))
      (polyPack hb hc) ha
  have pPair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
    have ha := pF f1
    have hP := pF (pA f1)
    have hE := pA (pA f1)
    have hpa := polyFrameAt ha hP
    have hpb := polyFrameAt a1 hP
    exact combine Bool.or (pEq ha a1) (combine Bool.and (polyNotB (pSame hpa hpb))
      (combine Bool.or (combine Bool.or (polyNotB (pNear hpa hpb)) (pArc hE ha a1))
        (pArc hE a1 ha)))
  have pCross : IsPolyTime fun s => frameLt (afterFrame s) (firstFrame (firstFrame s)) &&
      xor (anyF (fun u v => natEqRaw v u) (firstFrame (frameAt (afterFrame s)
          (firstFrame (firstFrame s)))) (afterFrame (firstFrame s)))
        (anyF (fun u v => natEqRaw v u) (afterFrame (frameAt (afterFrame s)
          (firstFrame (firstFrame s)))) (afterFrame (firstFrame s))) := by
    have he := polyFrameAt a1 (pF f1)
    have hm : IsPolyTime fun s => natEqRaw (afterFrame s) (firstFrame s) := pEq a1 f1
    exact combine Bool.and (polyFrameLt a1 (pF f1))
      (combine xor (polyAnyF (P := fun u v => natEqRaw v u) hm (pF he) (pA f1))
        (polyAnyF (P := fun u v => natEqRaw v u) hm (pA he) (pA f1)))
  have hP := pF f1
  have hE := pF (pA f1)
  have hK := pA (pA f1)
  have hh := pF a1
  have hS := pF (pA a1)
  have hX := pF (pA (pA a1))
  have hN := pA (pA (pA a1))
  have hlen : IsPolyTime fun s =>
      frameCountEq (encodeNat (decodeNat (firstFrame (afterFrame s)) +
        decodeNat (firstFrame (afterFrame s)))) (firstFrame (firstFrame s)) ||
      frameCountEq (encodeNat (decodeNat (firstFrame (afterFrame s)) +
        decodeNat (firstFrame (afterFrame s)) + 1)) (firstFrame (firstFrame s)) := by
    have h₁ := polyEncodeAdd hh hh
    have h₂ := polyEncodeAdd h₁ (polyConst (encodeNat 1))
    simp only [decode_encodeNat] at h₂
    exact combine Bool.or (polyFrameCountEq h₁ hP) (polyFrameCountEq h₂ hP)
  simp only [checkRaw]
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF (P := fun _ p => !(afterFrame (firstFrame p)).isEmpty &&
      !(afterFrame (afterFrame p)).isEmpty)
      (combine Bool.and (polyNotB (pE (pA (pF a1)))) (polyNotB (pE (pA (pA a1)))))
      (polyConst []) hP)
    (polyNodupRaw false hE))
    (polyAllF (P := fun c e => frameLt (firstFrame e) (firstFrame c) &&
      frameLt (afterFrame e) (firstFrame c) && !natEqRaw (firstFrame e) (afterFrame e) &&
      !arcRaw (afterFrame c) (afterFrame e) (firstFrame e))
      (combine Bool.and (combine Bool.and (combine Bool.and
        (polyFrameLt (pF a1) (pF f1)) (polyFrameLt (pA a1) (pF f1)))
        (polyNotB (pEq (pF a1) (pA a1)))) (polyNotB (pArc (pA f1) (pA a1) (pF a1))))
      (polyPack hP hE) hE))
    (polyNotB (pE hK)))
    (polyNodupRaw true hN))
    (polyAllF (P := fun P a => frameLt a P) (polyFrameLt a1 f1) hP hN))
    (polyAll2 (P := fun _ _ _ => true) (pE (polyConst [])) (polyConst []) hN hP))
    (polyAllF (P := fun P e => nearB (ptOf (frameAt (firstFrame e) P))
      (ptOf (frameAt (afterFrame e) P)))
      (pNear (polyFrameAt (pF a1) f1) (polyFrameAt (pA a1) f1)) hP hE))
    (polyAllF (P := fun c a => allF pairRaw
      (delimit a ++ (delimit (firstFrame c) ++ firstFrame (afterFrame c)))
      (afterFrame (afterFrame c)))
      (polyAllF (P := pairRaw) pPair (polyPack a1 (polyPack (pF f1) (pF (pA f1))))
        (pA (pA f1)))
      (polyPack hP (polyPack hE hN)) hN))
    (polyNodupRaw true hS))
    (polyAllF (P := fun P v => frameLt v P) (polyFrameLt a1 f1) hP hS))
    (polyFrameCountEq hh hS))
    hlen)
    (polyNodupRaw true hX))
    (polyFrameCountEq hK hX))
    (polyAllF (P := fun c j => frameLt j (firstFrame c) &&
      xor (anyF (fun u v => natEqRaw v u) (firstFrame (frameAt j (firstFrame c))) (afterFrame c))
        (anyF (fun u v => natEqRaw v u) (afterFrame (frameAt j (firstFrame c))) (afterFrame c)))
      pCross (polyPack hE hS) hX)

/-! ### Membership -/

-- A certificate within the bounds of `Small` has an encoding quadratic in the length of the
-- encoded instance: its numbers are below `|P|` or `|E|`, both at most that length.
private theorem length_cert_le {x : List Bool} {i : MaxCutUnitDiskGraphsInstance} {q : Cert}
    (hx : bitDecode x = some i) (hq : Small i q) :
    (bitEncode q).length ≤ 20 * (x.length + 1) ^ 2 := by
  obtain ⟨P, E, K⟩ := i
  obtain ⟨c, S, X, N⟩ := q
  obtain ⟨hc, hSl, hSb, hXl, hXb, hNl, hNb⟩ := hq
  dsimp only at hc hSl hSb hXl hXb hNl hNb
  have hPm : P.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have hEm : E.length ≤ x.length :=
    (Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le
      (decode_pair_fields hx).2).trans (length_afterFrame_le x)
  generalize x.length = m at hPm hEm ⊢
  have hsz (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have hnat (l : List ℕ) (b : ℕ) (hb : ∀ a ∈ l, a < b) (hbm : b ≤ m) :
      (bitEncode l).length ≤ l.length * (2 * m + 1) :=
    (MinimumEquivalentDigraph.length_encode_list_le l m fun a ha => by
      rw [BinaryNatEncoding.length_bitEncode]
      have := hsz a
      have := hb a ha
      omega)
  have h₁ : (bitEncode c).length ≤ m := by
    rw [BinaryNatEncoding.length_bitEncode]
    have := hsz c
    omega
  have h₂ := hnat S P.length hSb hPm
  have h₃ := hnat X E.length hXb hEm
  have h₄ := hnat N P.length hNb hPm
  change (delimit (bitEncode c) ++ (delimit (bitEncode S) ++ (delimit (bitEncode X) ++
    bitEncode N))).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₅ : S.length * (2 * m + 1) ≤ m * (2 * m + 1) := Nat.mul_le_mul_right _ (by omega)
  have h₆ : X.length * (2 * m + 1) ≤ m * (2 * m + 1) := Nat.mul_le_mul_right _ (by omega)
  have h₇ : N.length * (2 * m + 1) ≤ m * (2 * m + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **MAXIMUM BISECTION on unit disk graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maxBisectionUnitDisk_mem_NP :
    maxBisectionUnitDiskDec ∈ Cslib.Complexity.NP := by
  -- The check: the instance and the certificate decode, and the raw check passes.
  let check : List Bool × List Bool → Bool := fun q =>
    (bitDecode (α := MaxCutUnitDiskGraphsInstance) q.1).isSome &&
      (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2
  have hcheck : IsPolyTime check := by
    have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have hr := polyDecodable_prod hp polyDecodable_nat
    have hI : PolyDecodable MaxCutUnitDiskGraphsInstance :=
      polyDecodable_prod (polyDecodable_list (polyDecodable_prod hr hr))
        (polyDecodable_prod (polyDecodable_list hp) polyDecodable_nat)
    have hl := polyDecodable_list polyDecodable_nat
    have hQ : PolyDecodable Cert :=
      polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl (polyDecodable_prod hl hl))
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hc : IsPolyTime fun s =>
        checkRaw (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (firstFrame s))
          (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (afterFrame s)) := by
      simpa [Function.comp_def] using (polyPack hx hw).comp polyCheckRaw
    refine polyFromRaw (combine Bool.and (combine Bool.and (hI _ hx) (hQ _ hw)) hc) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, check]
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, check, hcheck, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutUnitDiskGraphsInstance) x with
  | none => simp [maxBisectionUnitDiskDec, hx, check]
  | some i =>
    simp only [maxBisectionUnitDiskDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨q, hv, hs⟩ := valid_of_feasible hw hf
      refine ⟨bitEncode q, by simpa using length_cert_le hx hs, ?_⟩
      simp only [check, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkRaw_eq hx (bitDecode_bitEncode q)).mpr hv
    · rintro ⟨w, -, hv⟩
      cases hq : bitDecode (α := Cert) w with
      | none => simp [check, hq] at hv
      | some q =>
        simp only [check, hx, hq, Option.isSome_some, Bool.true_and] at hv
        exact sound_of_valid ((checkRaw_eq hx hq).mp hv)

end MetaMathlibExt.Complexity.NPComplete.MaxBisectionUnitDisk
