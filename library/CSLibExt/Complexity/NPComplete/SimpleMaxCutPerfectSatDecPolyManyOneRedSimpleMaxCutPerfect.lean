/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutPerfectDefs
public import MathlibExt.Combinatorics.SimpleGraph.Splittance
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Card

/-!
# SAT reduces to SIMPLE MAX CUT on perfect graphs

The reduction uses INDEPENDENT-SET. The input vertices and an anchor form a clique.
Independent auxiliary vertices adjust each pair's cut contribution so that selecting
both endpoints of an input edge costs two crossing edges. The output uses the canonical
edge-list encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutPerfect

open MaxCut (MaxCutInstance MaxCutFeasible)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)
open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

private abbrev Edge := ℕ × ℕ
private abbrev PairBit := Edge × Bool

-- The anchor is 0, source vertex i is i+1, and n+1 is a leaf of the anchor.
private def anchorEdges (n : ℕ) : List Edge :=
  (0, n + 1) :: (List.range n).map fun i => (0, i + 1)

-- The first edge is in the clique. The remaining edges form either two paths to
-- the anchor or a path between the endpoints and two leaves of the anchor.
private def pairEdges (p : PairBit) (v : ℕ) : List Edge :=
  let i := p.1.1 + 1
  let j := p.1.2 + 1
  if p.2 then [(i, j), (0, v), (i, v), (0, v + 1), (j, v + 1)]
  else [(i, j), (i, v), (j, v), (0, v + 1), (0, v + 2)]

private def blocks : ℕ → List PairBit → List Edge
  | _, [] => []
  | v, p :: ps => pairEdges p v ++ blocks (v + 3) ps

private def instanceOf (k n : ℕ) (ps : List PairBit) : MaxCutInstance :=
  (n + 2 + 3 * ps.length, anchorEdges n ++ blocks (n + 2) ps, 1 + k + 4 * ps.length)

private def crosses (a : ℕ → Bool) (e : Edge) : Bool := a e.1 != a e.2

private def score (a : ℕ → Bool) (es : List Edge) : ℕ := es.countP (crosses a)

private def badPair (a : ℕ → Bool) (p : PairBit) : Bool :=
  p.2 && a (p.1.1 + 1) && a (p.1.2 + 1)

private theorem pairEdges_bound (a : ℕ → Bool) (ha : a 0 = false) (p : PairBit) (v : ℕ) :
    score a (pairEdges p v) + 2 * (badPair a p).toNat ≤ 4 := by
  rcases p with ⟨⟨i, j⟩, b⟩
  cases b <;> cases hi : a (i + 1) <;> cases hj : a (j + 1) <;>
    cases hv : a v <;> cases hv' : a (v + 1) <;> cases hv'' : a (v + 2) <;>
    simp [pairEdges, score, crosses, badPair, ha, hi, hj, hv, hv', hv'']

private theorem pairEdges_score (a : ℕ → Bool) (ha : a 0 = false) (p : PairBit) (v : ℕ)
    (hv : a v = !a (p.1.1 + 1))
    (hv' : a (v + 1) = if p.2 then !a (p.1.2 + 1) else true)
    (hv'' : a (v + 2) = true) :
    score a (pairEdges p v) + 2 * (badPair a p).toNat = 4 := by
  rcases p with ⟨⟨i, j⟩, b⟩
  cases b <;> cases hi : a (i + 1) <;> cases hj : a (j + 1) <;>
    simp_all [pairEdges, score, crosses, badPair]

private theorem blocks_bound (a : ℕ → Bool) (ha : a 0 = false) (v : ℕ) (ps : List PairBit) :
    score a (blocks v ps) + 2 * ps.countP (badPair a) ≤ 4 * ps.length := by
  induction ps generalizing v with
  | nil => simp [blocks, score]
  | cons p ps ih =>
    have hp := pairEdges_bound a ha p v
    have hs := ih (v + 3)
    cases hb : badPair a p <;>
      simp only [blocks, score, List.countP_append, List.length_cons, List.countP_cons, hb,
        Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte] at * <;> omega

private theorem blocks_score (a : ℕ → Bool) (ha : a 0 = false) (v : ℕ) (ps : List PairBit)
    (h : ∀ (t : ℕ) (ht : t < ps.length),
      let p := ps[t]
      let w := v + 3 * t
      a w = !a (p.1.1 + 1) ∧
        a (w + 1) = (if p.2 then !a (p.1.2 + 1) else true) ∧ a (w + 2) = true) :
    score a (blocks v ps) + 2 * ps.countP (badPair a) = 4 * ps.length := by
  induction ps generalizing v with
  | nil => simp [blocks, score]
  | cons p ps ih =>
    obtain ⟨h₁, h₂, h₃⟩ := h 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at h₁ h₂ h₃
    have hp := pairEdges_score a ha p v h₁ h₂ h₃
    have hs := ih (v + 3) fun t ht => by
      have he : v + 3 * (t + 1) = v + 3 + 3 * t := by omega
      have hx := h (t + 1) (by simpa using ht)
      dsimp only at hx
      simpa only [List.getElem_cons_succ, he] using hx
    cases hb : badPair a p <;>
      simp only [blocks, score, List.countP_append, List.length_cons, List.countP_cons, hb,
        Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte] at * <;> omega

private def selected (n : ℕ) (a : ℕ → Bool) : Finset ℕ :=
  (Finset.range n).filter fun i => a (i + 1)

private theorem anchorEdges_score (n : ℕ) (a : ℕ → Bool) (ha : a 0 = false) :
    score a (anchorEdges n) = (a (n + 1)).toNat + (selected n a).card := by
  have count (m : ℕ) : (List.range m).countP (fun i => a (i + 1)) = (selected m a).card := by
    induction m with
    | zero => simp [selected]
    | succ m ih =>
      rw [List.range_succ, List.countP_append, ih]
      cases hm : a (m + 1) <;>
        simp [selected, Finset.range_add_one, Finset.filter_insert, hm]
  cases hl : a (n + 1) <;>
    simp [anchorEdges, score, List.countP_map, crosses, ha, hl,
      Function.comp_def, count, Nat.add_comm]

private theorem feasible_iff_score (i : MaxCutInstance) (hw : MaxCut.WellFormed i) :
    MaxCutFeasible i ↔ ∃ a : ℕ → Bool, a 0 = false ∧ i.2.2 ≤ score a i.2.1 := by
  constructor
  · rintro ⟨S, _, cut, hsub, hlen, hc⟩
    let a : ℕ → Bool := fun v => decide (v ∈ S) != decide (0 ∈ S)
    have hp (e : Edge) (he : e ∈ cut) : crosses a e = true := by
      rcases hc e he with h | h <;> cases h₀ : decide (0 ∈ S) <;>
        simp [crosses, a, h₀, h.1, h.2]
    have hf := hsub.filter (crosses a)
    rw [List.filter_eq_self.mpr hp] at hf
    exact ⟨a, by simp [a], hlen.trans (by simpa [score, List.countP_eq_length_filter]
      using hf.length_le)⟩
  · rintro ⟨a, _, h⟩
    let S := (Finset.range i.1).filter fun v => a v
    refine ⟨S, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
      i.2.1.filter (crosses a), List.filter_sublist, ?_, ?_⟩
    · simpa [score, List.countP_eq_length_filter] using h
    · intro e he
      obtain ⟨he, hc⟩ := List.mem_filter.mp he
      obtain ⟨hu, hv, _, _⟩ := hw.2 e he
      cases h₁ : a e.1 <;> cases h₂ : a e.2 <;>
        simp_all [S, crosses, Finset.mem_range]

private def coreEdge (p : PairBit) : Edge := (p.1.1 + 1, p.1.2 + 1)

private def Extra (n v m : ℕ) (e : Edge) : Prop := e.1 ≤ n ∧ v ≤ e.2 ∧ e.2 < m

private theorem pair_shape {n v : ℕ} (p : PairBit) (hi : p.1.1 < p.1.2)
    (hj : p.1.2 < n) (hv : n < v) :
    (pairEdges p v).Nodup ∧ coreEdge p ∈ pairEdges p v ∧
      ∀ e ∈ pairEdges p v, e = coreEdge p ∨ Extra n v (v + 3) e := by
  rcases p with ⟨⟨i, j⟩, b⟩
  dsimp at hi hj
  cases b <;> constructor
  all_goals first
    | simp [pairEdges, Prod.ext_iff]; omega
    | refine ⟨by simp [coreEdge, pairEdges], ?_⟩
      rintro e he
      simp only [pairEdges, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [coreEdge, Extra] <;> omega

private structure BlockShape (n v : ℕ) (ps : List PairBit) : Prop where
  nodup : (blocks v ps).Nodup
  contains : ∀ p ∈ ps, coreEdge p ∈ blocks v ps
  shape : ∀ e ∈ blocks v ps, e ∈ ps.map coreEdge ∨ Extra n v (v + 3 * ps.length) e

private theorem blockShape {n : ℕ} (ps : List PairBit) (hd : (ps.map coreEdge).Nodup)
    (hb : ∀ p ∈ ps, p.1.1 < p.1.2 ∧ p.1.2 < n) (v : ℕ) (hv : n < v) :
    BlockShape n v ps := by
  induction ps generalizing v with
  | nil => exact ⟨.nil, by simp, by simp [blocks]⟩
  | cons p ps ih =>
    obtain ⟨hnew, hd⟩ := List.nodup_cons.mp hd
    obtain ⟨hi, hj⟩ := hb p (by simp)
    have tail := ih hd (fun q hq => hb q (by simp [hq])) (v + 3) (by omega)
    obtain ⟨hn, hc, hs⟩ := pair_shape p hi hj hv
    have low (e : Edge) (he : e ∈ ps.map coreEdge) : e.2 ≤ n := by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      exact (hb q (by simp [hq])).2
    refine ⟨List.nodup_append.mpr ⟨hn, tail.nodup, ?_⟩, ?_, ?_⟩
    · rintro e he _ he' rfl
      rcases hs e he with rfl | h <;> rcases tail.shape _ he' with hm | hh
      · exact hnew hm
      · simp only [Extra, coreEdge] at hh
        omega
      · have := low _ hm
        exact (not_lt_of_ge this) (hv.trans_le h.2.1)
      · exact h.2.2.not_ge hh.2.1
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_append_left _ hc
      · exact List.mem_append_right _ (tail.contains _ hq)
    · intro e he
      rcases List.mem_append.mp he with hl | hr
      · rcases hs e hl with rfl | h
        · exact Or.inl (by simp)
        · exact Or.inr ⟨h.1, h.2.1, by simp only [List.length_cons]; have := h.2.2; omega⟩
      · rcases tail.shape e hr with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · obtain ⟨h₁, h₂, h₃⟩ := h
          exact Or.inr ⟨h₁, by omega, by simp only [List.length_cons]; omega⟩

private theorem anchor_mem (n : ℕ) (e : Edge) :
    e ∈ anchorEdges n ↔ e.1 = 0 ∧ 0 < e.2 ∧ e.2 ≤ n + 1 := by
  rcases e with ⟨u, v⟩
  simp only [anchorEdges, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨i, hi, _, _⟩) <;> simp_all; omega
  · rintro ⟨rfl, hv, hn⟩
    by_cases h : v = n + 1
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨v - 1, by omega, rfl, by omega⟩

private theorem target_wf_and_split (n k : ℕ) (bs : List Bool) (hl : bs.length = (pairs n).length) :
    let i := instanceOf k n ((pairs n).zip bs)
    WellFormed i ∧ (edgeGraph i.1 i.2.1).splittance = 0 := by
  let ps := (pairs n).zip bs
  let inst := instanceOf k n ps
  have keys : ps.map Prod.fst = pairs n := List.map_fst_zip hl.ge
  have hb (p : PairBit) (hp : p ∈ ps) : p.1.1 < p.1.2 ∧ p.1.2 < n :=
    mem_pairs.mp (List.of_mem_zip hp).1
  let shift : Edge → Edge := fun e => (e.1 + 1, e.2 + 1)
  have eqmap : ps.map coreEdge = (pairs n).map shift := by
    rw [← keys, List.map_map]; rfl
  have hd : (ps.map coreEdge).Nodup := by
    rw [eqmap]
    exact (pairs_nodup n).map (fun e f h => by simpa [shift, Prod.ext_iff] using h)
  have shape := blockShape ps hd hb (n + 2) (by omega)
  have ends (e : Edge) (he : e ∈ blocks (n + 2) ps) :
      e.1 ≤ n ∧ e.1 < e.2 ∧ e.2 < inst.1 ∧ (0 < e.1 ∨ n + 2 ≤ e.2) := by
    rcases shape.shape _ he with hl | ⟨h₁, h₂, h₃⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      obtain ⟨hi, hj⟩ := hb _ hp
      simp only [coreEdge, inst, instanceOf]
      omega
    · exact ⟨h₁, by omega, h₃, Or.inr h₂⟩
  have edge (e : Edge) (he : e ∈ inst.2.1) :
      e.1 ≤ n ∧ e.1 < e.2 ∧ e.2 < inst.1 := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨h₁, h₂, h₃⟩ := (anchor_mem _ _).mp he
      simp only [inst, instanceOf]; omega
    · exact ⟨(ends _ he).1, (ends _ he).2.1, (ends _ he).2.2.1⟩
  have wf : MaxCut.WellFormed inst := by
    constructor
    · refine List.nodup_append.mpr ⟨?_, shape.nodup, ?_⟩
      · simp [anchorEdges, List.nodup_map_iff_inj_on, List.nodup_range]
      · rintro e ha _ he rfl
        obtain ⟨ha, -, hle⟩ := (anchor_mem _ _).mp ha
        rcases (ends e he).2.2.2 with h | h <;> omega
    · intro e he
      obtain ⟨-, h, h'⟩ := edge _ he
      exact ⟨h.trans h', h', h.ne, fun hr => h.not_gt (edge _ hr).2.1⟩
  suffices hs : (edgeGraph inst.1 inst.2.1).splittance = 0 from
    ⟨⟨wf, SimpleGraph.isPerfect_of_splittance_eq_zero _ hs,
      by change 0 < 1 + k + 4 * ps.length; omega⟩, hs⟩
  apply (SimpleGraph.splittance_eq_zero_iff _).mpr
  have between {u v : ℕ} (huv : u < v) (hv : v ≤ n) : (u, v) ∈ inst.2.1 := by
    cases u with
    | zero => exact List.mem_append_left _ ((anchor_mem _ _).mpr ⟨rfl, huv, by omega⟩)
    | succ u =>
      cases v with
      | zero => omega
      | succ v =>
        have hm : (u, v) ∈ ps.map Prod.fst := by
          rw [keys]; exact mem_pairs.mpr ⟨by omega, by omega⟩
        obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
        exact List.mem_append_right _ (by simpa [coreEdge, he] using shape.contains p hp)
  refine ⟨{v | v.val ≤ n}, ?_, ?_⟩
  · intro x hx y hy hxy
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    refine ⟨hxy, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
    · exact Or.inl (between h hy)
    · exact Or.inr (between h hx)
  · intro x hx y hy _ ha
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp ha).2 with h | h
    · exact hx (edge _ h).1
    · exact hy (edge _ h).1

private theorem target_wf (n k : ℕ) (bs : List Bool) (hl : bs.length = (pairs n).length) :
    WellFormed (instanceOf k n ((pairs n).zip bs)) :=
  (target_wf_and_split n k bs hl).1

private def Witness (n k : ℕ) (ps : List PairBit) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card = k ∧
    ∀ p ∈ ps, p.2 = true → p.1.1 ∈ S → p.1.2 ∉ S

private theorem witness_iff (n k : ℕ) (bs : List Bool) (hl : bs.length = (pairs n).length) :
    Witness n k ((pairs n).zip bs) ↔ indSetDec (encodeKG k n bs) = true := by
  rw [indSetDec, kgDec_encodeKG_eq_true, and_iff_right hl, KGVerify.indep_iff]
  let test (S : Finset ℕ) (e : Edge) (b : Bool) :=
    KGVerify.Mode.ok .indep b (decide (e.1 ∈ S)) (decide (e.2 ∈ S))
  have ok (S : Finset ℕ) :
      (∀ p ∈ (pairs n).zip bs, p.2 = true → p.1.1 ∈ S → p.1.2 ∉ S) ↔
        ∀ i j, i < j → j < n → test S (i, j) (adjBits n bs i j) = true := by
    rw [← KGVerify.all_zip_pairs hl, List.all_eq_true]
    apply forall_congr' fun p => forall_congr' fun _ => ?_
    cases p.2 <;> simp [test, KGVerify.Mode.ok]; tauto
  constructor
  · rintro ⟨S, hS, hk, hp⟩
    let F := S.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    refine ⟨F, ?_, fun i j hij => ?_⟩
    · have hr : ∀ a ∈ S, a ∈ Set.range (Fin.val : Fin n → ℕ) := fun a ha =>
        ⟨⟨a, Finset.mem_range.mp (hS ha)⟩, rfl⟩
      rw [Finset.card_preimage, Finset.filter_true_of_mem hr, hk]
    · simpa [F, test] using (ok S).mp hp i j hij j.isLt
  · rintro ⟨F, hk, hf⟩
    let S := F.image Fin.val
    refine ⟨S, ?_, (Finset.card_image_of_injective F Fin.val_injective).trans hk, (ok S).mpr ?_⟩
    · intro v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr w.isLt
    · intro i j hij hj
      let u : Fin n := ⟨i, hij.trans hj⟩
      let v : Fin n := ⟨j, hj⟩
      have mem (x : Fin n) : x.val ∈ S ↔ x ∈ F := by simp [S, Fin.val_inj]
      simpa only [test, ← mem] using hf u v hij

private theorem witness_of_score (k n : ℕ) (ps : List PairBit) (a : ℕ → Bool)
    (ha : a 0 = false) (h : (instanceOf k n ps).2.2 ≤ score a (instanceOf k n ps).2.1) :
    Witness n k ps := by
  let A := selected n a
  let D := ((ps.filter (badPair a)).map fun p => p.1.1).toFinset
  have hd : D.card ≤ ps.countP (badPair a) := by
    simpa [D, List.countP_eq_length_filter] using
      List.toFinset_card_le ((ps.filter (badPair a)).map fun p => p.1.1)
  have hs := blocks_bound a ha (n + 2) ps
  change 1 + k + 4 * ps.length ≤
    (anchorEdges n ++ blocks (n + 2) ps).countP (crosses a) at h
  rw [List.countP_append] at h
  change _ ≤ score a (anchorEdges n) + score a (blocks (n + 2) ps) at h
  rw [anchorEdges_score n a ha] at h
  change _ ≤ _ + A.card + _ at h
  have hcap := Finset.le_card_sdiff D A
  have hbit : (a (n + 1)).toNat ≤ 1 := by cases a (n + 1) <;> decide
  obtain ⟨S, sub, hc⟩ := Finset.exists_subset_card_eq (show k ≤ (A \ D).card by omega)
  have mem {v} (hv : v ∈ S) : v ∈ A ∧ v ∉ D := Finset.mem_sdiff.mp (sub hv)
  refine ⟨S, fun v hv => (Finset.mem_filter.mp (mem hv).1).1, hc, ?_⟩
  intro p hp hbit hi hj
  have h₁ := (Finset.mem_filter.mp (mem hi).1).2
  have h₂ := (Finset.mem_filter.mp (mem hj).1).2
  exact (mem hi).2 (List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨p, List.mem_filter.mpr ⟨hp, by simp [badPair, hbit, h₁, h₂]⟩, rfl⟩))

private theorem attained (k n : ℕ) (ps : List PairBit) (hb : ∀ p ∈ ps, p.1.1 < n ∧ p.1.2 < n)
    (h : Witness n k ps) :
    ∃ a : ℕ → Bool, a 0 = false ∧ (instanceOf k n ps).2.2 ≤ score a (instanceOf k n ps).2.1 := by
  obtain ⟨S, hS, hk, hind⟩ := h
  let a (u : ℕ) : Bool :=
    if u = 0 then false else if u ≤ n then decide (u - 1 ∈ S)
    else if u = n + 1 then true else
      let t := u - (n + 2)
      let p := ps.getD (t / 3) ((0, 0), false)
      if t % 3 = 0 then decide (p.1.1 ∉ S)
      else if t % 3 = 1 ∧ p.2 then decide (p.1.2 ∉ S) else true
  have hzero : a 0 = false := by simp [a]
  have leaf : a (n + 1) = true := by simp [a]
  have orig (i : ℕ) (hi : i < n) : a (i + 1) = decide (i ∈ S) := by
    simp [a, Nat.succ_le_of_lt hi]
  have hsel : selected n a = S := by
    ext i
    simp only [selected, Finset.mem_filter, Finset.mem_range]
    by_cases hi : i < n
    · simp [orig i hi, hi]
    · exact iff_of_false (fun h => hi h.1) (fun h => hi (Finset.mem_range.mp (hS h)))
  have count : ps.countP (badPair a) = 0 := by
    apply List.countP_eq_zero.mpr
    intro p hp
    obtain ⟨hi, hj⟩ := hb p hp
    simp only [badPair, orig _ hi, orig _ hj, Bool.and_eq_true, decide_eq_true_eq, not_and]
    exact fun h => hind _ hp h.1 h.2
  have hs := blocks_score a hzero (n + 2) ps (fun t ht => by
    have hp := hb _ (List.getElem_mem (l := ps) ht)
    have aux (r : ℕ) (hr : r < 3) :
        a (n + 2 + 3 * t + r) =
          (if r = 0 then decide (ps[t].1.1 ∉ S)
           else if r = 1 ∧ ps[t].2 then decide (ps[t].1.2 ∉ S) else true) := by
      have he : n + 2 + 3 * t + r - (n + 2) = 3 * t + r := by omega
      simp only [a, show n + 2 + 3 * t + r ≠ 0 by omega, ↓reduceIte,
        show ¬n + 2 + 3 * t + r ≤ n by omega, show n + 2 + 3 * t + r ≠ n + 1 by omega,
        he, show (3 * t + r) / 3 = t by omega, show (3 * t + r) % 3 = r by omega,
        List.getD_eq_getElem _ _ ht]
    simpa [orig _ hp.1, orig _ hp.2, decide_not] using
      And.intro (aux 0 (by decide)) (And.intro (aux 1 (by decide)) (aux 2 (by decide))))
  refine ⟨a, hzero, ?_⟩
  change _ ≤ (anchorEdges n ++ blocks (n + 2) ps).countP (crosses a)
  rw [List.countP_append]
  change 1 + k + 4 * ps.length ≤ score a (anchorEdges n) + score a (blocks (n + 2) ps)
  rw [anchorEdges_score _ _ hzero, leaf, hsel, hk]
  rw [count] at hs
  change 1 + k + 4 * ps.length ≤ 1 + k + score a (blocks (n + 2) ps)
  omega

private theorem encoded_correct (k n : ℕ) (bs : List Bool) (hl : bs.length = (pairs n).length) :
    indSetDec (encodeKG k n bs) =
      simpleMaxCutPerfectDec (bitEncode (instanceOf k n ((pairs n).zip bs))) := by
  classical
  let ps := (pairs n).zip bs
  have hw := target_wf n k bs hl
  rw [Bool.eq_iff_iff, simpleMaxCutPerfectDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right hw, feasible_iff_score _ hw.1, ← witness_iff n k bs hl]
  refine ⟨attained k n ps ?_, fun ⟨a, ha, h⟩ => witness_of_score k n ps a ha h⟩
  intro p hp
  obtain ⟨hi, hj⟩ := mem_pairs.mp (List.of_mem_zip hp).1
  exact ⟨hi.trans hj, hj⟩

open MetaMathlibExt Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst polyLengthLe polyEncode)
open Cslib.Complexity.DensestKSubgraph.Internal

private abbrev Word := List Bool

-- Assemble blocks by counting down the first frame. A polynomial number of padding bits
-- pays for each emitted block, so iteration never increases the total state length.
private theorem writeRange {c : Word → Word} {f : Word → ℕ → Word} (hc : IsPolyTime c)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (c x).length).flatMap (f x) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let pad := Polynomial.C 2 * Polynomial.X * q
  let pack (u x : Word) := delimit u ++ x
  let state (u x out : Word) := pack (pack u x) (pack out
    (List.replicate (pad.eval (pack u x).length) false))
  let rest (s : Word) := pack (firstFrame (firstFrame s)).tail (afterFrame (firstFrame s))
  let build (s : Word) := pack (rest s)
    (pack (f (afterFrame (rest s)) (firstFrame (rest s)).length ++ firstFrame (afterFrame s))
      (List.replicate (pad.eval (rest s).length) false))
  let tick (s : Word) :=
    if (firstFrame (firstFrame s)).isEmpty then s else if (build s).length ≤ s.length then build s
    else s
  have hid : IsPolyTime (id : Word → Word) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hr : IsPolyTime rest := polyPack ((polyFirstFrame.comp polyFirstFrame).comp polyTail)
    (polyFirstFrame.comp polyAfterFrame)
  have hout := polyAfterFrame.comp polyFirstFrame
  have hw : IsPolyTime build := polyPack hr
    (polyPack (polyAppend (hr.comp hf) hout) (hr.comp (polySize pad)))
  have step : IsPolyTime tick := by
    simpa only [tick, Function.comp_def, decide_eq_true_eq, id_eq] using
      polyIte ((polyFirstFrame.comp polyFirstFrame).comp polyIsEmpty) hid
        (polyIte ((polyPair hid hw).comp polyLengthLe) hw hid)
  have run (u x out : Word) (t : ℕ) (ht : u.length ≤ t) :
      firstFrame (afterFrame (tick^[t] (state u x out))) =
        (List.range u.length).flatMap (f x) ++ out := by
    induction u generalizing out t with
    | nil =>
      have stop : tick (state [] x out) = state [] x out := by simp [tick, state, pack]
      rw [Function.iterate_fixed stop]
      simp [state, pack]
    | cons b u ih =>
      cases t with
      | zero => simp at ht
      | succ t =>
        let m := (pack u x).length
        have hm : (pack (b :: u) x).length = m + 2 := by simp [m, pack, length_delimit]; omega
        have hcost : (f x u.length).length ≤ q.eval m := by
          simpa [m, pack] using hq (pack u x)
        have hmono := TM2Composition.eval_mono q (Nat.le_add_right m 2)
        have hmore := Nat.mul_le_mul_left (2 * m) hmono
        have sz : (state u x (f x u.length ++ out)).length ≤ (state (b :: u) x out).length := by
          have size (s y : Word) : (state s x y).length =
              2 * (pack s x).length + 1 + (2 * y.length + 1 + pad.eval (pack s x).length) := by
            simp [state, pack, length_delimit]
          rw [size, size, hm]
          change 2 * m + 1 + (2 * (f x u.length ++ out).length + 1 + pad.eval m) ≤ _
          simp only [List.length_append, pad, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          nlinarith
        have next : tick (state (b :: u) x out) = state u x (f x u.length ++ out) := by
          have val : build (state (b :: u) x out) = state u x (f x u.length ++ out) := by
            simp only [build, rest, state, pack, firstFrame_delimit, afterFrame_delimit,
              List.tail_cons]
          have nonempty : (firstFrame (firstFrame (state (b :: u) x out))).isEmpty = false := by
            simp [state, pack]
          dsimp only [tick]
          rw [nonempty, ite_eq_right Bool.false_ne_true, val, ite_eq_left sz]
        rw [Function.iterate_succ_apply, next, ih _ t (by simpa using ht)]
        simp [List.range_succ, List.append_assoc]
  have bound (s : Word) : (bitEncode (tick s)).length ≤ (bitEncode s).length + 0 := by
    simp only [length_bitEncode_bits, tick]
    split_ifs <;> omega
  have ctx := polyPack hc hid
  have init : IsPolyTime fun x => state (c x) x [] :=
    polyPack ctx (polyPack (polyConst []) (ctx.comp (polySize pad)))
  convert (init.comp (step.iterate 0 bound)).comp hout using 2 with x
  symm
  simp only [Function.comp_apply]
  simpa only [List.append_nil] using run (c x) x [] ((bitEncode (state (c x) x [])).length + 1)
    (by simp [state, pack, length_bitEncode_bits, length_delimit]; omega)

private def unaryPart (front : Bool) : Word → Word := scan
  (fun (reading : Bool) b => (reading && b,
    if (if front then reading && b else !reading) then [b] else [])) (fun _ => []) true

private theorem unaryPart_spec (front : Bool) (m : ℕ) (w : Word) :
    unaryPart front (List.replicate m true ++ false :: w) =
      if front then List.replicate m true else w := by
  have tail (v : Word) : scan (fun (q : Bool) b => (q && b,
      if (if front then q && b else !q) then [b] else [])) (fun _ => []) false v =
      if front then [] else v := by
    induction v with
    | nil => cases front <;> rfl
    | cons b v ih => cases front <;> simp_all [scan]
  induction m with
  | zero => cases front <;> simp_all [unaryPart, scan]
  | succ m ih => cases front <;> simpa [unaryPart, List.replicate_succ, scan] using ih

private abbrev vertexCounter (x : Word) := unaryPart true (unaryPart false x)

private abbrev maskBits (x : Word) := unaryPart false (unaryPart false x)

private def allOnes : Word → Word := scan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) ()

private theorem allOnes_spec (w : Word) : allOnes w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [allOnes, scan, List.replicate_succ] using ih

private def pairTable (x : Word) : Word :=
  firstFrame (afterFrame (CliqueCorrect.cliqueToDensest
    ([false] ++ (vertexCounter x ++ ([false] ++ allOnes (maskBits x))))))

private theorem pairTable_spec (k n : ℕ) (bs : Word) (hl : bs.length = (pairs n).length) :
    pairTable (encodeKG k n bs) = bitEncode (pairs n) := by
  have marked (es : List Edge) : markedEdges es (List.replicate es.length true) = es := by
    induction es with
    | nil => rfl
    | cons e es ih => simpa [markedEdges, List.replicate_succ] using ih
  simp only [pairTable, vertexCounter, maskBits, encodeKG, unaryPart_spec, Bool.false_eq_true,
    ↓reduceIte, allOnes_spec, hl]
  change firstFrame (afterFrame (CliqueCorrect.cliqueToDensest
    (encodeKG 0 n (List.replicate (pairs n).length true)))) = _
  simp only [CliqueCorrect.cliqueToDensest, decodeKG_encodeKG, List.length_replicate, ↓reduceIte,
    CliqueCorrect.edgesOfBits, marked]
  change firstFrame (afterFrame (delimit _ ++ (delimit _ ++ _))) = _
  simp

private theorem readFrame {α : Type} [BitstringEncoding α] (xs : List α) (i : ℕ)
    (hi : i < xs.length) : frameAt (encodeNat i) (bitEncode xs) = bitEncode xs[i] := by
  change (match undelimitBlocks (((xs.map bitEncode).map delimit).flatten) with
    | some ps => ps.getD (decodeNat (encodeNat i)) []
    | none => []) = _
  rw [undelimitBlocks_flatten_delimit]
  simp only [decode_encodeNat]
  rw [List.getD_eq_getElem (xs.map bitEncode) [] (show i < (xs.map bitEncode).length by simpa),
    List.getElem_map]

private def entry (x : Word) (i : ℕ) : PairBit :=
  let e := frameAt (encodeNat i) (pairTable x)
  ((decodeNat (firstFrame e), decodeNat (afterFrame e)),
    (frameAt (encodeNat i) (bitEncode (maskBits x))).headD false)

private theorem entry_spec (k n : ℕ) (bs : Word) (hl : bs.length = (pairs n).length)
    (i : ℕ) (hi : i < ((pairs n).zip bs).length) :
    entry (encodeKG k n bs) i = ((pairs n).zip bs)[i] := by
  have hi' : i < bs.length := by simpa [hl] using hi
  unfold entry
  rw [pairTable_spec k n bs hl, readFrame _ _ (hi'.trans_eq hl)]
  simp only [maskBits, encodeKG, unaryPart_spec, Bool.false_eq_true, ↓reduceIte,
    readFrame _ _ hi', List.getElem_zip]
  obtain ⟨a, b⟩ := (pairs n)[i]
  change ((decodeNat (firstFrame (delimit (encodeNat a) ++ encodeNat b)),
    decodeNat (afterFrame (delimit (encodeNat a) ++ encodeNat b))), [bs[i]].headD false) = _
  simp [decode_encodeNat]

private abbrev nVertices (x : Word) := (vertexCounter x).length

private def graphCode (x : Word) : Word :=
  let n := nVertices x
  let k := (unaryPart true x).length
  let m := (maskBits x).length
  let es := (List.range m).flatMap fun i => pairEdges (entry x i) (n + 2 + 3 * i)
  bitEncode ((n + 2 + 3 * m, anchorEdges n ++ es, 1 + k + 4 * m) : MaxCutInstance)

private theorem graphCode_spec (k n : ℕ) (bs : Word) (hl : bs.length = (pairs n).length) :
    graphCode (encodeKG k n bs) = bitEncode (instanceOf k n ((pairs n).zip bs)) := by
  have walk (ps : List PairBit) (v : ℕ) (g : ℕ → PairBit)
      (h : ∀ i (hi : i < ps.length), g i = ps[i]) :
      (List.range ps.length).flatMap (fun i => pairEdges (g i) (v + 3 * i)) = blocks v ps := by
    induction ps generalizing v g with
    | nil => rfl
    | cons p ps ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, blocks]
      simp only [Nat.mul_zero, Nat.add_zero, h 0 (by simp), List.getElem_cons_zero]
      congr 1
      simpa [Function.comp_def, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
        using ih (v + 3) (fun i => g (i + 1)) (fun i hi => h (i + 1) (by simpa using hi))
  have len : ((pairs n).zip bs).length = bs.length := by simp [hl]
  have he := walk ((pairs n).zip bs) (n + 2) _ (entry_spec k n bs hl)
  rw [len] at he
  unfold graphCode
  simp only [nVertices, vertexCounter, maskBits, encodeKG, unaryPart_spec, Bool.false_eq_true,
    ↓reduceIte, List.length_replicate] at he ⊢
  rw [he]
  simp [instanceOf, len]

private abbrev NumTime (f : Word → ℕ) := IsPolyTime fun x => encodeNat (f x)

-- The Karp converter serializes the unary threshold even on the graph with zero vertices.
private theorem timeLength : NumTime List.length := by
  have input : IsPolyTime (fun x => allOnes x ++ [false, false]) :=
    polyAppend (polyScan _ _ _) (polyConst _)
  have writer := (input.comp CliqueReduction.isPolyTime_cliqueToDensest).comp
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  convert writer using 2 with x
  have key : allOnes x ++ [false, false] = encodeKG x.length 0 [] := by rw [allOnes_spec]; rfl
  simp only [Function.comp_apply, key, CliqueCorrect.cliqueToDensest, decodeKG_encodeKG]
  change encodeNat x.length = firstFrame (afterFrame (afterFrame (delimit _ ++
    (delimit _ ++ (delimit (encodeNat x.length) ++ _)))))
  simp

private theorem timeAdd {a b : Word → ℕ} (ha : NumTime a) (hb : NumTime b) :
    NumTime (fun x => a x + b x) := by
  simpa only [decode_encodeNat] using polyEncodeAdd ha hb

private theorem timeTimes (m : ℕ) {a : Word → ℕ} (ha : NumTime a) :
    NumTime (fun x => m * a x) := by
  simpa only [decode_encodeNat] using polyEncodeMul (polyConst (encodeNat m)) ha

private abbrev EdgeTime (f : Word → List Edge) := IsPolyTime fun x => bitEncode (f x)

private theorem timeCons {u v : Word → ℕ} {es : Word → List Edge} (hu : NumTime u)
    (hv : NumTime v) (he : EdgeTime es) : EdgeTime fun x => (u x, v x) :: es x :=
  polyPack (polyPack hu hv) he

private theorem timeCat {es fs : Word → List Edge} (he : EdgeTime es) (hf : EdgeTime fs) :
    EdgeTime fun x => es x ++ fs x := by
  simpa only [EdgeTime, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_append] using polyAppend he hf

private theorem timeRows {n : Word → Word} {es : Word → ℕ → List Edge} (hn : IsPolyTime n)
    (he : EdgeTime fun s => es (afterFrame s) (firstFrame s).length) :
    EdgeTime fun x => (List.range (n x).length).flatMap (es x) := by
  have h := writeRange (f := fun s i => bitEncode (es s i)) hn he
  simpa only [EdgeTime, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_assoc, Function.comp_def] using h

private theorem timeGraphCode : IsPolyTime graphCode := by
  have ht (b : Bool) : IsPolyTime (unaryPart b) := polyScan _ _ _
  have hn : IsPolyTime vertexCounter := (ht false).comp (ht true)
  have hm : IsPolyTime maskBits := (ht false).comp (ht false)
  have cn : NumTime nVertices := hn.comp timeLength
  have cm : NumTime fun x => (maskBits x).length := hm.comp timeLength
  have ck : NumTime fun x => (unaryPart true x).length := (ht true).comp timeLength
  have c (v : ℕ) : NumTime (fun _ => v) := polyConst _
  have empty : EdgeTime (fun _ => []) := polyConst []
  have tbl : IsPolyTime pairTable :=
    (((polyAppend (polyConst [false]) (polyAppend hn (polyAppend (polyConst [false])
      (hm.comp (polyScan _ _ _))))).comp CliqueReduction.isPolyTime_cliqueToDensest).comp
        polyAfterFrame).comp polyFirstFrame
  have ci : NumTime fun s => (firstFrame s).length := polyFirstFrame.comp timeLength
  have cells := polyFrameAt ci (polyAfterFrame.comp tbl)
  have fieldCode {w : Word → Word} (hw : IsPolyTime w) :
      NumTime (fun x => decodeNat (w x)) := by
    simpa only [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
      using hw.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hi := timeAdd (fieldCode (cells.comp polyFirstFrame)) (c 1)
  have hj := timeAdd (fieldCode (cells.comp polyAfterFrame)) (c 1)
  have flag := polyHead (polyFrameAt ci ((polyAfterFrame.comp hm).comp polyEncode))
  have base := timeAdd cn (c 2)
  have fresh := timeAdd (polyAfterFrame.comp base) (timeTimes 3 ci)
  have next := timeAdd fresh (c 1)
  have last := timeAdd fresh (c 2)
  have hrows : EdgeTime fun x => (List.range (maskBits x).length).flatMap
      (fun i => pairEdges (entry x i) (nVertices x + 2 + 3 * i)) := by
    apply timeRows hm
    convert polyIte flag
      (timeCons hi hj (timeCons (c 0) fresh (timeCons hi fresh
        (timeCons (c 0) next (timeCons hj next empty)))))
      (timeCons hi hj (timeCons hi fresh (timeCons hj fresh
        (timeCons (c 0) next (timeCons (c 0) last empty))))) using 2 with x
    dsimp only [pairEdges, entry, Function.comp_apply]
    split <;> rfl
  have anchors : EdgeTime (fun x => anchorEdges (nVertices x)) := by
    apply timeCons (c 0) (timeAdd cn (c 1))
    have h := timeRows (es := fun _ i => [(0, i + 1)]) hn
      (timeCons (c 0) (timeAdd ci (c 1)) empty)
    have eqn (l : List ℕ) : l.flatMap (fun i => [(0, i + 1)]) = l.map (fun i => (0, i + 1)) := by
      induction l <;> simp_all
    simpa only [eqn] using h
  exact polyPack (timeAdd base (timeTimes 3 cm))
    (polyPack (timeCat anchors hrows) (timeAdd (timeAdd (c 1) ck) (timeTimes 4 cm)))

/-- **Transferring the SAT reduction on split graphs.** Suppose a decision problem `L` agrees
with SIMPLE MAX CUT for perfect graphs on every canonically encoded instance with a well-formed
simple edge list, a positive threshold and a perfect graph of zero splittance (its vertices
split into a clique and an independent set). Then SAT has a polynomial-time many-one reduction
to `L` on all bit strings. -/
public theorem satDec_polyManyOneRed_of_agree_on_split {L : Cslib.Complexity.DecisionProblem}
    (agree : ∀ i : MaxCutInstance, WellFormed i → (edgeGraph i.1 i.2.1).splittance = 0 →
      simpleMaxCutPerfectDec (bitEncode i) = L (bitEncode i)) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec L := by
  let source := flipKG ∘ reduceClique
  refine ⟨graphCode ∘ source, (isPolyTime_reduceClique.comp isPolyTime_flipKG).comp timeGraphCode,
    fun x => ?_⟩
  have hr : ∃ k n bs, source x = encodeKG k n bs ∧ bs.length = (pairs n).length := by
    cases hc : Cslib.CookLevin.decodeCNF x with
    | none =>
      exact ⟨1, 0, [], by simp [source, reduceClique, hc, noKG, flipKG], rfl⟩
    | some φ =>
      exact ⟨φ.length, (occs φ).length, (cliqueBits φ).map not,
        by simp [source, reduceClique, hc, toClique, flipKG], by simp [cliqueBits]⟩
  obtain ⟨k, n, bs, he, hl⟩ := hr
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG]
  change indSetDec (source x) = L (graphCode (source x))
  rw [he, graphCode_spec _ _ _ hl, encoded_correct _ _ _ hl]
  obtain ⟨hw, hs⟩ := target_wf_and_split n k bs hl
  exact agree _ hw hs

/-- **SAT reduces to SIMPLE MAX CUT for perfect graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND16]; Bodlaender and Jansen
(2000); de Figueiredo, de Melo, Sasaki and Silva (2022), Table 1. -/
public theorem satDec_polyManyOneRed_simpleMaxCutPerfect :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutPerfectDec
    := satDec_polyManyOneRed_of_agree_on_split fun _ _ _ => rfl

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutPerfect
