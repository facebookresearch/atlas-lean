/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeightedRadiusZeroOneDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Perm.Basic

/-!
# WEIGHTED RADIUS with lengths zero and one belongs to NP for `K = 1`

Pair the input lengths with a permutation of the edges. A certificate gives this permutation,
a centre and a rank for every vertex. Every noncentre must have a neighbour of smaller rank;
a unit edge may serve only when the smaller rank is below `n` and the larger one is not.
Following predecessors therefore uses at most one unit edge. Conversely, rank a vertex by the
minimum, over walks from the centre, of `n` times the total weight plus the number of steps.
A feasible path has rank below `2n`, so the last step of a minimising walk passes the check.

The verifier uses the GRAPH COLORING check with `n` colours for the simple edge list. It scans
only supplied lists, not the range of a binary number. In a yes-instance every vertex other
than the centre is an edge endpoint, which bounds the size of the rank table.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open WeightedDiameter (WeightedDiameterInstance Graph edgeLength weightedLength)
open WeightedRadiusTrees (WeightedRadiusFeasible)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise gcInst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Pairs := List (ℕ × ℕ)

/-- Colours for the input edge list, edges in length order, centre, and vertex-rank pairs. -/
private abbrev Certificate := Pairs × Pairs × ℕ × Pairs

/-- The edge `e` with length `w` can be used to go from row `s` to row `r`. -/
private def allows (n : ℕ) (r s e : ℕ × ℕ) (w : ℕ) : Bool :=
  (decide (e = (s.1, r.1)) || decide (e = (r.1, s.1))) &&
    (decide (w = 0) || (decide (s.2 < n) && !decide (r.2 < n)))

/-- Find a usable edge by negating a simultaneous universal scan. The enclosing check
also checks the lengths of `D` and `C`, so unequal lengths never certify a solution. -/
private def parent (n : ℕ) (D : Pairs) (C : List ℕ) (r s : ℕ × ℕ) : Bool :=
  decide (s.2 < r.2) && !(decide (D.length = C.length) &&
    (D.zip C).all fun p => !allows n r s p.1 p.2)

private theorem parent_iff {n : ℕ} {D : Pairs} {C : List ℕ} {r s : ℕ × ℕ}
    (hl : D.length = C.length) : parent n D C r s = true ↔
      s.2 < r.2 ∧ ∃ p ∈ D.zip C, (p.1 = (s.1, r.1) ∨ p.1 = (r.1, s.1)) ∧
        (p.2 = 0 ∨ s.2 < n ∧ ¬r.2 < n) := by
  simp only [parent, hl, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.all_eq_false, Bool.not_eq_false, allows, Bool.or_eq_true,
    decide_eq_false_iff_not]

/-- The check on decoded inputs and certificates. -/
private def check (i : WeightedDiameterInstance) (z : Certificate) : Bool :=
  let (n, E, C, K) := i
  let (g, D, c, R) := z
  GraphColoring.Verification.ok n n E g && decide (K = 1) &&
    C.all (fun w => decide (w = 0) || decide (w = 1)) &&
    decide (E.length = D.length) && decide (D.length = C.length) &&
    E.all (fun e => D.any fun f => decide (e = f)) && decide (c < n) &&
    decide (R.length = n) && ascending Prod.fst R (n, 0) &&
    R.all fun r => decide (r.1 = c) || R.any (parent n D C r)

/-! ### Translating between the two orders of the labelled edges -/

private theorem reorder_left {α β : Type} {l l' : List α} {t : List β}
    (hp : l.Perm l') (hl : l'.length = t.length) :
    ∃ u, List.Perm u t ∧ (l.zip u).Perm (l'.zip t) := by
  have h : l.Perm ((l'.zip t).map Prod.fst) := by rwa [List.map_fst_zip hl.le]
  obtain ⟨z, hz, hperm⟩ := (congrFun (congrFun (List.eq_map_comp_perm Prod.fst) l)
    (l'.zip t)).mpr h
  refine ⟨z.map Prod.snd, ?_, ?_⟩
  · simpa only [List.map_snd_zip hl.ge] using hperm.map Prod.snd
  · rw [hz, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
    exact hperm

private theorem reorder_right {E : Pairs} {C L : List ℕ} (hp : C.Perm L)
    (hl : E.length = L.length) : ∃ D, List.Perm D E ∧ (D.zip C).Perm (E.zip L) := by
  obtain ⟨D, hd, hz⟩ := reorder_left hp hl.symm
  exact ⟨D, hd, by simpa only [List.zip_swap] using hz.map Prod.swap⟩

/-- A matching entry of the labelled edge list is the unique match, even up to reversal. -/
private theorem length_of_entry {i : WeightedDiameterInstance} {L : List ℕ}
    (hw : WellFormed i) (hl : i.2.1.length = L.length) {a b : ℕ} {p : (ℕ × ℕ) × ℕ}
    (hp : p ∈ i.2.1.zip L) (he : p.1 = (a, b) ∨ p.1 = (b, a)) :
    edgeLength i L a b = p.2 := by
  have hn : ((i.2.1.zip L).map Prod.fst).Nodup := by
    rw [List.map_fst_zip hl.le]
    exact hw.1.1
  have hmem : ∀ q ∈ i.2.1.zip L, q.1 ∈ i.2.1 := fun q hq => (List.of_mem_zip hq).1
  have hrev := (hw.1.2.1 _ (hmem p hp)).2.2.2
  unfold edgeLength
  cases hf : (i.2.1.zip L).find? (fun q => decide (q.1 = (a, b) ∨ q.1 = (b, a))) with
  | none => exact (List.find?_eq_none.mp hf p hp (decide_eq_true he)).elim
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have hqe := List.find?_some hf
    simp only [decide_eq_true_eq] at hqe
    have hm := hmem q hq
    have heq : p.1 = q.1 := by
      rcases he with h | h <;> rcases hqe with h' | h' <;> rw [h, h']
      all_goals exact (hrev (by rw [h]; exact h' ▸ hm)).elim
    rw [List.inj_on_of_nodup_map hn hp hq heq]
    rfl

private theorem weight_concat {i : WeightedDiameterInstance} (L : List ℕ)
    {c u v : Fin i.1} (p : (Graph i).Walk c u) (h : (Graph i).Adj u v) :
    weightedLength i L (p.concat h) = weightedLength i L p + edgeLength i L u v := by
  simp [weightedLength, SimpleGraph.Walk.darts_concat, List.concat_eq_append]

/-! ### Soundness -/

private theorem check_sound {i : WeightedDiameterInstance} {z : Certificate}
    (h : check i z = true) : WellFormed i ∧ WeightedRadiusFeasible i := by
  obtain ⟨n, E, C, K⟩ := i
  obtain ⟨g, D, c, R⟩ := z
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, rfl⟩, hb⟩, hed⟩, hdc⟩, hsub⟩, hc⟩, hR⟩, ha⟩, hr⟩ := h
  have he := (GraphColoring.Verification.sound hg).1
  have hw : WellFormed (n, E, C, 1) :=
    ⟨⟨he.1, he.2, (hed.trans hdc).symm, Nat.zero_lt_one⟩, hb, rfl⟩
  have hp : E.Perm D := (List.subperm_of_subset he.1 fun e h => by
    obtain ⟨f, hf, rfl⟩ := hsub e h
    exact hf).perm_of_length_le hed.ge
  obtain ⟨L, hl, hz⟩ := reorder_left hp hdc
  let i : WeightedDiameterInstance := (n, E, C, 1)
  let root : Fin n := ⟨c, hc⟩
  obtain ⟨-, hsort, hbound⟩ := ascending_iff.mp ha
  have reach : ∀ k, ∀ r ∈ R, r.2 = k → ∀ hv : r.1 < n,
      ∃ p : (Graph i).Walk root ⟨r.1, hv⟩, weightedLength i L p ≤ 1 ∧
        (k < n → weightedLength i L p = 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rintro ⟨v, d⟩ hrow rfl hv
      rcases hr _ hrow with hroot | ⟨s, hs, hpar⟩
      · change v = c at hroot
        subst v
        exact ⟨.nil, by simp [weightedLength]⟩
      obtain ⟨hlt, p, hpd, hmatch, hcost⟩ := (parent_iff hdc).mp hpar
      obtain ⟨q, hq, hzero⟩ := ih _ hlt s hs rfl (hbound s hs)
      have hpe := hz.mem_iff.mpr hpd
      have hedg := (List.of_mem_zip hpe).1
      have hne := (he.2 _ hedg).2.2.1
      have hadj : (Graph i).Adj ⟨s.1, hbound s hs⟩ ⟨v, hv⟩ := by
        simp only [Graph, i, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
          ne_eq, Fin.mk.injEq]
        rcases hmatch with hm | hm <;> rw [hm] at hedg hne
        · exact ⟨hne, Or.inl hedg⟩
        · exact ⟨Ne.symm hne, Or.inr hedg⟩
      refine ⟨q.concat hadj, ?_⟩
      rw [weight_concat, length_of_entry hw ((hed.trans hdc).trans hl.length_eq.symm) hpe hmatch]
      have hbit := hb _ (List.of_mem_zip hpd).2
      dsimp only at hcost hlt ⊢
      omega
  refine ⟨hw, L, hl, root, fun v => ?_⟩
  have hv : v.val ∈ R.map Prod.fst := mem_of_pairwise hsort (by
    rintro a ha
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp ha
    exact hbound r hr') (by simp [hR]) v.isLt
  obtain ⟨r, hrow, heq⟩ := List.mem_map.mp hv
  obtain ⟨p, hweight, -⟩ := reach _ r hrow rfl (hbound r hrow)
  have hv' : (⟨r.1, hbound r hrow⟩ : Fin n) = v := Fin.ext heq
  rw [← hv']
  refine ⟨p.bypass, p.bypass_isPath, le_trans ?_ hweight⟩
  unfold weightedLength
  exact (p.darts_bypass_sublist_darts.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-! ### Completeness -/

/-- The minimum score is below `2n`. Off the centre, the minimum at the penultimate
vertex plus the cost of the last step is at most the minimum at the given vertex. -/
private theorem ranks {i : WeightedDiameterInstance} {L : List ℕ} {c : Fin i.1}
    (hf : ∀ v, ∃ p : (Graph i).Walk c v, p.IsPath ∧ weightedLength i L p ≤ 1) :
    ∃ d : Fin i.1 → ℕ, (∀ v, d v < 2 * i.1) ∧ ∀ v, v ≠ c →
      ∃ u, (Graph i).Adj u v ∧ d u < d v ∧
        (edgeLength i L u v = 0 ∨ d u < i.1 ∧ ¬d v < i.1) := by
  classical
  let score {v : Fin i.1} (p : (Graph i).Walk c v) := i.1 * weightedLength i L p + p.length
  have hex (v : Fin i.1) : ∃ k, ∃ p : (Graph i).Walk c v, score p = k := by
    obtain ⟨p, -⟩ := hf v
    exact ⟨_, p, rfl⟩
  let d (v : Fin i.1) := Nat.find (hex v)
  have hmin {v} (p : (Graph i).Walk c v) : d v ≤ score p := Nat.find_min' (hex v) ⟨p, rfl⟩
  have hbound (v : Fin i.1) : d v < 2 * i.1 := by
    obtain ⟨p, hp, hw⟩ := hf v
    have hlen := hp.length_lt
    rw [Fintype.card_fin] at hlen
    have hm := Nat.mul_le_mul_left i.1 hw
    apply lt_of_le_of_lt (hmin p)
    unfold score
    omega
  refine ⟨d, hbound, fun v hv => ?_⟩
  obtain ⟨p, hp⟩ := Nat.find_spec (hex v)
  have ha := p.adj_penultimate (fun h => hv h.eq.symm)
  have hs : score (p.dropLast.concat ha) = d v := by rwa [SimpleGraph.Walk.concat_dropLast]
  unfold score at hs
  rw [weight_concat, SimpleGraph.Walk.length_concat, Nat.mul_add] at hs
  have hm := hmin p.dropLast
  unfold score at hm
  refine ⟨p.penultimate, ha, by omega, ?_⟩
  by_cases h : edgeLength i L p.penultimate v = 0
  · exact Or.inl h
  have hle := Nat.mul_le_mul_left i.1 (show 1 ≤ edgeLength i L p.penultimate v by omega)
  have := hbound v
  right
  omega

/-- Coverage by the centre and the endpoints bounds a binary vertex count. -/
private theorem vertex_bound {i : WeightedDiameterInstance} {c : Fin i.1}
    (ha : ∀ v, v ≠ c → ∃ u, (Graph i).Adj u v) : i.1 ≤ 2 * i.2.1.length + 1 := by
  have hsub : List.range i.1 ⊆ c.val :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) := by
    intro a ha'
    have hv := List.mem_range.mp ha'
    by_cases he : a = c.val
    · exact List.mem_cons.mpr (Or.inl he)
    obtain ⟨u, hu⟩ := ha ⟨a, hv⟩ (fun h => he (congrArg Fin.val h))
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hu
    refine List.mem_cons.mpr (Or.inr (List.mem_append.mpr ?_))
    rcases hu.2 with h | h
    · exact Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)
    · exact Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)
  have h := (List.subperm_of_subset List.nodup_range hsub).length_le
  simp only [List.length_range, List.length_cons, List.length_append, List.length_map] at h
  omega

private theorem check_complete {x : List Bool} {i : WeightedDiameterInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : WeightedRadiusFeasible i) :
    ∃ z : Certificate, check i z = true ∧ (bitEncode z).length ≤ 300 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨n, E, C, K⟩ := i
  obtain ⟨L, hl, c, hpaths⟩ := hf
  have hk : K = 1 := hw.2.2
  subst K
  have he : GraphColoring.WellFormed (n, E, n) := ⟨hw.1.1, hw.1.2.1⟩
  have hlen : C.length = E.length := hw.1.2.2.1
  have hel := (hl.length_eq.trans hlen).symm
  obtain ⟨D, hd, hz⟩ := reorder_right hl.symm hel
  have hdc := hd.length_eq.trans hlen.symm
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨g, hg, hgl, hgb⟩ := GraphColoring.Verification.complete he hcol
  obtain ⟨d, hb, hstep⟩ := ranks hpaths
  have hn : n ≤ 2 * E.length + 1 := vertex_bound (c := c) (i := (n, E, C, 1)) fun v hv => by
    obtain ⟨u, h, -⟩ := hstep v hv
    exact ⟨u, h⟩
  let row (a : ℕ) := (a, if h : a < n then d ⟨a, h⟩ else 0)
  let R := (List.range n).map row
  have hrow (v : Fin n) : row v = (v.val, d v) := by simp [row]
  have hR : R.length = n := by simp [R]
  have hc : c.val < n := c.isLt
  refine ⟨(g, D, c.val, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      List.any_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, trivial⟩, hw.2.1⟩, hd.length_eq.symm⟩, hdc⟩, ?_⟩, hc⟩, hR⟩, ?_⟩, ?_⟩
    · exact fun e h => ⟨e, hd.mem_iff.mpr h, rfl⟩
    · apply ascending_iff.mpr
      refine ⟨fun h => by rw [h, List.length_nil] at hR; omega, ?_, ?_⟩
      · simpa [R, List.map_map, row, Function.comp_def] using List.pairwise_lt_range (n := n)
      · intro r hr
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        exact List.mem_range.mp ha
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      let v : Fin n := ⟨a, List.mem_range.mp ha⟩
      change (row v).1 = c.val ∨ ∃ s ∈ R, parent n D C (row v) s = true
      by_cases hvc : v = c
      · exact Or.inl (congrArg Fin.val hvc)
      obtain ⟨u, hadj, hlt, hcost⟩ := hstep v hvc
      refine Or.inr ⟨row u, List.mem_map.mpr ⟨_, List.mem_range.mpr u.isLt, rfl⟩, ?_⟩
      rw [hrow, hrow, parent_iff hdc]
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      have hmatch : ∃ e ∈ E, e = (u.val, v.val) ∨ e = (v.val, u.val) := by
        rcases hadj.2 with h | h
        · exact ⟨_, h, Or.inl rfl⟩
        · exact ⟨_, h, Or.inr rfl⟩
      obtain ⟨e, he', hmatch⟩ := hmatch
      rw [← List.map_fst_zip hel.le] at he'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he'
      rw [length_of_entry hw hel hp hmatch] at hcost
      exact ⟨hlt, p, hz.mem_iff.mpr hp, hmatch, hcost⟩
  · have hex : E.length ≤ x.length :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have small (T : Pairs) (ht : T.length ≤ 2 * x.length + 1)
        (hb' : ∀ t ∈ T, t.1 < 4 * x.length + 2 ∧ t.2 < 4 * x.length + 2) :
        (bitEncode T).length ≤ 48 * (x.length + 1) ^ 2 := by
      apply le_trans (GraphColoring.Verification.witness_length_le T _ hb')
      apply le_trans (Nat.mul_le_mul_right _ ht)
      nlinarith
    have bg := small g (by omega) fun e h => by have := hgb e h; omega
    have bd := small D (by omega) fun e h => by
      obtain ⟨h₁, h₂, -⟩ := he.2 e (hd.mem_iff.mp h)
      dsimp only at h₁ h₂
      omega
    have br := small R (by omega) fun r hr => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      have hv := List.mem_range.mp ha
      have hd' : d ⟨a, hv⟩ < 2 * n := hb _
      simp only [row, hv, ↓reduceDIte]
      omega
    have bc : (bitEncode c.val).length ≤ 2 * x.length + 1 := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr (lt_trans (by omega : c.val < 2 * x.length + 1) Nat.lt_two_pow_self)
    change (delimit (bitEncode g) ++ (delimit (bitEncode D) ++
      (delimit (bitEncode c.val) ++ bitEncode R))).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith

/-! ### Reading the certificate on bit strings -/

private abbrev Bits := List Bool

/-- Decode a pair of naturals from its two fields. -/
private def pair (x : Bits) : ℕ × ℕ := (decodeNat (firstFrame x), decodeNat (afterFrame x))

/-- In context `(n,r,s)`, the labelled edge cannot justify the step from `s` to `r`. -/
private def forbidden (t e w : Bits) : Bool :=
  !allows (decodeNat (firstFrame t)) (pair (firstFrame (afterFrame t)))
    (pair (afterFrame (afterFrame t))) (pair e) (decodeNat w)

/-- In context `(r,n,D,C)`, test the candidate parent `s`. -/
private def parentRaw (t s : Bits) : Bool :=
  let r := firstFrame t
  let n := firstFrame (afterFrame t)
  let dc := afterFrame (afterFrame t)
  decide ((pair s).2 < (pair r).2) &&
    !all2 forbidden (delimit n ++ (delimit r ++ s)) (firstFrame dc) (afterFrame dc)

/-- In context `(c,R,n,D,C)`, accept the centre or find a parent. -/
private def rowRaw (t r : Bits) : Bool :=
  decide ((pair r).1 = decodeNat (firstFrame t)) ||
    anyF parentRaw (delimit r ++ afterFrame (afterFrame t)) (firstFrame (afterFrame t))

/-- Check both membership and length for the permutation, and scan the rank table against
its shift ending with `(n,0)` to check strict increase and the upper bound. -/
private def fields (N E C K G D c R : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) G && decide (decodeNat K = 1) &&
    allF (fun _ w => decide (decodeNat w = 0) || decide (decodeNat w = 1)) [] C &&
    all2 (fun _ _ _ => true) [] E D && all2 (fun _ _ _ => true) [] D C &&
    allF (fun d e => anyF (fun a b => decide (pair a = pair b)) e d) D E &&
    decide (decodeNat c < decodeNat N) && frameCountEq N R &&
    all2 (fun _ a b => decide ((pair a).1 < (pair b).1)) [] R
      (afterFrame R ++ delimit (delimit N)) &&
    allF rowRaw (delimit c ++ (delimit R ++ (delimit N ++ (delimit D ++ C)))) R

/-- Project the four fields of each input. -/
private def raw (x w : Bits) : Bool :=
  fields (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
    (afterFrame (afterFrame (afterFrame x))) (firstFrame w) (firstFrame (afterFrame w))
    (firstFrame (afterFrame (afterFrame w))) (afterFrame (afterFrame (afterFrame w)))

/-- Reject failed decodings before using the field checks. -/
private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := WeightedDiameterInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

private theorem pair_eq {x : Bits} {p : ℕ × ℕ} (h : bitDecode x = some p) : pair x = p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem rowRaw_eq {c R N D C r : Bits} {rs ds : Pairs} {cs : List ℕ} {a : ℕ × ℕ}
    (hR : bitDecode R = some rs) (hD : bitDecode D = some ds) (hC : bitDecode C = some cs)
    (hr : bitDecode r = some a) :
    rowRaw (delimit c ++ (delimit R ++ (delimit N ++ (delimit D ++ C)))) r =
      (decide (a.1 = decodeNat c) || rs.any (parent (decodeNat N) ds cs a)) := by
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, pair_eq hr]
  congr 1
  refine anyF_decode hR fun s b hs => ?_
  simp only [parentRaw, parent, firstFrame_delimit, afterFrame_delimit, pair_eq hr, pair_eq hs]
  rw [all2_decode (Q := fun e w => !allows (decodeNat N) a b e w) hD hC fun e w p l he hw => by
    simp only [forbidden, firstFrame_delimit, afterFrame_delimit, pair_eq hr, pair_eq hs,
      pair_eq he, Option.some.inj hw]]

/-- Removing the first row and appending the upper bound works also for noncanonical
encodings: the remaining frames need not be re-encoded. -/
private theorem shift_rows {R : Bits} {rs : Pairs} (h : bitDecode R = some rs) (N : Bits) :
    bitDecode (α := Pairs) (afterFrame R ++ delimit (delimit N)) =
      some (rs.tail ++ [(decodeNat N, 0)]) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have ht : bs.tail.mapM (bitDecode (α := ℕ × ℕ)) = some rs.tail := by
    apply List.mapM_eq_some_iff_forall₂.mpr
    cases List.mapM_eq_some_iff_forall₂.mp hm with
    | nil => exact List.Forall₂.nil
    | cons _ h' => exact h'
  have hs : bitDecode (α := ℕ × ℕ) (delimit N) = some (decodeNat N, 0) := by
    rw [← List.append_nil (delimit N), Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit]
    rfl
  have hx : afterFrame R ++ delimit (delimit N) =
      ((bs.tail ++ [delimit N]).map delimit).flatten := by
    rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
    cases bs <;> simp [afterFrame_delimit]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [hx, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, ht]
  simp [List.mapM_cons, hs]

private theorem same_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y : Bits} {xs : List α} {ys : List β} (hx : bitDecode x = some xs)
    (hy : bitDecode y = some ys) :
    all2 (fun _ _ _ => true) [] x y = decide (xs.length = ys.length) := by
  rw [all2_decode (Q := fun _ _ => true) hx hy fun _ _ _ _ _ _ => rfl]
  simp

private theorem raw_eq {x w : Bits} {i : WeightedDiameterInstance} {z : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some z) : raw x w = check i z := by
  obtain ⟨n, es, cs, k⟩ := i
  obtain ⟨g, ds, c, rs⟩ := z
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hx''⟩ := decode_pair_fields hx'
  obtain ⟨hC, hk⟩ := decode_pair_fields hx''
  obtain ⟨hg, hw'⟩ := decode_pair_fields hw
  obtain ⟨hd, hw''⟩ := decode_pair_fields hw'
  obtain ⟨hc, hr⟩ := decode_pair_fields hw''
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance)
      (gcInst (firstFrame x) (firstFrame (afterFrame x))) = some (n, es, n) := by
    simp only [gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [raw, fields, check, GraphColoring.Verification.gcCheck, hgc, hg,
    same_length he hd, same_length hd hC, frameCountEq_decode hr, Option.some.inj hk,
    Option.some.inj hc, Option.some.inj hn]
  rw [allF_decode (Q := fun l => decide (l = 0) || decide (l = 1)) hC fun b a h => by
      simp only [Option.some.inj h],
    allF_decode (Q := fun e => ds.any fun f => decide (e = f)) he fun b a h => by
      exact anyF_decode hd fun u v hu => by rw [pair_eq h, pair_eq hu],
    all2_decode (Q := fun a b => decide (a.1 < b.1)) hr (shift_rows hr (firstFrame x))
      fun b b' _ _ h h' => by rw [pair_eq h, pair_eq h'],
    allF_decode hr fun b a h => rowRaw_eq hr hd hC h, Option.some.inj hn, Option.some.inj hc]
  rfl

/-! ### Polynomial time -/

private theorem polyForbidden : IsPolyTime fun x => forbidden (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have n := f.comp f
  have r := (f.comp a).comp f
  have s := (f.comp a).comp a
  have e := a.comp f
  simp only [forbidden, allows, pair, Prod.mk.injEq, Bool.decide_and]
  exact polyNotB (combine Bool.and
    (combine Bool.or
      (combine Bool.and (polyNatEq (e.comp f) (s.comp f)) (polyNatEq (e.comp a) (r.comp f)))
      (combine Bool.and (polyNatEq (e.comp f) (r.comp f)) (polyNatEq (e.comp a) (s.comp f))))
    (combine Bool.or (polyNatEq (a.comp a) (polyConst []))
      (combine Bool.and (polyNatLt (s.comp a) n) (polyNotB (polyNatLt (r.comp a) n)))))

private theorem polyRow : IsPolyTime fun x => rowRaw (firstFrame x) (afterFrame x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have r := f.comp f
  have n := (f.comp a).comp f
  have dc := (f.comp a).comp a
  have par : IsPolyTime fun x => parentRaw (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNatLt (a.comp a) (r.comp a)) (polyNotB
      (polyAll2 polyForbidden (polyPack n (polyPack r a)) (dc.comp f) (dc.comp a)))
  exact combine Bool.or (polyNatEq (a.comp f) (f.comp f))
    (polyAnyF par (polyPack a dc) n)

private theorem polyFields {N E C K G D c R : Bits → Bits}
    (hN : IsPolyTime N) (hE : IsPolyTime E) (hC : IsPolyTime C) (hK : IsPolyTime K)
    (hG : IsPolyTime G) (hD : IsPolyTime D) (hc : IsPolyTime c) (hR : IsPolyTime R) :
    IsPolyTime fun x => fields (N x) (E x) (C x) (K x) (G x) (D x) (c x) (R x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have z := polyConst []
  have one := polyConst [true]
  have hd := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have app := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have gc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (app (app (hN.comp hd) (hE.comp hd)) hN) hG).comp GraphColoring.Verification.isPolyTime_gcCheck
  have bit := polyAllF (P := fun _ w => decide (decodeNat w = 0) || decide (decodeNat w = 1))
    (combine Bool.or (polyNatEq a z) (polyNatEq a one)) z hC
  have ed := polyAll2 (P := fun _ _ _ => true) (polyHead one) z hE hD
  have dc := polyAll2 (P := fun _ _ _ => true) (polyHead one) z hD hC
  have eq : IsPolyTime fun x => decide (pair (firstFrame x) = pair (afterFrame x)) := by
    simp only [pair, Prod.mk.injEq, Bool.decide_and]
    exact combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  have sub := polyAllF (P := fun d e => anyF (fun p q => decide (pair p = pair q)) e d)
    (polyAnyF (P := fun p q => decide (pair p = pair q)) eq a f) hD hE
  have asc := polyAll2 (P := fun _ p q => decide ((pair p).1 < (pair q).1))
    (polyNatLt ((a.comp f).comp f) ((a.comp a).comp f)) z hR
    (app (hR.comp a) ((hN.comp hd).comp hd))
  have rows := polyAllF polyRow (polyPack hc (polyPack hR (polyPack hN (polyPack hD hC)))) hR
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and gc (polyNatEq hK one)) bit) ed) dc) sub) (polyNatLt hc hN))
      (polyFrameCountEq hN hR)) asc) rows

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := f.comp hu
  have w := a.comp hu
  have nat := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod nat nat)
  have hi : PolyDecodable WeightedDiameterInstance := polyDecodable_prod nat
    (polyDecodable_prod pairs (polyDecodable_prod (polyDecodable_list nat) nat))
  have hz : PolyDecodable Certificate := polyDecodable_prod pairs
    (polyDecodable_prod pairs (polyDecodable_prod nat pairs))
  have hr := polyFields (x.comp f) ((x.comp a).comp f) (((x.comp a).comp a).comp f)
    (((x.comp a).comp a).comp a) (w.comp f) ((w.comp a).comp f) (((w.comp a).comp a).comp f)
    (((w.comp a).comp a).comp a)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hz _ w)) hr) ?_
  rintro ⟨u, v⟩
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify, raw]

/-- **WEIGHTED RADIUS with 0/1 lengths belongs to NP for `K = 1`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem weightedRadiusZeroOne_mem_NP :
    weightedRadiusZeroOneDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := WeightedDiameterInstance) x with
  | none => simp [weightedRadiusZeroOneDec, hx, verify]
  | some i =>
    simp only [weightedRadiusZeroOneDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨z, hz, hb⟩ := check_complete hx hw hf
      refine ⟨bitEncode z, by simpa using hb, ?_⟩
      simp [verify, hx, raw_eq hx (bitDecode_bitEncode z), hz]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some z =>
        apply check_sound (z := z)
        simpa [verify, hx, hw, raw_eq hx hw] using hv

end MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne
