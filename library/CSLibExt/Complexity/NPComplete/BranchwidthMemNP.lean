/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BranchwidthDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort

/-!
# BRANCHWIDTH belongs to NP

The certificate supplies sorted adjacency lists and a labelling of leaves by input edges.
For each directed tree edge it supplies a cut crossed only by that edge and a short list
covering all shared endpoints of labels on opposite sides. The cuts prove acyclicity.
The degree sum and the specified number of vertices then force connectivity, so the cuts
are precisely the components obtained by deleting the respective edges.

Only input edges, certificate rows and their fields are scanned. In particular we never
iterate up to the binary vertex count or the binary width bound. A GRAPH COLORING
certificate with as many colours as vertices checks well-formedness.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Branchwidth

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory SimpleGraph
open MaximumLeafSpanningTree
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Edge := ℕ × ℕ
private abbrev Row := ℕ × List ℕ
private abbrev Label := Edge × ℕ
private abbrev Cut := List ℕ × List ℕ
private abbrev Cert := List Edge × ℕ × List Row × List Label × List Cut

/-- The adjacency lists of a loopless symmetric graph on `m` vertices. -/
private def Rows (m : ℕ) (R : List Row) : Prop :=
  R.length = m ∧ ascending Prod.fst R (m, []) = true ∧
  (∀ r ∈ R, ascending id r.2 m = true ∧ (r.2.length = 1 ∨ r.2.length = 3) ∧ r.1 ∉ r.2) ∧
  ∀ r ∈ R, ∀ s ∈ R, s.1 ∈ r.2 → r.1 ∈ s.2

/-- A bijection between input edges and leaves, given by its graph. -/
private def Labels (es : List Edge) (R : List Row) (L : List Label) : Prop :=
  (∀ e ∈ es, ∃ l ∈ L, l.1 = e) ∧
  (∀ l ∈ L, l.1 ∈ es ∧ ∃ r ∈ R, r.1 = l.2 ∧ r.2.length = 1) ∧
  (∀ r ∈ R, r.2.length = 1 → ∃ l ∈ L, l.2 = r.1) ∧
  ∀ a ∈ L, ∀ b ∈ L, (a.1 = b.1 → a.2 = b.2) ∧ (a.2 = b.2 → a.1 = b.1)

/-- The cut separates `x` from `y`, only `xy` leaves its first side, and its second
list covers the middle set. No distinctness test on that list is needed. -/
private def CutOK (R : List Row) (L : List Label) (K x y : ℕ) (c : Cut) : Prop :=
  x ∈ c.1 ∧ y ∉ c.1 ∧ c.2.length ≤ K ∧
  (∀ r ∈ R, ∀ s ∈ R, s.1 ∈ r.2 → r.1 ∈ c.1 → s.1 ∉ c.1 → r.1 = x ∧ s.1 = y) ∧
  ∀ a ∈ L, ∀ b ∈ L, a.2 ∈ c.1 → b.2 ∉ c.1 →
    ((a.1.1 = b.1.1 ∨ a.1.1 = b.1.2) → a.1.1 ∈ c.2) ∧
    ((a.1.2 = b.1.1 ∨ a.1.2 = b.1.2) → a.1.2 ∈ c.2)

private def Valid (es : List Edge) (K m : ℕ) (R : List Row) (L : List Label)
    (C : List Cut) : Prop :=
  (es ++ es).tail.tail.length = m ∧ Rows m R ∧ Labels es R L ∧
  ∀ r ∈ R, ∀ s ∈ R, s.1 ∈ r.2 → ∃ c ∈ C, CutOK R L K r.1 s.1 c

private def Accept (i : BranchwidthInstance) (w : Cert) : Prop :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 w.1 = true ∧
    (i.2.1.length ≤ 1 ∨ Valid i.2.1 i.2.2 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2)

/-! ### The size and cuts of the tree -/

open Classical in
private theorem degree_count {m t : ℕ} {T : SimpleGraph (Fin m)} {τ : Fin t → Fin m}
    (hd : ∀ x, T.degree x = 1 ∨ T.degree x = 3) (hi : Function.Injective τ)
    (hl : ∀ x, T.degree x = 1 ↔ x ∈ Set.range τ) :
    2 * T.edgeSet.ncard + 2 * t = 3 * m := by
  classical
  have hL : (Finset.univ.filter fun x => T.degree x = 1) = Finset.univ.image τ := by
    ext x
    simp [hl, Set.mem_range]
  have hs : ∑ x, (T.degree x + 2 * (if T.degree x = 1 then 1 else 0)) =
      ∑ _ : Fin m, (3 : ℕ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases hd x with h | h <;> simp [h]
  rw [Finset.sum_add_distrib, sum_degrees_eq_twice_card_edges, ← Finset.mul_sum,
    Finset.sum_boole, hL, Finset.card_image_of_injective _ hi, edgeFinset_card] at hs
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_id, Finset.sum_const, smul_eq_mul,
    Nat.mul_comm] using hs

private theorem side_of_reachable {m : ℕ} {T : SimpleGraph (Fin m)} {x y : Fin m}
    (A : Fin m → Prop) (hx : A x)
    (hcross : ∀ u v, T.Adj u v → A u → ¬ A v → u = x ∧ v = y) {z : Fin m}
    (hz : (T.deleteEdges {s(x, y)}).Reachable x z) : A z := by
  rw [reachable_iff_reflTransGen] at hz
  induction hz with
  | refl => exact hx
  | @tail u v _ huv ih =>
    obtain ⟨ha, hn⟩ := deleteEdges_adj.mp huv
    by_contra hv
    exact hn (Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr (.inl (hcross u v ha ih hv))))

private theorem side_iff {m : ℕ} {T : SimpleGraph (Fin m)} {x y : Fin m}
    (hc : T.Connected) (A : Fin m → Prop) (hx : A x) (hy : ¬ A y)
    (hcross : ∀ u v, T.Adj u v → A u → ¬ A v → u = x ∧ v = y) (z : Fin m) :
    (T.deleteEdges {s(x, y)}).Reachable x z ↔ A z := by
  classical
  constructor
  · exact side_of_reachable A hx hcross
  · intro hz
    have h := (reachable_iff_reflTransGen _ _).mp (hc.preconnected x z)
    induction h with
    | refl => exact .rfl
    | @tail u v _ huv ih =>
      by_cases hu : A u
      · refine (ih hu).trans (Adj.reachable (deleteEdges_adj.mpr ⟨huv, ?_⟩))
        intro he
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hy hz
        · exact hy hu
      · rw [(hcross v u huv.symm hz hu).1]

open Classical in
private noncomputable def middle (n : ℕ) (es : List Edge) {m : ℕ} (T : SimpleGraph (Fin m))
    (τ : Fin es.length → Fin m) (x y : Fin m) : Finset ℕ :=
  (Finset.range n).filter fun v =>
    (∃ j, (T.deleteEdges {s(x, y)}).Reachable x (τ j) ∧
      (v = (es.get j).1 ∨ v = (es.get j).2)) ∧
    (∃ j, ¬ (T.deleteEdges {s(x, y)}).Reachable x (τ j) ∧
      (v = (es.get j).1 ∨ v = (es.get j).2))

/-! ### Soundness -/

open Classical in
private theorem graph_of_rows {m : ℕ} {R : List Row} (hr : Rows m R) :
    ∃ (T : SimpleGraph (Fin m)) (r : Fin m → Row),
      (∀ x, r x ∈ R) ∧ (∀ x, (r x).1 = x.val) ∧ (∀ a ∈ R, ∃ x, r x = a) ∧
      (∀ x y, T.Adj x y ↔ y.val ∈ (r x).2) ∧ (∀ x, T.degree x = (r x).2.length) := by
  classical
  obtain ⟨hlen, hkeys, hrow, hsym⟩ := hr
  obtain ⟨-, hp, hb⟩ := ascending_iff.mp hkeys
  have hex : ∀ x : Fin m, ∃ a ∈ R, a.1 = x.val := fun x =>
    List.mem_map.mp (mem_of_pairwise hp (by simpa using hb) (by simpa using hlen) x.isLt)
  choose r hm hk using hex
  have honto : ∀ a ∈ R, ∃ x, r x = a := by
    intro a ha
    let x : Fin m := ⟨a.1, hb a ha⟩
    have hn : (R.map Prod.fst).Nodup := hp.imp ne_of_lt
    exact ⟨x, (List.nodup_map_iff_inj_on (hn.of_map _)).mp hn _ (hm x) _ ha (hk x)⟩
  let T : SimpleGraph (Fin m) := {
    Adj x y := y.val ∈ (r x).2
    symm := by
      constructor
      intro x y h
      rw [← hk x]
      exact hsym _ (hm x) _ (hm y) (by rwa [hk])
    loopless := ⟨fun x h => (hrow _ (hm x)).2.2 (by rwa [hk])⟩ }
  let _ : DecidableRel T.Adj := fun _ _ => Classical.propDecidable _
  refine ⟨T, r, hm, hk, honto, fun _ _ => Iff.rfl, fun x => ?_⟩
  obtain ⟨-, hp', hb'⟩ := ascending_iff.mp (hrow _ (hm x)).1
  simp only [List.map_id_fun, id_eq] at hp' hb'
  have hn : (r x).2.Nodup := hp'.imp ne_of_lt
  have he : (T.neighborFinset x).image Fin.val = (r x).2.toFinset := by
    ext a
    simp only [Finset.mem_image, mem_neighborFinset, List.mem_toFinset]
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun ha => ⟨⟨a, hb' a ha⟩, ha, rfl⟩⟩
  exact (T.card_neighborFinset_eq_degree x).symm.trans
    ((Finset.card_image_of_injective _ Fin.val_injective).symm.trans
      ((congrArg Finset.card he).trans (List.toFinset_card_of_nodup hn)))

open Classical in
private theorem valid_sound {n K m : ℕ} {es : List Edge} {R : List Row} {L : List Label}
    {C : List Cut} (hnd : es.Nodup) (he : 1 < es.length) (h : Valid es K m R L C) :
    BranchwidthFeasible (n, es, K) := by
  classical
  obtain ⟨hlen, hr, ⟨htot, hlabel, hleaf, hfun⟩, hcuts⟩ := h
  obtain ⟨T, r, hm, hk, ho, ha, hd⟩ := graph_of_rows hr
  have hdeg : ∀ x, T.degree x = 1 ∨ T.degree x = 3 := by
    intro x
    rw [hd]
    exact (hr.2.2.1 _ (hm x)).2.1
  have hex : ∀ j : Fin es.length, ∃ x : Fin m, (es.get j, x.val) ∈ L ∧ T.degree x = 1 := by
    intro j
    obtain ⟨⟨e, a⟩, hl, rfl'⟩ := htot _ (es.get_mem j)
    obtain ⟨b, hb, hba, hlen'⟩ := (hlabel _ hl).2
    obtain ⟨x, rfl⟩ := ho b hb
    change e = es.get j at rfl'
    change (r x).1 = a at hba
    rw [hk] at hba
    exact ⟨x, by rwa [← rfl', hba], (hd x).trans hlen'⟩
  choose τ hτ hτd using hex
  have hi : Function.Injective τ := fun i j hij => hnd.get_inj_iff.mp
    ((hfun _ (hτ i) _ (hτ j)).2 (congrArg Fin.val hij))
  have hl : ∀ x, T.degree x = 1 ↔ x ∈ Set.range τ := by
    intro x
    refine ⟨fun hx => ?_, by rintro ⟨j, rfl⟩; exact hτd j⟩
    obtain ⟨l, hl, heq⟩ := hleaf _ (hm x) ((hd x).symm.trans hx)
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hlabel _ hl).1
    exact ⟨j, Fin.ext (((hfun _ (hτ j) _ hl).1 hj).trans (heq.trans (hk x)))⟩
  have cut : ∀ x y, T.Adj x y → ∃ c ∈ C, CutOK R L K x.val y.val c := by
    intro x y hxy
    simpa only [hk] using hcuts _ (hm x) _ (hm y) (by rw [hk]; exact (ha x y).mp hxy)
  have cross : ∀ (x y : Fin m) (c : Cut), CutOK R L K x.val y.val c →
      ∀ u v, T.Adj u v → u.val ∈ c.1 → v.val ∉ c.1 → u = x ∧ v = y := by
    intro x y c hc u v huv hu hv
    have hc' := hc.2.2.2.1 _ (hm u) _ (hm v)
    rw [hk, hk] at hc'
    exact And.imp Fin.ext Fin.ext (hc' ((ha _ _).mp huv) hu hv)
  have hac : T.IsAcyclic := by
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro x y hxy
    obtain ⟨c, -, hc⟩ := cut x y hxy
    exact isBridge_iff.mpr fun hreach => hc.2.1
      (side_of_reachable (fun z => z.val ∈ c.1) hc.1 (cross x y c hc) hreach)
  have ht : T.IsTree := by
    refine isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr ⟨hac, ?_⟩
    have hcount := degree_count hdeg hi hl
    simp only [List.length_tail, List.length_append] at hlen
    rw [Nat.card_fin]
    omega
  refine Or.inr ⟨m, T, τ, ht, hdeg, hi, hl, ?_⟩
  intro x y hxy
  obtain ⟨c, -, hc⟩ := cut x y hxy
  have hs := side_iff ht.connected (fun z => z.val ∈ c.1) hc.1 hc.2.1 (cross x y c hc)
  change (middle n es T τ x y).card ≤ K
  refine le_trans (Finset.card_le_card (t := c.2.toFinset) ?_)
    ((List.toFinset_card_le _).trans hc.2.2.1)
  intro v hv
  obtain ⟨-, ⟨i, hix, hvi⟩, ⟨j, hjx, hvj⟩⟩ := Finset.mem_filter.mp hv
  have hh := hc.2.2.2.2 _ (hτ i) _ (hτ j) ((hs _).mp hix) (mt (hs _).mpr hjx)
  rw [List.mem_toFinset]
  rcases hvi with rfl | rfl
  · exact hh.1 hvj
  · exact hh.2 hvj

/-! ### Constructing a certificate -/

open Classical in
private noncomputable def row {m : ℕ} (T : SimpleGraph (Fin m)) (x : Fin m) : Row :=
  (x.val, ((T.neighborFinset x).image Fin.val).sort (· ≤ ·))

open Classical in
private theorem row_length {m : ℕ} (T : SimpleGraph (Fin m)) (x : Fin m) :
    (row T x).2.length = T.degree x := by
  rw [row, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective,
    card_neighborFinset_eq_degree]

private theorem row_mem {m : ℕ} (T : SimpleGraph (Fin m)) (x y : Fin m) :
    y.val ∈ (row T x).2 ↔ T.Adj x y := by simp [row, Fin.val_inj]

private theorem row_lt {m : ℕ} (T : SimpleGraph (Fin m)) (x : Fin m) (a : ℕ)
    (ha : a ∈ (row T x).2) : a < m := by
  simp only [row, Finset.mem_sort, Finset.mem_image] at ha
  obtain ⟨z, -, rfl⟩ := ha
  exact z.isLt

open Classical in
private noncomputable def side {m : ℕ} (T : SimpleGraph (Fin m)) (x y : Fin m) : List ℕ :=
  ((Finset.univ.filter fun z => (T.deleteEdges {s(x, y)}).Reachable x z).image Fin.val).toList

private theorem side_mem {m : ℕ} (T : SimpleGraph (Fin m)) (x y z : Fin m) :
    z.val ∈ side T x y ↔ (T.deleteEdges {s(x, y)}).Reachable x z := by
  simp [side, Fin.val_inj]

private noncomputable def cuts (n : ℕ) (es : List Edge) {m : ℕ} (T : SimpleGraph (Fin m))
    (τ : Fin es.length → Fin m) : List Cut :=
  (List.finRange m).flatMap fun x => List.ofFn fun y : Fin m =>
    (side T x y, (middle n es T τ x y).toList)

private theorem valid_complete {n K m : ℕ} {es : List Edge} (hw : WellFormed (n, es, K))
    {T : SimpleGraph (Fin m)} {τ : Fin es.length → Fin m}
    (h : IsBranchDecompositionOfWidth n es K T τ) :
    m + 2 = 2 * es.length ∧ Valid es K m (List.ofFn (row T))
      (List.ofFn fun j => (es.get j, (τ j).val)) (cuts n es T τ) := by
  classical
  obtain ⟨ht, hd, hi, hl, hk⟩ := h
  have hsize : m + 2 = 2 * es.length := by
    have hcount := degree_count hd hi hl
    have hcard := ht.ncard_edgeSet_add_one
    rw [Nat.card_fin] at hcard
    omega
  have hm : m ≠ 0 := by
    obtain ⟨x⟩ := ht.connected.nonempty
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt)
  have heq : ∀ i j : Fin es.length, es.get i = es.get j → i = j :=
    fun _ _ => hw.1.get_inj_iff.mp
  refine ⟨hsize, by simp only [List.length_tail, List.length_append]; omega, ?_, ?_, ?_⟩
  · refine ⟨List.length_ofFn, ascending_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro he
      exact hm (List.length_ofFn.symm.trans (congrArg List.length he))
    · rw [List.map_ofFn, List.pairwise_ofFn]
      intro i j hij
      exact hij
    · intro r hr
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hr
      exact x.isLt
    · intro r hr
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hr
      refine ⟨ascending_iff.mpr ⟨?_, ?_, row_lt T x⟩, by rw [row_length]; exact hd x,
        mt (row_mem T x x).mp (T.loopless.irrefl _)⟩
      · intro he
        have hzero := congrArg List.length he
        rw [row_length, List.length_nil] at hzero
        rcases hd x with h | h <;> omega
      · rw [List.map_id_fun]
        exact (Finset.sortedLT_sort ((T.neighborFinset x).image Fin.val)).pairwise
    · intro r hr s hs
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hs
      exact fun hxy => (row_mem T y x).mpr ((row_mem T x y).mp hxy).symm
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
      exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩
    · intro l hl'
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl'
      exact ⟨es.get_mem _, _, List.mem_ofFn.mpr ⟨τ j, rfl⟩, rfl,
        (row_length T _).trans ((hl _).mpr ⟨j, rfl⟩)⟩
    · intro r hr hlen
      obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨j, rfl⟩ := (hl x).mp ((row_length T _).symm.trans hlen)
      exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩
    · intro a ha b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      exact ⟨fun h => congrArg (fun k => (τ k).val) (heq i j h),
        fun h => congrArg es.get (hi (Fin.ext h))⟩
  · intro r hr s hs hadj
    obtain ⟨x, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hs
    have hxy := (row_mem T x y).mp hadj
    refine ⟨(side T x y, (middle n es T τ x y).toList),
      List.mem_flatMap.mpr ⟨x, List.mem_finRange _, List.mem_ofFn.mpr ⟨y, rfl⟩⟩,
      (side_mem T x y x).mpr .rfl, mt (side_mem T x y y).mp
        (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hxy)),
      by rw [Finset.length_toList]; exact hk x y hxy, ?_, ?_⟩
    · intro a ha b hb hab hin hout
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hb
      have he : s(u, v) = s(x, y) := by
        by_contra hn
        exact hout ((side_mem T x y v).mpr (((side_mem T x y u).mp hin).trans
          (Adj.reachable (deleteEdges_adj.mpr ⟨(row_mem T u v).mp hab, hn⟩))))
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact (hout ((side_mem T _ _ _).mpr .rfl)).elim
    · intro a ha b hb hin hout
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      have hmem (v : ℕ) (hv : v < n) (hvi : v = (es.get i).1 ∨ v = (es.get i).2)
          (hvj : v = (es.get j).1 ∨ v = (es.get j).2) : v ∈ (middle n es T τ x y).toList :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv,
          ⟨i, (side_mem T x y _).mp hin, hvi⟩, ⟨j, mt (side_mem T x y _).mpr hout, hvj⟩⟩)
      have hu := hw.2 _ (es.get_mem i)
      exact ⟨hmem _ hu.1 (.inl rfl), hmem _ hu.2.1 (.inr rfl)⟩

/-! ### Polynomial size, including isolated vertices given only by a binary count -/

private theorem middle_card_le (n : ℕ) (es : List Edge) {m : ℕ} (T : SimpleGraph (Fin m))
    (τ : Fin es.length → Fin m) (x y : Fin m) : (middle n es T τ x y).card ≤ 2 * es.length := by
  classical
  let f (j : Fin es.length) := (es.get j).1
  let g (j : Fin es.length) := (es.get j).2
  have hsub : middle n es T τ x y ⊆ Finset.univ.image f ∪ Finset.univ.image g := by
    intro v hv
    obtain ⟨-, ⟨j, -, h | h⟩, -⟩ := Finset.mem_filter.mp hv
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  simpa [two_mul] using Nat.add_le_add (Finset.card_image_le (s := Finset.univ) (f := f))
    (Finset.card_image_le (s := Finset.univ) (f := g))

private theorem pair_bound {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α} {b : β} {A B : ℕ} (ha : (bitEncode a).length ≤ A) (hb : (bitEncode b).length ≤ B) :
    (bitEncode (a, b)).length ≤ 2 * A + 1 + B := by
  change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
  rw [List.length_append, length_delimit]
  omega

private theorem list_bound {α : Type} [BitstringEncoding α] {l : List α} {m B : ℕ}
    (hl : l.length ≤ m) (h : ∀ a ∈ l, (bitEncode a).length ≤ B) :
    (bitEncode l).length ≤ m * (2 * B + 1) :=
  (length_encode_list_le l h).trans (Nat.mul_le_mul_right _ hl)

private theorem small_nat {a M : ℕ} (h : a ≤ M) : (bitEncode a).length ≤ M := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)

/-- Upper bounds for an edge, a list of vertices, and the four lists of the certificate,
using `M` to bound both counts and the bit lengths of individual numbers. -/
private def budget {A : Type} [Semiring A] (M : A) : A :=
  let pair (a b : A) := 2 * a + 1 + b
  let many (n a : A) := n * (2 * a + 1)
  let e := pair M M
  let ns := many M M
  pair (many M e) (pair M (pair (many M (pair M ns))
    (pair (many M (pair e M)) (many (M * M) (pair ns ns)))))

private theorem complete_bounded {n K : ℕ} {es : List Edge} {x : List Bool}
    (hx : bitDecode x = some (n, es, K)) (hw : WellFormed (n, es, K))
    (hf : BranchwidthFeasible (n, es, K)) :
    ∃ w : Cert, Accept (n, es, K) w ∧ (bitEncode w).length ≤ budget (2 * (x.length + 1)) := by
  classical
  let M := 2 * (x.length + 1)
  have he := decoded_middle_list_length_le hx
  have hn : n.size ≤ M := by
    have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
    rw [← hn, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    have := length_frames x
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by unfold M; omega)
  have hsmall : ∀ a < n, (bitEncode a).length ≤ M := fun a ha => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size ha.le).trans hn
  have hgc : GraphColoring.GraphColoringFeasible (n, es, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n es).colorable_of_fintype
  obtain ⟨g, hg, hlen, hb⟩ := GraphColoring.Verification.complete (K := n) hw hgc
  have heM : 2 * es.length ≤ M := by unfold M; omega
  have hg' := list_bound (l := g) (m := M) (by omega) fun a ha =>
    pair_bound (small_nat ((hb a ha).1.le.trans heM)) (small_nat ((hb a ha).2.le.trans heM))
  by_cases hshort : es.length ≤ 1
  · refine ⟨(g, 0, [], [], []), ⟨hg, .inl hshort⟩, ?_⟩
    unfold budget
    exact pair_bound hg' (pair_bound (small_nat (Nat.zero_le M))
      (pair_bound (Nat.zero_le _) (pair_bound (Nat.zero_le _) (Nat.zero_le _))))
  obtain ⟨m, T, τ, ht⟩ := hf.resolve_left hshort
  obtain ⟨hm, hv⟩ := valid_complete hw ht
  have hmM : m ≤ M := by omega
  have hfin (a : Fin m) := small_nat (a.isLt.le.trans hmM)
  have hR : (bitEncode (List.ofFn (row T))).length ≤
      M * (2 * (2 * M + 1 + M * (2 * M + 1)) + 1) := by
    refine list_bound (by rw [List.length_ofFn]; exact hmM) ?_
    intro a ha
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
    refine pair_bound (hfin u)
      (list_bound ?_ fun v hv => small_nat ((row_lt T u v hv).le.trans hmM))
    change (row T u).2.length ≤ M
    rw [row_length]
    exact (T.degree_lt_card_verts u).le.trans (by simpa using hmM)
  have hL : (bitEncode (List.ofFn fun j => (es.get j, (τ j).val))).length ≤
      M * (2 * (2 * (2 * M + 1 + M) + 1 + M) + 1) := by
    refine list_bound (by rw [List.length_ofFn]; omega) ?_
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hj := hw.2 _ (es.get_mem j)
    exact pair_bound (pair_bound (hsmall _ hj.1) (hsmall _ hj.2.1)) (hfin _)
  refine ⟨(g, m, List.ofFn (row T), List.ofFn fun j => (es.get j, (τ j).val), cuts n es T τ),
    ⟨hg, .inr hv⟩, pair_bound hg' (pair_bound (small_nat hmM) (pair_bound hR (pair_bound hL ?_)))⟩
  refine list_bound (m := M * M) (B := 2 * (M * (2 * M + 1)) + 1 + M * (2 * M + 1)) ?_ ?_
  · simpa [cuts, List.length_flatMap, List.map_const'] using Nat.mul_le_mul hmM hmM
  intro c hc
  obtain ⟨u, -, hcu⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hcu
  refine pair_bound (list_bound ?_ ?_) (list_bound ?_ ?_)
  · rw [side, Finset.length_toList]
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _ |>.trans (by simpa using hmM))
  · intro a ha
    simp only [side, Finset.mem_toList, Finset.mem_image] at ha
    obtain ⟨z, -, rfl⟩ := ha
    exact hfin z
  · rw [Finset.length_toList]
    exact (middle_card_le _ _ _ _ _ _).trans heM
  · intro a ha
    exact hsmall a (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1)

/-! ### Polynomial checks on decoded fields

`Access` extracts a field, preserving successful decoding rather than requiring canonical
encodings. `Checks` tests a predicate on decoded data; its raw machine runs in polynomial
time even on invalid strings. For a bounded quantifier the new context is the pair of the
old context and the current frame, so the inner test can still access all outer fields.
-/

private abbrev Bits := List Bool

section Checks

variable {Γ α β : Type} [BitstringEncoding Γ] [BitstringEncoding α] [BitstringEncoding β]

private def Access (f : Γ → α) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s g, bitDecode s = some g → bitDecode (F s) = some (f g)

private def Checks (P : Γ → Prop) : Prop :=
  ∃ F : Bits → Bool, IsPolyTime F ∧ ∀ s g, bitDecode s = some g → (F s = true ↔ P g)

private theorem pack_decode {a : α} {b : β} {u v : Bits} (hu : bitDecode u = some a)
    (hv : bitDecode v = some b) : bitDecode (delimit u ++ v) = some (a, b) := by
  simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hu, hv, Option.map_some]

private theorem Access.self : Access (fun g : Γ => g) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ _ h => h⟩

private theorem Access.const (a : α) : Access (fun _ : Γ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Access.left {f : Γ → α × β} (h : Access f) : Access (fun g => (f g).1) := by
  obtain ⟨F, hp, hf⟩ := h
  exact ⟨_, hp.comp polyFirstFrame, fun s g hs => (decode_pair_fields (hf s g hs)).1⟩

private theorem Access.right {f : Γ → α × β} (h : Access f) : Access (fun g => (f g).2) := by
  obtain ⟨F, hp, hf⟩ := h
  exact ⟨_, hp.comp polyAfterFrame, fun s g hs => (decode_pair_fields (hf s g hs)).2⟩

private theorem Access.pair {a : Γ → α} {b : Γ → β} (ha : Access a) (hb : Access b) :
    Access (fun g => (a g, b g)) := by
  obtain ⟨A, hA, h₁⟩ := ha
  obtain ⟨B, hB, h₂⟩ := hb
  exact ⟨_, polyPack hA hB, fun s g hs => pack_decode (h₁ s g hs) (h₂ s g hs)⟩

private theorem Access.tail {l : Γ → List α} (h : Access l) : Access (fun g => (l g).tail) := by
  obtain ⟨F, hF, hf⟩ := h
  refine ⟨_, hF.comp polyAfterFrame, fun s g hs => ?_⟩
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp (hf s g hs)
  have he : F s = (bs.map delimit).flatten := blocks_decode_sound hb
  have ht : afterFrame (F s) = (bs.tail.map delimit).flatten := by
    rw [he]; cases bs <;> simp [afterFrame_delimit]
  change (undelimitBlocks (afterFrame (F s))).bind (List.mapM bitDecode) = _
  rw [ht, undelimitBlocks_flatten_delimit, Option.bind_some]
  apply List.mapM_eq_some_iff_forall₂.mpr
  dsimp only
  generalize l g = xs at hm ⊢
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => exact .nil
  | cons _ h => exact h

private theorem Access.append {a b : Γ → List α} (ha : Access a) (hb : Access b) :
    Access (fun g => a g ++ b g) := by
  obtain ⟨A, hA, h₁⟩ := ha
  obtain ⟨B, hB, h₂⟩ := hb
  refine ⟨_, StreamScan.polyAppend hA hB, fun s g hs => ?_⟩
  obtain ⟨as, ha', hma⟩ := Option.bind_eq_some_iff.mp (h₁ s g hs)
  obtain ⟨bs, hb', hmb⟩ := Option.bind_eq_some_iff.mp (h₂ s g hs)
  have he : A s ++ B s = ((as ++ bs).map delimit).flatten := by
    rw [List.map_append, List.flatten_append, blocks_decode_sound ha', blocks_decode_sound hb']
  change (undelimitBlocks (A s ++ B s)).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append
    (List.mapM_eq_some_iff_forall₂.mp hma) (List.mapM_eq_some_iff_forall₂.mp hmb))

private theorem Access.single {a : Γ → α} (h : Access a) : Access (fun g => [a g]) := by
  obtain ⟨A, hp, ha⟩ := h
  refine ⟨_, hp.comp StreamScan.polyDelimit, fun s g hs => ?_⟩
  have he : delimit (A s) = ([A s].map delimit).flatten := by simp
  change (undelimitBlocks (delimit (A s))).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr (.cons (ha s g hs) .nil)

variable {P Q : Γ → Prop}

private theorem Checks.both (hp : Checks P) (hq : Checks Q) : Checks (fun g => P g ∧ Q g) := by
  obtain ⟨_, hA, ha⟩ := hp
  obtain ⟨_, hB, hb⟩ := hq
  exact ⟨_, combine Bool.and hA hB, fun s g hs => by
    simp only [Bool.and_eq_true, ha s g hs, hb s g hs]⟩

private theorem Checks.either (hp : Checks P) (hq : Checks Q) : Checks (fun g => P g ∨ Q g) := by
  obtain ⟨_, hA, ha⟩ := hp
  obtain ⟨_, hB, hb⟩ := hq
  exact ⟨_, combine Bool.or hA hB, fun s g hs => by
    simp only [Bool.or_eq_true, ha s g hs, hb s g hs]⟩

private theorem Checks.neg (hp : Checks P) : Checks (fun g => ¬ P g) := by
  obtain ⟨_, hA, ha⟩ := hp
  exact ⟨_, polyNotB hA, fun s g hs => by simp [← ha s g hs]⟩

private theorem Checks.imp (hp : Checks P) (hq : Checks Q) : Checks (fun g => P g → Q g) := by
  simpa only [imp_iff_not_or] using hp.neg.either hq

private theorem Checks.eqNat {a b : Γ → ℕ} (ha : Access a) (hb : Access b) :
    Checks (fun g => a g = b g) := by
  obtain ⟨_, hA, h₁⟩ := ha
  obtain ⟨_, hB, h₂⟩ := hb
  exact ⟨_, polyNatEq hA hB, fun s g hs => by
    simp only [decide_eq_true_eq, Option.some.inj (h₁ s g hs), Option.some.inj (h₂ s g hs)]⟩

private theorem Checks.eqEdge {a b : Γ → Edge} (ha : Access a) (hb : Access b) :
    Checks (fun g => a g = b g) := by
  simp only [Prod.ext_iff]
  exact (Checks.eqNat ha.left hb.left).both (Checks.eqNat ha.right hb.right)

private theorem Checks.count {a : Γ → List α} {b : Γ → ℕ} (ha : Access a) (hb : Access b) :
    Checks (fun g => (a g).length = b g) := by
  obtain ⟨_, hA, h₁⟩ := ha
  obtain ⟨_, hB, h₂⟩ := hb
  exact ⟨_, polyFrameCountEq hB hA, fun s g hs => by
    simp only [frameCountEq_decode (h₁ s g hs), Option.some.inj (h₂ s g hs), decide_eq_true_eq]⟩

private theorem Checks.bound {a : Γ → List α} {b : Γ → ℕ} (ha : Access a) (hb : Access b) :
    Checks (fun g => (a g).length ≤ b g) := by
  obtain ⟨_, hA, h₁⟩ := ha
  obtain ⟨_, hB, h₂⟩ := hb
  exact ⟨_, polyNotB (polyFrameLt hB hA), fun s g hs => by
    simp [frameLt_decode (h₁ s g hs), Option.some.inj (h₂ s g hs)]⟩

private theorem Checks.each {a : Γ → List α} {p : Γ → α → Prop} (ha : Access a)
    (hp : Checks (fun q : Γ × α => p q.1 q.2)) : Checks (fun g => ∀ x ∈ a g, p g x) := by
  classical
  obtain ⟨A, hA, h₁⟩ := ha
  obtain ⟨F, hF, h₂⟩ := hp
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, polyAllF (P := fun c b => F (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hF) hid hA, fun s g hs => ?_⟩
  rw [allF_decode (Q := fun x => decide (p g x)) (h₁ s g hs) (fun b x hx =>
    Bool.eq_iff_iff.mpr ((h₂ _ _ (pack_decode hs hx)).trans (iff_of_eq decide_eq_true_eq).symm))]
  simp

private theorem Checks.someIn {a : Γ → List α} {p : Γ → α → Prop} (ha : Access a)
    (hp : Checks (fun q : Γ × α => p q.1 q.2)) : Checks (fun g => ∃ x ∈ a g, p g x) := by
  classical
  simpa using (Checks.each (p := fun g x => ¬ p g x) ha hp.neg).neg

private theorem Checks.memNat {a : Γ → ℕ} {l : Γ → List ℕ} (ha : Access a) (hl : Access l) :
    Checks (fun g => a g ∈ l g) := by
  obtain ⟨A, hA, h₁⟩ := ha
  have h : Access (fun q : Γ × ℕ => a q.1) :=
    ⟨_, polyFirstFrame.comp hA, fun s g hs => h₁ _ _ (decode_pair_fields hs).1⟩
  simpa using Checks.someIn (p := fun g x => x = a g) hl (Checks.eqNat Access.self.right h)

private theorem Checks.memEdge {a : Γ → Edge} {l : Γ → List Edge} (ha : Access a) (hl : Access l) :
    Checks (fun g => a g ∈ l g) := by
  obtain ⟨A, hA, h₁⟩ := ha
  have h : Access (fun q : Γ × Edge => a q.1) :=
    ⟨_, polyFirstFrame.comp hA, fun s g hs => h₁ _ _ (decode_pair_fields hs).1⟩
  simpa using Checks.someIn (p := fun g x => x = a g) hl (Checks.eqEdge Access.self.right h)

private theorem Checks.asc {key : α → ℕ} {a : Γ → List α} {b : Γ → α} (hk : Access key)
    (ha : Access a) (hb : Access b) : Checks (fun g => ascending key (a g) (b g) = true) := by
  obtain ⟨D, hD, hd⟩ := ha.tail.append hb.single
  obtain ⟨A, hA, ha'⟩ := ha
  obtain ⟨K, hK, hk'⟩ := hk
  refine ⟨_, polyAll2 (P := fun _ x y => decide (decodeNat (K x) < decodeNat (K y)))
    (polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp hK)
      ((polyAfterFrame.comp polyAfterFrame).comp hK)) (polyConst []) hA hD, fun s g hs => ?_⟩
  rw [all2_decode (Q := fun x y => decide (key x < key y)) (ha' s g hs) (hd s g hs)
    fun x y u v hu hv => by rw [Option.some.inj (hk' x u hu), Option.some.inj (hk' y v hv)]]
  rfl

private theorem Checks.graph {n : Γ → ℕ} {es cs : Γ → List Edge}
    (hn : Access n) (he : Access es) (hc : Access cs) :
    Checks (fun g => GraphColoring.Verification.ok (n g) (n g) (es g) (cs g) = true) := by
  obtain ⟨I, hI, hi⟩ := hn.pair (he.pair hn)
  obtain ⟨C, hC, h⟩ := hc
  refine ⟨_, (StreamScan.polyPair hI hC).comp GraphColoring.Verification.isPolyTime_gcCheck,
    fun s g hs => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, hi s g hs, h s g hs]

end Checks

/-- Compile the checks compositionally. Each quantifier ranges over a decoded list. -/
private theorem polyAccept : Checks (fun q : BranchwidthInstance × Cert => Accept q.1 q.2) := by
  unfold Accept Valid Rows Labels CutOK
  repeat' first
    | apply Checks.both
    | apply Checks.either
    | apply Checks.each
    | apply Checks.someIn
    | apply Checks.neg
    | apply Checks.imp
    | apply Checks.graph
    | apply Checks.asc
    | apply Checks.bound
    | apply Checks.count
    | apply Checks.eqNat
    | apply Checks.eqEdge
    | apply Checks.memNat
    | apply Checks.memEdge
    | exact Access.self
    | apply Access.left
    | apply Access.right
    | apply Access.tail
    | apply Access.append
    | apply Access.pair
    | apply Access.const

private def verify (F : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := BranchwidthInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && F (delimit q.1 ++ q.2)

private theorem polyVerify {F : Bits → Bool} (hF : IsPolyTime F) : IsPolyTime (verify F) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have he := polyDecodable_prod hn hn
  have hi : PolyDecodable BranchwidthInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list he) hn)
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list he)
    (polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hl))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod he hn))
        (polyDecodable_list (polyDecodable_prod hl hl)))))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hX) (hc _ hW))
    ((polyPack hX hW).comp hF)) fun ⟨x, w⟩ => ?_
  have heq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, heq, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **BRANCHWIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem branchwidth_mem_NP :
    branchwidthDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨F, hF, htest⟩ := polyAccept
  refine ⟨budget (2 * (Polynomial.X + 1)), verify F, polyVerify hF, fun x => ?_⟩
  cases hx : bitDecode (α := BranchwidthInstance) x with
  | none => simp [branchwidthDec, hx, verify]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [branchwidthDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, ha, hlen⟩ := complete_bounded hx hw hf
      refine ⟨bitEncode w, ?_, ?_⟩
      · simpa [budget] using hlen
      · simpa only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and] using
          (htest _ _ (pack_decode hx (bitDecode_bitEncode w))).mpr ha
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        have ha : Accept (n, es, K) c := (htest _ _ (pack_decode hx hw)).mp
          (by simpa [verify, hx, hw] using hv)
        have hgood := (GraphColoring.Verification.sound ha.1).1
        refine ⟨hgood, ?_⟩
        by_cases h : es.length ≤ 1
        · exact .inl h
        · exact valid_sound hgood.1 (Nat.lt_of_not_ge h) (ha.2.resolve_left h)

end MetaMathlibExt.Complexity.NPComplete.Branchwidth
