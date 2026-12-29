/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# ACHROMATIC NUMBER OF TREES belongs to NP

Proves `achromaticNumberTrees_mem_NP`. Membership is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Computability (decodeNat encodeNat)
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
  (AchromaticNumberInstance AchromaticNumberFeasible)
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree
  (VRec ascending ascending_iff)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top (decode_nat)

/-! ### The check on decoded data -/

-- The certificate carries a GRAPH COLORING certificate for the edge list with as many colors as
-- vertices, the number `q` of colors, the list `0, …, q - 1`, and one record `(v, p, d, c)` per
-- vertex `v`, listed in increasing order of `v` with depth `d` and color `c`. Only non-root
-- vertices (`v ≠ 0`) require `p` to be a neighbouring parent of smaller depth; vertex `0` (the
-- root) is exempt from the parent-edge and depth check, and completeness sets its parent to `0`.

private def dflt : VRec := (0, 0, 0, 0)

-- The depth and the color of the record at position `v`; `0` past the end.
private def dep (R : List VRec) (v : ℕ) : ℕ := (R.getD v dflt).2.2.1
private def col (R : List VRec) (v : ℕ) : ℕ := (R.getD v dflt).2.2.2

private def Good (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (cs : List (ℕ × ℕ)) (q : ℕ) (U : List ℕ)
    (R : List VRec) : Prop :=
  GraphColoring.Verification.ok n n es cs = true ∧ es.length + 1 = n ∧ R.length = n ∧
    ascending (·.1) R (n, 0, 0, 0) = true ∧
    (∀ r ∈ R, r.1 = 0 ∨ (((r.1, r.2.1) ∈ es ∨ (r.2.1, r.1) ∈ es) ∧ dep R r.2.1 < r.2.2.1)) ∧
    (∀ r ∈ R, r.2.2.2 < q) ∧ (∀ e ∈ es, col R e.1 ≠ col R e.2) ∧
    U.length = q ∧ ascending id U q = true ∧ (∀ a ∈ U, ∃ r ∈ R, r.2.2.2 = a) ∧
    (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∃ e ∈ es,
      (col R e.1 = a ∧ col R e.2 = b) ∨ (col R e.1 = b ∧ col R e.2 = a)) ∧
    0 < k ∧ k ≤ q

-- `m` strictly increasing numbers below `m` are `0, …, m - 1`.
private theorem eq_range {l : List ℕ} {m : ℕ} (hp : l.Pairwise (· < ·)) (hb : ∀ a ∈ l, a < m)
    (hl : l.length = m) : l = List.range m := by
  have hperm := (List.subperm_of_subset (hp.imp ne_of_lt) fun a ha =>
    List.mem_range.2 (hb a ha)).perm_of_length_le (by simp [hl])
  exact hperm.eq_of_pairwise (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl a)) hp
    List.pairwise_lt_range

private theorem keys_eq {R : List VRec} {n : ℕ} (hl : R.length = n)
    (ha : ascending (·.1) R (n, 0, 0, 0) = true) : R.map (·.1) = List.range n := by
  by_cases hR : R = []
  · subst hR
    simp only [List.length_nil] at hl
    simp [← hl]
  obtain ⟨-, hp, hb⟩ := ascending_iff.mp ha
  exact eq_range hp (by simpa using hb) (by simp [hl])

private theorem key_getElem {R : List VRec} {n : ℕ} (hl : R.length = n)
    (ha : ascending (·.1) R (n, 0, 0, 0) = true) {v : ℕ} (hv : v < R.length) :
    R[v].1 = v := by
  have h := congrArg (·[v]?) (keys_eq hl ha)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hv, List.getElem?_range (hl ▸ hv),
    Option.map_some, Option.some.injEq] at h
  exact h

-- A simple edge list has one edge of the graph per entry.
private theorem card_edgeSet {n k : ℕ} {es : List (ℕ × ℕ)}
    (hw : AchromaticNumber.WellFormed (n, es, k)) :
    Nat.card (Cslib.Complexity.Karp.edgeGraph n es).edgeSet = es.length := by
  classical
  obtain ⟨hnd, hs⟩ := hw
  have hs' : ∀ e ∈ es.toFinset, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es :=
    fun e he => hs e (List.mem_toFinset.mp he)
  let g : {e // e ∈ es.toFinset} → Sym2 (Fin n) := fun e =>
    s(⟨e.1.1, (hs' e.1 e.2).1⟩, ⟨e.1.2, (hs' e.1 e.2).2.1⟩)
  have hinj : Function.Injective g := by
    rintro ⟨⟨a, b⟩, h₁⟩ ⟨⟨c, d⟩, h₂⟩ h
    simp only [g, Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact ((hs' _ h₁).2.2.2 (List.mem_toFinset.mp h₂)).elim
  have hset : (Cslib.Complexity.Karp.edgeGraph n es).edgeFinset = Finset.univ.image g := by
    ext x
    induction x using Sym2.inductionOn with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro h
        change u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) at h
        rcases h.2 with h' | h'
        · exact ⟨⟨_, List.mem_toFinset.mpr h'⟩, rfl⟩
        · exact ⟨⟨_, List.mem_toFinset.mpr h'⟩, Sym2.eq_swap⟩
      · rintro ⟨⟨e, he⟩, h⟩
        rw [← SimpleGraph.mem_edgeSet, ← h]
        exact ⟨fun h' => (hs' e he).2.2.1 (congrArg Fin.val h'),
          Or.inl (List.mem_toFinset.mp he)⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hset,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
    List.toFinset_card_of_nodup hnd]

/-! ### Soundness and completeness of the decoded check -/

private theorem adj_iff {n : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  Iff.rfl

private theorem good_sound {n k q : ℕ} {es cs : List (ℕ × ℕ)} {U : List ℕ} {R : List VRec}
    (h : Good n es k cs q U R) : WellFormed (n, es, k) ∧ AchromaticNumberFeasible (n, es, k) := by
  obtain ⟨hok, hcnt, hlen, hasc, hrec, hcol, hprop, hUl, hUa, hused, hcomp, hk, hkq⟩ := h
  have hwf : AchromaticNumber.WellFormed (n, es, k) := (GraphColoring.Verification.sound hok).1
  have hn : 0 < n := by omega
  have hget : ∀ v (hv : v < n), R.getD v dflt = R[v]'(hlen ▸ hv) := fun v hv =>
    List.getD_eq_getElem _ _ _
  -- Every vertex reaches vertex `0` along records of decreasing depth.
  have hreach : ∀ m v (hv : v < n), dep R v < m →
      (Cslib.Complexity.Karp.edgeGraph n es).Reachable ⟨0, hn⟩ ⟨v, hv⟩ := by
    intro m
    induction m with
    | zero => intro v hv h; omega
    | succ m ih =>
      intro v hv hd
      have hvR : v < R.length := hlen ▸ hv
      have hr := hrec R[v] (List.getElem_mem hvR)
      rw [key_getElem hlen hasc hvR] at hr
      rcases hr with rfl | ⟨he, hlt⟩
      · rfl
      · have hp : R[v].2.1 < n := by
          rcases he with he | he
          · exact (hwf.2 _ he).2.1
          · exact (hwf.2 _ he).1
        have hne : R[v].2.1 ≠ v := by
          rcases he with he | he
          · exact fun h => (hwf.2 _ he).2.2.1 h.symm
          · exact (hwf.2 _ he).2.2.1
        have hdv : dep R v = R[v].2.2.1 := by rw [dep, hget v hv]
        refine (ih _ hp (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        rw [adj_iff]
        exact ⟨fun h => hne (congrArg Fin.val h), he.symm⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : (Cslib.Complexity.Karp.edgeGraph n es).Connected := ⟨fun u w =>
    (hreach _ u.1 u.2 (Nat.lt_succ_self _)).symm.trans (hreach _ w.1 w.2 (Nat.lt_succ_self _))⟩
  have htree : (Cslib.Complexity.Karp.edgeGraph n es).IsTree :=
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, by
      rw [card_edgeSet (k := 0) hwf, Nat.card_fin]
      exact hcnt⟩
  have hU : U = List.range q := by
    obtain ⟨-, hp, hb⟩ := ascending_iff.mp hUa
    exact eq_range (by simpa using hp) (by simpa using hb) hUl
  have hcolv : ∀ v (hv : v < n), (R.map (·.2.2.2)).getD v 0 = col R v := fun v hv => by
    rw [col, hget v hv, List.getD_eq_getElem _ _ (by simpa [hlen] using hv), List.getElem_map]
  refine ⟨⟨hwf, htree, hk⟩, q, hkq, R.map (·.2.2.2), by simp [hlen],
    fun v hv => ?_, fun c hc => ?_, fun e he => ?_, fun a ha b hb hab => ?_⟩
  · rw [hcolv v hv, col, hget v hv]
    exact hcol _ (List.getElem_mem _)
  · obtain ⟨r, hr, rfl⟩ := hused c (hU ▸ List.mem_range.mpr hc)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨i, hlen ▸ hi, by rw [hcolv i (hlen ▸ hi), col, hget i (hlen ▸ hi)]⟩
  · rw [hcolv _ (hwf.2 e he).1, hcolv _ (hwf.2 e he).2.1]
    exact hprop e he
  · obtain ⟨e, he, h⟩ := hcomp a (hU ▸ List.mem_range.mpr ha) b (hU ▸ List.mem_range.mpr hb) hab
    refine ⟨e, he, ?_⟩
    rw [hcolv _ (hwf.2 e he).1, hcolv _ (hwf.2 e he).2.1]
    exact h

-- The certificate built from a feasible instance: records give a breadth-first parent and the
-- distance to vertex `0`, and the colors of the given coloring.
private theorem good_complete {n k : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, k))
    (hf : AchromaticNumberFeasible (n, es, k)) :
    ∃ cs q R, Good n es k cs q (List.range q) R ∧ q ≤ n ∧ cs.length = es.length ∧
      (∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) ∧ R.length = n ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n := by
  classical
  obtain ⟨hwf, htree, hk⟩ := hw
  obtain ⟨q, hkq, c, hcl, hlt, hsurj, hproper, hcompl⟩ := hf
  set G := Cslib.Complexity.Karp.edgeGraph n es
  have hconn : G.Connected := htree.connected
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr hconn.nonempty
  let r₀ : Fin n := ⟨0, hn⟩
  let P : Fin n → Fin n := fun v =>
    if h : v = r₀ then r₀ else Classical.choose (SimpleGraph.exists_parent hconn h)
  have hP : ∀ v, v ≠ r₀ → G.Adj v (P v) ∧ G.dist r₀ (P v) + 1 = G.dist r₀ v := fun v h => by
    simp only [P, h]
    exact Classical.choose_spec (SimpleGraph.exists_parent hconn h)
  let R : List VRec := List.ofFn fun v : Fin n => (v.val, (P v).val, G.dist r₀ v, c.getD v 0)
  have hRl : R.length = n := List.length_ofFn
  have hRget : ∀ v : Fin n, R.getD v.val dflt = (v.val, (P v).val, G.dist r₀ v, c.getD v 0) :=
    fun v => by rw [List.getD_eq_getElem _ _ (by simp [R]), List.getElem_ofFn]
  have hmemR : ∀ r ∈ R, ∃ v : Fin n, r = (v.val, (P v).val, G.dist r₀ v, c.getD v 0) := by
    intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨v, rfl⟩
  have hcolR : ∀ v (hv : v < n), col R v = c.getD v 0 := fun v hv => by
    rw [col, hRget ⟨v, hv⟩]
  have hq : q ≤ n := by
    have hsub : Finset.range q ⊆ (Finset.range n).image fun v => c.getD v 0 := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := hsurj a (Finset.mem_range.mp ha)
      exact Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, rfl⟩
    simpa using (Finset.card_le_card hsub).trans Finset.card_image_le
  have hgc : GraphColoring.WellFormed (n, es, n) := hwf
  have hcolorable : GraphColoring.GraphColoringFeasible (n, es, n) := by
    have := (Cslib.Complexity.Karp.edgeGraph n es).selfColoring.colorable
    rwa [Fintype.card_fin] at this
  obtain ⟨cs, hok, hcsl, hcsb⟩ := GraphColoring.Verification.complete hgc hcolorable
  have hcnt : es.length + 1 = n := by
    have h := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    rwa [card_edgeSet hwf, Nat.card_fin] at h
  have hdist : ∀ v : Fin n, G.dist r₀ v < n := fun v => by
    obtain ⟨w, hw, hl⟩ := hconn.exists_path_of_dist r₀ v
    simpa [← hl] using hw.length_lt
  refine ⟨cs, q, R, ⟨hok, hcnt, hRl, ?_, ?_, ?_, ?_, List.length_range, ?_, ?_, ?_, hk, hkq⟩,
    hq, hcsl, hcsb, hRl, ?_⟩
  · refine ascending_iff.mpr ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg List.length h
      simp [hRl] at this
      omega
    · have : R.map (·.1) = List.range n := by
        apply List.ext_getElem (by simp [hRl])
        intro i h₁ h₂
        simp [R]
      rw [this]
      exact List.pairwise_lt_range
    · intro r hr
      obtain ⟨v, rfl⟩ := hmemR r hr
      exact v.2
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    by_cases hv : v = r₀
    · left
      simp [hv, r₀]
    · right
      obtain ⟨hadj, hd⟩ := hP v hv
      rw [adj_iff] at hadj
      refine ⟨hadj.2, ?_⟩
      change dep R (P v).val < G.dist r₀ v
      rw [dep, hRget]
      dsimp only
      omega
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    exact hlt v v.2
  · intro e he
    rw [hcolR _ (hwf.2 e he).1, hcolR _ (hwf.2 e he).2.1]
    exact hproper e he
  · refine ascending_iff.mpr ⟨?_, by simpa using List.pairwise_lt_range, fun a ha => ?_⟩
    · simp only [ne_eq, List.range_eq_nil]
      omega
    · simpa using ha
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := hsurj a (List.mem_range.mp ha)
    exact ⟨_, List.mem_ofFn.mpr ⟨⟨v, hv⟩, rfl⟩, rfl⟩
  · intro a ha b hb hab
    obtain ⟨e, he, h⟩ := hcompl a (List.mem_range.mp ha) b (List.mem_range.mp hb) hab
    refine ⟨e, he, ?_⟩
    rw [hcolR _ (hwf.2 e he).1, hcolR _ (hwf.2 e he).2.1]
    exact h
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    exact ⟨v.2, (P v).2, hdist v, (hlt v v.2).trans_le hq⟩

/-! ### The check on raw bit strings -/

private def eqN (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

private def ltN (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)

-- The four fields of a raw record `(v, p, d, c)`.
private def fV (ρ : Bits) : Bits := firstFrame ρ
private def fP (ρ : Bits) : Bits := firstFrame (afterFrame ρ)
private def fD (ρ : Bits) : Bits := firstFrame (afterFrame (afterFrame ρ))
private def fC (ρ : Bits) : Bits := afterFrame (afterFrame (afterFrame ρ))

-- The raw edge `e` is `(u, v)`, for the context `delimit u ++ v`.
private def joins (c e : Bits) : Bool :=
  eqN (firstFrame e) (firstFrame c) && eqN (afterFrame e) (afterFrame c)

-- The context is `delimit E ++ R`.
private def recOkRaw (c ρ : Bits) : Bool :=
  eqN (fV ρ) [] ||
    (anyF joins (delimit (fV ρ) ++ fP ρ) (firstFrame c) ||
        anyF joins (delimit (fP ρ) ++ fV ρ) (firstFrame c)) &&
      ltN (fD (frameAt (fP ρ) (afterFrame c))) (fD ρ)

private def colLtRaw (Q ρ : Bits) : Bool := ltN (fC ρ) Q

-- The context is `R`.
private def properRaw (R e : Bits) : Bool :=
  !eqN (fC (frameAt (firstFrame e) R)) (fC (frameAt (afterFrame e) R))

private def hasColRaw (a ρ : Bits) : Bool := eqN (fC ρ) a

private def usedRaw (R a : Bits) : Bool := anyF hasColRaw a R

-- The endpoints of `e` have the colors `a` and `b`; the context is
-- `delimit a ++ (delimit b ++ R)`.
private def colorsRaw (c e : Bits) : Bool :=
  eqN (fC (frameAt (firstFrame e) (afterFrame (afterFrame c)))) (firstFrame c) &&
    eqN (fC (frameAt (afterFrame e) (afterFrame (afterFrame c)))) (firstFrame (afterFrame c))

-- The context is `delimit a ++ (delimit R ++ E)`.
private def pairRaw (c b : Bits) : Bool :=
  eqN (firstFrame c) b ||
    anyF colorsRaw (delimit (firstFrame c) ++ (delimit b ++ firstFrame (afterFrame c)))
      (afterFrame (afterFrame c)) ||
    anyF colorsRaw (delimit b ++ (delimit (firstFrame c) ++ firstFrame (afterFrame c)))
      (afterFrame (afterFrame c))

-- The context is `delimit U ++ (delimit R ++ E)`.
private def completeRaw (c a : Bits) : Bool :=
  allF pairRaw (delimit a ++ afterFrame c) (firstFrame c)

private def check (N E K C Q U R : Bits) : Bool :=
  (bitDecode (α := List (ℕ × ℕ)) C).isSome && (bitDecode (α := List ℕ) U).isSome &&
    (bitDecode (α := List VRec) R).isSome &&
    GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst N E) C &&
    frameCountEq N (delimit [] ++ E) && frameCountEq N R &&
    all2 MaximumLeafSpanningTree.keyLtRaw [] R
      (afterFrame R ++ delimit (MaximumLeafSpanningTree.sentinel N)) &&
    allF recOkRaw (delimit E ++ R) R && allF colLtRaw Q R && allF properRaw R E &&
    frameCountEq Q U && all2 MaximumLeafSpanningTree.natLtRaw [] U (afterFrame U ++ delimit Q) &&
    allF usedRaw R U && allF completeRaw (delimit U ++ (delimit R ++ E)) U &&
    ltN [] K && !ltN Q K

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := AchromaticNumberInstance) x).isSome &&
    check (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame w)))

/-! ### The raw check reads the decoded data -/

private theorem nat_of_decode {b : Bits} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

-- The record read field by field from a raw frame; `[]` reads as `(0, 0, 0, 0)`.
private def rdV (ρ : Bits) : VRec :=
  (decodeNat (fV ρ), decodeNat (fP ρ), decodeNat (fD ρ), decodeNat (fC ρ))

private theorem rdV_of_decode {ρ : Bits} {r : VRec} (h : bitDecode ρ = some r) : rdV ρ = r := by
  obtain ⟨v, p, d, c⟩ := r
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨h21, h22⟩ := decode_pair_fields h2
  obtain ⟨h221, h222⟩ := decode_pair_fields h22
  simp only [rdV, fV, fP, fD, fC, nat_of_decode h1, nat_of_decode h21, nat_of_decode h221,
    nat_of_decode h222]

private theorem rdV_frameAt {R j : Bits} {rs : List VRec} (h : bitDecode R = some rs) :
    rdV (frameAt j R) = rs.getD (decodeNat j) dflt := by
  by_cases hj : decodeNat j < rs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact rdV_of_decode (frameAt_decode h hj)
  · have hnil : frameAt j R = [] := by
      change (bitDecode (α := List VRec) R) = some rs at h
      obtain ⟨L, hL, hm⟩ := Option.bind_eq_some_iff.mp h
      simp only [frameAt, hL]
      exact List.getD_eq_default _ _
        ((List.mapM_eq_some_iff_forall₂.mp hm).length_eq ▸ not_lt.mp hj)
    rw [hnil, List.getD_eq_default _ _ (not_lt.mp hj)]
    rfl

private theorem dep_frameAt {R j : Bits} {rs : List VRec} (h : bitDecode R = some rs) :
    decodeNat (fD (frameAt j R)) = dep rs (decodeNat j) := by
  rw [dep, ← rdV_frameAt h]
  rfl

private theorem col_frameAt {R j : Bits} {rs : List VRec} (h : bitDecode R = some rs) :
    decodeNat (fC (frameAt j R)) = col rs (decodeNat j) := by
  rw [col, ← rdV_frameAt h]
  rfl

private theorem joins_eq (u v : Bits) {e : Bits} {p : ℕ × ℕ} (he : bitDecode e = some p) :
    joins (delimit u ++ v) e = decide (p = (decodeNat u, decodeNat v)) := by
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  rw [Bool.eq_iff_iff]
  simp [joins, eqN, nat_of_decode h1, nat_of_decode h2, Prod.ext_iff]

private theorem any_eq_decide {α : Type} [DecidableEq α] (l : List α) (a : α) :
    l.any (fun x => decide (x = a)) = decide (a ∈ l) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨x, hx, he⟩ => of_decide_eq_true he ▸ hx, fun h => ⟨a, h, decide_eq_true rfl⟩⟩

private theorem recOkRaw_eq {E R ρ : Bits} {es : List (ℕ × ℕ)} {rs : List VRec} {r : VRec}
    (hE : bitDecode E = some es) (hR : bitDecode R = some rs) (hρ : bitDecode ρ = some r) :
    recOkRaw (delimit E ++ R) ρ = decide (r.1 = 0 ∨
      (((r.1, r.2.1) ∈ es ∨ (r.2.1, r.1) ∈ es) ∧ dep rs r.2.1 < r.2.2.1)) := by
  have hr := rdV_of_decode hρ
  simp only [rdV, Prod.ext_iff] at hr
  obtain ⟨hv, hp, hd, -⟩ := hr
  simp only [recOkRaw, firstFrame_delimit, afterFrame_delimit,
    anyF_decode (Q := fun p => decide (p = (decodeNat (fV ρ), decodeNat (fP ρ)))) hE
      fun e p he => joins_eq _ _ he,
    anyF_decode (Q := fun p => decide (p = (decodeNat (fP ρ), decodeNat (fV ρ)))) hE
      fun e p he => joins_eq _ _ he, any_eq_decide, eqN, ltN, dep_frameAt hR, hv, hp, hd,
    show decodeNat [] = 0 from rfl]
  rw [Bool.eq_iff_iff]
  simp

private theorem colLtRaw_eq (Q : Bits) {ρ : Bits} {r : VRec} (hρ : bitDecode ρ = some r) :
    colLtRaw Q ρ = decide (r.2.2.2 < decodeNat Q) := by
  have hr := rdV_of_decode hρ
  simp only [rdV, Prod.ext_iff] at hr
  simp only [colLtRaw, ltN, hr.2.2.2]

private theorem properRaw_eq {R e : Bits} {rs : List VRec} {p : ℕ × ℕ}
    (hR : bitDecode R = some rs) (he : bitDecode e = some p) :
    properRaw R e = decide (col rs p.1 ≠ col rs p.2) := by
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  rw [Bool.eq_iff_iff]
  simp [properRaw, eqN, col_frameAt hR, nat_of_decode h1, nat_of_decode h2]

private theorem usedRaw_eq {R a : Bits} {rs : List VRec} {x : ℕ} (hR : bitDecode R = some rs)
    (ha : bitDecode a = some x) : usedRaw R a = decide (∃ r ∈ rs, r.2.2.2 = x) := by
  rw [usedRaw, anyF_decode (Q := fun r => decide (r.2.2.2 = x)) hR fun ρ r hρ => by
    have hr := rdV_of_decode hρ
    simp only [rdV, Prod.ext_iff] at hr
    simp only [hasColRaw, eqN, hr.2.2.2, nat_of_decode ha]]
  rw [Bool.eq_iff_iff]
  simp

private theorem colorsRaw_eq (a b : Bits) {R e : Bits} {rs : List VRec} {p : ℕ × ℕ}
    (hR : bitDecode R = some rs) (he : bitDecode e = some p) :
    colorsRaw (delimit a ++ (delimit b ++ R)) e =
      decide (col rs p.1 = decodeNat a ∧ col rs p.2 = decodeNat b) := by
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  rw [Bool.eq_iff_iff]
  simp [colorsRaw, eqN, col_frameAt hR, nat_of_decode h1, nat_of_decode h2]

private theorem pairRaw_eq {a R E b : Bits} {rs : List VRec} {es : List (ℕ × ℕ)} {x y : ℕ}
    (hR : bitDecode R = some rs) (hE : bitDecode E = some es) (ha : bitDecode a = some x)
    (hb : bitDecode b = some y) :
    pairRaw (delimit a ++ (delimit R ++ E)) b = decide (x = y ∨ ∃ e ∈ es,
      (col rs e.1 = x ∧ col rs e.2 = y) ∨ (col rs e.1 = y ∧ col rs e.2 = x)) := by
  simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, eqN, nat_of_decode ha,
    nat_of_decode hb]
  rw [anyF_decode (P := colorsRaw) (Q := fun p => decide (col rs p.1 = x ∧ col rs p.2 = y)) hE
      fun e p he => by rw [colorsRaw_eq _ _ hR he, nat_of_decode ha, nat_of_decode hb],
    anyF_decode (P := colorsRaw) (Q := fun p => decide (col rs p.1 = y ∧ col rs p.2 = x)) hE
      fun e p he => by rw [colorsRaw_eq _ _ hR he, nat_of_decode ha, nat_of_decode hb]]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ((h | ⟨e, he, h⟩) | ⟨e, he, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, Or.inl h⟩
    · exact Or.inr ⟨e, he, Or.inr h⟩
  · rintro (h | ⟨e, he, h | h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨e, he, h⟩)
    · exact Or.inr ⟨e, he, h⟩

private theorem completeRaw_eq {U R E a : Bits} {us : List ℕ} {rs : List VRec}
    {es : List (ℕ × ℕ)} {x : ℕ} (hU : bitDecode U = some us) (hR : bitDecode R = some rs)
    (hE : bitDecode E = some es) (ha : bitDecode a = some x) :
    completeRaw (delimit U ++ (delimit R ++ E)) a = decide (∀ y ∈ us, x = y ∨ ∃ e ∈ es,
      (col rs e.1 = x ∧ col rs e.2 = y) ∨ (col rs e.1 = y ∧ col rs e.2 = x)) := by
  simp only [completeRaw, firstFrame_delimit, afterFrame_delimit]
  rw [allF_decode (Q := fun y => decide (x = y ∨ ∃ e ∈ es,
      (col rs e.1 = x ∧ col rs e.2 = y) ∨ (col rs e.1 = y ∧ col rs e.2 = x))) hU
    fun b y hb => pairRaw_eq hR hE ha hb]
  rw [Bool.eq_iff_iff]
  simp

private theorem all_iff {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    l.all (fun a => decide (P a)) = true ↔ ∀ a ∈ l, P a := by
  simp

private theorem check_iff {N E K C Q U R : Bits} {es cs : List (ℕ × ℕ)} {us : List ℕ}
    {rs : List VRec} (hE : bitDecode E = some es) (hC : bitDecode C = some cs)
    (hU : bitDecode U = some us) (hR : bitDecode R = some rs) :
    check N E K C Q U R = true ↔
      Good (decodeNat N) es (decodeNat K) cs (decodeNat Q) us rs := by
  have h1 := MaximumLeafSpanningTree.gcCheck_eq (decode_nat N) hE hC
  have h2 := MaximumLeafSpanningTree.frameCountEq_cons_nil hE N
  have h3 := frameCountEq_decode hR N
  have h4 : all2 MaximumLeafSpanningTree.keyLtRaw [] R
      (afterFrame R ++ delimit (MaximumLeafSpanningTree.sentinel N)) =
        ascending (·.1) rs (decodeNat N, 0, 0, 0) := by
    rw [all2_decode hR (MaximumLeafSpanningTree.decode_shift hR
      (MaximumLeafSpanningTree.decode_sentinel N))
      fun _ _ _ _ ha hb => MaximumLeafSpanningTree.keyLtRaw_eq [] ha hb]
    rfl
  have h5 : allF recOkRaw (delimit E ++ R) R = true ↔ ∀ r ∈ rs, r.1 = 0 ∨
      (((r.1, r.2.1) ∈ es ∨ (r.2.1, r.1) ∈ es) ∧ dep rs r.2.1 < r.2.2.1) := by
    rw [allF_decode hR fun ρ r hρ => recOkRaw_eq hE hR hρ, all_iff]
  have h6 : allF colLtRaw Q R = true ↔ ∀ r ∈ rs, r.2.2.2 < decodeNat Q := by
    rw [allF_decode hR fun ρ r hρ => colLtRaw_eq Q hρ, all_iff]
  have h7 : allF properRaw R E = true ↔ ∀ e ∈ es, col rs e.1 ≠ col rs e.2 := by
    rw [allF_decode hE fun e p he => properRaw_eq hR he, all_iff]
  have h8 := frameCountEq_decode hU Q
  have h9 : all2 MaximumLeafSpanningTree.natLtRaw [] U (afterFrame U ++ delimit Q) =
      ascending id us (decodeNat Q) := by
    rw [all2_decode hU (MaximumLeafSpanningTree.decode_shift hU (decode_nat Q))
      fun _ _ _ _ ha hb => MaximumLeafSpanningTree.natLtRaw_eq [] ha hb]
    rfl
  have h10 : allF usedRaw R U = true ↔ ∀ a ∈ us, ∃ r ∈ rs, r.2.2.2 = a := by
    rw [allF_decode hU fun a x ha => usedRaw_eq hR ha, all_iff]
  have h11 : allF completeRaw (delimit U ++ (delimit R ++ E)) U = true ↔ ∀ a ∈ us, ∀ b ∈ us,
      a ≠ b → ∃ e ∈ es, (col rs e.1 = a ∧ col rs e.2 = b) ∨ (col rs e.1 = b ∧ col rs e.2 = a) := by
    rw [allF_decode hU fun a x ha => completeRaw_eq hU hR hE ha, all_iff]
    simp only [or_iff_not_imp_left]
  have h12 : ltN [] K = true ↔ 0 < decodeNat K := by
    simp only [ltN, decide_eq_true_eq]
    rfl
  have h13 : (!ltN Q K) = true ↔ decodeNat K ≤ decodeNat Q := by
    simp [ltN]
  unfold check
  rw [hC, hU, hR, h1, h2, h3, h4, h9, h8]
  simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, h5, h6, h7,
    h10, h11, h12, h13]
  unfold Good
  simp only [and_assoc]

/-! ### The verifier is polynomial-time -/

private theorem polyFields {ρ : Bits → Bits} (h : IsPolyTime ρ) :
    IsPolyTime (fun s => fV (ρ s)) ∧ IsPolyTime (fun s => fP (ρ s)) ∧
      IsPolyTime (fun s => fD (ρ s)) ∧ IsPolyTime (fun s => fC (ρ s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact ⟨h.comp f, (h.comp a).comp f, ((h.comp a).comp a).comp f, ((h.comp a).comp a).comp a⟩

private theorem polyJoins : IsPolyTime fun s => joins (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact combine Bool.and (polyNatEq (a.comp f) (f.comp f)) (polyNatEq (a.comp a) (f.comp a))

private theorem polyRecOk : IsPolyTime fun s => recOkRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  obtain ⟨hv, hp, hd, -⟩ := polyFields a
  have hE := f.comp f
  have hR := f.comp a
  have j₁ := polyAnyF polyJoins (polyAppend (hv.comp polyDelimit) hp) hE
  have j₂ := polyAnyF polyJoins (polyAppend (hp.comp polyDelimit) hv) hE
  exact combine Bool.or (polyNatEq hv (polyConst []))
    (combine Bool.and (combine Bool.or j₁ j₂) (polyNatLt (polyFields (polyFrameAt hp hR)).2.2.1 hd))

private theorem polyColLt : IsPolyTime fun s => colLtRaw (firstFrame s) (afterFrame s) :=
  polyNatLt (polyFields polyAfterFrame).2.2.2 polyFirstFrame

private theorem polyProper : IsPolyTime fun s => properRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact polyNotB (polyNatEq (polyFields (polyFrameAt (a.comp f) f)).2.2.2
    (polyFields (polyFrameAt (a.comp a) f)).2.2.2)

private theorem polyUsed : IsPolyTime fun s => usedRaw (firstFrame s) (afterFrame s) := by
  have hc : IsPolyTime fun s => hasColRaw (firstFrame s) (afterFrame s) :=
    polyNatEq (polyFields polyAfterFrame).2.2.2 polyFirstFrame
  exact polyAnyF hc polyAfterFrame polyFirstFrame

private theorem polyColors : IsPolyTime fun s => colorsRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hR := (f.comp a).comp a
  exact combine Bool.and (polyNatEq (polyFields (polyFrameAt (a.comp f) hR)).2.2.2 (f.comp f))
    (polyNatEq (polyFields (polyFrameAt (a.comp a) hR)).2.2.2 ((f.comp a).comp f))

private theorem polyPair' : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have ha := f.comp f
  have hR := (f.comp a).comp f
  have hE := (f.comp a).comp a
  exact combine Bool.or (combine Bool.or (polyNatEq ha a)
    (polyAnyF polyColors (polyAppend (ha.comp polyDelimit)
      (polyAppend (a.comp polyDelimit) hR)) hE))
    (polyAnyF polyColors (polyAppend (a.comp polyDelimit)
      (polyAppend (ha.comp polyDelimit) hR)) hE)

private theorem polyComplete : IsPolyTime fun s => completeRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact polyAllF polyPair' (polyAppend (a.comp polyDelimit) (f.comp a)) (f.comp f)

private theorem polyCheck {N E K C Q U R : Bits → Bits} (hN : IsPolyTime N) (hE : IsPolyTime E)
    (hK : IsPolyTime K) (hC : IsPolyTime C) (hQ : IsPolyTime Q) (hU : IsPolyTime U)
    (hR : IsPolyTime R) :
    IsPolyTime fun s => check (N s) (E s) (K s) (C s) (Q s) (U s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hn := polyDecodable_nat
  have hd := combine Bool.and (combine Bool.and
    (polyDecodable_list (polyDecodable_prod hn hn) _ hC) (polyDecodable_list hn _ hU))
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn)))
      _ hR)
  have hgc := (polyPair (polyAppend (polyAppend (hN.comp polyDelimit) (hE.comp polyDelimit)) hN)
    hC).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hkey : IsPolyTime fun s => MaximumLeafSpanningTree.keyLtRaw (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt ((a.comp f).comp f) ((a.comp a).comp f)
  have hnat : IsPolyTime fun s => MaximumLeafSpanningTree.natLtRaw (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatLt (a.comp f) (a.comp a)
  have hascR := polyAll2 hkey (polyConst []) hR
    (polyAppend (hR.comp a) ((polyAppend (hN.comp polyDelimit) (polyConst [false, false])).comp
      polyDelimit))
  have hascU := polyAll2 hnat (polyConst []) hU (polyAppend (hU.comp a) (hQ.comp polyDelimit))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and hd hgc)
      (polyFrameCountEq hN (polyAppend (polyConst (delimit [])) hE)))
      (polyFrameCountEq hN hR)) hascR)
      (polyAllF polyRecOk (polyAppend (hE.comp polyDelimit) hR) hR))
      (polyAllF polyColLt hQ hR)) (polyAllF polyProper hR hE)) (polyFrameCountEq hQ hU)) hascU)
      (polyAllF polyUsed hR hU))
      (polyAllF polyComplete (polyAppend (hU.comp polyDelimit)
        (polyAppend (hR.comp polyDelimit) hE)) hU))
      (polyNatLt (polyConst []) hK)) (polyNotB (polyNatLt hQ hK))

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have hn := polyDecodable_nat
  have hd : PolyDecodable AchromaticNumberInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have h := combine Bool.and (hd _ x) (polyCheck (x.comp f) ((x.comp a).comp f)
    ((x.comp a).comp a) (w.comp f) ((w.comp a).comp f) (((w.comp a).comp a).comp f)
    (((w.comp a).comp a).comp a))
  apply polyFromRaw h
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### The certificate bound and membership -/

private def pack (C Q U R : Bits) : Bits := delimit C ++ (delimit Q ++ (delimit U ++ R))

private noncomputable def bound : Polynomial ℕ := Polynomial.C 100 * (Polynomial.X + 2) ^ 2

private theorem length_bitEncode_nat_le (a : ℕ) : (bitEncode a).length ≤ a := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem pack_size {n q l : ℕ} {es cs : List (ℕ × ℕ)} {R : List VRec}
    (hnl : n ≤ l + 1) (hcnt : es.length + 1 = n) (hq : q ≤ n) (hcsl : cs.length = es.length)
    (hcsb : ∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) (hRl : R.length = n)
    (hRb : ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n) :
    (pack (bitEncode cs) (bitEncode q) (bitEncode (List.range q)) (bitEncode R)).length ≤
      bound.eval l := by
  have hC := GraphColoring.Verification.witness_length_le cs (2 * es.length) hcsb
  have hQ := length_bitEncode_nat_le q
  have hU := MaximumLeafSpanningTree.length_encode_list_le (List.range q) (B := n) fun a ha =>
    (length_bitEncode_nat_le a).trans ((List.mem_range.mp ha).le.trans hq)
  have hR := MaximumLeafSpanningTree.length_encode_list_le R (B := 7 * n + 3) fun r hr =>
    MaximumLeafSpanningTree.length_encode_vrec_le r (hRb r hr).1 (hRb r hr).2.1 (hRb r hr).2.2.1
      (hRb r hr).2.2.2
  simp only [List.length_range, hcsl, hRl] at hU hR hC
  simp only [pack, List.length_append, length_delimit, bound, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  have hq' : q * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ hq
  have he : es.length ≤ l := by omega
  have h1 : es.length * (6 * (2 * es.length) + 3) ≤ l * (12 * l + 3) := by nlinarith
  have h2 : n * (2 * (7 * n + 3) + 1) ≤ (l + 1) * (14 * (l + 1) + 7) := by nlinarith
  have h3 : n * (2 * n + 1) ≤ (l + 1) * (2 * (l + 1) + 1) := by nlinarith
  nlinarith

private theorem check_decodes {N E K C Q U R : Bits} (h : check N E K C Q U R = true) :
    (bitDecode (α := List (ℕ × ℕ)) C).isSome ∧ (bitDecode (α := List ℕ) U).isSome ∧
      (bitDecode (α := List VRec) R).isSome := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  tauto

/-- **ACHROMATIC NUMBER OF TREES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem achromaticNumberTrees_mem_NP :
    achromaticNumberTreesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := AchromaticNumberInstance) x with
  | none => simp [achromaticNumberTreesDec, verify, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    obtain ⟨N, t, rfl, hN, ht⟩ := decoded_pair_parts hx
    obtain ⟨E, K, rfl, hE, hK⟩ := decoded_pair_parts ht
    obtain rfl : decodeNat N = n := nat_of_decode hN
    obtain rfl : decodeNat K = k := nat_of_decode hK
    simp only [achromaticNumberTreesDec, verify, hx, decide_eq_true_eq, Option.isSome_some,
      Bool.true_and, firstFrame_delimit, afterFrame_delimit]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, q, R, hgood, hq, hcsl, hcsb, hRl, hRb⟩ := good_complete hw hf
      have hcnt := hgood.2.1
      refine ⟨pack (bitEncode cs) (bitEncode q) (bitEncode (List.range q)) (bitEncode R),
        pack_size ?_ hcnt hq hcsl hcsb hRl hRb, ?_⟩
      · have := decoded_list_length_le hE
        simp only [List.length_append, length_delimit]
        omega
      · have hq' : decodeNat (bitEncode q) = q := Computability.decode_encodeNat q
        have hc := (check_iff (N := N) (K := K) (Q := bitEncode q) hE (bitDecode_bitEncode cs)
          (bitDecode_bitEncode (List.range q)) (bitDecode_bitEncode R)).mpr (by rwa [hq'])
        simpa only [pack, firstFrame_delimit, afterFrame_delimit] using hc
    · rintro ⟨w, -, hc⟩
      obtain ⟨hC, hU, hR⟩ := check_decodes hc
      obtain ⟨cs, hC⟩ := Option.isSome_iff_exists.mp hC
      obtain ⟨us, hU⟩ := Option.isSome_iff_exists.mp hU
      obtain ⟨rs, hR⟩ := Option.isSome_iff_exists.mp hR
      exact good_sound ((check_iff hE hC hU hR).mp hc)

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberTrees
