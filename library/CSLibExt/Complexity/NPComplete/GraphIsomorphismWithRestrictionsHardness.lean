/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictionsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.KemenyScoreHardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Combinatorics.SimpleGraph.RookGraph

/-!
# SAT reduces to GRAPH ISOMORPHISM WITH RESTRICTIONS

Use the same rook graph on both sides, on a square of side `3 * n` for a 3-COLOR input
with `n` vertices. Divide each axis into three bands of length `n`. Require diagonal cells
to go to diagonal cells and each cell `(i, j)` listed as an input edge to go to a cell
whose two coordinates are in different bands.

The image of `(i, i)` gives the color of `i`. The image of `(i, j)` must see both images
of the diagonal cells, so it tests exactly those colors. Conversely, permuting each triple
of copies of a vertex on both axes realizes any coloring. This construction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions

open MetaMathlibExt BitstringEncoding Cslib.Complexity.Karp

private abbrev Cell := ℕ × ℕ
private abbrev Board (m : ℕ) := Fin m × Fin m

private def cells (m : ℕ) := List.range m ×ˢ List.range m
private def index (m : ℕ) (p : Cell) := p.2 + m * p.1

-- Both edge lists and restrictions are obtained by selecting pairs of cells.
private def table (m : ℕ) (xs : List Cell) (test : Cell → Cell → Bool) : List Cell :=
  ((xs ×ˢ cells m).filter fun z => test z.1 z.2).map fun z => (index m z.1, index m z.2)

private def forward (p q : Cell) : Bool :=
  decide ((p.1 = q.1 ∧ p.2 < q.2) ∨ (p.2 = q.2 ∧ p.1 < q.1))

private def offDiag (p q : Cell) : Bool := decide (p.1 = p.2 ∧ q.1 ≠ q.2)

private def band (n i : ℕ) : Fin 3 := if i < n then 0 else if i < n + n then 1 else 2

private def monochrome (n : ℕ) (_p q : Cell) : Bool := decide (band n q.1 = band n q.2)

private def edges (m : ℕ) := table m (cells m) forward

private def target (n : ℕ) (es : List Cell) : GraphIsomorphismWithRestrictionsInstance :=
  let m := 3 * n
  (m * m, edges m, edges m, table m (cells m) offDiag ++ table m es (monochrome n))

variable {m n : ℕ} {es xs : List Cell} {test : Cell → Cell → Bool}

private theorem in_cells {p : Cell} : p ∈ cells m ↔ p.1 < m ∧ p.2 < m := by
  rcases p with ⟨i, j⟩
  simp [cells]

private def coords (p : Board m) : Cell := (p.1.val, p.2.val)

private theorem coords_mem (p : Board m) : coords p ∈ cells m :=
  in_cells.mpr ⟨p.1.isLt, p.2.isLt⟩

private theorem index_lt {p : Cell} (h : p ∈ cells m) : index m p < m * m :=
  (finProdFinEquiv (⟨p.1, (in_cells.mp h).1⟩, ⟨p.2, (in_cells.mp h).2⟩)).isLt

private theorem index_inj {p q : Cell} (hp : p ∈ cells m) (hq : q ∈ cells m)
    (h : index m p = index m q) : p = q := by
  have he : ((⟨p.1, (in_cells.mp hp).1⟩, ⟨p.2, (in_cells.mp hp).2⟩) : Board m) =
      (⟨q.1, (in_cells.mp hq).1⟩, ⟨q.2, (in_cells.mp hq).2⟩) :=
    finProdFinEquiv.injective (Fin.ext h)
  exact congrArg coords he

private theorem table_entry {e : Cell} (he : e ∈ table m xs test) :
    ∃ p ∈ xs, ∃ q ∈ cells m, test p q = true ∧ (index m p, index m q) = e := by
  simpa only [table, List.mem_map, List.mem_filter, List.mem_product, Prod.exists,
    and_assoc, exists_and_left] using he

private theorem mem_table (hs : xs ⊆ cells m) {p q : Cell} (hp : p ∈ cells m)
    (hq : q ∈ cells m) : (index m p, index m q) ∈ table m xs test ↔ p ∈ xs ∧ test p q = true := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, ht, he⟩ := table_entry h
    obtain rfl := index_inj (hs ha) hp (Prod.mk.inj he).1
    obtain rfl := index_inj hb hq (Prod.mk.inj he).2
    exact ⟨ha, ht⟩
  · rintro ⟨h, ht⟩
    exact List.mem_map.mpr ⟨(p, q), List.mem_filter.mpr ⟨List.mem_product.mpr ⟨h, hq⟩, ht⟩, rfl⟩

private theorem mem_edges {p q : Cell} (hp : p ∈ cells m) (hq : q ∈ cells m) :
    (index m p, index m q) ∈ edges m ↔
      (p.1 = q.1 ∧ p.2 < q.2) ∨ (p.2 = q.2 ∧ p.1 < q.1) := by
  rw [edges, mem_table (List.Subset.refl _) hp hq, and_iff_right hp, forward, decide_eq_true_eq]

private theorem wellFormed (h : es ⊆ cells (3 * n)) : WellFormed (target n es) := by
  have hg (k : ℕ) : (edges k).Nodup ∧ ∀ e ∈ edges k, e.1 < k * k ∧ e.2 < k * k ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges k := by
    constructor
    · have hd : (cells k).Nodup := List.nodup_range.product List.nodup_range
      refine (List.Nodup.filter _ (hd.product hd)).map_on ?_
      intro a ha b hb he
      obtain ⟨ha₁, ha₂⟩ := List.mem_product.mp (List.mem_filter.mp ha).1
      obtain ⟨hb₁, hb₂⟩ := List.mem_product.mp (List.mem_filter.mp hb).1
      exact Prod.ext (index_inj ha₁ hb₁ (Prod.mk.inj he).1) (index_inj ha₂ hb₂ (Prod.mk.inj he).2)
    · intro e he
      obtain ⟨p, hp, q, hq, ht, rfl⟩ := table_entry he
      rw [forward, decide_eq_true_eq] at ht
      refine ⟨index_lt hp, index_lt hq, fun heq => ?_, ?_⟩
      · obtain rfl := index_inj hp hq heq
        omega
      · rw [mem_edges hq hp]
        omega
  refine ⟨hg _, hg _, fun e he => ?_⟩
  have bound {ys : List Cell} (hy : ys ⊆ cells (3 * n)) {f : Cell → Cell → Bool}
      (hm : e ∈ table (3 * n) ys f) : e.1 < 3 * n * (3 * n) ∧ e.2 < 3 * n * (3 * n) := by
    obtain ⟨p, hp, q, hq, -, rfl⟩ := table_entry hm
    exact ⟨index_lt (hy hp), index_lt hq⟩
  exact (List.mem_append.mp he).elim (bound (List.Subset.refl _)) (bound h)

-- Numbering the cells gives the graph in the actual edge-list encoding.
private def numbering (m : ℕ) : SimpleGraph.rookGraph m m ≃g edgeGraph (m * m) (edges m) where
  toEquiv := finProdFinEquiv
  map_rel_iff' := by
    intro p q
    change finProdFinEquiv p ≠ finProdFinEquiv q ∧
      ((index m (coords p), index m (coords q)) ∈ edges m ∨
        (index m (coords q), index m (coords p)) ∈ edges m) ↔ _
    rw [mem_edges (coords_mem p) (coords_mem q), mem_edges (coords_mem q) (coords_mem p),
      SimpleGraph.rookGraph_adj, ne_eq, Equiv.apply_eq_iff_eq]
    simp only [coords, ne_eq, Prod.ext_iff, Fin.ext_iff]
    omega

private theorem feasible_iff (h : es ⊆ cells (3 * n)) :
    GraphIsomorphismWithRestrictionsFeasible (target n es) ↔
      ∃ π : SimpleGraph.rookGraph (3 * n) (3 * n) ≃g SimpleGraph.rookGraph (3 * n) (3 * n),
        ∀ p, (p.1 = p.2 → (π p).1 = (π p).2) ∧
          (coords p ∈ es → band n (π p).1 ≠ band n (π p).2) := by
  let e := numbering (3 * n)
  have good (p q : Board (3 * n)) : ((e p).val, (e q).val) ∉ (target n es).2.2.2 ↔
      (p.1 = p.2 → q.1 = q.2) ∧ (coords p ∈ es → band n q.1 ≠ band n q.2) := by
    change (index (3 * n) (coords p), index (3 * n) (coords q)) ∉
      table (3 * n) (cells (3 * n)) offDiag ++ table (3 * n) es (monochrome n) ↔ _
    rw [List.mem_append, mem_table (List.Subset.refl _) (coords_mem p) (coords_mem q),
      mem_table h (coords_mem p) (coords_mem q), and_iff_right (coords_mem p)]
    rw [offDiag, decide_eq_true_eq, monochrome, decide_eq_true_eq]
    simp only [coords, ne_eq, Fin.ext_iff]
    tauto
  let G := edgeGraph (3 * n * (3 * n)) (edges (3 * n))
  change (∃ π : G ≃g G, ∀ v, (v.val, (π v).val) ∉ (target n es).2.2.2) ↔ _
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨(e.trans π).trans e.symm, fun p => (good p _).mp ?_⟩
    simp only [RelIso.trans_apply, RelIso.apply_symm_apply]
    exact hπ (e p)
  · rintro ⟨π, hπ⟩
    refine ⟨(e.symm.trans π).trans e, fun v => ?_⟩
    obtain ⟨p, rfl⟩ := e.surjective v
    simp only [RelIso.trans_apply, RelIso.symm_apply_apply]
    exact (good p (π p)).mpr (hπ p)

private theorem realize (n : ℕ) (c : ℕ → Fin 3) :
    ∃ σ : Equiv.Perm (Fin (3 * n)), ∀ i, i.val < n → band n (σ i) = c i := by
  let e : Fin 3 × Fin n ≃ Fin (3 * n) := finProdFinEquiv
  let shift := Equiv.prodCongrLeft (fun j : Fin n => Equiv.swap 0 (c j))
  refine ⟨e.symm.trans (shift.trans e), fun i hi => ?_⟩
  let j : Fin n := ⟨i, hi⟩
  have he : e (0, j) = i := Fin.ext (by change j.val + n * 0 = i.val; simp [j])
  have hb (a : Fin 3) : band n (e (a, j)) = a := by
    change band n (j.val + n * a.val) = a
    have := j.isLt
    fin_cases a <;> simp [band]
    split_ifs <;> omega
  change band n (e (shift (e.symm i))) = c i
  rw [show e.symm i = (0, j) from e.symm_apply_eq.mpr he.symm]
  change band n (e (Equiv.swap 0 (c j) 0, j)) = c i
  rw [Equiv.swap_apply_left, hb]

private theorem correct (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = graphIsomorphismWithRestrictionsDec (bitEncode (target n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hs : es ⊆ cells (3 * n) := by
    intro e he
    have := hr e he
    rw [in_cells]
    omega
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [graphIsomorphismWithRestrictionsDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed hs, true_and, feasible_iff hs]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨σ, hσ⟩ := realize n c
    let π : SimpleGraph.rookGraph (3 * n) (3 * n) ≃g SimpleGraph.rookGraph (3 * n) (3 * n) :=
      { toEquiv := Equiv.prodCongr σ σ
        map_rel_iff' := by
          intro x y
          simp [SimpleGraph.rookGraph_adj, Prod.ext_iff] }
    refine ⟨π, fun p => ⟨fun he => congrArg σ he, fun hp => ?_⟩⟩
    obtain ⟨hi, hj⟩ := hr _ hp
    change band n (σ p.1) ≠ band n (σ p.2)
    rw [hσ p.1 hi, hσ p.2 hj]
    exact hc _ hp
  · rintro ⟨π, hπ⟩
    let d (i : Fin (3 * n)) := (π (i, i)).1
    have hd (i : Fin (3 * n)) : π (i, i) = (d i, d i) := Prod.ext rfl ((hπ _).1 rfl).symm
    refine ⟨fun i => if hi : i < 3 * n then band n (d ⟨i, hi⟩) else 0, ?_⟩
    rintro ⟨i, j⟩ he
    obtain ⟨hi, hj, hne⟩ := hb _ he
    dsimp only at hi hj hne
    let u : Fin (3 * n) := ⟨i, by omega⟩
    let v : Fin (3 * n) := ⟨j, by omega⟩
    have huv : u ≠ v := fun h => hne (congrArg Fin.val h)
    have hdiff : d u ≠ d v := by
      intro h
      have heq : π (u, u) = π (v, v) := by rw [hd, hd, h]
      exact huv (congrArg Prod.fst (π.injective heq))
    have ha := (π.map_rel_iff (a := (u, v)) (b := (u, u))).mpr
      ⟨fun h => huv (congrArg Prod.snd h).symm, Or.inl rfl⟩
    have hb' := (π.map_rel_iff (a := (u, v)) (b := (v, v))).mpr
      ⟨fun h => huv (congrArg Prod.fst h), Or.inr rfl⟩
    rw [hd u, SimpleGraph.rookGraph_adj] at ha
    rw [hd v, SimpleGraph.rookGraph_adj] at hb'
    have hc := (hπ (u, v)).2 he
    dsimp only
    rw [dite_eq_left u.isLt, dite_eq_left v.isLt]
    change band n (d u) ≠ band n (d v)
    dsimp only at ha hb'
    rcases ha.2 with h | h <;> rcases hb'.2 with k | k
    · exact (hdiff (h.symm.trans k)).elim
    · rwa [← h, ← k]
    · rw [← h, ← k]; exact hc.symm
    · exact (hdiff (h.symm.trans k)).elim

/-! ### Emitting tables

Use the framed-list traversal and unary graph parser from `KemenyScoreHardness`. Enumerate
pairs of cells in unary, then convert the coordinates to binary to test the pairs and
compute the two vertex numbers.
-/

open KemenyScore (Emits frames unary pack arcCode graphInput parseGraph)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)
open Computability ComplexityTheory Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

section

variable {α β γ : Type} {s : α → Bits}

private theorem emitProduct {xs : α → List β} {ys : α → List γ} {u : β → Bits} {v : γ → Bits}
    (hx : Emits s fun x => frames u (xs x)) (hy : Emits s fun x => frames v (ys x)) :
    Emits s fun x => frames (fun p : β × γ => pack (u p.1) (v p.2)) (xs x ×ˢ ys x) := by
  have h := hy.each (out := fun x i => (ys x).flatMap fun j => delimit (pack (u i) (v j))) hx (by
    have z := Emits.self fun z : α × β => pack (frames v (ys z.1)) (u z.2)
    exact z.snd.each (out := fun a j => delimit (pack (u a.2) (v j))) z.fst
      (Emits.self _ |>.frame) false) false
  change Emits s (fun x => frames _ ((xs x).product (ys x)))
  simpa only [frames, List.product, List.flatMap_assoc, List.flatMap_map, Bool.false_eq_true,
    ↓reduceIte] using h

private theorem emitIndex {k : α → ℕ} {p : α → Cell} (hk : Emits s fun x => unary (k x))
    (hp : Emits s fun x => arcCode (p x)) : Emits s fun x => bitEncode (index (k x) (p x)) := by
  change Emits s fun x => pack (unary (p x).1) (unary (p x).2) at hp
  obtain ⟨_, hw, ew⟩ := hk.binary
  obtain ⟨_, hi, ei⟩ := hp.fst.binary
  obtain ⟨_, hj, ej⟩ := hp.snd.binary
  refine ⟨_, polyEncodeAdd hj (polyEncodeMul hw hi), fun x => ?_⟩
  simp only [ei, ej, ew, BinaryNatEncoding.bitEncode_nat, decode_encodeNat, index]

-- Tests read the size and four coordinates as binary numbers.
private def Testable (t : ℕ → Cell → Cell → Bool) : Prop :=
  ∀ {a b c d e : Bits → Bits}, IsPolyTime a → IsPolyTime b → IsPolyTime c → IsPolyTime d →
    IsPolyTime e → IsPolyTime fun x => t (decodeNat (a x)) (decodeNat (b x), decodeNat (c x))
      (decodeNat (d x), decodeNat (e x))

private theorem forward_test : Testable (fun _ => forward) := by
  intro a b c d e _ hb hc hd he
  convert IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyNatEq hb hd) (polyNatLt hc he))
    (IsPolyTime.combine Bool.and (polyNatEq hc he) (polyNatLt hb hd)) using 2 with x
  rw [Bool.eq_iff_iff]
  simp [forward]

private theorem diag_test : Testable (fun _ => offDiag) := by
  intro a b c d e _ hb hc hd he
  convert IsPolyTime.combine Bool.and (polyNatEq hb hc) (polyNotB (polyNatEq hd he)) using 2 with x
  rw [Bool.eq_iff_iff]
  simp only [offDiag, decide_eq_true_eq]
  simp

private theorem band_test : Testable monochrome := by
  intro a b c d e ha _ _ hd he
  have h := polyEncodeAdd ha ha
  have same {u : Bits → Bits} (hu : IsPolyTime u) :=
    IsPolyTime.combine (fun x y => x == y) (polyNatLt hd hu) (polyNatLt he hu)
  convert IsPolyTime.combine Bool.and (same ha) (same h) using 2 with x
  rw [Bool.eq_iff_iff]
  simp only [monochrome, decode_encodeNat, Bool.and_eq_true, beq_iff_eq, decide_eq_decide,
    decide_eq_true_eq, band]
  split_ifs <;> omega

private theorem emitTable {r : α → ℕ} {ls : α → List Cell} {t : ℕ → Cell → Cell → Bool}
    (hr : Emits s fun x => unary (r x)) (hl : Emits s fun x => frames arcCode (ls x))
    (ht : Testable t) : Emits s fun x => bitEncode (table (3 * r x) (ls x) (t (r x))) := by
  have hk := hr.calcSize (m := fun x => 3 * r x) (Polynomial.C 3 * Polynomial.X) (by simp)
  have hc : Emits s fun x => frames arcCode (cells (3 * r x)) := emitProduct hk.range hk.range
  let chunk (n : ℕ) (z : Cell × Cell) := if t n z.1 z.2 then
    delimit (bitEncode (index (3 * n) z.1, index (3 * n) z.2)) else []
  have h := hr.each (out := fun x => chunk (r x)) (emitProduct hl hc) (by
    have hctx := Emits.self fun z : α × (Cell × Cell) =>
      pack (unary (r z.1)) (pack (arcCode z.2.1) (arcCode z.2.2))
    have hm := hctx.fst.calcSize (m := fun z => 3 * r z.1) (Polynomial.C 3 * Polynomial.X) (by simp)
    have hp := hctx.snd.fst
    have hq := hctx.snd.snd
    obtain ⟨_, hw, ew⟩ := ((emitIndex hm hp).pair (emitIndex hm hq)).frame
    change Emits _ (fun z : α × Cell × Cell => pack (unary z.2.1.1) (unary z.2.1.2)) at hp
    change Emits _ (fun z : α × Cell × Cell => pack (unary z.2.2.1) (unary z.2.2.2)) at hq
    obtain ⟨_, ha, ea⟩ := hctx.fst.binary
    obtain ⟨_, hb, eb⟩ := hp.fst.binary
    obtain ⟨_, hc, ec⟩ := hp.snd.binary
    obtain ⟨_, hd, ed⟩ := hq.fst.binary
    obtain ⟨_, he, ee⟩ := hq.snd.binary
    refine ⟨_, polyIte (ht ha hb hc hd he) hw
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []), fun z => ?_⟩
    simp only [ea, eb, ec, ed, ee, ew, BinaryNatEncoding.bitEncode_nat, decode_encodeNat, chunk]
    rfl) false
  convert h using 1
  funext x
  simp only [table, bitEncode_eq_flatMap, List.flatMap_map, Bool.false_eq_true, ↓reduceIte]
  generalize ls x ×ˢ cells (3 * r x) = zs
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.filter_cons, List.flatMap_cons, ← ih]
    unfold chunk
    split <;> simp

end

private theorem emitTarget : Emits graphInput fun g => bitEncode (target g.1 g.2) := by
  have hn := parseGraph.fst
  have hk := hn.calcSize (m := fun g => 3 * g.1) (Polynomial.C 3 * Polynomial.X) (by simp)
  have hc : Emits graphInput fun g => frames arcCode (cells (3 * g.1)) :=
    emitProduct hk.range hk.range
  have he := emitTable hn hc (@forward_test)
  have hr := (emitTable hn hc (@diag_test)).append (emitTable hn parseGraph.snd (@band_test))
  have hsize := hk.calcSize (m := fun g => (3 * g.1) * (3 * g.1))
    (Polynomial.X * Polynomial.X) (by simp)
  simp only [bitEncode_eq_flatMap, ← List.flatMap_append] at hr
  simp only [← bitEncode_eq_flatMap] at hr
  exact hsize.binary.pair (he.pair (he.pair hr))

/-- **SAT reduces to GRAPH ISOMORPHISM WITH RESTRICTIONS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Lubiw (1981). -/
public theorem satDec_polyManyOneRed_graphIsomorphismWithRestrictions :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphIsomorphismWithRestrictionsDec := by
  obtain ⟨f, hf, he⟩ := emitTarget
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, h⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  exact (correct h).trans (congrArg graphIsomorphismWithRestrictionsDec (he (n, es)).symm)

end MetaMathlibExt.Complexity.NPComplete.GraphIsomorphismWithRestrictions
