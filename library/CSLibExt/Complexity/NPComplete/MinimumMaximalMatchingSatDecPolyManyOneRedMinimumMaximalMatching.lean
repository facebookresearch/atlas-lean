/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Combinatorics.SimpleGraph.MatchingPolynomial
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import MathlibExt.Data.List.SplitLengths

/-!
# From SAT to minimum maximal matching

Start with the simple graph produced by `GraphColoring.Hardness.target` after the Karp
reduction to 3-colorability. Give each vertex a triangle, with one position per color, and
join equal positions across each original edge. A matching of one edge per triangle can leave
the chosen colors uncovered. Conversely, maximality leaves at most one position uncovered per
triangle, and the size bound forces equality. Those positions give a proper coloring.

The construction and proof here use the public graph-coloring transducer twice more as a
counter and as a source of consecutively numbered triangles. All further bit operations are
finite-state scans and concatenations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching

open Cslib.Complexity.Karp SimpleGraph

private def triangle (i : ℕ) : List (ℕ × ℕ) :=
  [(3 * i, 3 * i + 1), (3 * i + 2, 3 * i), (3 * i + 2, 3 * i + 1)]

private def layer (a : Fin 3) (e : ℕ × ℕ) : ℕ × ℕ := (3 * e.1 + a, 3 * e.2 + a)

private abbrev expand (k : ℕ) (es : List (ℕ × ℕ)) : MinimumMaximalMatchingInstance :=
  (k * 3, (List.range k).flatMap triangle ++
    (List.finRange 3).flatMap (fun a => es.map (layer a)), k)

variable {k : ℕ} {es : List (ℕ × ℕ)}

private theorem mem_triangles (u v : ℕ) :
    (u, v) ∈ (List.range k).flatMap triangle ↔
      u / 3 = v / 3 ∧ u / 3 < k ∧
        ((u % 3 = 0 ∧ v % 3 = 1) ∨ (u % 3 = 2 ∧ v % 3 ≠ 2)) := by
  simp only [List.mem_flatMap, List.mem_range, triangle, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, he⟩
    omega
  · intro h
    exact ⟨u / 3, by omega⟩

private theorem mem_layers (u v : ℕ) :
    (u, v) ∈ (List.finRange 3).flatMap (fun a => es.map (layer a)) ↔
      u % 3 = v % 3 ∧ (u / 3, v / 3) ∈ es := by
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨a, ⟨i, j⟩, hij, h⟩
    simp only [layer, Prod.mk.injEq] at h
    refine ⟨by omega, ?_⟩
    rwa [show u / 3 = i by omega, show v / 3 = j by omega]
  · rintro ⟨h, he⟩
    exact ⟨⟨u % 3, by omega⟩, _, he, Prod.ext (by dsimp [layer]; omega) (by dsimp [layer]; omega)⟩

private theorem expand_wellFormed (hk : 0 < k) (hd : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < k ∧ e.2 < k ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) :
    WellFormed (expand k es) := by
  refine ⟨⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩, hk, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun i _ => by simp [triangle], ?_⟩
    refine List.nodup_range.imp fun {i j} hij e he he' => ?_
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at he he'
    omega
  · refine List.nodup_flatMap.mpr ⟨fun a _ => hd.map ?_, ?_⟩
    · rintro ⟨u, v⟩ ⟨s, t⟩ h
      simpa [layer] using h
    · refine (List.nodup_finRange 3).imp fun {a b} hab e he he' => ?_
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
      obtain ⟨y, -, heq⟩ := List.mem_map.mp he'
      simp only [layer, Prod.mk.injEq] at heq
      omega
  · rintro ⟨u, v⟩ h e he rfl
    rw [mem_triangles] at h
    rw [mem_layers] at he
    omega
  · rintro ⟨u, v⟩ h
    simp only [List.mem_append, mem_triangles, mem_layers] at h ⊢
    rcases h with h | h
    · omega
    · obtain ⟨hu, hv, hne, hr⟩ := hb _ h.2
      dsimp only at hu hv hne hr
      refine ⟨by omega, by omega, by omega, not_or.mpr ⟨by omega, fun he => hr he.2⟩⟩
  · change k ≤ (_ ++ _ : List (ℕ × ℕ)).length
    rw [List.length_append, List.length_flatMap_range k 3 triangle (fun _ _ => rfl)]
    omega

private theorem expand_adj (i j : Fin k) (a b : Fin 3) :
    (Graph (expand k es)).Adj (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) ↔
      (i = j ∧ a ≠ b) ∨ (i ≠ j ∧ a = b ∧ ((i.val, j.val) ∈ es ∨ (j.val, i.val) ∈ es)) := by
  have div (c : Fin 3) (v : Fin k) : (c.val + 3 * v.val) / 3 = v.val := by omega
  have rem (c : Fin 3) (v : Fin k) : (c.val + 3 * v.val) % 3 = c.val := by omega
  simp only [Graph, expand, edgeGraph, fromRel_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq, finProdFinEquiv_apply_val, List.mem_append, mem_triangles, mem_layers,
    div, rem, Fin.ext_iff]
  grind

/-! ### A proper coloring leaves one independent position in each triangle. -/

private theorem feasible_of_coloring {f : ℕ → Fin 3} (hf : ColProper f es) :
    MinimumMaximalMatchingFeasible (expand k es) := by
  let p (a : Fin 3) (i : Fin k) := finProdFinEquiv (i, f i + a)
  have inj (a : Fin 3) : Function.Injective (p a) := fun _ _ h =>
    (Prod.mk.inj (finProdFinEquiv.injective h)).1
  have disj : Disjoint (Set.range (p 1)) (Set.range (p 2)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    obtain ⟨rfl, e⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
    exact (by decide : (2 : Fin 3) ≠ 1) (add_left_cancel e)
  let e (a : Fin 3) := Equiv.ofInjective (p a) (inj a)
  obtain ⟨M, hverts, hm⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
    (G := Graph (expand k es)) disj ((e 1).symm.trans (e 2)) (by
      intro x
      obtain ⟨i, rfl⟩ := (e 1).surjective x
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact (expand_adj _ _ _ _).mpr (.inl ⟨rfl, fun h =>
        (by decide : (1 : Fin 3) ≠ 2) (add_left_cancel h)⟩))
  refine ⟨M, hm, ?_, ?_⟩
  · have h := Set.ncard_union_le (Set.range (p 1)) (Set.range (p 2))
    rw [← hverts, hm.ncard_verts_eq_two_mul_ncard_edgeSet, Set.ncard_range_of_injective (inj 1),
      Set.ncard_range_of_injective (inj 2), Nat.card_fin] at h
    change M.edgeSet.ncard ≤ k
    omega
  · have miss (i : Fin k) (a : Fin 3) (h : finProdFinEquiv (i, a) ∉ M.verts) : a = f i := by
      have ht : ∀ x y : Fin 3, x = y ∨ x = y + 1 ∨ x = y + 2 := by decide
      rcases ht a (f i) with ha | rfl | rfl
      · exact ha
      · exact (h (hverts.symm ▸ Set.mem_union_left _ (Set.mem_range_self (f := p 1) i))).elim
      · exact (h (hverts.symm ▸ Set.mem_union_right _ (Set.mem_range_self (f := p 2) i))).elim
    intro u v huv _
    by_cases hu : u ∈ M.verts
    · obtain ⟨w, hw, -⟩ := hm hu
      exact ⟨w, Or.inl hw⟩
    by_cases hv : v ∈ M.verts
    · obtain ⟨w, hw, -⟩ := hm hv
      exact ⟨w, Or.inr hw⟩
    obtain ⟨⟨i, a⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := 3)).surjective u
    obtain ⟨⟨j, b⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := 3)).surjective v
    rw [expand_adj, miss i a hu, miss j b hv] at huv
    rcases huv with ⟨rfl, h⟩ | ⟨-, h, h' | h'⟩
    · exact (h rfl).elim
    · exact (hf _ h' h).elim
    · exact (hf _ h' h.symm).elim

/-! ### The size bound forces every triangle to have an uncovered position. -/

private theorem coloring_of_feasible (hb : ∀ e ∈ es, e.1 < k ∧ e.2 < k ∧ e.1 ≠ e.2)
    (h : MinimumMaximalMatchingFeasible (expand k es)) : ∃ f, ColProper f es := by
  obtain ⟨M, hm, hsize, hmax⟩ := h
  have sep {u v} (hu : u ∉ M.verts) (hv : v ∉ M.verts) (ha : (Graph (expand k es)).Adj u v) :
      False := by
    obtain ⟨w, hw | hw⟩ := hmax u v ha fun h => hu h.fst_mem
    · exact hu hw.fst_mem
    · exact hv hw.fst_mem
  -- Projection to the triangle index is injective on uncovered vertices. Since there
  -- are at least 3k - 2k of them, every triangle occurs in the image.
  let row (x : Fin (k * 3)) := ((finProdFinEquiv (m := k) (n := 3)).symm x).1
  have inj : Set.InjOn row M.vertsᶜ := by
    intro u hu v hv he
    obtain ⟨⟨i, a⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := 3)).surjective u
    obtain ⟨⟨j, b⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := 3)).surjective v
    simp only [row, Equiv.symm_apply_apply] at he
    subst j
    by_contra hne
    exact sep hu hv ((expand_adj i i a b).mpr (.inl ⟨rfl, fun e => hne (by rw [e])⟩))
  have full : row '' M.vertsᶜ = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    have hc := Set.ncard_compl_add_ncard M.verts
    change M.edgeSet.ncard ≤ k at hsize
    rw [hm.ncard_verts_eq_two_mul_ncard_edgeSet] at hc
    change _ + _ = Nat.card (Fin (k * 3)) at hc
    rw [Nat.card_fin] at hc
    rw [Set.ncard_univ, Nat.card_fin, inj.ncard_image]
    omega
  have free (i : Fin k) : ∃ a : Fin 3, finProdFinEquiv (i, a) ∉ M.verts := by
    obtain ⟨u, hu, rfl⟩ := (show i ∈ row '' M.vertsᶜ by rw [full]; trivial)
    obtain ⟨⟨j, a⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := 3)).surjective u
    refine ⟨a, ?_⟩
    simp only [row, Equiv.symm_apply_apply]
    exact hu
  choose c hc using free
  refine ⟨fun i => if h : i < k then c ⟨i, h⟩ else 0, ?_⟩
  rintro ⟨u, v⟩ he
  obtain ⟨hu, hv, hne⟩ := hb _ he
  dsimp only at hu hv hne ⊢
  rw [dite_eq_left hu, dite_eq_left hv]
  intro eq
  exact sep (hc ⟨u, hu⟩) (hc ⟨v, hv⟩) ((expand_adj _ _ _ _).mpr
    (.inr ⟨fun h => hne (congrArg Fin.val h), eq, .inl he⟩))

/-! ### The three copies of the edge list

With least significant bits first, multiplying a vertex number by three and adding the
position `a` needs only a carry in `Fin 3`, initially `a`. The first number of a pair is
delimited; the second runs to the end of the frame.
-/

open Computability BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding StreamScan FrameMap FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open GraphColoring.Hardness
open GraphColoring.Transducer (convF isPolyTime_convF)

private def digit (c : Fin 3) (b : Bool) : Fin 3 × Bool :=
  let v := c.val + if b then 3 else 0
  (⟨v / 2, by unfold v; split <;> omega⟩, decide (v % 2 = 1))

private theorem digit_spec (c : Fin 3) {n : ℕ} (hn : n ≠ 0) :
    let d := digit c (decide (n % 2 = 1))
    encodeNat (3 * n + c.val) = d.2 :: encodeNat (3 * (n / 2) + d.1.val) := by
  rw [TM2Recursive.encodeNat_eq_cons (show 3 * n + c.val ≠ 0 by omega)]
  simp only [digit, List.cons.injEq, decide_eq_decide, decide_eq_true_eq]
  split <;> exact ⟨by omega, congrArg encodeNat (by omega)⟩

private def layerStep (a : Fin 3) : Option Bool × Fin 3 → Bool → (Option Bool × Fin 3) × List Bool
  | (some false, c), false => ((none, a), delimit (encodeNat c.val))
  | (some false, c), true => ((some true, c), [])
  | (some true, c), b => ((some false, (digit c b).1), [true, (digit c b).2])
  | (none, c), b => ((none, (digit c b).1), [(digit c b).2])

private def layerEnd (q : Option Bool × Fin 3) := encodeNat q.2.val

private theorem scan_layer (a : Fin 3) (e : ℕ × ℕ) :
    scan (layerStep a) layerEnd (some false, a) (bitEncode e) = bitEncode (layer a e) := by
  have second (n : ℕ) (c : Fin 3) : scan (layerStep a) layerEnd (none, c) (encodeNat n) =
      encodeNat (3 * n + c.val) := by
    induction n using Nat.strong_induction_on generalizing c with
    | ind n ih =>
      by_cases h : n = 0
      · subst n; simp [TM2Recursive.encodeNat_zero, scan, layerEnd]
      rw [TM2Recursive.encodeNat_eq_cons h, digit_spec c h, scan]
      simp only [layerStep, List.singleton_append, ih (n / 2) (by omega)]
  obtain ⟨u, v⟩ := e
  suffices ∀ c : Fin 3, scan (layerStep a) layerEnd (some false, c)
      (delimit (encodeNat u) ++ encodeNat v) =
      delimit (encodeNat (3 * u + c.val)) ++ encodeNat (3 * v + a.val) from this a
  intro c
  induction u using Nat.strong_induction_on generalizing c with
  | ind u ih =>
    by_cases h : u = 0
    · subst u
      simp only [TM2Recursive.encodeNat_zero, delimit, List.cons_append, List.nil_append, scan,
        layerStep, second, Nat.mul_zero, Nat.zero_add]
    rw [TM2Recursive.encodeNat_eq_cons h, digit_spec c h]
    simp only [delimit, List.cons_append, scan, layerStep, List.nil_append, ih (u / 2) (by omega)]

private def copyLayer (a : Fin 3) := frameMap (layerStep a) layerEnd (some false, a)

private theorem copyLayer_spec (a : Fin 3) (es : List (ℕ × ℕ)) :
    copyLayer a (bitEncode es) = bitEncode (es.map (layer a)) := by
  change frameMap _ _ _ ((es.map bitEncode).map delimit).flatten =
    (((es.map (layer a)).map bitEncode).map delimit).flatten
  rw [frameMap_frames]
  simp only [List.map_map, Function.comp_def, scan_layer]

/-! ### Numbering the triangles

Feed the graph-coloring transducer one dummy edge `(0,0)` per input bit, starting at zero.
The first output field counts three vertices per bit. Of each six-edge gadget keep just
edges three, four and five: the triangle on the three consecutive fresh labels. This use of
the transducer needs only its encoding identity, not well-formedness of the dummy input.
-/

private def generate (x : List Bool) :=
  convF (scan (fun (_ : Unit) _ => ((), [false, false])) (fun _ => [false]) () x)

private theorem generate_spec (x : List Bool) :
    generate x = bitEncode (target 0 (List.replicate x.length (0, 0))) := by
  rw [← convF_encodeE, generate]
  congr 1
  induction x with
  | nil => rfl
  | cons b x ih => rw [scan, ih, List.length_cons, List.replicate_succ]; rfl

private def selectStep (q : Fin 6 × Bool) (b : Bool) : (Fin 6 × Bool) × List Bool :=
  ((if q.2 || b then q.1 else q.1 + 1, !q.2 && b),
    if 2 ≤ q.1.val ∧ q.1.val ≤ 4 then [b] else [])

private def selectFrom (i : Fin 6) := scan selectStep (fun _ => []) (i, false)

private theorem select_frame (i : Fin 6) (p r : List Bool) :
    selectFrom i (delimit p ++ r) =
      (if 2 ≤ i.val ∧ i.val ≤ 4 then delimit p else []) ++ selectFrom (i + 1) r := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    unfold selectFrom at *
    simp only [delimit, List.cons_append, scan, selectStep, Bool.false_or, Bool.true_or,
      Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, ↓reduceIte, ih]
    split <;> rfl

private theorem select_gad (m t : ℕ) :
    selectFrom 0 (bitEncode (gad (3 * t) (List.replicate m (0, 0)))) =
      bitEncode ((List.range' t m).flatMap triangle) := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, gad, List.range'_succ, List.flatMap_cons]
    simp only [gadget, triangle, List.cons_append, List.nil_append, bitEncode_cons]
    rw [select_frame, select_frame, select_frame, select_frame, select_frame, select_frame]
    rw [show 3 * t + 3 = 3 * (t + 1) by omega]
    exact congrArg (fun l => delimit (bitEncode (3 * t, 3 * t + 1)) ++
      (delimit (bitEncode (3 * t + 2, 3 * t)) ++ (delimit (bitEncode (3 * t + 2, 3 * t + 1)) ++ l)))
      (ih (t + 1))

/-! ### Assembly and correctness on the full range of the SAT reduction -/

-- For a unary graph code of length L we can afford 3L triangles, padding the graph
-- with isolated vertices. `generate` on three copies of the input gives both the
-- triangle edges and the new vertex count; on one copy it gives the bound.
private def assemble (x : List Bool) : List Bool :=
  let g := generate (x ++ x ++ x)
  let edges := firstFrame (afterFrame (convF x))
  delimit (firstFrame g) ++ (delimit (selectFrom 0 (firstFrame (afterFrame g)) ++
    (copyLayer 0 edges ++ (copyLayer 1 edges ++ copyLayer 2 edges))) ++ firstFrame (generate x))

private theorem poly_assemble : IsPolyTime (assemble ∘ reduceCol) := by
  have gen : IsPolyTime generate := (polyScan _ _ _).comp isPolyTime_convF
  have hx := isPolyTime_reduceCol
  have hg := (polyAppend (polyAppend hx hx) hx).comp gen
  have layers (a : Fin 3) : IsPolyTime (fun x => copyLayer a
      (firstFrame (afterFrame (convF (reduceCol x))))) :=
    (((hx.comp isPolyTime_convF).comp polyAfterFrame).comp polyFirstFrame).comp (polyFrameMap _ _ _)
  exact polyPack (hg.comp polyFirstFrame) (polyPack (polyAppend
    (((hg.comp polyAfterFrame).comp polyFirstFrame).comp (polyScan selectStep _ _))
    (polyAppend (layers 0) (polyAppend (layers 1) (layers 2)))) ((hx.comp gen).comp polyFirstFrame))

private theorem assemble_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    assemble (encodeE n es) = bitEncode (expand (3 * (encodeE n es).length) (gad n es)) := by
  have enc (v : ℕ) (l : List (ℕ × ℕ)) (b : ℕ) :
      bitEncode (v, l, b) = delimit (bitEncode v) ++ (delimit (bitEncode l) ++ bitEncode b) := rfl
  rw [assemble, generate_spec, convF_encodeE, generate_spec]
  simp only [target, expand, enc, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
    Nat.zero_add, List.length_append, copyLayer_spec]
  generalize (encodeE n es).length = m
  have sel := select_gad (3 * m) 0
  rw [Nat.mul_zero, ← List.range_eq_range'] at sel
  rw [show m + m + m = 3 * m by omega, show 3 * (3 * m) = 3 * m * 3 by omega, sel,
    show List.finRange 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bitEncode_eq_flatMap,
    List.flatMap_append]

private theorem expand_correct {n : ℕ} (hk : 0 < k) (hle : n ≤ k)
    (hw : GraphColoring.WellFormed (n, es, 3)) :
    minimumMaximalMatchingDec (bitEncode (expand k es)) =
      GraphColoring.graphColoringDec (bitEncode (n, es, 3)) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have hk' := expand_wellFormed hk hw.1 fun e he =>
    ⟨(hb e he).1.trans_le hle, (hb e he).2.1.trans_le hle, (hw.2 e he).2.2⟩
  apply Bool.eq_iff_iff.mpr
  simp only [minimumMaximalMatchingDec, GraphColoring.graphColoringDec, bitDecode_bitEncode,
    decide_eq_true_eq, hk', hw, true_and]
  change _ ↔ (edgeGraph n es).Colorable 3
  rw [colorable_iff_exists_colProper hb]
  exact ⟨coloring_of_feasible (fun e he =>
    ⟨(hb e he).1.trans_le hle, (hb e he).2.1.trans_le hle, (hb e he).2.2⟩),
    fun ⟨_, hf⟩ => feasible_of_coloring hf⟩

/-- **SAT reduces to MINIMUM MAXIMAL MATCHING.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT10]; Yannakakis and Gavril
(1980). -/
public theorem satDec_polyManyOneRed_minimumMaximalMatching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumMaximalMatchingDec := by
  refine ⟨assemble ∘ reduceCol, poly_assemble, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, assemble_spec,
    ← graphColoringDec_target hb]
  have hlen : es.length ≤ (edgeBits es).length := by
    clear hx hb
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  have hsize : n + 3 * es.length < 3 * (encodeE n es).length := by
    rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  exact (expand_correct (by omega) hsize.le
    (wellFormed_target fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)).symm

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatching
