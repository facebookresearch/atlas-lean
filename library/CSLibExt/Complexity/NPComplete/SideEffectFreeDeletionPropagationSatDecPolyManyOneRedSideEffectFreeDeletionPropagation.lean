/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagationDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.SatVerifierSpec
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to side-effect-free deletion propagation

`satDec_polyManyOneRed_sideEffectFreeDeletionPropagation` composes the repository's reduction
from SAT to graph 3-coloring with a reduction from 3-coloring, rather than following the
monotone 3SAT reduction of Buneman, Khanna and Tan.

Each vertex `u` gets three join keys, one per color, and the view tuple to delete is `(0, 0)`.
Keeping the view tuple `(0, u + 1)` forces some key of `u` to survive in `R₁`, which selects a
color for `u`. For each edge and color, keeping its view tuple forces a key of one endpoint
with that color to survive in `R₂`, which is possible only if that endpoint does not select the
color.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation

open Cslib.Databases
section Helpers

open BitstringEncoding ComplexityTheory Computability Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyDecode polyEncode)

private abbrev Bits := List Bool
private abbrev Edge := ℕ × ℕ
private abbrev Row := Tuple (Fin 3) ℕ
private abbrev L := pairTuple 0 1
private abbrev R := pairTuple 1 2
private abbrev V := pairTuple 0 2

private theorem coords {x y : Fin 3} (h : x ≠ y) {a b c d : ℕ}
    (he : pairTuple x y a b = pairTuple x y c d) : a = c ∧ b = d := by
  exact ⟨by simpa [pairTuple] using congrFun he x,
    by simpa [pairTuple, Ne.symm h] using congrFun he y⟩

private theorem path {s t : Finset Row} {a b c : ℕ}
    (hs : L a b ∈ s) (ht : R b c ∈ t) : V a c ∈ view s t := by
  refine Finset.mem_image.mpr ⟨_, mem_join.mpr ⟨_, hs, _, ht, ?_, rfl⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [L, R, pairTuple]
  · funext i
    fin_cases i <;> simp [Tuple.restrict, Tuple.merge, L, R, V, pairTuple]

private theorem unpack {i : SideEffectFreeDeletionPropagationInstance} {s t : Finset Row}
    (hs : s ⊆ rel₁ i) (ht : t ⊆ rel₂ i) {z : Row} (hz : z ∈ view s t) :
    ∃ a b c, (a, b) ∈ i.1 ∧ (b, c) ∈ i.2.1 ∧ L a b ∈ s ∧ R b c ∈ t ∧ V a c = z := by
  obtain ⟨_, hj, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨u, hu, v, hv, hc, rfl⟩ := mem_join.mp hj
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hs hu))
  obtain ⟨⟨d, c⟩, hdc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (ht hv))
  have h : b = d := by simpa [pairTuple] using hc 1
  subst d
  refine ⟨a, b, c, hab, hdc, hu, hv, ?_⟩
  funext k
  fin_cases k <;> simp [V, Tuple.restrict, Tuple.merge, pairTuple]

private def key (x : Bits) (i : Fin 3) :=
  decodeNat (delimit x ++ (List.replicate i.val false ++ [true]))

private theorem code (x : Bits) (i : Fin 3) :
    encodeNat (key x i) = delimit x ++ (List.replicate i.val false ++ [true]) :=
  (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).mpr (Or.inr (by simp))

private theorem key_ne (x : Bits) (i : Fin 3) : key x i ≠ 0 := by
  intro h
  have he := code x i
  rw [h, show encodeNat 0 = [] from rfl] at he
  simp at he

private theorem key_inj {x y : Bits} {i j : Fin 3} (h : key x i = key y j) :
    x = y ∧ i = j := by
  have he := congrArg encodeNat h
  rw [code, code] at he
  have hx : x = y := by simpa using congrArg firstFrame he
  subst y
  exact ⟨rfl, Fin.ext (by simpa using congrArg List.length he)⟩

private def tag (u : ℕ) := key (encodeNat u)

private theorem tag_inj {u v : ℕ} {i j : Fin 3} (h : tag u i = tag v j) :
    u = v ∧ i = j :=
  ⟨by simpa [decode_encodeNat] using congrArg decodeNat (key_inj h).1, (key_inj h).2⟩

private def colors : List (Fin 3) := [0, 1, 2]

private theorem mem_colors (i : Fin 3) : i ∈ colors := by fin_cases i <;> decide

private def grid (n : ℕ) := List.product (List.range n) colors

private theorem grid_mem {n u : ℕ} {i : Fin 3} : (u, i) ∈ grid n ↔ u < n := by
  simp [grid, mem_colors]

private theorem grid_nd (n : ℕ) : (grid n).Nodup :=
  List.nodup_range.product (by decide : colors.Nodup)

private def base (n : ℕ) := (grid n).map fun p => ((0 : ℕ), tag p.1 p.2)

private def columns (n : ℕ) := (grid n).map fun p => (tag p.1 p.2, p.1 + 1)

private def roots (n : ℕ) := (grid n).map fun p => (tag p.1 p.2, (0 : ℕ))

private def links (endpoints : ℕ → Bits × Bits) (p : ℕ × Fin 3) : List Edge :=
  [(tag p.1 p.2, key (endpoints p.1).1 p.2), (tag p.1 p.2, key (endpoints p.1).2 p.2)]

private def db (n m : ℕ) (endpoints : ℕ → Bits × Bits) :
    SideEffectFreeDeletionPropagationInstance :=
  (base n ++ (grid m).flatMap (links endpoints), roots n ++ columns n, 0, 0)

variable {n m : ℕ} {endpoints : ℕ → List Bool × List Bool} {g : List (ℕ × ℕ)}

private def Good (n m : ℕ) (endpoints : ℕ → Bits × Bits) (g : List Edge) : Prop :=
  0 < n ∧ (∀ k, k < m → ∃ u v : ℕ, u < n ∧ v < n ∧ u ≠ v ∧ (u, v) ∈ g ∧
    endpoints k = (encodeNat u, encodeNat v)) ∧
  ∀ p ∈ g, ∃ k < m, endpoints k = (encodeNat p.1, encodeNat p.2)

private theorem left_mem {a b : ℕ} :
    (a, b) ∈ (db n m endpoints).1 ↔
      (∃ u < n, ∃ i, a = 0 ∧ b = tag u i) ∨
      ∃ k < m, ∃ i, a = tag k i ∧ (b = key (endpoints k).1 i ∨ b = key (endpoints k).2 i) := by
  simp [db, base, links, List.mem_flatMap, grid_mem, Prod.exists, eq_comm, ← and_or_left,
    exists_and_left]

private theorem right_mem {b c : ℕ} :
    (b, c) ∈ (db n m endpoints).2.1 ↔ ∃ u < n, ∃ i, b = tag u i ∧ (c = 0 ∨ c = u + 1) := by
  simp [db, roots, columns, grid_mem, Prod.exists, eq_comm, and_or_left,
    exists_or, exists_and_left]

private theorem lmem {i : SideEffectFreeDeletionPropagationInstance} {a b : ℕ}
    (h : (a, b) ∈ i.1) : L a b ∈ rel₁ i :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h, rfl⟩)

private theorem rmem {i : SideEffectFreeDeletionPropagationInstance} {b c : ℕ}
    (h : (b, c) ∈ i.2.1) : R b c ∈ rel₂ i :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h, rfl⟩)

private theorem valid (h : Good n m endpoints g) : WellFormed (db n m endpoints) := by
  have inj : Function.Injective (fun p : ℕ × Fin 3 => tag p.1 p.2) :=
    fun _ _ he => Prod.ext (tag_inj he).1 (tag_inj he).2
  refine ⟨List.nodup_append.mpr ⟨(grid_nd n).map (fun _ _ he => inj (congrArg Prod.snd he)),
    List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩, List.nodup_append.mpr
      ⟨(grid_nd n).map (fun _ _ he => inj (congrArg Prod.fst he)),
       (grid_nd n).map (fun _ _ he => inj (congrArg Prod.fst he)), ?_⟩,
    path (lmem (left_mem.mpr (.inl ⟨0, h.1, 0, rfl, rfl⟩)))
      (rmem (right_mem.mpr ⟨0, h.1, 0, rfl, .inl rfl⟩))⟩
  · rintro ⟨k, i⟩ hk
    obtain ⟨u, v, -, -, hn, -, he⟩ := h.2.1 k (grid_mem.mp hk)
    simp only [links, he, List.nodup_cons, List.mem_singleton, Prod.mk.injEq, true_and,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, and_true]
    exact fun he => hn (tag_inj he).1
  · apply (grid_nd m).imp
    intro p q hp z hz hz'
    have fst (x) (hx : z ∈ links endpoints x) : z.1 = tag x.1 x.2 := by
      simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    exact hp (inj ((fst p hz).symm.trans (fst q hz')))
  · rintro ⟨a, b⟩ ha _ hb rfl
    obtain ⟨p, -, he⟩ := List.mem_map.mp ha
    obtain ⟨q, -, hq⟩ := List.mem_flatMap.mp hb
    simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hq
    exact key_ne (encodeNat q.1) q.2 (by unfold tag at hq; grind)
  · rintro z hz _ hz' rfl
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hz
    obtain ⟨q, -, he⟩ := List.mem_map.mp hz'
    simp at he

private theorem feasible (h : Good n m endpoints g) (f : ℕ → Fin 3) (hf : ColProper f g) :
    SideEffectFreeDeletionPropagationFeasible (db n m endpoints) := by
  classical
  let d := db n m endpoints
  let sel (b : ℕ) := ∃ u, b = tag u (f u)
  let s := (rel₁ d).filter fun z => ∃ b, z = L 0 b ∧ ¬sel b
  let t := (rel₂ d).filter fun z => ∃ b, z = R b 0 ∧ sel b
  have keepL {a b} (hab : (a, b) ∈ d.1) (ha : a = 0 → sel b) :
      L a b ∈ rel₁ d \ s := by
    refine Finset.mem_sdiff.mpr ⟨lmem hab, fun hs => ?_⟩
    obtain ⟨_, x, hx, hn⟩ := Finset.mem_filter.mp hs
    obtain ⟨h0, rfl⟩ := coords (by decide) hx
    exact hn (ha h0)
  have keepR {b c} (hbc : (b, c) ∈ d.2.1) (hc : c = 0 → ¬sel b) :
      R b c ∈ rel₂ d \ t := by
    refine Finset.mem_sdiff.mpr ⟨rmem hbc, fun ht => ?_⟩
    obtain ⟨_, x, hx, hy⟩ := Finset.mem_filter.mp ht
    obtain ⟨rfl, h0⟩ := coords (by decide) hx
    exact hc h0 hy
  refine ⟨s, Finset.filter_subset _ _, t, Finset.filter_subset _ _, ?_⟩
  ext z
  rw [Finset.mem_erase]
  constructor
  · intro hz
    obtain ⟨a, b, c, hab, hbc, hl, hr, rfl⟩ :=
      unpack (i := d) Finset.sdiff_subset Finset.sdiff_subset hz
    refine ⟨fun he => ?_, path (lmem hab) (rmem hbc)⟩
    change V a c = V 0 0 at he
    obtain ⟨rfl, rfl⟩ := coords (by decide) he
    by_cases hb : sel b
    · exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨rmem hbc, b, rfl, hb⟩)
    · exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨lmem hab, b, rfl, hb⟩)
  · rintro ⟨hne, hz⟩
    obtain ⟨a, b, c, hab, hbc, -, -, rfl⟩ :=
      unpack (i := d) (Finset.Subset.refl _) (Finset.Subset.refl _) hz
    by_cases ha : a = 0
    · subst a
      obtain ⟨u, hu, _, -, hc | hc⟩ := right_mem.mp hbc
      · subst c
        exact (hne rfl).elim
      subst c
      exact path (keepL (left_mem.mpr (.inl ⟨u, hu, f u, rfl, rfl⟩)) (fun _ => ⟨u, rfl⟩))
        (keepR (right_mem.mpr ⟨u, hu, f u, rfl, .inr rfl⟩) (by simp))
    by_cases hc : c = 0
    · subst c
      rcases left_mem.mp hab with ⟨_, -, _, h0, -⟩ | ⟨k, hk, i, rfl, -⟩
      · exact (ha h0).elim
      obtain ⟨u, v, hu, hv, -, huv, he⟩ := h.2.1 k hk
      have pick : ∃ w < n, (w = u ∨ w = v) ∧ i ≠ f w := by
        by_cases hi : i = f u
        · exact ⟨v, hv, .inr rfl, hi ▸ hf (u, v) huv⟩
        exact ⟨u, hu, .inl rfl, hi⟩
      obtain ⟨w, hw, hw', hi⟩ := pick
      refine path (keepL (left_mem.mpr (.inr ⟨k, hk, i, rfl, ?_⟩)) (fun h0 => (ha h0).elim))
        (keepR (right_mem.mpr ⟨w, hw, i, rfl, .inl rfl⟩) ?_)
      · rw [he]
        rcases hw' with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      · rintro _ ⟨y, hy⟩
        obtain ⟨rfl, hi'⟩ := tag_inj hy
        exact hi hi'
    exact path (keepL hab (fun h0 => (ha h0).elim)) (keepR hbc (fun h0 => (hc h0).elim))

private theorem coloring (h : Good n m endpoints g)
    (hd : SideEffectFreeDeletionPropagationFeasible (db n m endpoints)) :
    ∃ f, ColProper f g := by
  let d := db n m endpoints
  obtain ⟨s, -, t, -, he⟩ := hd
  have survives {a b c : ℕ} (hl : (a, b) ∈ d.1) (hr : (b, c) ∈ d.2.1)
      (hne : V a c ≠ V 0 0) :
      ∃ x, (a, x) ∈ d.1 ∧ (x, c) ∈ d.2.1 ∧ L a x ∈ rel₁ d \ s ∧ R x c ∈ rel₂ d \ t := by
    have hz : V a c ∈ view (rel₁ d \ s) (rel₂ d \ t) := by
      rw [he]
      exact Finset.mem_erase.mpr ⟨hne, path (lmem hl) (rmem hr)⟩
    obtain ⟨a', x, c', hx, hy, hu, hv, hz'⟩ :=
      unpack (i := d) Finset.sdiff_subset Finset.sdiff_subset hz
    obtain ⟨rfl, rfl⟩ := coords (by decide) hz'
    exact ⟨x, hx, hy, hu, hv⟩
  have pick (u : ℕ) : ∃ i, u < n → L 0 (tag u i) ∈ rel₁ d \ s := by
    by_cases hu : u < n
    · obtain ⟨b, -, hb, hl, -⟩ := survives (left_mem.mpr (.inl ⟨u, hu, 0, rfl, rfl⟩))
        (right_mem.mpr ⟨u, hu, 0, rfl, .inr rfl⟩) (fun he => Nat.succ_ne_zero u
          (coords (by decide) he).2)
      obtain ⟨w, -, i, rfl, hw⟩ := right_mem.mp hb
      have : u = w := by omega
      subst w
      exact ⟨i, fun _ => hl⟩
    exact ⟨0, fun hlt => (hu hlt).elim⟩
  choose f hf using pick
  refine ⟨f, ?_⟩
  rintro ⟨u, v⟩ huv (hc : f u = f v)
  obtain ⟨k, hk, he'⟩ := h.2.2 (u, v) huv
  obtain ⟨u', v', hu, hv, -, -, hk'⟩ := h.2.1 k hk
  rw [he'] at hk'
  have eu : u = u' := by simpa [decode_encodeNat] using congrArg decodeNat (Prod.mk.inj hk').1
  have ev : v = v' := by simpa [decode_encodeNat] using congrArg decodeNat (Prod.mk.inj hk').2
  subst u' v'
  obtain ⟨b, hb, -, -, hr⟩ := survives
    (left_mem.mpr (.inr ⟨k, hk, f u, rfl, .inl (by rw [he']; rfl)⟩))
    (right_mem.mpr ⟨u, hu, f u, rfl, .inl rfl⟩)
    (fun hz => key_ne _ _ (coords (by decide) hz).1)
  have hl : L 0 b ∈ rel₁ d \ s := by
    rcases left_mem.mp hb with ⟨_, -, _, hz, -⟩ | ⟨l, -, i, hi, hb'⟩
    · exact (key_ne _ _ hz).elim
    obtain ⟨rfl, rfl⟩ := tag_inj hi
    rw [he'] at hb'
    rcases hb' with rfl | rfl
    · exact hf u hu
    · rw [hc]
      exact hf v hv
  have hz := path hl hr
  rw [he] at hz
  exact (Finset.mem_erase.mp hz).1 rfl

/-! ## Emitting the two relations -/

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private def edgeField (x : Bits) :=
  firstFrame (afterFrame (GraphColoring.Transducer.convF x))

private def readPair (w : Bits) (k : ℕ) :=
  let p := frameAt (encodeNat k) w
  (firstFrame p, afterFrame p)

private def bound (x : Bits) := x ++ x ++ [false]

private def build (x : Bits) :=
  db (bound x).length (frameMarks (edgeField x)).length (readPair (edgeField x))

private theorem polyNum {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun x => encodeNat (w x).length := by
  have hh (x : Bits) : firstFrame (delimit x) = x := by simpa using firstFrame_delimit x []
  simpa only [Function.comp_def, hh] using
    (hw.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

private theorem polyKey {w : Bits → Bits} (hw : IsPolyTime w) (i : Fin 3) :
    IsPolyTime fun x => encodeNat (key (w x) i) := by
  simp only [code]
  exact polyPack hw (polyConst _)

private theorem polyGrid {w : Bits → Bits} (hw : IsPolyTime w)
    (f : Bits → ℕ × Fin 3 → Bits)
    (hf : ∀ i, IsPolyTime fun s => f (afterFrame s) ((firstFrame s).length, i)) :
    IsPolyTime fun x => (grid (w x).length).flatMap (f x) := by
  have hn : IsPolyTime fun x => List.replicate (w x).length false := by
    simpa [Function.comp_def] using hw.comp (polySize Polynomial.X)
  simp only [grid, List.product, List.flatMap_assoc, List.flatMap_map]
  apply polyFlatMapRange hn
  exact polyAppend (hf 0) (polyAppend (hf 1) (polyAppend (hf 2) (polyConst [])))

private theorem polyBuild : IsPolyTime fun x => bitEncode (build x) := by
  have hid : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have hn : IsPolyTime bound := polyAppend (polyAppend hid hid) (polyConst [false])
  have he : IsPolyTime edgeField :=
    (GraphColoring.Transducer.isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hi := polyNum polyFirstFrame
  have hj : IsPolyTime fun s => encodeNat ((firstFrame s).length + 1) := by
    simpa only [List.length_append, List.length_cons, List.length_nil] using
      polyNum (polyAppend polyFirstFrame (polyConst [false]))
  have hp := polyFrameAt hi (polyAfterFrame.comp he)
  have hb : IsPolyTime fun x => bitEncode (base (bound x).length) := by
    simp only [base, bitEncode_eq_flatMap, List.flatMap_map]
    apply polyGrid hn
    intro i
    exact (polyPack (polyConst []) (polyKey hi i)).comp polyDelimit
  have hr : IsPolyTime fun x => bitEncode (roots (bound x).length) := by
    simp only [roots, bitEncode_eq_flatMap, List.flatMap_map]
    apply polyGrid hn
    intro i
    exact (polyPack (polyKey hi i) (polyConst [])).comp polyDelimit
  have hc : IsPolyTime fun x => bitEncode (columns (bound x).length) := by
    simp only [columns, bitEncode_eq_flatMap, List.flatMap_map]
    apply polyGrid hn
    intro i
    exact (polyPack (polyKey hi i) hj).comp polyDelimit
  have hl : IsPolyTime fun x => bitEncode ((grid (frameMarks (edgeField x)).length).flatMap
      (links (readPair (edgeField x)))) := by
    simp only [bitEncode_eq_flatMap, List.flatMap_assoc]
    apply polyGrid (he.comp hm)
    intro i
    exact polyPack (polyPack (polyKey hi i) (polyKey (hp.comp polyFirstFrame) i))
      (polyPack (polyPack (polyKey hi i) (polyKey (hp.comp polyAfterFrame) i)) (polyConst []))
  have append (a b : List Edge) : bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
  change IsPolyTime (fun x => delimit (bitEncode (build x).1) ++
    (delimit (bitEncode (build x).2.1) ++ bitEncode ((0, 0) : Edge)))
  simp only [build, db, append]
  exact polyPack (polyAppend hb hl) (polyPack (polyAppend hr hc) (polyConst _))

private theorem readPair_eq (k : ℕ) (hk : k < g.length) :
    readPair (bitEncode g) k = (encodeNat g[k].1, encodeNat g[k].2) := by
  have ha : frameAt (encodeNat k) (bitEncode g) = bitEncode g[k] := by
    change frameAt _ ((g.map bitEncode).map delimit).flatten = _
    rw [frameAt, undelimitBlocks_flatten_delimit]
    simp [decode_encodeNat, List.getD_eq_getElem?_getD, hk]
  rw [readPair, ha]
  change (firstFrame (delimit (encodeNat g[k].1) ++ encodeNat g[k].2),
    afterFrame (delimit (encodeNat g[k].1) ++ encodeNat g[k].2)) = _
  simp

private theorem good_of_edges (hn : 0 < n)
    (hg : ∀ p ∈ g, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    Good n (frameMarks (bitEncode g)).length (readPair (bitEncode g)) g := by
  have hm : (frameMarks (bitEncode g)).length = g.length := by
    change (frameMarks ((g.map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  rw [hm]
  refine ⟨hn, fun k hk => ?_, fun p hp => ?_⟩
  · have hp := List.getElem_mem hk
    obtain ⟨ha, hb, hc⟩ := hg _ hp
    exact ⟨_, _, ha, hb, hc, hp, readPair_eq k hk⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨k, hk, readPair_eq k hk⟩

private theorem correct (hb : ∀ p ∈ g, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    col3Dec (encodeE n g) =
      sideEffectFreeDeletionPropagationDec (bitEncode (build (encodeE n g))) := by
  let x := encodeE n g
  let gs := GraphColoring.Hardness.gad n g
  have field : edgeField x = bitEncode gs := by
    rw [edgeField, GraphColoring.Hardness.convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * g.length)) ++
      (delimit (bitEncode gs) ++ bitEncode (3 : ℕ)))) = _
    simp
  have size : n + 3 * g.length ≤ (bound x).length := by
    have aux (l : List Edge) : l.length + l.length ≤ (edgeBits l).length := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
        omega
    have := aux g
    simp only [bound, x, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hr : ∀ p ∈ g, p.1 < n ∧ p.2 < n := fun p hp => ⟨(hb p hp).1, (hb p hp).2.1⟩
  have bounds : ∀ p ∈ gs, p.1 < n + 3 * g.length ∧ p.2 < n + 3 * g.length ∧ p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨-, hu, hv, hne, -⟩ := (GraphColoring.Hardness.gad_good n g n le_rfl hr).2 p hp
    exact ⟨hu, hv, hne⟩
  have hg : Good (bound x).length (frameMarks (edgeField x)).length
      (readPair (edgeField x)) gs := by
    rw [field]
    apply good_of_edges (by simp [bound])
    intro p hp
    obtain ⟨ha, hc, hd⟩ := bounds p hp
    exact ⟨ha.trans_le size, hc.trans_le size, hd⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    ← GraphColoring.Hardness.colorable_target_iff hb]
  change (edgeGraph (n + 3 * g.length) gs).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper bounds]
  simp only [sideEffectFreeDeletionPropagationDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨fun ⟨f, hf⟩ => ⟨valid hg, feasible hg f hf⟩, fun h => coloring hg h.2⟩

end Helpers

open Cslib.Complexity.Karp in
/-- **SAT reduces to SIDE-EFFECT-FREE DELETION PROPAGATION for the project-join view `Π_{A,C}(R₁ ⋈
R₂)`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Buneman, Khanna and Tan (2002), Theorem 2.1. -/
public theorem satDec_polyManyOneRed_sideEffectFreeDeletionPropagation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sideEffectFreeDeletionPropagationDec
    := by
  refine ⟨_, isPolyTime_reduceCol.comp polyBuild, fun x => ?_⟩
  obtain ⟨n, g, hx, hg⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  exact correct hg

end MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation
