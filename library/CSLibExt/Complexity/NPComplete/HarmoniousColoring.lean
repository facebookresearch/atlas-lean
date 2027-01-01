/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HarmoniousColoringDefs
public import CSLibExt.Complexity.NPComplete.HarmoniousColoringMemNP
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to harmonious coloring

For `satDec_polyManyOneRed_harmoniousColoring`, start with the CLIQUE instance on
`n` vertices. Add a universal vertex to its complement and take the disjoint union
with a clique of order `k`. The universal vertex forces its component to use all
`n + 1` colors injectively. The colors reused on the separate clique must therefore
correspond to an independent set in that component.

Historical credit for NP-hardness, Hopcroft and Krishnamoorthy (1983) (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

section Helpers

variable {k n : ℕ} {bs : List Bool}

private def flag (k n : ℕ) (bs : List Bool) (p : ℕ × ℕ) : Bool :=
  if p.1 < k ∨ p.2 < k then decide (p.1 < k ∧ p.2 < k)
  else if p.1 = k ∨ p.2 = k then true
  else !adjBits n bs (p.1 - (k + 1)) (p.2 - (k + 1))

private def target (k n : ℕ) (bs : List Bool) : HarmoniousColoringInstance :=
  (k + (n + 1), edgesOfBits (k + (n + 1)) ((pairs (k + (n + 1))).map (flag k n bs)), n + 1)

private abbrev G (k n : ℕ) (bs : List Bool) : SimpleGraph (Fin (k + (n + 1))) :=
  Graph (target k n bs)

private theorem adjacency (u v : Fin (k + (n + 1))) :
    (G k n bs).Adj u v ↔ u ≠ v ∧ flag k n bs (u.val, v.val) = true := by
  let es := (target k n bs).2.1
  have mem (i j : Fin (k + (n + 1))) (h : i < j) :
      (i.val, j.val) ∈ es ↔ flag k n bs (i.val, j.val) = true := by
    unfold es target
    rw [mem_edges (by simp) h j.isLt, adjBits_map_pairs _ h j.isLt]
  have rev (i j : Fin (k + (n + 1))) (h : i < j) : (j.val, i.val) ∉ es :=
    fun he => h.not_gt (edge_increasing he).1
  change (u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es)) ↔ _
  refine and_congr_right fun h => ?_
  rcases lt_or_gt_of_ne h with hl | hl
  · simp only [mem _ _ hl, rev _ _ hl, or_false]
  · rw [or_iff_right (rev _ _ hl), mem _ _ hl]
    simp only [flag, or_comm (a := v.val < k), or_comm (a := v.val = k),
      and_comm (a := v.val < k), adjBits_comm n bs (v.val - (k + 1))]

private def leftV (n : ℕ) (i : Fin k) : Fin (k + (n + 1)) := ⟨i.val, by omega⟩

private def rightV (k : ℕ) (i : Fin (n + 1)) : Fin (k + (n + 1)) :=
  ⟨k + i.val, by omega⟩

private theorem left_adj {i j : Fin k} (h : i ≠ j) :
    (G k n bs).Adj (leftV n i) (leftV n j) := by
  rw [adjacency]
  exact ⟨fun e => h (Fin.ext (congrArg (fun x : Fin (k + (n + 1)) => x.val) e)),
    by simp [flag, leftV]⟩

private theorem right_adj (i j : Fin (n + 1)) :
    (G k n bs).Adj (rightV k i) (rightV k j) ↔
      i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ adjBits n bs (i.val - 1) (j.val - 1) = false) := by
  rw [adjacency]
  simp only [rightV, flag, ne_eq, Fin.ext_iff, Nat.add_left_cancel_iff, Nat.add_sub_add_left]
  rw [ite_eq_right (by omega)]
  split
  · simp only [and_true]
    omega
  · rw [Bool.not_eq_true']
    grind

private theorem components {u v : Fin (k + (n + 1))} (h : (G k n bs).Adj u v) :
    (∃ i j, u = leftV n i ∧ v = leftV n j) ∨
    (∃ i j, u = rightV k i ∧ v = rightV k j) := by
  have hf := (adjacency u v).mp h |>.2
  unfold flag at hf
  by_cases hl : u.val < k ∨ v.val < k
  · rw [ite_eq_left hl, decide_eq_true_eq] at hf
    exact .inl ⟨⟨_, hf.1⟩, ⟨_, hf.2⟩, rfl, rfl⟩
  · exact .inr ⟨⟨u.val - k, by omega⟩, ⟨v.val - k, by omega⟩,
      Fin.ext (Nat.add_sub_of_le (by omega)).symm, Fin.ext (Nat.add_sub_of_le (by omega)).symm⟩

private theorem buildColor {s : Finset (Fin n)} (hs : (toGraph n bs).IsNClique k s) :
    HarmoniousColoringFeasible (target k n bs) := by
  let e := (Finset.equivFinOfCardEq hs.card_eq).symm
  let f (i : Fin k) := (e i).val.succ
  have inj : Function.Injective f := fun _ _ h =>
    e.injective (Subtype.ext (Fin.succ_injective _ h))
  have avoid (i j : Fin k) : ¬ (G k n bs).Adj (rightV k (f i)) (rightV k (f j)) := by
    rw [right_adj]
    rintro ⟨hne, ha⟩
    have hd : (e i).val ≠ (e j).val := fun h => hne (congrArg Fin.succ h)
    have hb : adjBits n bs (e i).val.val (e j).val.val = true :=
      (hs.1 (e i).property (e j).property hd).2
    simp [f, hb] at ha
  let c (u : Fin (k + (n + 1))) : Fin (n + 1) :=
    if h : u.val < k then f ⟨_, h⟩ else ⟨u.val - k, by omega⟩
  have cl (i : Fin k) : c (leftV n i) = f i := by simp [c, leftV]
  have cr (i : Fin (n + 1)) : c (rightV k i) = i := by simp [c, rightV]
  have proper : ∀ {u v}, (G k n bs).Adj u v → c u ≠ c v := by
    intro u v huv
    rcases components huv with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
    · rw [cl, cl]
      exact fun h => huv.ne (congrArg (leftV n) (inj h))
    · rw [cr, cr]
      exact (right_adj i j).mp huv |>.1
  have unique : ∀ {u v x y}, (G k n bs).Adj u v → (G k n bs).Adj x y →
      c u = c x → c v = c y → s(u, v) = s(x, y) := by
    intro u v x y huv hxy hx hy
    rcases components huv with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ <;>
      rcases components hxy with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ <;>
      simp only [cl, cr] at hx hy
    · rw [inj hx, inj hy]
    · exact (avoid i j (by rwa [hx, hy])).elim
    · exact (avoid a b (by rwa [← hx, ← hy])).elim
    · rw [hx, hy]
  refine ⟨SimpleGraph.Coloring.mk c proper, ?_⟩
  intro u v x y huv hxy he
  change s(c u, c v) = s(c x, c y) at he
  rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact unique huv hxy hx hy
  · exact (unique huv hxy.symm hx hy).trans Sym2.eq_swap

private theorem recover (hk : k ≤ n) (hc : HarmoniousColoringFeasible (target k n bs)) :
    ∃ s, (toGraph n bs).IsNClique k s := by
  obtain ⟨c, hh⟩ := hc
  let d : Fin (n + 1) → Fin (n + 1) := fun i => c (rightV k i)
  have star (i : Fin (n + 1)) (hi : i ≠ 0) : (G k n bs).Adj (rightV k 0) (rightV k i) :=
    (right_adj _ _).mpr ⟨Ne.symm hi, Or.inl rfl⟩
  have inj : Function.Injective d := by
    intro i j he
    by_cases hi : i = 0
    · subst i
      exact Classical.byContradiction fun h => c.valid (star j (Ne.symm h)) he
    by_cases hj : j = 0
    · subst j
      exact Classical.byContradiction fun h => c.valid (star i h) he.symm
    have heq := hh _ _ _ _ (star i hi) (star j hj)
      (congrArg (fun z => s(d 0, z)) he)
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact Fin.ext (Nat.add_left_cancel (congrArg (fun x : Fin (k + (n + 1)) => x.val) h))
    · exact ((star j hj).ne h).elim
  have sur := Finite.surjective_of_injective inj
  choose f hf using fun i : Fin k => sur (c (leftV n i))
  have pair (i j : Fin k) (h : i ≠ j) :
      f i ≠ f j ∧ (f i).val ≠ 0 ∧ (f j).val ≠ 0 ∧
      adjBits n bs ((f i).val - 1) ((f j).val - 1) = true := by
    have a : (G k n bs).Adj (leftV n i) (leftV n j) := left_adj h
    have ne : f i ≠ f j := fun e =>
      c.valid a ((hf i).symm.trans ((congrArg d e).trans (hf j)))
    have hn : ¬ (G k n bs).Adj (rightV k (f i)) (rightV k (f j)) := by
      intro b
      have eq := hh _ _ _ _ b a (congrArg₂ (fun x y => s(x, y)) (hf i) (hf j))
      rcases Sym2.eq_iff.mp eq with ⟨he, _⟩ | ⟨he, _⟩ <;>
        have hv := congrArg (fun x : Fin (k + (n + 1)) => x.val) he <;>
        simp only [rightV, leftV] at hv <;> omega
    rw [right_adj] at hn
    exact ⟨ne, fun h => hn ⟨ne, .inl h⟩, fun h => hn ⟨ne, .inr (.inl h)⟩,
      Bool.eq_true_of_not_eq_false fun h => hn ⟨ne, .inr (.inr h)⟩⟩
  let g (i : Fin k) : Fin n := ⟨(f i).val - 1, by have := i.isLt; have := (f i).isLt; omega⟩
  have gi : Function.Injective g := by
    intro i j e
    by_contra h
    obtain ⟨hne, hi, hj, _⟩ := pair i j h
    have he : (f i).val - 1 = (f j).val - 1 := congrArg Fin.val e
    exact hne (Fin.ext (by omega))
  refine ⟨Finset.univ.image g, ⟨?_, by simp [Finset.card_image_of_injective _ gi]⟩⟩
  intro u hu v hv h
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨h, (pair i j (fun e => h (congrArg g e))).2.2.2⟩

/-! ## Encoding the graph -/

private def row (k n i : ℕ) : Bits :=
  List.replicate (n + 1) false ++ List.replicate (k - (i + 1)) true

private theorem constantRow {m : ℕ} {f : ℕ → Bool} {b : Bool}
    (h : ∀ i < m, f i = b) : (List.range m).reverse.map f = List.replicate m b := by
  convert (List.map_eq_replicate_iff (l := (List.range m).reverse) (f := f) (b := b)).mpr
    (fun i hi => h i (by simpa using hi)) using 1
  simp

private theorem matrix (k : ℕ) (hb : bs.length = (pairs n).length) :
    (pairs (k + (n + 1))).map (flag k n bs) =
      (List.range k).flatMap (row k n) ++ (List.replicate n true ++ bs.map Bool.not) := by
  induction k with
  | zero =>
    rw [Nat.zero_add, KGVerify.pairs_succ, List.map_append, List.map_map, List.map_map]
    simp only [List.range_zero, List.flatMap_nil, List.nil_append]
    congr 1
    · apply constantRow
      intro i _
      simp [flag]
    · apply List.ext_getElem (by simp [hb])
      intro i hi hi'
      simp only [List.getElem_map, Function.comp_apply, flag, Nat.not_lt_zero, or_self,
        Nat.succ_ne_zero, ↓reduceIte, Nat.zero_add, Nat.add_sub_cancel]
      rw [List.length_map] at hi
      have he := List.getElem_mem (l := pairs n) (n := i) hi
      obtain ⟨hlt, hlt'⟩ := mem_pairs.mp
        (show ((pairs n)[i].1, (pairs n)[i].2) ∈ pairs n from he)
      rw [adjBits_eq_getElem hb hlt hlt']
      simp only [Prod.mk.eta, (pairs_nodup n).idxOf_getElem]
  | succ k ih =>
    rw [Nat.succ_add, KGVerify.pairs_succ, List.map_append, List.map_map, List.map_map,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    have shift : flag (k + 1) n bs ∘ (fun p : ℕ × ℕ => (p.1 + 1, p.2 + 1)) =
        flag k n bs := by
      funext p
      simp [flag, Nat.add_sub_add_right]
    have next : (fun a : ℕ => row (k + 1) n a.succ) = row k n := by
      funext i
      simp [row]
    rw [shift, next, ih]
    congr 1
    rw [List.range_add, List.reverse_append, List.map_append, ← List.map_reverse, List.map_map]
    simp only [row, Nat.add_sub_cancel, Nat.zero_add]
    congr 1
    · apply constantRow
      intro i _
      simp [flag]
    · apply constantRow
      intro i hi
      simp [flag, hi]

-- Read either the first unary field or the suffix following its terminator.
private def part (front : Bool) : Bits → Bits :=
  scan (fun reading b => (reading && b,
    if front then if reading && b then [true] else [] else if reading then [] else [b]))
    (fun _ => []) true

private theorem part_field (front : Bool) (m : ℕ) (x : Bits) :
    part front (List.replicate m true ++ false :: x) =
      if front then List.replicate m true else x := by
  induction m with
  | zero =>
    cases front <;> simp [part, scan] <;> induction x <;> simp_all [scan]
  | succ m ih =>
    cases front <;> simp_all [part, List.replicate_succ, scan]

private theorem polyPart (front : Bool) : IsPolyTime (part front) := polyScan _ _ _

private theorem polyMap (f : Bool → Bool) : IsPolyTime (fun x : Bits => x.map f) := by
  convert polyScan (fun (_ : Unit) b => ((), [f b])) (fun _ => []) () using 1
  funext x
  induction x <;> simp_all [scan]

private theorem fill {f : Bits → Bits} (hf : IsPolyTime f) (b : Bool) :
    IsPolyTime (fun x => List.replicate (f x).length b) := by
  convert hf.comp (polyMap fun _ => b) using 1
  funext x
  exact (List.map_eq_replicate_iff.mpr (fun _ _ => rfl)).symm

private def width (x : Bits) := (part true x).length
private def order (x : Bits) := width (part false x)

private theorem polyKG {a b : Bits → ℕ} {f : Bits → Bits}
    (ha : IsPolyTime fun x => List.replicate (a x) true)
    (hb : IsPolyTime fun x => List.replicate (b x) true) (hf : IsPolyTime f) :
    IsPolyTime fun x => encodeKG (a x) (b x) (f x) :=
  polyAppend ha (polyAppend (polyConst [false])
    (polyAppend hb (polyAppend (polyConst [false]) hf)))

-- The independent-set to vertex-cover machine computes the difference of two unary fields.
private theorem polyDifference {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => List.replicate ((f x).length - (g x).length) true := by
  have h := polyKG (fill hg true) (fill hf true) (polyConst [])
  have hd := (h.comp isPolyTime_isToVc).comp (polyPart true)
  convert polyIte ((polyPair hf hg).comp polyLengthLe) hd (polyConst []) using 1
  funext x
  simp only [Function.comp_apply, decide_eq_true_eq, isToVc, decodeKG_encodeKG]
  by_cases he : (g x).length ≤ (f x).length
  · simp [he, encodeKG, part_field]
  · simp [he, Nat.sub_eq_zero_of_le (le_of_not_ge he)]

private def dataBits (x : Bits) :=
  (List.range (width x)).flatMap (row (width x) (order x)) ++
    (List.replicate (order x) true ++ (part false (part false x)).map Bool.not)

private theorem polyData : IsPolyTime dataBits := by
  have hk := polyPart true
  have hn := (polyPart false).comp hk
  have hr : IsPolyTime fun s => row (width (afterFrame s)) (order (afterFrame s))
      (firstFrame s).length := by
    have hp := fill (polyAfterFrame.comp hn) false
    have hi := polyAppend polyFirstFrame (polyConst [true])
    have hd := polyDifference (polyAfterFrame.comp hk) hi
    simp only [Function.comp_def, List.length_append, List.length_singleton] at hd
    simp only [row, List.replicate_succ]
    exact polyAppend (polyAppend (polyConst [false]) hp) hd
  exact polyAppend (polyFlatMapRange (n := width) (f := fun x => row (width x) (order x))
    (fill hk false) hr) (polyAppend (fill hn true)
      (((polyPart false).comp (polyPart false)).comp (polyMap Bool.not)))

-- The edge-list converter emits an additional fourth field. Retain just the first three.
private def project (x : Bits) : Bits :=
  delimit (firstFrame x) ++
    (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame (afterFrame x)))

private def translate (x : Bits) : Bits :=
  if width x ≤ order x then
    project (cliqueToDensest (encodeKG (order x + 1) (width x + (order x + 1)) (dataBits x)))
  else []

private theorem polyTranslate : IsPolyTime translate := by
  have hp : IsPolyTime project := polyPack polyFirstFrame
    (polyPack (polyAfterFrame.comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame))
  have hk := polyPart true
  have hn := (polyPart false).comp hk
  have hq : IsPolyTime fun x => List.replicate (order x + 1) true := by
    simp only [List.replicate_succ]
    exact polyAppend (polyConst [true]) (fill hn true)
  have ht : IsPolyTime fun x => List.replicate (width x + (order x + 1)) true := by
    simp only [List.replicate_add (width _)]
    exact polyAppend (fill hk true) hq
  have h := ((polyKG hq ht polyData).comp isPolyTime_cliqueToDensest).comp hp
  convert polyIte ((polyPair hn hk).comp polyLengthLe) h (polyConst []) using 1
  funext x
  simp only [translate, Function.comp_apply, decide_eq_true_eq, order, width]
  split
  · exact ite_eq_left (by assumption)
  · exact ite_eq_right (by assumption)

private theorem project_eq (a : ℕ) (es : List (ℕ × ℕ)) (b d : ℕ) :
    project (bitEncode (a, es, b, d)) = bitEncode (a, es, b) := by
  change project (delimit (bitEncode a) ++
    (delimit (bitEncode es) ++ (delimit (bitEncode b) ++ bitEncode d))) = _
  simp only [project, firstFrame_delimit, afterFrame_delimit]
  rfl

private theorem correct (k n : ℕ) (bs : Bits) (hb : bs.length = (pairs n).length) :
    cliqueDec (encodeKG k n bs) = harmoniousColoringDec (translate (encodeKG k n bs)) := by
  have hw : width (encodeKG k n bs) = k := by simp [width, encodeKG, part_field]
  have ho : order (encodeKG k n bs) = n := by simp [order, width, encodeKG, part_field]
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, translate, hw, ho]
  split_ifs with hk
  · have hd : dataBits (encodeKG k n bs) = (pairs (k + (n + 1))).map (flag k n bs) := by
      rw [dataBits, hw, ho, matrix k hb]
      simp [encodeKG, part_field]
    rw [hd, cliqueToDensest, decodeKG_encodeKG]
    simp only [List.length_map, ↓reduceIte, project_eq]
    change _ ↔ harmoniousColoringDec (bitEncode (target k n bs)) = true
    have wf : WellFormed (target k n bs) :=
      ⟨wellFormed_edges _ (n + 1) _, Nat.succ_pos _⟩
    simp only [harmoniousColoringDec, bitDecode_bitEncode, decide_eq_true_eq, and_iff_right wf]
    exact ⟨fun ⟨_, h⟩ => buildColor h, recover hk⟩
  · rw [show harmoniousColoringDec [] = false from rfl, Bool.false_eq_true, iff_false]
    rintro ⟨s, h⟩
    have hle := Finset.card_le_univ s
    rw [h.card_eq, Fintype.card_fin] at hle
    exact hk hle

end Helpers

/-- **SAT reduces to HARMONIOUS COLORING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Hopcroft and Krishnamoorthy (1983). -/
public theorem satDec_polyManyOneRed_harmoniousColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec harmoniousColoringDec
    := by
  refine ⟨translate ∘ reduceClique, isPolyTime_reduceClique.comp polyTranslate, fun x => ?_⟩
  rw [Function.comp_apply, satDec_eq_cliqueDec_reduceClique]
  unfold reduceClique
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact correct 1 0 [] rfl
  | some φ => exact correct φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring
