/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import CSLibExt.Complexity.NPComplete.ClosestStringMemNP

/-!
# SAT reduces to CLOSEST STRING

`MetaMathlibExt.Complexity.NPComplete.ClosestString.satDec_polyManyOneRed_closestString`
reduces SAT through three-coloring. Each vertex gets four bits. The two constant strings
force a center of weight half its length. A vertex string forces at least two zeros in the
block, so some color position among the first three is zero. For each edge and color, a
string with just those two positions set forbids both endpoints from choosing that color.

Source: J. K. Lanctot et al., "Distinguishing string selection problems" (2003); M. Frances and A.
Litman, "On covering problems of codes" (1997).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

open Cslib.Complexity Karp PolynomialEncoding
open MetaMathlibExt.BitstringEncoding

private abbrev Block := Bool × Bool × Bool × Bool
private abbrev Row := ℕ → Block

private def bits (b : Block) := [b.1, b.2.1, b.2.2.1, b.2.2.2]

private def word (n : ℕ) (r : Row) := (List.range n).flatMap fun i => bits (r i)

private theorem word_succ (n : ℕ) (r : Row) :
    word (n + 1) r = bits (r 0) ++ word n (fun i => r (i + 1)) := by
  simp only [word, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

private theorem word_length (n : ℕ) (r : Row) : (word n r).length = 4 * n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [word_succ, List.length_append, ih]; simp [bits]; omega

private theorem word_surj {n : ℕ} {s : List Bool} (h : s.length = 4 * n) :
    ∃ r, s = word n r := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at h
    exact ⟨fun _ => (false, false, false, false), h⟩
  | succ n ih =>
    obtain _ | ⟨a, s⟩ := s
    · simp at h
    obtain _ | ⟨b, s⟩ := s
    · simp at h; omega
    obtain _ | ⟨c, s⟩ := s
    · simp at h; omega
    obtain _ | ⟨d, s⟩ := s
    · simp at h; omega
    obtain ⟨r, rfl⟩ := ih (s := s) (by simp at h; omega)
    refine ⟨fun | 0 => (a, b, c, d) | i + 1 => r i, ?_⟩
    rw [word_succ]
    rfl

private def distBits (s t : List Bool) :=
  ((s.zip t).filter (fun p => !(p.1 == p.2))).length

private def cost (a b : Block) := distBits (bits a) (bits b)

private def distRows (n : ℕ) (c r : Row) := distBits (word n c) (word n r)

private theorem dist_succ (n : ℕ) (c r : Row) :
    distRows (n + 1) c r = cost (c 0) (r 0) +
      distRows n (fun i => c (i + 1)) (fun i => r (i + 1)) := by
  rw [distRows, word_succ, word_succ, distBits,
    List.zip_append (by simp [bits] : (bits (c 0)).length = (bits (r 0)).length),
    List.filter_append, List.length_append]
  rfl

private def replaceAt (r : Row) (j : ℕ) (b : Block) : Row :=
  fun i => if i = j then b else r i

private theorem dist_replace {n j : ℕ} (hj : j < n) (c r : Row) (b : Block) :
    distRows n c (replaceAt r j b) + cost (c j) (r j) =
      distRows n c r + cost (c j) b := by
  induction n generalizing j c r with
  | zero => omega
  | succ n ih =>
    rw [dist_succ, dist_succ]
    cases j with
    | zero => simp [replaceAt]; omega
    | succ j =>
      have h := ih (j := j) (by omega) (fun i => c (i + 1)) (fun i => r (i + 1))
      simpa [replaceAt, Nat.add_assoc] using! h

private def solid (b : Bool) : Block := (b, b, b, b)

private def base (b : Bool) : Row := fun _ => solid b

private theorem complementary (n : ℕ) (c : Row) :
    distRows n c (base false) + distRows n c (base true) = 4 * n := by
  have h : ∀ a : Block, cost a (solid false) + cost a (solid true) = 4 := by
    simp only [Block, Prod.forall]
    decide
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [dist_succ, dist_succ]
    specialize ih (fun i => c (i + 1))
    specialize h (c 0)
    unfold base at ih ⊢
    omega

private def mark (k : Fin 3) : Block := (decide (k = 0), decide (k = 1), decide (k = 2), false)

private def colorBlock (k : Fin 3) : Block :=
  (decide (k ≠ 0), decide (k ≠ 1), decide (k ≠ 2), false)

private def readColor (a : Block) : Fin 3 :=
  if a.1 = false then 0 else if a.2.1 = false then 1 else 2

private theorem chosen_zero : ∀ a : Block, cost a (solid false) ≤ cost a (solid true) →
    cost a (mark (readColor a)) = cost a (solid false) + 1 := by
  simp only [Block, Prod.forall]
  decide

private theorem color_cost : ∀ k : Fin 3, ∀ b : Bool, cost (colorBlock k) (solid b) = 2 := by
  decide

private theorem edge_cost : ∀ a b k : Fin 3, a ≠ b →
    cost (colorBlock a) (mark k) + cost (colorBlock b) (mark k) ≤ 4 := by
  decide

private def vertex (j : ℕ) := replaceAt (base true) j (solid false)

private def edge (e : ℕ × ℕ) (k : Fin 3) :=
  replaceAt (replaceAt (base false) e.1 (mark k)) e.2 (mark k)

private def rows (n : ℕ) (es : List (ℕ × ℕ)) : List Row :=
  base false :: base true :: ((List.range n).map vertex ++
    es.flatMap fun e => [edge e 0, edge e 1, edge e 2])

private def make (n : ℕ) (es : List (ℕ × ℕ)) : ClosestStringInstance :=
  ((rows n es).map (word n), n + n)

private theorem uniform (n : ℕ) (es : List (ℕ × ℕ)) : WellFormed (make n es) := by
  intro s hs t ht
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
  rw [word_length, word_length]

private theorem feasible_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    ClosestStringFeasible (make n es) ↔
      ∃ c, ∀ r ∈ rows n es, distRows n c r ≤ n + n := by
  constructor
  · rintro ⟨s, hs, h⟩
    change s.length = (word n (base false)).length at hs
    obtain ⟨c, rfl⟩ := word_surj (hs.trans (word_length _ _))
    exact ⟨c, fun r hr => h _ (List.mem_map_of_mem hr)⟩
  · rintro ⟨c, h⟩
    refine ⟨word n c, ?_, fun s hs => ?_⟩
    · change _ = (word n (base false)).length
      rw [word_length, word_length]
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact h r hr

private theorem edge_dist {n : ℕ} {e : ℕ × ℕ} (he : e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (c : Row) (k : Fin 3) :
    distRows n c (edge e k) + cost (c e.1) (solid false) + cost (c e.2) (solid false) =
      distRows n c (base false) + cost (c e.1) (mark k) + cost (c e.2) (mark k) := by
  have h₁ := dist_replace he.1 c (base false) (mark k)
  have h₂ := dist_replace he.2.1 c (replaceAt (base false) e.1 (mark k)) (mark k)
  rw [show replaceAt (base false) e.1 (mark k) e.2 = base false e.2 by
    simp [replaceAt, Ne.symm he.2.2]] at h₂
  unfold edge
  unfold base at *
  omega

private theorem colored_base (n : ℕ) (f : ℕ → Fin 3) (b : Bool) :
    distRows n (colorBlock ∘ f) (base b) = n + n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [dist_succ]
    change cost (colorBlock (f 0)) (solid b) +
      distRows n (colorBlock ∘ fun i => f (i + 1)) (base b) = _
    rw [color_cost, ih]
    omega

private theorem feasible_of_proper {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {f : ℕ → Fin 3} (hf : ColProper f es) :
    ClosestStringFeasible (make n es) := by
  have good (e) (he : e ∈ es) (k : Fin 3) :
      distRows n (colorBlock ∘ f) (edge e k) ≤ n + n := by
    have h := edge_dist (hb e he) (colorBlock ∘ f) k
    rw [colored_base] at h
    simp only [Function.comp_apply, color_cost] at h
    have := edge_cost _ _ k (hf e he)
    omega
  apply (feasible_iff n es).2
  refine ⟨colorBlock ∘ f, fun r hr => ?_⟩
  simp only [rows, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨e, he, h⟩
  · exact (colored_base n f false).le
  · exact (colored_base n f true).le
  · have h := dist_replace hj (colorBlock ∘ f) (base true) (solid false)
    rw [colored_base] at h
    change distRows n _ (vertex j) + cost (colorBlock (f j)) (solid true) = _ at h
    simp only [Function.comp_apply, color_cost, Nat.add_right_cancel_iff] at h
    exact h.le
  · rcases h with rfl | rfl | rfl <;> exact good e he _

private theorem proper_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hf : ClosestStringFeasible (make n es)) :
    ∃ f, ColProper f es := by
  obtain ⟨c, hc⟩ := (feasible_iff n es).1 hf
  have h₀ := hc (base false) (by simp [rows])
  have h₁ := hc (base true) (by simp [rows])
  have hsum := complementary n c
  have hz (j : ℕ) (hj : j < n) :
      cost (c j) (mark (readColor (c j))) = cost (c j) (solid false) + 1 := by
    apply chosen_zero
    have h := hc (vertex j) (by
      unfold rows
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hj)))))
    have hv := dist_replace hj c (base true) (solid false)
    unfold vertex at h
    unfold base at h hv h₀ h₁ hsum
    omega
  refine ⟨readColor ∘ c, fun e he heq => ?_⟩
  change readColor (c e.1) = readColor (c e.2) at heq
  have hm (k : Fin 3) : edge e k ∈ rows n es := by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, ?_⟩)))
    rcases hk with rfl | rfl | rfl <;> simp
  have h := hc _ (hm (readColor (c e.2)))
  have hd := edge_dist (hb e he) c (readColor (c e.2))
  have hu := hz e.1 (hb e he).1
  rw [heq] at hu
  have hv := hz e.2 (hb e he).2.1
  omega

/-! ### Writing the instance in polynomial time -/

private theorem raw_replace {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) (r : α → Row) (b : Block)
    (hr : PolyRaw (fun a => bits (r a (i a)))) :
    PolyRaw (fun a => bits (replaceAt (r a) (j a) b (i a))) := by
  refine (((hi.pair hj).comp PolyRaw.natEq).ite (PolyRaw.const (bits b)) hr).congr ?_
  intro a
  by_cases h : i a = j a <;> simp [replaceAt, h]

private theorem raw_word {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {x : α → List Bool} (hx : PolyRaw x) (r : α → Row)
    (hr : PolyRaw (fun p : α × ℕ => bits (r p.1 p.2))) :
    PolyRaw (fun a => word (x a).length (r a)) :=
  PolyRaw.listFlatMap (f := fun a i => bits (r a i)) (hx.comp PolyRaw.rangeLength) hr

private theorem raw_make :
    PolyRaw (fun p : List Bool × List (ℕ × ℕ) => make p.1.length p.2) := by
  let A := List Bool × List (ℕ × ℕ)
  have hx : PolyRaw (fun p : A => p.1) := PolyRaw.fst
  have hb (b : Bool) : PolyRaw (fun p : A => word p.1.length (base b)) :=
    raw_word hx (fun _ => base b) (PolyRaw.const (bits (solid b)))
  have hv : PolyRaw (fun p : A =>
      (List.range p.1.length).map fun j => word p.1.length (vertex j)) := by
    refine PolyRaw.listMap (f := fun p j => word p.1.length (vertex j))
      (hx.comp PolyRaw.rangeLength) ?_
    refine raw_word (PolyRaw.fst.comp hx) (fun p : A × ℕ => vertex p.2) ?_
    exact raw_replace PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd) (fun _ => base true)
      (solid false) (PolyRaw.const (bits (solid true)))
  have he (k : Fin 3) : PolyRaw (fun p : A × (ℕ × ℕ) =>
      word p.1.1.length (edge p.2 k)) := by
    refine raw_word (PolyRaw.fst.comp hx) (fun p : A × (ℕ × ℕ) => edge p.2 k) ?_
    have hu : PolyRaw (fun p : (A × (ℕ × ℕ)) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
    refine raw_replace PolyRaw.snd (hu.comp PolyRaw.snd)
      (fun p => replaceAt (base false) p.1.2.1 (mark k)) (mark k) ?_
    exact raw_replace PolyRaw.snd (hu.comp PolyRaw.fst) (fun _ => base false)
      (mark k) (PolyRaw.const (bits (solid false)))
  have hes : PolyRaw (fun p : A => p.2.flatMap fun e =>
      [word p.1.length (edge e 0), word p.1.length (edge e 1), word p.1.length (edge e 2)]) :=
    PolyRaw.listFlatMap (h := fun p : A => p.2)
      (f := fun p e => [word p.1.length (edge e 0), word p.1.length (edge e 1),
        word p.1.length (edge e 2)])
      PolyRaw.snd ((he 0).cons ((he 1).cons (he 2).singleton))
  have hd : PolyRaw (fun p : A => p.1.length + p.1.length) :=
    ((hx.append hx).comp PolyRaw.length).congr fun _ => List.length_append
  refine (((hb false).cons ((hb true).cons (hv.append hes))).pair hd).congr ?_
  intro p
  simp only [make, rows, List.map_cons, List.map_append, List.map_map, Function.comp_def,
    List.map_flatMap, List.map_nil]

open GraphColoring.Hardness GraphColoring.Transducer
open StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

-- The unary graph code bounds the number of vertices even after the coloring gadgets
-- introduce three fresh vertices per edge. Extra blocks represent isolated vertices.
private def padding (x : List Bool) := x ++ x ++ x

private theorem enough_blocks (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 3 * es.length ≤ (padding (encodeE n es)).length := by
  have h : 2 * es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  simp only [padding, encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem raw_graph :
    PolyRaw (fun p : List Bool × GraphColoring.GraphColoringInstance =>
      make p.1.length p.2.2.1) :=
  (PolyRaw.fst.pair (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))).comp raw_make

private theorem correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = closestStringDec
      (bitEncode (make (padding (encodeE n es)).length (gad n es))) := by
  have bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧
      e.1 ≠ e.2 := by
    intro e he
    obtain ⟨_, hu, hv, hne, _⟩ := (gad_good n es n le_rfl bounds).2 e he
    exact ⟨hu, hv, hne⟩
  have hp : ∀ e ∈ gad n es, e.1 < (padding (encodeE n es)).length ∧
      e.2 < (padding (encodeE n es)).length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨hu, hv, hne⟩ := hg e he
    exact ⟨hu.trans_le (enough_blocks n es), hv.trans_le (enough_blocks n es), hne⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right bounds, ← colorable_target_iff hb]
  simp only [closestStringDec, bitDecode_bitEncode, decide_eq_true_eq, and_iff_right (uniform _ _)]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hg]
  exact ⟨fun ⟨_, hf⟩ => feasible_of_proper hp hf, proper_of_feasible hp⟩

/-- **SAT reduces to CLOSEST STRING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: J. K. Lanctot et al., "Distinguishing string selection
problems" (2003); M. Frances and A. Litman, "On covering problems of codes" (1997). -/
public theorem satDec_polyManyOneRed_closestString :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec closestStringDec
    := by
  obtain ⟨write, hw, hwrites⟩ := raw_graph
  have hpad : IsPolyTime padding := polyAppend (polyAppend polyId polyId) polyId
  let pack := fun x => delimit (bitEncode (padding x)) ++ convF x
  have hpack : IsPolyTime pack :=
    polyAppend ((hpad.comp polyEncode).comp polyDelimit) isPolyTime_convF
  refine ⟨fun x => write (pack (reduceCol x)), (isPolyTime_reduceCol.comp hpack).comp hw, ?_⟩
  intro x
  obtain ⟨n, es, heq, hb⟩ := reduceCol_range x
  change Cslib.CookLevin.satDec x = closestStringDec (write (pack (reduceCol x)))
  rw [satDec_eq_col3Dec_reduceCol, heq]
  unfold pack
  rw [convF_encodeE, ← PolyRaw.encode_pair, hwrites]
  exact correct hb

end MetaMathlibExt.Complexity.NPComplete.ClosestString
