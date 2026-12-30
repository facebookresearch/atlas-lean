/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsDefs

public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to EXACT COVER BY 3-SETS

`MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets`
reduces SAT to EXACT COVER BY 3-SETS in polynomial time. The reduction passes through
graph three-colorability and three-dimensional matching. It places the three coordinates
of each triple in disjoint intervals, so a perfect matching gives an exact cover and
conversely. The proof also handles bit strings that do not encode a formula.

## References

M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), EXACT COVER BY 3-SETS.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open ThreeDimensionalMatching (ThreeDimensionalMatchingFeasible)
open BitstringEncoding ComplexityTheory

private abbrev Triple := ℕ × ℕ × ℕ

private def row (q : ℕ) (t : Triple) : List ℕ := [t.1, q + t.2.1, 2 * q + t.2.2]

private def cover (q : ℕ) (ts : List Triple) : ExactCoverBy3SetsInstance :=
  (q, ts.map (row q))

private theorem cover_wf {q : ℕ} {ts : List Triple}
    (h : ThreeDimensionalMatching.WellFormed (q, ts)) : WellFormed (cover q ts) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hx, hy, hz⟩ := h t ht
  change t.1 < q at hx
  change t.2.1 < q at hy
  change t.2.2 < q at hz
  simp [row, cover]
  omega

private theorem unique_row (q x : ℕ) (m : List Triple) (f : Triple → Prop)
    (hf : ∀ t ∈ m, x ∈ row q t ↔ f t) :
    (∃! s ∈ m.map (row q), x ∈ s) ↔ ∃! t ∈ m, f t := by
  have inj : Function.Injective (row q) := by
    rintro ⟨a, b, c⟩ ⟨d, e, g⟩
    simp [row]
  constructor
  · rintro ⟨s, ⟨hs, hx⟩, hu⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact ⟨t, ⟨ht, (hf _ ht).mp hx⟩, fun u h =>
      inj (hu _ ⟨List.mem_map_of_mem h.1, (hf _ h.1).mpr h.2⟩)⟩
  · rintro ⟨t, ⟨ht, hx⟩, hu⟩
    refine ⟨row q t, ⟨List.mem_map_of_mem ht, (hf _ ht).mpr hx⟩, ?_⟩
    rintro s ⟨hs, hy⟩
    obtain ⟨u, h, rfl⟩ := List.mem_map.mp hs
    exact congrArg _ (hu u ⟨h, (hf u h).mp hy⟩)

private def once (m : List Triple) (q : ℕ) (f : Triple → ℕ) : Prop :=
  ∀ i < q, ∃! t ∈ m, f t = i

private theorem intervals {m : List Triple} {q : ℕ}
    (h : ∀ t ∈ m, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q) :
    (∀ x < 3 * q, ∃! s ∈ m.map (row q), x ∈ s) ↔
      once m q Prod.fst ∧ once m q (·.2.1) ∧ once m q (·.2.2) := by
  let P := fun x => ∃! s ∈ m.map (row q), x ∈ s
  have first (i : ℕ) (hi : i < q) : P i ↔ ∃! t ∈ m, t.1 = i := by
    refine unique_row q i m (fun t => t.1 = i) ?_
    intro t _
    simp only [row, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have second (i : ℕ) (hi : i < q) : P (q + i) ↔ ∃! t ∈ m, t.2.1 = i := by
    refine unique_row q (q + i) m (fun t => t.2.1 = i) ?_
    intro t ht
    have := h t ht
    simp only [row, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have third (i : ℕ) (hi : i < q) : P (2 * q + i) ↔ ∃! t ∈ m, t.2.2 = i := by
    refine unique_row q (2 * q + i) m (fun t => t.2.2 = i) ?_
    intro t ht
    have := h t ht
    simp only [row, List.mem_cons, List.not_mem_nil, or_false]
    omega
  constructor
  · exact fun H => ⟨fun i hi => (first i hi).mp (H i (by omega)),
      fun i hi => (second i hi).mp (H _ (by omega)),
      fun i hi => (third i hi).mp (H _ (by omega))⟩
  · rintro ⟨a, b, c⟩ x hx
    change P x
    by_cases h₁ : x < q
    · exact (first x h₁).mpr (a x h₁)
    by_cases h₂ : x < 2 * q
    · rw [show x = q + (x - q) by omega]
      exact (second _ (by omega)).mpr (b _ (by omega))
    rw [show x = 2 * q + (x - 2 * q) by omega]
    exact (third _ (by omega)).mpr (c _ (by omega))

private theorem cover_iff {q : ℕ} {ts : List Triple}
    (h : ThreeDimensionalMatching.WellFormed (q, ts)) :
    ExactCoverBy3SetsFeasible (cover q ts) ↔ ThreeDimensionalMatchingFeasible (q, ts) := by
  change ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q at h
  constructor
  · rintro ⟨s, hs, hs'⟩
    obtain ⟨m, hm, rfl⟩ := List.sublist_map_iff.mp hs
    have hb := fun t ht => h t (hm.subset ht)
    have H := (intervals hb).mp hs'
    have hd : (m.dedup.map Prod.fst).Nodup := by
      apply (List.nodup_dedup m).map_on
      simp only [List.mem_dedup]
      intro u hu v hv he
      exact (H.1 _ (hb u hu).1).unique ⟨hu, rfl⟩ ⟨hv, he.symm⟩
    have hp : (m.dedup.map Prod.fst).Perm (List.range q) := by
      apply (List.perm_ext_iff_of_nodup hd List.nodup_range).mpr
      intro i
      simp only [List.mem_map, List.mem_dedup, List.mem_range]
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact (hb _ hu).1, fun hi => (H.1 i hi).exists⟩
    refine ⟨m.dedup, (List.dedup_sublist _).trans hm, by simpa using hp.length_eq, ?_⟩
    simpa only [once, List.mem_dedup] using H
  · rintro ⟨m, hm, _, H⟩
    exact ⟨_, hm.map (row q), (intervals fun t ht => h t (hm.subset ht)).mpr H⟩

private abbrev Edges := List (ℕ × ℕ)
private abbrev GraphData := List Bool × Edges

-- The first endpoint sits inside two frames. The vertex count and second endpoint
-- each sit inside one. Use the lengths of the enclosed lists as the numbers.
def frameStep : Option Bool → Bool → Option Bool × List Bool
  | some true, true => (some true, List.replicate 11 true ++ [false])
  | s, true => (s, List.replicate 5 true ++ [false])
  | some true, false => (some false, [true, false])
  | _, false => (some true, [false])

open StreamScan in
private def frameGraph := scan frameStep (fun _ => [])

private def tally (n : ℕ) := List.replicate n true

private def tallyEdge (e : ℕ × ℕ) := (tally e.1, tally e.2)

theorem frameGraph_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    StreamScan.scan frameStep (fun _ => []) none (encodeE n es) =
      bitEncode (List.replicate n true, es.map fun e =>
        (List.replicate e.1 true, List.replicate e.2 true)) := by
  change frameGraph none (encodeE n es) = bitEncode (tally n, es.map tallyEdge)
  have single (k : ℕ) (r : List Bool) (s : Option Bool) (hs : s ≠ some true) :
      frameGraph s (tally k ++ false :: r) =
        delimit (bitEncode (tally k)) ++ frameGraph (some true) r := by
    induction k with
    | zero => cases s with
      | none => rfl
      | some b => cases b <;> first | rfl | exact (hs rfl).elim
    | succ k ih =>
      rw [show tally (k + 1) = true :: tally k from List.replicate_succ, List.cons_append,
        PolyRaw.encode_cons, PolyRaw.encode_bool]
      cases s with
      | none => exact congrArg (fun l => (List.replicate 5 true ++ [false]) ++ l) ih
      | some b =>
        cases b
        · exact congrArg (fun l => (List.replicate 5 true ++ [false]) ++ l) ih
        · exact (hs rfl).elim
  have edge (u v : ℕ) (r : List Bool) :
      frameGraph (some true) (tally u ++ false :: (tally v ++ false :: r)) =
        delimit (bitEncode (tally u, tally v)) ++ frameGraph (some true) r := by
    rw [PolyRaw.encode_pair]
    induction u with
    | zero =>
      exact congrArg (fun l => [true, false] ++ l) (single v r (some false) (by decide))
    | succ u ih =>
      rw [show tally (u + 1) = true :: tally u from List.replicate_succ, List.cons_append,
        PolyRaw.encode_cons, PolyRaw.encode_bool]
      exact congrArg (fun l => (List.replicate 11 true ++ [false]) ++ l) ih
  rw [encodeE_eq, PolyRaw.encode_pair, ← show tally n = List.replicate n true from rfl,
    single n (edgeBits es) none (by decide)]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, PolyRaw.encode_cons, ← ih]
    simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact edge e.1 e.2 _

private abbrev Tallies := List Bool × List (List Bool × List Bool)

private def readGraph (x : Tallies) : GraphData :=
  (x.1, x.2.map fun p => (p.1.length, p.2.length))

private theorem poly_readGraph : PolyRaw readGraph := by
  unfold readGraph
  refine PolyRaw.pair PolyRaw.fst (PolyRaw.listMap
    (f := fun _ (p : List Bool × List Bool) => (p.1.length, p.2.length))
    PolyRaw.snd ?_)
  exact (PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.snd_snd.comp PolyRaw.length)

private def partSize (g : GraphData) := (4 * g.1.length + 1) * g.2.length

private theorem poly_partSize : PolyRaw partSize :=
  (((PolyRaw.const 4).natMul (PolyRaw.fst.comp PolyRaw.length)).natAdd
    (PolyRaw.const 1)).natMul (PolyRaw.snd.comp PolyRaw.length)

private theorem poly_cover : PolyRaw (fun p : ℕ × List Triple => cover p.1 p.2) := by
  refine PolyRaw.pair PolyRaw.fst
    (PolyRaw.listMap (f := fun p => row p.1) PolyRaw.snd ?_)
  have q : PolyRaw (fun p : (ℕ × List Triple) × Triple => p.1.1) :=
    PolyRaw.fst.comp PolyRaw.fst
  exact PolyRaw.cons PolyRaw.snd_fst (PolyRaw.cons
    (q.natAdd (PolyRaw.snd_snd.comp PolyRaw.fst))
    (((PolyRaw.const 2).natMul q).natAdd (PolyRaw.snd_snd.comp PolyRaw.snd)).singleton)

private theorem poly_free (c : ℕ) :
    PolyRaw (fun g : GraphData => freeTriples g.1.length g.2.length c) := by
  unfold freeTriples
  refine PolyRaw.listMap (PolyRaw.snd.comp PolyRaw.rangeLength) ?_
  have n : PolyRaw (fun p : GraphData × ℕ => p.1.1.length) :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.length
  have m : PolyRaw (fun p : GraphData × ℕ => p.1.2.length) :=
    (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.length
  have base := (((PolyRaw.const 3).natMul n).natMul m).natAdd
    (PolyRaw.snd.natMul (n.natAdd (PolyRaw.const 1)))
  exact (base.natAdd (PolyRaw.const 2)).pair
    ((base.natAdd (PolyRaw.const c)).pair (base.natAdd n))

-- Index the edges together with their endpoints, so the inner loop needs no lookup.
private theorem poly_grid (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → Triple)
    (hf : ∀ {α : Type} [BitstringEncoding α] {n m v i a b : α → ℕ},
      PolyRaw n → PolyRaw m → PolyRaw v → PolyRaw i → PolyRaw a → PolyRaw b →
      PolyRaw (fun x => f (n x) (m x) (v x) (i x) (a x, b x))) :
    PolyRaw (fun g : GraphData => (List.range g.1.length).flatMap fun v =>
      (List.range g.2.length).map fun i => f g.1.length g.2.length v i (g.2.getD i (0, 0))) := by
  have h : PolyRaw (fun g : GraphData => (List.range g.1.length).flatMap fun v =>
      g.2.zipIdx.map fun e => f g.1.length g.2.length v e.2 e.1) := by
    refine PolyRaw.listFlatMap (PolyRaw.fst.comp PolyRaw.rangeLength) ?_
    refine PolyRaw.listMapIdx (PolyRaw.fst.comp PolyRaw.snd) ?_
    exact hf ((PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)).comp PolyRaw.length)
      ((PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.length)
      (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd_snd (PolyRaw.snd_fst.comp PolyRaw.fst)
      (PolyRaw.snd_fst.comp PolyRaw.snd)
  refine h.congr fun g => ?_
  congr 1
  funext v
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi' : i < g.2.length := by simpa using hi
  simp [List.getElem?_eq_getElem hi']

private theorem poly_pass (c : ℕ) :
    PolyRaw (fun g : GraphData => passTriples g.1.length g.2.length c) := by
  apply poly_grid (fun n m v i _ =>
    (3 * (i * n + v) + c, 3 * (i * n + v) + c, 3 * n * m + i * (n + 1) + v))
  intro α inst n m v i a b hn hm hv hi _ _
  have j := ((PolyRaw.const 3).natMul ((hi.natMul hn).natAdd hv)).natAdd (PolyRaw.const c)
  have k := (((PolyRaw.const 3).natMul hn).natMul hm).natAdd
    (hi.natMul (hn.natAdd (PolyRaw.const 1)))
  exact j.pair (j.pair (k.natAdd hv))

private theorem poly_absorb (c : ℕ) :
    PolyRaw (fun g : GraphData => absorbTriples g.1.length g.2.length c) := by
  apply poly_grid (fun n m v i _ =>
    (3 * (i * n + v) + c, 3 * (((i + 1) % m) * n + v) + c, 3 * (i * n + v) + c))
  intro α inst n m v i a b hn hm hv hi _ _
  have index {e : α → ℕ} (he : PolyRaw e) :=
    ((PolyRaw.const 3).natMul ((he.natMul hn).natAdd hv)).natAdd (PolyRaw.const c)
  have next : PolyRaw (fun x => (i x + 1) % m x) :=
    ((hi.natAdd (PolyRaw.const 1)).pair hm).comp BinaryNatArith.natMod_raw
  exact (index hi).pair ((index next).pair (index hi))

private theorem poly_port (c : ℕ) :
    PolyRaw (fun g : GraphData => portTriples g.1.length g.2 c) := by
  apply poly_grid (fun n m v i e =>
    let base := 3 * n * m + i * (n + 1)
    let z := 3 * (i * n + v) + c
    let d := base + 3 + dummyRank e.1 e.2 v
    if v = e.1 then (base, base + c, z)
    else if v = e.2 then (base + 1, base + c, z)
    else (d, d, z))
  intro α inst n m v i a b hn hm hv hi ha hb
  have base := (((PolyRaw.const 3).natMul hn).natMul hm).natAdd
    (hi.natMul (hn.natAdd (PolyRaw.const 1)))
  have z := ((PolyRaw.const 3).natMul ((hi.natMul hn).natAdd hv)).natAdd (PolyRaw.const c)
  have lt {u : α → ℕ} (hu : PolyRaw u) : PolyRaw (fun x => if u x < v x then 1 else 0) := by
    simpa using ((hu.pair hv).comp PolyRaw.natLt).ite (PolyRaw.const 1) (PolyRaw.const 0)
  have d := (base.natAdd (PolyRaw.const 3)).natAdd ((hv.natSub (lt ha)).natSub (lt hb))
  have yz := (base.natAdd (PolyRaw.const c)).pair z
  have right := ((hv.pair hb).comp PolyRaw.natEq).ite
    ((base.natAdd (PolyRaw.const 1)).pair yz) (d.pair (d.pair z))
  simpa only [decide_eq_true_eq, dummyRank] using
    ((hv.pair ha).comp PolyRaw.natEq).ite (base.pair yz) right

theorem poly_triples :
    PolyRaw (fun g : List Bool × List (ℕ × ℕ) => colorTriples g.1.length g.2) := by
  have colors {f : ℕ → GraphData → List Triple} (h : ∀ c, PolyRaw (f c)) :=
    ((h 0).append (h 1)).append (h 2)
  exact (((colors poly_free).append (colors poly_pass)).append
    (colors poly_absorb)).append (colors poly_port)

private theorem triples_wf (n : ℕ) (es : Edges) (hn : 3 ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ThreeDimensionalMatching.WellFormed ((4 * n + 1) * es.length, colorTriples n es) := by
  let q := (4 * n + 1) * es.length
  let valid (t : Triple) := t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q
  have block (i : ℕ) (hi : i < es.length) :
      3 * n * es.length + i * (n + 1) + n < q := by
    have h := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt hi)
    unfold q
    nlinarith
  have body (i v c : ℕ) (hi : i < es.length) (hv : v < n) (hc : c < 3) :
      3 * (i * n + v) + c < q := by
    have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
    unfold q
    nlinarith
  have free (c : ℕ) (hc : c < 3) : ∀ t ∈ freeTriples n es.length c, valid t := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have := block i (List.mem_range.mp hi)
    dsimp [valid]
    omega
  have pass (c : ℕ) (hc : c < 3) : ∀ t ∈ passTriples n es.length c, valid t := by
    intro t ht
    obtain ⟨v, hv, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hv' := List.mem_range.mp hv
    have hi' := List.mem_range.mp hi
    have := block i hi'
    have hj := body i v c hi' hv' hc
    dsimp [valid]
    omega
  have absorb (c : ℕ) (hc : c < 3) : ∀ t ∈ absorbTriples n es.length c, valid t := by
    intro t ht
    obtain ⟨v, hv, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hv' := List.mem_range.mp hv
    have hi' := List.mem_range.mp hi
    have hj := body i v c hi' hv' hc
    exact ⟨hj, body _ v c (Nat.mod_lt _ (by omega)) hv' hc, hj⟩
  have port (c : ℕ) (hc : c < 3) : ∀ t ∈ portTriples n es c, valid t := by
    intro t ht
    obtain ⟨v, hv, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hv' := List.mem_range.mp hv
    have hi' := List.mem_range.mp hi
    have hb := block i hi'
    have hj := body i v c hi' hv' hc
    have hu := he es[i] (List.getElem_mem hi')
    dsimp only
    rw [List.getD_eq_getElem _ _ hi']
    split
    · dsimp [valid]
      omega
    split
    · dsimp [valid]
      omega
    · dsimp [valid, dummyRank]
      split_ifs <;> omega
  change ∀ t ∈ colorTriples n es, valid t
  simp only [colorTriples, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨free 0 (by decide), free 1 (by decide)⟩, free 2 (by decide)⟩,
    ⟨⟨pass 0 (by decide), pass 1 (by decide)⟩, pass 2 (by decide)⟩⟩,
    ⟨⟨absorb 0 (by decide), absorb 1 (by decide)⟩, absorb 2 (by decide)⟩⟩,
    ⟨⟨port 0 (by decide), port 1 (by decide)⟩, port 2 (by decide)⟩⟩

private theorem graph_reduction :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧
      ∀ (n : ℕ) (es : Edges), 3 ≤ n → 1 ≤ es.length →
        (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
        col3Dec (encodeE n es) = exactCoverBy3SetsDec (F (encodeE n es)) := by
  obtain ⟨f, hf, henc⟩ := poly_readGraph.comp ((poly_partSize.pair poly_triples).comp poly_cover)
  refine ⟨f ∘ frameGraph none, (StreamScan.polyScan frameStep (fun _ => []) none).comp hf, ?_⟩
  intro n es hn hm he
  have read : readGraph (tally n, es.map tallyEdge) = (tally n, es) := by
    simp [readGraph, List.map_map, Function.comp_def, tallyEdge, tally]
  have hw := triples_wf n es hn he
  have ht : (tally n).length = n := List.length_replicate
  have frame : frameGraph none (encodeE n es) = bitEncode (tally n, es.map tallyEdge) :=
    frameGraph_eq n es
  rw [Function.comp_apply, frame, henc, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [read, partSize, ht, exactCoverBy3SetsDec, bitDecode_bitEncode, decide_eq_true_eq,
    cover_wf hw, cover_iff hw, true_and, ← colorable_iff_threeDM n es hn hm he]
  exact and_iff_right fun e h => ⟨(he e h).1, (he e h).2.1⟩

/-- **SAT reduces to EXACT COVER BY 3-SETS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), EXACT COVER BY 3-SETS. -/
public theorem satDec_polyManyOneRed_exactCoverBy3Sets :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec exactCoverBy3SetsDec := by
  obtain ⟨f, hf, correct⟩ := graph_reduction
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  unfold reduceCol
  split
  · rename_i φ _
    have h := colGood_colSt φ
    apply correct _ _ h.three_le
    · rw [List.length_reverse]
      exact List.length_pos_of_mem h.palette.1
    · simpa only [List.mem_reverse] using h.em_lt
  · unfold noCol
    exact correct _ _ (by decide) (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets
