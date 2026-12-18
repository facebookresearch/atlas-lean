/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphColoringBZeroVPGDefs

import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.Host
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to GRAPH K-COLORABILITY ON B₀-VPG GRAPHS

This module proves `satDec_polyManyOneRed_graphColoringBZeroVPG`: SAT reduces in polynomial time
to GRAPH K-COLORABILITY ON B₀-VPG GRAPHS (`graphColoringBZeroVPGDec`).

## Construction

The reduction composes `Cslib.Complexity.Karp.reduceCol` (SAT to 3-COLOR) with a polynomial-time
transducer that turns a loop-free graph `(n, es)` with `n ≥ 3` into a well-formed `B₀`-VPG
instance `(N, E', 3)` that is 3-colorable if and only if `(n, es)` is 3-colorable.

This departs from the proof of Theorem 8 in Asinowski et al. (2012), pp. 143-144, which reduces
circle-graph `m`-colorability (variable `m ≥ 3`) to `B₀`-VPG `m`-colorability by splitting each
1-bend path at its bend with an `(m - 1)`-clique (Figure 8, p. 144). Here `m = 3` is fixed and
arbitrary 3-COLOR instances are embedded directly on a grid:

* Each source vertex `r < n` becomes a continuous horizontal grid segment `H_r` on row `8r + 4`.
* Each source edge `e_k = (u, v)` with `a = min u v < b = max u v` occupies the disjoint column
  strip `x ∈ [8k + 1, 8k + 7]`.
* At each intermediate row `r` with `a < r < b`, a 14-segment `B₀`-VPG crossover gadget around
  `H_r`, coupled to the previous vertical port by a `K₂` equality coupler (the `m = 3` case of
  the `(m - 1)`-clique gadget), forces its top and bottom ports to share a color while permitting
  every pair of colors on `H_r` and the vertical signal.
* At row `b`, a 3-segment cap (`K₂` coupler plus a vertical segment meeting `H_b`) forces the
  propagated color of `H_a` to differ from the color of `H_b`.

Every emitted edge `(x, y)` satisfies `x < y < N` with `y` fresh in its step, so the edge list has
no loops, duplicates, or reversed pairs. The multi-stack Turing machine transducer is adapted from
`CSLibExt.Complexity.NPComplete.GraphColoring.Hardness` and runs in `O(|x|²)` steps.

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT4] (not read; unverified).
* [A. Asinowski, E. Cohen, M. C. Golumbic, V. Limouzy, M. Lipshteyn, and M. Stern, *Vertex
  Intersection Graphs of Paths on a Grid* (Theorem 8, Figure 8, pp. 143-144)][asinowski2012vpg].
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringBZeroVPG

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness
  (dropWhile_unary ones_unary other₁ other₂)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Transducer
  (dOne pairBits pairBits_length_le isBitBlock_ones ones ones_split ends_dropWhile head_false
    length_split)

/-! ### Edge specification table and pure graph construction -/

/-- Endpoint register for an emitted edge: fresh vertex counter `c`, current row `r`, or
previous vertical port `pv`. -/
private inductive Src | c | r | pv
  deriving DecidableEq

private def Src.val : Src → ℕ → ℕ → ℕ → ℕ
  | .c, nc, _, _ => nc
  | .r, _, nr, _ => nr
  | .pv, _, _, npv => npv

/-- Table of the 31 crossover-step edges (`0..30`) and 6 cap edges (`31..36`). Each entry
`(s₁, o₁), (s₂, o₂)` specifies the edge `(s₁ + o₁, s₂ + o₂)`. -/
private def edgeSpec (k : Fin 37) : (Src × ℕ) × (Src × ℕ) :=
  match k.val with
  -- 5 link edges (K₂ coupler from `pv` to bottom port `S = c + 10`)
  | 0 => ((.pv, 0), (.c, 0))
  | 1 => ((.pv, 0), (.c, 1))
  | 2 => ((.c, 0), (.c, 1))
  | 3 => ((.c, 0), (.c, 10))
  | 4 => ((.c, 1), (.c, 10))
  -- 6 edges meeting horizontal wire `H_r = r`
  | 5 => ((.r, 0), (.c, 2))
  | 6 => ((.r, 0), (.c, 3))
  | 7 => ((.r, 0), (.c, 8))
  | 8 => ((.r, 0), (.c, 9))
  | 9 => ((.r, 0), (.c, 14))
  | 10 => ((.r, 0), (.c, 15))
  -- 20 internal edges of the 14-segment crossover gadget (`c + 2 .. c + 15`)
  | 11 => ((.c, 2), (.c, 4))
  | 12 => ((.c, 2), (.c, 5))
  | 13 => ((.c, 2), (.c, 10))
  | 14 => ((.c, 2), (.c, 12))
  | 15 => ((.c, 3), (.c, 4))
  | 16 => ((.c, 3), (.c, 6))
  | 17 => ((.c, 3), (.c, 10))
  | 18 => ((.c, 3), (.c, 11))
  | 19 => ((.c, 4), (.c, 5))
  | 20 => ((.c, 5), (.c, 6))
  | 21 => ((.c, 6), (.c, 7))
  | 22 => ((.c, 7), (.c, 8))
  | 23 => ((.c, 7), (.c, 9))
  | 24 => ((.c, 8), (.c, 9))
  | 25 => ((.c, 10), (.c, 11))
  | 26 => ((.c, 11), (.c, 12))
  | 27 => ((.c, 12), (.c, 13))
  | 28 => ((.c, 13), (.c, 14))
  | 29 => ((.c, 13), (.c, 15))
  | 30 => ((.c, 14), (.c, 15))
  -- 6 cap edges (K₂ coupler `c, c + 1` from `pv` to `W = c + 2`, plus `H_b - W`)
  | 31 => ((.pv, 0), (.c, 0))
  | 32 => ((.pv, 0), (.c, 1))
  | 33 => ((.c, 0), (.c, 1))
  | 34 => ((.c, 0), (.c, 2))
  | 35 => ((.c, 1), (.c, 2))
  | _ => ((.r, 0), (.c, 2))

private def evalSpec (c r pv : ℕ) (k : Fin 37) : ℕ × ℕ :=
  let s := edgeSpec k
  (s.1.1.val c r pv + s.1.2, s.2.1.val c r pv + s.2.2)

private def crossEdges (c r pv : ℕ) : List (ℕ × ℕ) :=
  (List.finRange 31).map fun i => evalSpec c r pv ⟨i.val, by omega⟩

private def capEdges (c b pv : ℕ) : List (ℕ × ℕ) :=
  (List.finRange 6).map fun i => evalSpec c b pv ⟨31 + i.val, by omega⟩

/-- Emit `d` crossover steps starting at fresh base `c`, row `r`, and previous port `pv`.
Returns `(new_c, new_pv, edges)`. -/
private def crossLoop : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × List (ℕ × ℕ)
  | 0, c, _, pv => (c, pv, [])
  | d + 1, c, r, pv =>
      let res := crossLoop d (c + 16) (r + 1) (c + 4)
      (res.1, res.2.1, crossEdges c r pv ++ res.2.2)

/-- Emit one source edge `(u, v)` starting at vertex counter `c`. A self-loop emits nothing. -/
private def oneEdge (c u v : ℕ) : ℕ × List (ℕ × ℕ) :=
  if u = v then (c, [])
  else
    let a := min u v
    let b := max u v
    let mid := crossLoop (b - a - 1) c (a + 1) a
    (mid.1 + 3, mid.2.2 ++ capEdges mid.1 b mid.2.1)

/-- Emit all source edges `es` starting at vertex counter `c`. -/
private def allEdges : ℕ → List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | c, [] => (c, [])
  | c, (u, v) :: es =>
      let p := oneEdge c u v
      let q := allEdges p.1 es
      (q.1, p.2 ++ q.2)

/-- Target `B₀`-VPG graph coloring instance with `K = 3` for a source graph `(n, es)`. -/
private def target (n : ℕ) (es : List (ℕ × ℕ)) : GraphColoringInstance :=
  let p := allEdges n es
  (p.1, p.2, 3)

/-! ### Structural invariants and graph well-formedness -/

private theorem crossLoop_fst (d c r pv : ℕ) : (crossLoop d c r pv).1 = c + 16 * d := by
  induction d generalizing c r pv with
  | zero => simp [crossLoop]
  | succ d ih =>
    simp only [crossLoop]
    rw [ih]
    omega

private theorem crossLoop_pv_lt (d c r pv : ℕ) (hpv : pv < c) :
    (crossLoop d c r pv).2.1 < (crossLoop d c r pv).1 := by
  induction d generalizing c r pv with
  | zero => simpa [crossLoop] using hpv
  | succ d ih =>
    simp only [crossLoop]
    exact ih (c + 16) (r + 1) (c + 4) (by omega)

private theorem crossSpec_distinct :
    ∀ i j : Fin 31, i ≠ j →
      let a := edgeSpec ⟨i.val, by omega⟩
      let b := edgeSpec ⟨j.val, by omega⟩
      a.2.2 ≠ b.2.2 ∨ (a.1.1 = .c ∧ b.1.1 = .c ∧ a.1.2 ≠ b.1.2) ∨
        (a.1.1 = .c ∧ b.1.1 ≠ .c) ∨ (a.1.1 ≠ .c ∧ b.1.1 = .c) := by decide

private theorem crossSpec_second_c :
    ∀ i : Fin 31, (edgeSpec ⟨i.val, by omega⟩).2.1 = .c := by decide

private theorem crossEdges_props {c r pv : ℕ} (hr : r < c) (hpv : pv < c) :
    (crossEdges c r pv).Nodup ∧
      ∀ e ∈ crossEdges c r pv, e.1 < e.2 ∧ c ≤ e.2 ∧ e.2 < c + 16 := by
  have hmem : ∀ i : Fin 31,
      let e := evalSpec c r pv ⟨i.val, by omega⟩
      e.1 < e.2 ∧ c ≤ e.2 ∧ e.2 < c + 16 := by
    intro i
    fin_cases i <;> simp [evalSpec, edgeSpec, Src.val] <;> omega
  refine ⟨?_, fun e he => ?_⟩
  · rw [crossEdges, List.nodup_map_iff_inj_on (List.nodup_finRange 31)]
    intro i _ j _ hij
    by_contra hne
    have h1 := congrArg Prod.fst hij
    have h2 := congrArg Prod.snd hij
    have hc1 := crossSpec_second_c i
    have hc2 := crossSpec_second_c j
    have h2' : c + (edgeSpec ⟨i.val, by omega⟩).2.2 = c + (edgeSpec ⟨j.val, by omega⟩).2.2 := by
      simpa [evalSpec, hc1, hc2, Src.val] using h2
    have hsrc : ∀ k : Fin 31,
        ((edgeSpec ⟨k.val, by omega⟩).1.1 = .c → c ≤ (evalSpec c r pv ⟨k.val, by omega⟩).1) ∧
        ((edgeSpec ⟨k.val, by omega⟩).1.1 ≠ .c → (evalSpec c r pv ⟨k.val, by omega⟩).1 < c) := by
      intro k
      fin_cases k <;> simp [evalSpec, edgeSpec, Src.val] <;> omega
    rcases crossSpec_distinct i j hne with hd | ⟨ha, hb, hd⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · omega
    · simp only [evalSpec, ha, hb, Src.val] at h1; omega
    · have := (hsrc i).1 ha; have := (hsrc j).2 hb; omega
    · have := (hsrc i).2 ha; have := (hsrc j).1 hb; omega
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact hmem i

private theorem capEdges_props {c b pv : ℕ} (hb : b < c) (hpv : pv < c) :
    (capEdges c b pv).Nodup ∧
      ∀ e ∈ capEdges c b pv, e.1 < e.2 ∧ c ≤ e.2 ∧ e.2 < c + 3 := by
  have hmem : ∀ i : Fin 6,
      let e := evalSpec c b pv ⟨31 + i.val, by omega⟩
      e.1 < e.2 ∧ c ≤ e.2 ∧ e.2 < c + 3 := by
    intro i
    fin_cases i <;> simp [evalSpec, edgeSpec, Src.val] <;> omega
  refine ⟨?_, fun e he => ?_⟩
  · rw [capEdges, List.nodup_map_iff_inj_on (List.nodup_finRange 6)]
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp [evalSpec, edgeSpec, Src.val] at hij ⊢ <;> omega
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact hmem i

private theorem crossLoop_good (n : ℕ) :
    ∀ (d c r pv : ℕ), n ≤ c → r + d ≤ n → pv < c →
      (crossLoop d c r pv).2.2.Nodup ∧
        ∀ e ∈ (crossLoop d c r pv).2.2,
          e.1 < e.2 ∧ c ≤ e.2 ∧ e.2 < (crossLoop d c r pv).1
  | 0, c, _, _, _, _, _ => by simp [crossLoop]
  | d + 1, c, r, pv, hc, hr, hpv => by
    obtain ⟨hn₁, hm₁⟩ := crossEdges_props (c := c) (r := r) (pv := pv) (by omega) hpv
    obtain ⟨hn₂, hm₂⟩ := crossLoop_good n d (c + 16) (r + 1) (c + 4)
      (by omega) (by omega) (by omega)
    have hge : c + 16 ≤ (crossLoop d (c + 16) (r + 1) (c + 4)).1 := by
      rw [crossLoop_fst]; omega
    simp only [crossLoop]
    refine ⟨List.nodup_append.2 ⟨hn₁, hn₂, fun a ha b hb hab => ?_⟩, fun e he => ?_⟩
    · subst hab
      have := (hm₁ a ha).2.2
      have := (hm₂ a hb).2.1
      omega
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨h1, h2, h3⟩ := hm₁ e he
        exact ⟨h1, h2, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := hm₂ e he
        exact ⟨h1, by omega, h3⟩

private theorem oneEdge_good {n c u v : ℕ} (hc : n ≤ c) (hu : u < n) (hv : v < n) :
    c ≤ (oneEdge c u v).1 ∧ (oneEdge c u v).2.Nodup ∧
      ∀ e ∈ (oneEdge c u v).2, e.1 < e.2 ∧ c ≤ e.2 ∧ e.2 < (oneEdge c u v).1 := by
  unfold oneEdge
  split_ifs with heq
  · simp
  · dsimp only
    set a := min u v
    set b := max u v
    have hab : a < b := by omega
    have hbn : b < n := by omega
    obtain ⟨hn₁, hm₁⟩ := crossLoop_good n (b - a - 1) c (a + 1) a hc (by omega) (by omega)
    have hmid : c ≤ (crossLoop (b - a - 1) c (a + 1) a).1 := by rw [crossLoop_fst]; omega
    have hpv : (crossLoop (b - a - 1) c (a + 1) a).2.1 < (crossLoop (b - a - 1) c (a + 1) a).1 :=
      crossLoop_pv_lt _ _ _ _ (by omega)
    obtain ⟨hn₂, hm₂⟩ := capEdges_props (c := (crossLoop (b - a - 1) c (a + 1) a).1) (b := b)
      (pv := (crossLoop (b - a - 1) c (a + 1) a).2.1) (by omega) hpv
    refine ⟨by omega, List.nodup_append.2 ⟨hn₁, hn₂, fun x hx y hy hxy => ?_⟩, fun e he => ?_⟩
    · subst hxy
      have := (hm₁ x hx).2.2
      have := (hm₂ x hy).2.1
      omega
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨h1, h2, h3⟩ := hm₁ e he
        exact ⟨h1, h2, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := hm₂ e he
        exact ⟨h1, by omega, h3⟩

private theorem allEdges_good (n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c → (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      c ≤ (allEdges c es).1 ∧ (allEdges c es).2.Nodup ∧
        ∀ e ∈ (allEdges c es).2, e.1 < e.2 ∧ c ≤ e.2 ∧ e.2 < (allEdges c es).1
  | [], c, _, _ => by simp [allEdges]
  | (u, v) :: es, c, hc, hb => by
    have huv := hb (u, v) (by simp)
    dsimp only at huv
    obtain ⟨hc₁, hn₁, hm₁⟩ := oneEdge_good hc huv.1 huv.2
    obtain ⟨hc₂, hn₂, hm₂⟩ := allEdges_good n es (oneEdge c u v).1 (by omega)
      (fun e he => hb e (List.mem_cons_of_mem _ he))
    simp only [allEdges]
    refine ⟨by omega, List.nodup_append.2 ⟨hn₁, hn₂, fun a ha b hb' hab => ?_⟩, fun e he => ?_⟩
    · subst hab
      have := (hm₁ a ha).2.2
      have := (hm₂ a hb').2.1
      omega
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨h1, h2, h3⟩ := hm₁ e he
        exact ⟨h1, h2, by omega⟩
      · obtain ⟨h1, h2, h3⟩ := hm₂ e he
        exact ⟨h1, by omega, h3⟩

private theorem graphColoring_wellFormed_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    GraphColoring.WellFormed (target n es) := by
  obtain ⟨-, hn, hm⟩ := allEdges_good n es n le_rfl hb
  refine ⟨hn, fun e he => ?_⟩
  dsimp only [target] at he ⊢
  obtain ⟨h1, -, h3⟩ := hm e he
  refine ⟨by omega, h3, by omega, fun hrev => ?_⟩
  have hrev' := (hm (e.2, e.1) hrev).1
  dsimp only at hrev'
  omega

/-! ### Explicit `B₀`-VPG grid-segment representation -/

private abbrev Seg := (ℕ × ℕ) × (ℕ × ℕ)

private def SegValid (s : Seg) : Prop :=
  s.1 ≤ s.2 ∧ (s.1.1 = s.2.1 ∨ s.1.2 = s.2.2)

@[reducible] private def segHit (s t : Seg) : Prop :=
  max s.1.1 t.1.1 ≤ min s.2.1 t.2.1 ∧ max s.1.2 t.1.2 ≤ min s.2.2 t.2.2

private theorem segHit_symm (s t : Seg) : segHit s t ↔ segHit t s := by
  simp only [segHit, max_comm, min_comm]

private theorem icc_inter_nonempty_iff_segHit (s t : Seg) :
    (Set.Icc s.1 s.2 ∩ Set.Icc t.1 t.2).Nonempty ↔ segHit s t := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, Prod.le_def]
  rfl

/-- The 14 segments of the crossover gadget at column offset `X` and row offset `Y`. -/
private def crossCoreSegs (X Y : ℕ) : List Seg :=
  [ ((X + 4, Y + 1), (X + 4, Y + 6)),  -- 2: a
    ((X + 6, Y + 2), (X + 6, Y + 7)),  -- 3: c
    ((X + 4, Y + 6), (X + 7, Y + 6)),  -- 4: N
    ((X + 4, Y + 6), (X + 4, Y + 7)),  -- 5: nt
    ((X + 3, Y + 7), (X + 6, Y + 7)),  -- 6: er
    ((X + 2, Y + 7), (X + 3, Y + 7)),  -- 7: Ht
    ((X + 2, Y + 4), (X + 2, Y + 7)),  -- 8: kt1
    ((X + 2, Y + 4), (X + 2, Y + 7)),  -- 9: kt2
    ((X + 4, Y + 2), (X + 7, Y + 2)),  -- 10: S
    ((X + 6, Y + 1), (X + 6, Y + 2)),  -- 11: sb
    ((X + 2, Y + 1), (X + 6, Y + 1)),  -- 12: wl
    ((X + 1, Y + 1), (X + 2, Y + 1)),  -- 13: Hb
    ((X + 1, Y + 1), (X + 1, Y + 4)),  -- 14: kb1
    ((X + 1, Y + 1), (X + 1, Y + 4)) ] -- 15: kb2

/-- All 16 segments of one crossover step at column `k`, row `r`, and previous vertical height
`py`. -/
private def crossStepSegs (k r py : ℕ) : List Seg :=
  let X := 8 * k
  let Y := 8 * r
  ((X + 7, py), (X + 7, Y + 2)) :: ((X + 7, py), (X + 7, Y + 2)) :: crossCoreSegs X Y

/-- The 3 segments of a cap at column `k`, target row `b`, and previous vertical height `py`. -/
private def capStepSegs (k b py : ℕ) : List Seg :=
  let X := 8 * k
  [ ((X + 7, py), (X + 7, py + 1)),
    ((X + 7, py), (X + 7, py + 1)),
    ((X + 7, py + 1), (X + 7, 8 * b + 4)) ]

private theorem crossStepSegs_length (k r py : ℕ) : (crossStepSegs k r py).length = 16 := rfl

private theorem capStepSegs_length (k b py : ℕ) : (capStepSegs k b py).length = 3 := rfl

/-- Check shift-invariant internal intersections among the 14 core crossover segments. -/
private theorem crossCore_hit_iff (X Y : ℕ) (i j : Fin 14) (hij : i.val < j.val) :
    segHit ((crossCoreSegs X Y)[i.val]) ((crossCoreSegs X Y)[j.val]) ↔
      (2 + i.val, 2 + j.val) ∈ crossEdges 0 100 100 := by
  have hdec : ∀ a b : Fin 14, a.val < b.val →
      (segHit ((crossCoreSegs 0 0)[a.val]) ((crossCoreSegs 0 0)[b.val]) ↔
        (2 + a.val, 2 + b.val) ∈ crossEdges 0 100 100) := by decide
  rw [← hdec i j hij]
  fin_cases i <;> fin_cases j <;> simp [crossCoreSegs, segHit]

/-- Check which of the 14 core crossover segments meet the horizontal wire at `y = 8 * r + 4`. -/
private theorem crossCore_hit_wire (X Y M : ℕ) (hXM : X + 7 ≤ 8 * M) (j : Fin 14) :
    segHit ((0, Y + 4), (8 * M, Y + 4)) ((crossCoreSegs X Y)[j.val]) ↔
      j.val ∈ ([0, 1, 6, 7, 12, 13] : List ℕ) := by
  fin_cases j <;> simp [crossCoreSegs, segHit] <;> omega

/-- All 16 segments of a crossover step are valid grid segments when `py ≤ 8 * r + 2`. -/
private theorem crossStepSegs_valid (k r py : ℕ) (hpy : py ≤ 8 * r + 2) (j : Fin 16) :
    SegValid ((crossStepSegs k r py)[j.val]) := by
  fin_cases j <;> simp [crossStepSegs, crossCoreSegs, SegValid, Prod.le_def] <;> omega

/-- All 3 segments of a cap step are valid grid segments when `py + 1 ≤ 8 * b + 4`. -/
private theorem capStepSegs_valid (k b py : ℕ) (hpy : py + 1 ≤ 8 * b + 4) (j : Fin 3) :
    SegValid ((capStepSegs k b py)[j.val]) := by
  fin_cases j
  · simp [capStepSegs, SegValid, Prod.le_def]
  · simp [capStepSegs, SegValid, Prod.le_def]
  · simp [capStepSegs, SegValid, Prod.le_def]; omega

/-- Invariant between completed source-edge columns `0 .. k - 1`. -/
private structure ValidState (n M k : ℕ) (segs : List Seg) (edges : List (ℕ × ℕ)) : Prop where
  hlen : n ≤ segs.length
  hvalid : ∀ i (hi : i < segs.length), SegValid segs[i]
  hwires : ∀ r (hr : r < n),
    segs[r]'(lt_of_lt_of_le hr hlen) = ((0, 8 * r + 4), (8 * M, 8 * r + 4))
  hcols : ∀ i (hi : i < segs.length), n ≤ i → segs[i].2.1 ≤ 8 * k
  hedges : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < segs.length
  hmatch : ∀ i j (hi : i < segs.length) (hj : j < segs.length), i < j →
    (segHit segs[i] segs[j] ↔ (i, j) ∈ edges)

/-- Invariant while building column `k` upward from row `a` toward row `b`. -/
private structure ColState (n M k a r pv py : ℕ)
    (segs : List Seg) (edges : List (ℕ × ℕ)) : Prop where
  hlen : n ≤ segs.length
  hvalid : ∀ i (hi : i < segs.length), SegValid segs[i]
  hwires : ∀ i (hi : i < n),
    segs[i]'(lt_of_lt_of_le hi hlen) = ((0, 8 * i + 4), (8 * M, 8 * i + 4))
  hpv_lt : pv < segs.length
  hpv_eq : (r = a + 1 ∧ pv = a ∧ py = 8 * a + 4) ∨
    (a + 1 < r ∧ n ≤ pv ∧ py = 8 * (r - 1) + 6 ∧
      segs[pv]'hpv_lt = ((8 * k + 4, py), (8 * k + 7, py)))
  hprev : ∀ i (hi : i < segs.length), n ≤ i →
    segs[i].2.1 ≤ 8 * k + 7 ∧
      (segs[i].2.1 ≤ 8 * k ∨ i = pv ∨ segs[i].2.2 < py ∨
        (segs[i].2.1 < 8 * k + 7 ∧ segs[i].2.2 ≤ py + 1))
  hedges : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < segs.length
  hmatch : ∀ i j (hi : i < segs.length) (hj : j < segs.length), i < j →
    (segHit segs[i] segs[j] ↔ (i, j) ∈ edges)

private theorem validState_init (n M : ℕ) :
    ValidState n M 0 ((List.range n).map fun r => ((0, 8 * r + 4), (8 * M, 8 * r + 4))) [] where
  hlen := by simp
  hvalid i hi := by
    simp only [List.length_map, List.length_range] at hi
    simp [SegValid, Prod.le_def]
  hwires r hr := by simp
  hcols i hi hni := by
    simp only [List.length_map, List.length_range] at hi
    omega
  hedges := by simp
  hmatch i j hi hj hij := by
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range, segHit, List.not_mem_nil, iff_false]
    omega

private theorem validState_to_colState {n M k a : ℕ} {segs : List Seg} {edges : List (ℕ × ℕ)}
    (hs : ValidState n M k segs edges) (ha : a < n) :
    ColState n M k a (a + 1) a (8 * a + 4) segs edges where
  hlen := hs.hlen
  hvalid := hs.hvalid
  hwires := hs.hwires
  hpv_lt := lt_of_lt_of_le ha hs.hlen
  hpv_eq := Or.inl ⟨rfl, rfl, rfl⟩
  hprev i hi hni := ⟨by have := hs.hcols i hi hni; omega, Or.inl (hs.hcols i hi hni)⟩
  hedges := hs.hedges
  hmatch := hs.hmatch

private theorem mem_crossEdges_pair_iff {c r pv : ℕ} (hr : r < c) (hpv : pv < c)
    (a : ℕ) (ha : a < c) (jb : Fin 16) :
    (a, c + jb.val) ∈ crossEdges c r pv ↔
      (a = pv ∧ (jb.val = 0 ∨ jb.val = 1)) ∨
        (a = r ∧ jb.val ∈ ([2, 3, 8, 9, 14, 15] : List ℕ)) := by
  simp only [crossEdges, List.mem_map, List.mem_finRange, true_and, evalSpec, Prod.mk.injEq]
  constructor
  · rintro ⟨i, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    fin_cases i <;> simp [edgeSpec, Src.val] at h1 h2 <;> omega
  · rintro (⟨rfl, hj | hj⟩ | ⟨rfl, hj⟩)
    · exact ⟨0, by simp [edgeSpec, Src.val, hj]⟩
    · exact ⟨1, by simp [edgeSpec, Src.val, hj]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with hj | hj | hj | hj | hj | hj
      · exact ⟨5, by simp [edgeSpec, Src.val, hj]⟩
      · exact ⟨6, by simp [edgeSpec, Src.val, hj]⟩
      · exact ⟨7, by simp [edgeSpec, Src.val, hj]⟩
      · exact ⟨8, by simp [edgeSpec, Src.val, hj]⟩
      · exact ⟨9, by simp [edgeSpec, Src.val, hj]⟩
      · exact ⟨10, by simp [edgeSpec, Src.val, hj]⟩

private theorem mem_crossEdges_inner_iff (c r pv : ℕ) (hr : r < c) (hpv : pv < c)
    (ja jb : Fin 16) (hab : ja.val < jb.val) :
    (c + ja.val, c + jb.val) ∈ crossEdges c r pv ↔
      (ja.val, jb.val) ∈ crossEdges 0 100 100 := by
  have h1 : (c + ja.val, c + jb.val) ∈ crossEdges c r pv ↔
      ∃ i : Fin 31, (evalSpec c r pv ⟨i.val, by omega⟩) = (c + ja.val, c + jb.val) := by
    simp [crossEdges]
  have h2 : (ja.val, jb.val) ∈ crossEdges 0 100 100 ↔
      ∃ i : Fin 31, (evalSpec 0 100 100 ⟨i.val, by omega⟩) = (ja.val, jb.val) := by
    simp [crossEdges]
  rw [h1, h2]
  refine exists_congr fun i => ?_
  fin_cases i <;> simp [evalSpec, edgeSpec, Src.val] <;> omega

private theorem crossStepSegs_core (k r py : ℕ) (i : Fin 14) :
    (crossStepSegs k r py)[2 + i.val]'(by simp [crossStepSegs_length]; omega) =
      (crossCoreSegs (8 * k) (8 * r))[i.val] := by
  have h : (crossStepSegs k r py)[2 + i.val]'(by simp [crossStepSegs_length]; omega) =
      (crossStepSegs k r py)[i.val + 2]'(by simp [crossStepSegs_length]; omega) := by
    congr 1; omega
  rw [h]
  rfl

private theorem crossStep_link_hit (k r py : ℕ) (hpy : py ≤ 8 * r) (jj : Fin 16) :
    segHit ((8 * k + 7, py), (8 * k + 7, 8 * r + 2)) ((crossStepSegs k r py)[jj.val]) ↔
      jj.val = 0 ∨ jj.val = 1 ∨ jj.val = 10 := by
  fin_cases jj <;> simp [crossStepSegs, crossCoreSegs, segHit] <;> omega

private theorem crossEdges_link_mem :
    ∀ (ji jj : Fin 16), ji.val < 2 → ji.val < jj.val →
      ((ji.val, jj.val) ∈ crossEdges 0 100 100 ↔ jj.val = 1 ∨ jj.val = 10) := by decide

private theorem crossStep_inner_hit (k r py : ℕ) (hpy : py ≤ 8 * r) (ji jj : Fin 16)
    (hab : ji.val < jj.val) :
    segHit ((crossStepSegs k r py)[ji.val]) ((crossStepSegs k r py)[jj.val]) ↔
      (ji.val, jj.val) ∈ crossEdges 0 100 100 := by
  by_cases hji2 : ji.val < 2
  · have hBi01 : (crossStepSegs k r py)[ji.val] = ((8 * k + 7, py), (8 * k + 7, 8 * r + 2)) := by
      have : ji.val = 0 ∨ ji.val = 1 := by omega
      rcases this with h | h <;> simp [crossStepSegs, h]
    rw [hBi01, crossStep_link_hit k r py hpy jj, crossEdges_link_mem ji jj hji2 hab]
    omega
  · obtain ⟨i', hi'⟩ : ∃ i' : Fin 14, ji.val = 2 + i'.val :=
      ⟨⟨ji.val - 2, by omega⟩, by dsimp only; omega⟩
    obtain ⟨j', hj'⟩ : ∃ j' : Fin 14, jj.val = 2 + j'.val :=
      ⟨⟨jj.val - 2, by omega⟩, by dsimp only; omega⟩
    have hBi : (crossStepSegs k r py)[ji.val] = (crossCoreSegs (8 * k) (8 * r))[i'.val] := by
      have h1 : (crossStepSegs k r py)[ji.val] =
          (crossStepSegs k r py)[2 + i'.val]'(by simp [crossStepSegs_length]; omega) := by congr 1
      rw [h1, crossStepSegs_core]
    have hBj : (crossStepSegs k r py)[jj.val] = (crossCoreSegs (8 * k) (8 * r))[j'.val] := by
      have h1 : (crossStepSegs k r py)[jj.val] =
          (crossStepSegs k r py)[2 + j'.val]'(by simp [crossStepSegs_length]; omega) := by congr 1
      rw [h1, crossStepSegs_core]
    rw [hBi, hBj, crossCore_hit_iff (8 * k) (8 * r) i' j' (by omega), ← hi', ← hj']

private theorem crossStep_preserve {n M k a r pv py : ℕ}
    {segs : List Seg} {edges : List (ℕ × ℕ)}
    (hs : ColState n M k a r pv py segs edges)
    (hkM : k < M) (hr : r < n) (har : a < r) :
    ColState n M k a (r + 1) (segs.length + 4) (8 * r + 6)
      (segs ++ crossStepSegs k r py) (edges ++ crossEdges segs.length r pv) := by
  set c := segs.length with hc_def
  set B := crossStepSegs k r py with hB_def
  have hBlen : B.length = 16 := rfl
  have hlen' : (segs ++ B).length = c + 16 := by simp [c, hBlen]
  have hpy_lo : 8 * a + 4 ≤ py := by rcases hs.hpv_eq with ⟨-, -, h⟩ | ⟨h1, -, h2, -⟩ <;> omega
  have hpy_hi : py + 2 ≤ 8 * r := by rcases hs.hpv_eq with ⟨h1, -, h2⟩ | ⟨h1, -, h2, -⟩ <;> omega
  have hr_lt : r < c := lt_of_lt_of_le hr hs.hlen
  have hpv_lt : pv < c := hs.hpv_lt
  have hget_old : ∀ i (hi : i < c),
      (segs ++ B)[i]'(by rw [hlen']; omega) = segs[i]'hi := fun i hi =>
    List.getElem_append_left hi
  have hget_new : ∀ j (hj : j < 16),
      (segs ++ B)[c + j]'(by rw [hlen']; omega) = B[j]'(by omega) := fun j hj => by
    rw [List.getElem_append_right (by omega)]
    simp [c]
  refine {
    hlen := by rw [hlen']; have := hs.hlen; omega
    hvalid := fun i hi => by
      by_cases hic : i < c
      · rw [List.getElem_append_left hic]; exact hs.hvalid i hic
      · have hj : i - c < 16 := by rw [hlen'] at hi; omega
        rw [List.getElem_append_right (by omega)]
        exact crossStepSegs_valid k r py (by omega) ⟨i - c, hj⟩
    hwires := fun i hi => by
      rw [List.getElem_append_left (lt_of_lt_of_le hi hs.hlen)]
      exact hs.hwires i hi
    hpv_lt := by rw [hlen']; omega
    hpv_eq := Or.inr ⟨by omega, by have := hs.hlen; omega, by omega, by
      rw [hget_new 4 (by omega)]; rfl⟩
    hprev := fun i hi hni => by
      by_cases hic : i < c
      · rw [List.getElem_append_left hic]
        obtain ⟨hx, hd⟩ := hs.hprev i hic hni
        refine ⟨hx, ?_⟩
        rcases hd with h1 | rfl | h3 | ⟨_, h4⟩
        · exact Or.inl h1
        · rcases hs.hpv_eq with ⟨-, rfl, -⟩ | ⟨-, -, -, heq⟩
          · omega
          · right; right; left; rw [heq]; dsimp only; omega
        · right; right; left; omega
        · right; right; left; omega
      · have hj : i - c < 16 := by rw [hlen'] at hi; omega
        rw [List.getElem_append_right (by omega)]
        obtain ⟨jj, hji⟩ : ∃ jj : Fin 16, i - c = jj.val := ⟨⟨i - c, hj⟩, rfl⟩
        have hi_eq : i = c + jj.val := by omega
        have hBeq : B[i - c]'(by omega) = B[jj.val] := by congr 1
        change B[i - c]'(by omega) |>.2.1 ≤ 8 * k + 7 ∧ _
        rw [hBeq]
        fin_cases jj <;> simp [B, crossStepSegs, crossCoreSegs, hi_eq]
    hedges := fun e he => by
      rcases List.mem_append.1 he with he | he
      · obtain ⟨h1, h2⟩ := hs.hedges e he; exact ⟨h1, by rw [hlen']; omega⟩
      · obtain ⟨h1, -, h3⟩ := (crossEdges_props hr_lt hpv_lt).2 e he
        exact ⟨h1, by rw [hlen']; omega⟩
    hmatch := fun i j hi hj hij => by
      by_cases hjc : j < c
      · have hic : i < c := lt_trans hij hjc
        rw [List.getElem_append_left hic, List.getElem_append_left hjc, List.mem_append]
        have hnot : (i, j) ∉ crossEdges c r pv := fun h => by
          have := (crossEdges_props hr_lt hpv_lt).2 _ h; dsimp only at this; omega
        simp only [hnot, or_false]
        exact hs.hmatch i j hic hjc hij
      · have hjb : j - c < 16 := by rw [hlen'] at hj; omega
        obtain ⟨jj, hjj_eq⟩ : ∃ jj : Fin 16, j - c = jj.val := ⟨⟨j - c, hjb⟩, rfl⟩
        have hj_eq : j = c + jj.val := by omega
        rw [List.getElem_append_right (i := j) (by rw [← hc_def]; omega)]
        by_cases hic : i < c
        · rw [List.getElem_append_left hic, List.mem_append]
          have hnot : (i, j) ∉ edges := fun h => by
            have := (hs.hedges _ h).2; dsimp only at this; omega
          simp only [hnot, false_or]
          have hBeq : B[j - c]'(by rw [hBlen]; omega) = B[jj.val] := by congr 1
          change segHit segs[i] (B[j - c]'(by rw [hBlen]; omega)) ↔ _
          rw [hBeq, hj_eq, mem_crossEdges_pair_iff hr_lt hpv_lt i hic jj]
          by_cases hin : i < n
          · rw [hs.hwires i hin]
            by_cases hj2 : jj.val < 2
            · have hB01 : B[jj.val] = ((8 * k + 7, py), (8 * k + 7, 8 * r + 2)) := by
                have : jj.val = 0 ∨ jj.val = 1 := by omega
                rcases this with h | h <;> simp [B, crossStepSegs, h]
              have hnotmem : jj.val ∉ ([2, 3, 8, 9, 14, 15] : List ℕ) := by simp; omega
              have hj01 : jj.val = 0 ∨ jj.val = 1 := by omega
              rw [hB01]
              simp only [hj01, and_true, hnotmem, and_false, or_false, segHit]
              rcases hs.hpv_eq with ⟨hr1, rfl, hpy⟩ | ⟨hr1, hpvn, hpy, -⟩
              · omega
              · omega
            · obtain ⟨j', hj'⟩ : ∃ j' : Fin 14, jj.val = 2 + j'.val :=
                ⟨⟨jj.val - 2, by omega⟩, by dsimp only; omega⟩
              have hBj : B[jj.val] = (crossCoreSegs (8 * k) (8 * r))[j'.val] := by
                have h1 : B[jj.val] =
                    (crossStepSegs k r py)[2 + j'.val]'(by simp [crossStepSegs_length]; omega) := by
                  congr 1
                rw [h1, crossStepSegs_core]
              rw [hBj]
              have hyrange : 8 * r + 1 ≤ ((crossCoreSegs (8 * k) (8 * r))[j'.val]).1.2 ∧
                  ((crossCoreSegs (8 * k) (8 * r))[j'.val]).2.2 ≤ 8 * r + 7 := by
                fin_cases j' <;> simp [crossCoreSegs]
              by_cases hir : i = r
              · subst hir
                rw [crossCore_hit_wire (8 * k) (8 * i) M (by omega) j']
                simp only [hj']
                fin_cases j' <;> simp
              · have hno : ¬ segHit ((0, 8 * i + 4), (8 * M, 8 * i + 4))
                    ((crossCoreSegs (8 * k) (8 * r))[j'.val]) := by
                  simp only [segHit]; omega
                have hnoR : ¬ ((i = pv ∧ (jj.val = 0 ∨ jj.val = 1)) ∨
                    (i = r ∧ jj.val ∈ ([2, 3, 8, 9, 14, 15] : List ℕ))) := by
                  rintro (⟨-, h01⟩ | ⟨h, -⟩)
                  · omega
                  · exact hir h
                exact iff_of_false hno hnoR
          · -- `n ≤ i < c`: an earlier column segment or earlier row of column `k`
            have hni : n ≤ i := by omega
            have hB_bounds : 8 * k + 1 ≤ B[jj.val].1.1 ∧
                (jj.val < 2 → B[jj.val] = ((8 * k + 7, py), (8 * k + 7, 8 * r + 2))) ∧
                (2 ≤ jj.val → 8 * r + 1 ≤ B[jj.val].1.2) := by
              fin_cases jj <;> simp [B, crossStepSegs, crossCoreSegs]
            obtain ⟨_, hprev⟩ := hs.hprev i hic hni
            have hir : i ≠ r := by omega
            by_cases hipv : i = pv
            · subst hipv
              rcases hs.hpv_eq with ⟨-, rfl, -⟩ | ⟨-, -, -, hpveq⟩
              · omega
              · rw [hpveq]
                by_cases hj2 : jj.val < 2
                · rw [hB_bounds.2.1 hj2]
                  have hj01 : jj.val = 0 ∨ jj.val = 1 := by omega
                  simp only [segHit, hir, false_and, or_false, true_and, hj01, iff_true]
                  omega
                · have hlo := hB_bounds.2.2 (by omega)
                  have hno : ¬ segHit ((8 * k + 4, py), (8 * k + 7, py)) B[jj.val] := by
                    simp only [segHit]; omega
                  have hnoR : ¬ ((i = i ∧ (jj.val = 0 ∨ jj.val = 1)) ∨
                      (i = r ∧ jj.val ∈ ([2, 3, 8, 9, 14, 15] : List ℕ))) := by
                    rintro (⟨-, h01⟩ | ⟨h, -⟩)
                    · omega
                    · exact hir h
                  exact iff_of_false hno hnoR
            · have hnoR : ¬ ((i = pv ∧ (jj.val = 0 ∨ jj.val = 1)) ∨
                  (i = r ∧ jj.val ∈ ([2, 3, 8, 9, 14, 15] : List ℕ))) := by
                rintro (⟨h, -⟩ | ⟨h, -⟩)
                · exact hipv h
                · exact hir h
              refine iff_of_false ?_ hnoR
              rcases hprev with h1 | h2 | h3 | ⟨h4x, h4y⟩
              · simp only [segHit]; have := hB_bounds.1; omega
              · exact absurd h2 hipv
              · simp only [segHit]
                by_cases hj2 : jj.val < 2
                · rw [hB_bounds.2.1 hj2]; dsimp only; omega
                · have := hB_bounds.2.2 (by omega); omega
              · simp only [segHit]
                by_cases hj2 : jj.val < 2
                · rw [hB_bounds.2.1 hj2]; dsimp only; omega
                · have := hB_bounds.2.2 (by omega); omega
        · -- Both `i` and `j` are in the new 16-segment block `B`
          have hia : i - c < 16 := by rw [hlen'] at hi; omega
          obtain ⟨ji, hji_eq⟩ : ∃ ji : Fin 16, i - c = ji.val := ⟨⟨i - c, hia⟩, rfl⟩
          have hi_eq : i = c + ji.val := by omega
          have hab : ji.val < jj.val := by omega
          rw [List.getElem_append_right (by omega), List.mem_append]
          have hnot : (i, j) ∉ edges := fun h => by
            have := (hs.hedges _ h).2; dsimp only at this; omega
          simp only [hnot, false_or]
          have hBi_eq : B[i - c]'(by rw [hBlen]; omega) =
              (crossStepSegs k r py)[ji.val]'ji.isLt := by congr 1
          have hBj_eq : B[j - c]'(by rw [hBlen]; omega) =
              (crossStepSegs k r py)[jj.val]'jj.isLt := by congr 1
          change segHit (B[i - c]'(by rw [hBlen]; omega)) (B[j - c]'(by rw [hBlen]; omega)) ↔ _
          rw [hBi_eq, hBj_eq, hi_eq, hj_eq, mem_crossEdges_inner_iff c r pv hr_lt hpv_lt ji jj hab]
          exact crossStep_inner_hit k r py (by omega) ji jj hab
  }

private theorem mem_capEdges_pair_iff {c b pv : ℕ} (hb : b < c) (hpv : pv < c)
    (a : ℕ) (ha : a < c) (jb : Fin 3) :
    (a, c + jb.val) ∈ capEdges c b pv ↔
      (a = pv ∧ (jb.val = 0 ∨ jb.val = 1)) ∨ (a = b ∧ jb.val = 2) := by
  simp only [capEdges, List.mem_map, List.mem_finRange, true_and, evalSpec, Prod.mk.injEq]
  constructor
  · rintro ⟨i, h1, h2⟩
    fin_cases i <;> simp [edgeSpec, Src.val] at h1 h2 <;> omega
  · rintro (⟨rfl, hj | hj⟩ | ⟨rfl, hj⟩)
    · exact ⟨0, by simp [edgeSpec, Src.val, hj]⟩
    · exact ⟨1, by simp [edgeSpec, Src.val, hj]⟩
    · exact ⟨5, by simp [edgeSpec, Src.val, hj]⟩

private theorem mem_capEdges_inner_iff {c b pv : ℕ}
    (ja jb : Fin 3) (hab : ja.val < jb.val) :
    (c + ja.val, c + jb.val) ∈ capEdges c b pv := by
  simp only [capEdges, List.mem_map, List.mem_finRange, true_and, evalSpec, Prod.mk.injEq]
  fin_cases ja <;> fin_cases jb <;> simp at hab
  · exact ⟨2, by simp [edgeSpec, Src.val]⟩
  · exact ⟨3, by simp [edgeSpec, Src.val]⟩
  · exact ⟨4, by simp [edgeSpec, Src.val]⟩

private theorem capStep_preserve {n M k a b pv py : ℕ}
    {segs : List Seg} {edges : List (ℕ × ℕ)}
    (hs : ColState n M k a b pv py segs edges)
    (hkM : k < M) (hb : b < n) (hab : a < b) :
    ValidState n M (k + 1)
      (segs ++ capStepSegs k b py) (edges ++ capEdges segs.length b pv) := by
  set c := segs.length with hc_def
  set B := capStepSegs k b py with hB_def
  have hBlen : B.length = 3 := rfl
  have hlen' : (segs ++ B).length = c + 3 := by simp [c, hBlen]
  have hpy_hi : py + 2 ≤ 8 * b := by rcases hs.hpv_eq with ⟨h1, -, h2⟩ | ⟨h1, -, h2, -⟩ <;> omega
  have hb_lt : b < c := lt_of_lt_of_le hb hs.hlen
  have hpv_lt : pv < c := hs.hpv_lt
  refine {
    hlen := by rw [hlen']; have := hs.hlen; omega
    hvalid := fun i hi => by
      by_cases hic : i < c
      · rw [List.getElem_append_left hic]; exact hs.hvalid i hic
      · have hj : i - c < 3 := by rw [hlen'] at hi; omega
        rw [List.getElem_append_right (by omega)]
        exact capStepSegs_valid k b py (by omega) ⟨i - c, hj⟩
    hwires := fun i hi => by
      rw [List.getElem_append_left (lt_of_lt_of_le hi hs.hlen)]
      exact hs.hwires i hi
    hcols := fun i hi hni => by
      by_cases hic : i < c
      · rw [List.getElem_append_left hic]
        have := (hs.hprev i hic hni).1; omega
      · have hj : i - c < 3 := by rw [hlen'] at hi; omega
        rw [List.getElem_append_right (by omega)]
        obtain ⟨jj, hjj⟩ : ∃ jj : Fin 3, i - c = jj.val := ⟨⟨i - c, hj⟩, rfl⟩
        have hBeq : B[i - c]'(by rw [hBlen]; omega) = B[jj.val] := by congr 1
        change (B[i - c]'(by rw [hBlen]; omega)).2.1 ≤ 8 * (k + 1)
        rw [hBeq]
        fin_cases jj <;> simp [B, capStepSegs] <;> omega
    hedges := fun e he => by
      rcases List.mem_append.1 he with he | he
      · obtain ⟨h1, h2⟩ := hs.hedges e he; exact ⟨h1, by rw [hlen']; omega⟩
      · obtain ⟨h1, -, h3⟩ := (capEdges_props hb_lt hpv_lt).2 e he
        exact ⟨h1, by rw [hlen']; omega⟩
    hmatch := fun i j hi hj hij => by
      by_cases hjc : j < c
      · have hic : i < c := lt_trans hij hjc
        rw [List.getElem_append_left hic, List.getElem_append_left hjc, List.mem_append]
        have hnot : (i, j) ∉ capEdges c b pv := fun h => by
          have := (capEdges_props hb_lt hpv_lt).2 _ h; dsimp only at this; omega
        simp only [hnot, or_false]
        exact hs.hmatch i j hic hjc hij
      · have hjb : j - c < 3 := by rw [hlen'] at hj; omega
        obtain ⟨jj, hjj_eq⟩ : ∃ jj : Fin 3, j - c = jj.val := ⟨⟨j - c, hjb⟩, rfl⟩
        have hj_eq : j = c + jj.val := by omega
        rw [List.getElem_append_right (i := j) (by rw [← hc_def]; omega)]
        by_cases hic : i < c
        · rw [List.getElem_append_left hic, List.mem_append]
          have hnot : (i, j) ∉ edges := fun h => by
            have := (hs.hedges _ h).2; dsimp only at this; omega
          simp only [hnot, false_or]
          have hBeq : B[j - c]'(by rw [hBlen]; omega) = B[jj.val]'jj.isLt := by congr 1
          change segHit segs[i] (B[j - c]'(by rw [hBlen]; omega)) ↔ _
          rw [hBeq, hj_eq, mem_capEdges_pair_iff hb_lt hpv_lt i hic jj]
          by_cases hin : i < n
          · rw [hs.hwires i hin]
            rcases hs.hpv_eq with ⟨hb1, rfl, hpy⟩ | ⟨hb1, hpvn, hpy, -⟩
            · fin_cases jj <;> simp [B, capStepSegs, segHit, hpy] <;> omega
            · fin_cases jj <;> simp [B, capStepSegs, segHit, hpy] <;> omega
          · have hni : n ≤ i := by omega
            have hib : i ≠ b := by omega
            obtain ⟨_, hprev⟩ := hs.hprev i hic hni
            by_cases hipv : i = pv
            · subst hipv
              rcases hs.hpv_eq with ⟨-, rfl, -⟩ | ⟨-, -, -, hpveq⟩
              · omega
              · rw [hpveq]
                fin_cases jj <;> simp [B, capStepSegs, segHit, hib]
            · have hnoR : ¬ ((i = pv ∧ (jj.val = 0 ∨ jj.val = 1)) ∨ (i = b ∧ jj.val = 2)) := by
                rintro (⟨h, -⟩ | ⟨h, -⟩)
                · exact hipv h
                · exact hib h
              refine iff_of_false ?_ hnoR
              rcases hprev with h1 | h2 | h3 | ⟨h4x, h4y⟩
              · fin_cases jj <;> simp [B, capStepSegs, segHit] <;> omega
              · exact absurd h2 hipv
              · fin_cases jj <;> simp [B, capStepSegs, segHit] <;> omega
              · fin_cases jj <;> simp [B, capStepSegs, segHit] <;> omega
        · have hia : i - c < 3 := by rw [hlen'] at hi; omega
          obtain ⟨ji, hji_eq⟩ : ∃ ji : Fin 3, i - c = ji.val := ⟨⟨i - c, hia⟩, rfl⟩
          have hi_eq : i = c + ji.val := by omega
          have hab' : ji.val < jj.val := by omega
          rw [List.getElem_append_right (by omega), List.mem_append]
          have hnot : (i, j) ∉ edges := fun h => by
            have := (hs.hedges _ h).2; dsimp only at this; omega
          simp only [hnot, false_or]
          have hBi_eq : B[i - c]'(by rw [hBlen]; omega) = B[ji.val]'ji.isLt := by congr 1
          have hBj_eq : B[j - c]'(by rw [hBlen]; omega) = B[jj.val]'jj.isLt := by congr 1
          change segHit (B[i - c]'(by rw [hBlen]; omega)) (B[j - c]'(by rw [hBlen]; omega)) ↔ _
          rw [hBi_eq, hBj_eq, hi_eq, hj_eq]
          simp only [mem_capEdges_inner_iff ji jj hab', iff_true]
          fin_cases ji <;> fin_cases jj <;> simp [B, capStepSegs, segHit] at hab' ⊢ <;> omega
  }

private theorem crossLoop_segs (n M k a : ℕ) (hkM : k < M) :
    ∀ (d r pv py : ℕ) (segs : List Seg) (edges : List (ℕ × ℕ)),
      ColState n M k a r pv py segs edges → a < r → r + d ≤ n →
      ∃ segs' py',
        segs'.length = (crossLoop d segs.length r pv).1 ∧
        ColState n M k a (r + d) (crossLoop d segs.length r pv).2.1 py'
          segs' (edges ++ (crossLoop d segs.length r pv).2.2)
  | 0, r, pv, py, segs, edges, hs, _, _ =>
      ⟨segs, py, rfl, by simpa [crossLoop] using hs⟩
  | d + 1, r, pv, py, segs, edges, hs, har, hrn => by
      have hs1 := crossStep_preserve hs hkM (by omega) har
      have hlen1 : (segs ++ crossStepSegs k r py).length = segs.length + 16 := by
        simp [crossStepSegs_length]
      obtain ⟨segs', py', hlen', hs'⟩ := crossLoop_segs n M k a hkM d (r + 1)
        (segs.length + 4) (8 * r + 6) (segs ++ crossStepSegs k r py)
        (edges ++ crossEdges segs.length r pv) hs1 (by omega) (by omega)
      refine ⟨segs', py', ?_, ?_⟩
      · simpa [crossLoop, hlen1] using hlen'
      · have heq : r + 1 + d = r + (d + 1) := by omega
        rw [heq] at hs'
        simpa [crossLoop, hlen1, List.append_assoc] using hs'

private theorem oneEdge_segs {n M k u v : ℕ} {segs : List Seg} {edges : List (ℕ × ℕ)}
    (hs : ValidState n M k segs edges) (hkM : k < M) (hu : u < n) (hv : v < n) :
    ∃ segs', segs'.length = (oneEdge segs.length u v).1 ∧
      ValidState n M (k + 1) segs' (edges ++ (oneEdge segs.length u v).2) := by
  unfold oneEdge
  split_ifs with heq
  · refine ⟨segs, rfl, ?_⟩
    simp only [List.append_nil]
    exact { hs with hcols := fun i hi hni => by have := hs.hcols i hi hni; omega }
  · set a := min u v
    set b := max u v
    have hab : a < b := by omega
    have ha : a < n := by omega
    have hb : b < n := by omega
    have hs0 := validState_to_colState hs ha
    obtain ⟨segs1, py1, hlen1, hs1⟩ := crossLoop_segs n M k a hkM (b - a - 1) (a + 1) a
      (8 * a + 4) segs edges hs0 (by omega) (by omega)
    have hba : a + 1 + (b - a - 1) = b := by omega
    rw [hba] at hs1
    have hs2 := capStep_preserve hs1 hkM hb hab
    refine ⟨segs1 ++ capStepSegs k b py1, ?_, ?_⟩
    · simp [capStepSegs_length, hlen1]
    · simpa [hlen1, List.append_assoc] using hs2

private theorem allEdges_segs (n M : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (k : ℕ) (segs : List Seg) (edges : List (ℕ × ℕ)),
      ValidState n M k segs edges → k + es.length ≤ M → (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      ∃ segs', segs'.length = (allEdges segs.length es).1 ∧
        ValidState n M (k + es.length) segs' (edges ++ (allEdges segs.length es).2)
  | [], k, segs, edges, hs, _, _ => ⟨segs, rfl, by simpa [allEdges] using hs⟩
  | (u, v) :: es, k, segs, edges, hs, hkM, hb => by
      have huv := hb (u, v) (by simp)
      obtain ⟨segs1, hlen1, hs1⟩ := oneEdge_segs hs (by simp at hkM; omega) huv.1 huv.2
      obtain ⟨segs2, hlen2, hs2⟩ := allEdges_segs n M es (k + 1) segs1
        (edges ++ (oneEdge segs.length u v).2) hs1 (by simp at hkM; omega)
        (fun e he => hb e (List.mem_cons_of_mem _ he))
      refine ⟨segs2, ?_, ?_⟩
      · simpa [allEdges, hlen1] using hlen2
      · have heq : k + 1 + es.length = k + ((u, v) :: es).length := by simp; omega
        rw [heq] at hs2
        simpa [allEdges, hlen1, List.append_assoc] using hs2

private theorem isBZeroVPG_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    IsBZeroVPG (Graph (target n es)) := by
  have hinit := validState_init n es.length
  have hlen0 : ((List.range n).map fun r => ((0, 8 * r + 4), (8 * es.length, 8 * r + 4))).length =
      n := by simp
  obtain ⟨segs, hlen, hs⟩ := allEdges_segs n es.length es 0 _ [] hinit (by omega) hb
  rw [hlen0] at hlen hs
  rw [List.nil_append] at hs
  have hN : (target n es).1 = segs.length := hlen.symm
  refine ⟨fun u => (segs[u.val]'(by omega)).1, fun u => (segs[u.val]'(by omega)).2,
    fun u => hs.hvalid u.val (by omega), fun u v huv => ?_⟩
  rw [icc_inter_nonempty_iff_segHit]
  change (edgeGraph (target n es).1 (target n es).2.1).Adj u v ↔ _
  rw [edgeGraph, SimpleGraph.fromRel_adj]
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := hs.hmatch u.val v.val (by omega) (by omega) hlt
    have hrev : ((v : ℕ), (u : ℕ)) ∉ (allEdges n es).2 := fun h => by
      have := (hs.hedges _ h).1; dsimp only at this; omega
    change (u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ (allEdges n es).2 ∨
      ((v : ℕ), (u : ℕ)) ∈ (allEdges n es).2)) ↔ _
    simp only [hrev, or_false]
    exact (and_iff_right huv).trans hm.symm
  · have hm := hs.hmatch v.val u.val (by omega) (by omega) hgt
    have hrev : ((u : ℕ), (v : ℕ)) ∉ (allEdges n es).2 := fun h => by
      have := (hs.hedges _ h).1; dsimp only at this; omega
    rw [segHit_symm]
    change (u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ (allEdges n es).2 ∨
      ((v : ℕ), (u : ℕ)) ∈ (allEdges n es).2)) ↔ _
    simp only [hrev, false_or]
    exact (and_iff_right huv).trans hm.symm

private theorem wellFormed_target {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (target n es) := by
  have hge := (allEdges_good n es n le_rfl hb).1
  exact ⟨graphColoring_wellFormed_target hb, ⟨le_rfl, by dsimp [target]; omega⟩,
    isBZeroVPG_target hb⟩

/-! ### Equivalence of 3-colorability -/

private theorem fin3_forced : ∀ a b x y : Fin 3,
    a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by decide

private theorem cross_sound {g : ℕ → Fin 3} {c r pv : ℕ}
    (hg : ColProper g (crossEdges c r pv)) : g (c + 4) = g pv := by
  have he : ∀ i : Fin 31, g (evalSpec c r pv ⟨i.val, by omega⟩).1 ≠
      g (evalSpec c r pv ⟨i.val, by omega⟩).2 := fun i =>
    hg _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  have e0 : g pv ≠ g c := by simpa [evalSpec, edgeSpec, Src.val] using he 0
  have e1 : g pv ≠ g (c + 1) := by simpa [evalSpec, edgeSpec, Src.val] using he 1
  have e2 : g c ≠ g (c + 1) := by simpa [evalSpec, edgeSpec, Src.val] using he 2
  have e3 : g c ≠ g (c + 10) := by simpa [evalSpec, edgeSpec, Src.val] using he 3
  have e4 : g (c + 1) ≠ g (c + 10) := by simpa [evalSpec, edgeSpec, Src.val] using he 4
  have e5 : g r ≠ g (c + 2) := by simpa [evalSpec, edgeSpec, Src.val] using he 5
  have e6 : g r ≠ g (c + 3) := by simpa [evalSpec, edgeSpec, Src.val] using he 6
  have e7 : g r ≠ g (c + 8) := by simpa [evalSpec, edgeSpec, Src.val] using he 7
  have e8 : g r ≠ g (c + 9) := by simpa [evalSpec, edgeSpec, Src.val] using he 8
  have e9 : g r ≠ g (c + 14) := by simpa [evalSpec, edgeSpec, Src.val] using he 9
  have e10 : g r ≠ g (c + 15) := by simpa [evalSpec, edgeSpec, Src.val] using he 10
  have e11 : g (c + 2) ≠ g (c + 4) := by simpa [evalSpec, edgeSpec, Src.val] using he 11
  have e12 : g (c + 2) ≠ g (c + 5) := by simpa [evalSpec, edgeSpec, Src.val] using he 12
  have e13 : g (c + 2) ≠ g (c + 10) := by simpa [evalSpec, edgeSpec, Src.val] using he 13
  have e14 : g (c + 2) ≠ g (c + 12) := by simpa [evalSpec, edgeSpec, Src.val] using he 14
  have e15 : g (c + 3) ≠ g (c + 4) := by simpa [evalSpec, edgeSpec, Src.val] using he 15
  have e16 : g (c + 3) ≠ g (c + 6) := by simpa [evalSpec, edgeSpec, Src.val] using he 16
  have e17 : g (c + 3) ≠ g (c + 10) := by simpa [evalSpec, edgeSpec, Src.val] using he 17
  have e18 : g (c + 3) ≠ g (c + 11) := by simpa [evalSpec, edgeSpec, Src.val] using he 18
  have e19 : g (c + 4) ≠ g (c + 5) := by simpa [evalSpec, edgeSpec, Src.val] using he 19
  have e20 : g (c + 5) ≠ g (c + 6) := by simpa [evalSpec, edgeSpec, Src.val] using he 20
  have e21 : g (c + 6) ≠ g (c + 7) := by simpa [evalSpec, edgeSpec, Src.val] using he 21
  have e22 : g (c + 7) ≠ g (c + 8) := by simpa [evalSpec, edgeSpec, Src.val] using he 22
  have e23 : g (c + 7) ≠ g (c + 9) := by simpa [evalSpec, edgeSpec, Src.val] using he 23
  have e24 : g (c + 8) ≠ g (c + 9) := by simpa [evalSpec, edgeSpec, Src.val] using he 24
  have e25 : g (c + 10) ≠ g (c + 11) := by simpa [evalSpec, edgeSpec, Src.val] using he 25
  have e26 : g (c + 11) ≠ g (c + 12) := by simpa [evalSpec, edgeSpec, Src.val] using he 26
  have e27 : g (c + 12) ≠ g (c + 13) := by simpa [evalSpec, edgeSpec, Src.val] using he 27
  have e28 : g (c + 13) ≠ g (c + 14) := by simpa [evalSpec, edgeSpec, Src.val] using he 28
  have e29 : g (c + 13) ≠ g (c + 15) := by simpa [evalSpec, edgeSpec, Src.val] using he 29
  have e30 : g (c + 14) ≠ g (c + 15) := by simpa [evalSpec, edgeSpec, Src.val] using he 30
  have hS : g (c + 10) = g pv :=
    fin3_forced _ _ _ _ e2 e3.symm e4.symm e0 e1
  have hHt : g (c + 7) = g r :=
    fin3_forced _ _ _ _ e24 e22 e23 e7 e8
  have hHb : g (c + 13) = g r :=
    fin3_forced _ _ _ _ e30 e28 e29 e9 e10
  rw [← hS]
  by_cases hac : g (c + 2) = g (c + 3)
  · have herH : g (c + 6) ≠ g r := hHt ▸ e21
    have hnt : g (c + 5) = g r :=
      fin3_forced (g (c + 2)) (g (c + 6)) _ _ (hac ▸ e16) e12.symm e20 e5 herH.symm
    have hwlH : g (c + 12) ≠ g r := hHb ▸ e27
    have hsb : g (c + 11) = g r :=
      fin3_forced (g (c + 3)) (g (c + 12)) _ _ (hac ▸ e14) e18.symm e26 e6 hwlH.symm
    exact fin3_forced (g (c + 2)) (g r) _ _ e5.symm e11.symm (hnt ▸ e19) e13.symm (hsb ▸ e25)
  · exact fin3_forced (g (c + 2)) (g (c + 3)) _ _ hac e11.symm e15.symm e13.symm e17.symm

private theorem crossLoop_sound (g : ℕ → Fin 3) :
    ∀ (d c r pv : ℕ), ColProper g (crossLoop d c r pv).2.2 →
      g (crossLoop d c r pv).2.1 = g pv
  | 0, _, _, _, _ => rfl
  | d + 1, c, r, pv, hg => by
      simp only [crossLoop] at hg ⊢
      have h1 : ColProper g (crossEdges c r pv) :=
        fun e he => hg e (List.mem_append_left _ he)
      have h2 : ColProper g (crossLoop d (c + 16) (r + 1) (c + 4)).2.2 :=
        fun e he => hg e (List.mem_append_right _ he)
      exact (crossLoop_sound g d (c + 16) (r + 1) (c + 4) h2).trans (cross_sound h1)

private theorem cap_sound {g : ℕ → Fin 3} {c b pv : ℕ}
    (hg : ColProper g (capEdges c b pv)) : g pv ≠ g b := by
  have he : ∀ i : Fin 6, g (evalSpec c b pv ⟨31 + i.val, by omega⟩).1 ≠
      g (evalSpec c b pv ⟨31 + i.val, by omega⟩).2 := fun i =>
    hg _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  have e0 : g pv ≠ g c := by simpa [evalSpec, edgeSpec, Src.val] using he 0
  have e1 : g pv ≠ g (c + 1) := by simpa [evalSpec, edgeSpec, Src.val] using he 1
  have e2 : g c ≠ g (c + 1) := by simpa [evalSpec, edgeSpec, Src.val] using he 2
  have e3 : g c ≠ g (c + 2) := by simpa [evalSpec, edgeSpec, Src.val] using he 3
  have e4 : g (c + 1) ≠ g (c + 2) := by simpa [evalSpec, edgeSpec, Src.val] using he 4
  have e5 : g b ≠ g (c + 2) := by simpa [evalSpec, edgeSpec, Src.val] using he 5
  have hW : g (c + 2) = g pv := fin3_forced _ _ _ _ e2 e3.symm e4.symm e0 e1
  exact fun h => e5 (h.symm.trans hW.symm)

private theorem proper_of_allEdges (g : ℕ → Fin 3) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), (∀ e ∈ es, e.1 ≠ e.2) →
      ColProper g (allEdges c es).2 → ColProper g es
  | [], _, _, _ => by simp [ColProper]
  | (u, v) :: es, c, hne, hg => by
      have huv : u ≠ v := hne (u, v) (by simp)
      have h1 : ColProper g (oneEdge c u v).2 :=
        fun e he => hg e (List.mem_append_left _ he)
      have h2 : ColProper g (allEdges (oneEdge c u v).1 es).2 :=
        fun e he => hg e (List.mem_append_right _ he)
      have ih := proper_of_allEdges g es (oneEdge c u v).1
        (fun e he => hne e (List.mem_cons_of_mem _ he)) h2
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · dsimp only
        unfold oneEdge at h1
        simp only [huv, ↓reduceIte] at h1
        have hloop :
            ColProper g (crossLoop (max u v - min u v - 1) c (min u v + 1) (min u v)).2.2 :=
          fun x hx => h1 x (List.mem_append_left _ hx)
        have hcap : ColProper g (capEdges _ (max u v) _) :=
          fun x hx => h1 x (List.mem_append_right _ hx)
        have heq := crossLoop_sound g _ _ _ _ hloop
        have hdiff := cap_sound hcap
        rw [heq] at hdiff
        rcases le_total u v with hle | hle
        · simpa [min_eq_left hle, max_eq_right hle] using hdiff
        · simpa [min_eq_right hle, max_eq_left hle] using hdiff.symm
      · exact ih e he

/-- Explicit 3-coloring of the 16 vertices of one crossover step for horizontal color `h` and
vertical signal color `v`. -/
private def crossColor (h v : Fin 3) (k : ℕ) : Fin 3 :=
  match k with
  | 0 => other₁ v
  | 1 => other₂ v
  | 4 => v
  | 7 => h
  | 8 => other₁ h
  | 9 => other₂ h
  | 10 => v
  | 13 => h
  | 14 => other₁ h
  | 15 => other₂ h
  | 2 => if v = h then other₁ h else -(h + v)
  | 3 => if v = h then other₂ h else -(h + v)
  | 5 => if v = h then other₂ h else h
  | 6 => if v = h then other₁ h else v
  | 11 => if v = h then other₁ h else h
  | _ => if v = h then other₂ h else v

private def evalColor (h v : Fin 3) (p : Src × ℕ) : Fin 3 :=
  match p.1 with
  | .pv => v
  | .r => h
  | .c => crossColor h v p.2

private theorem crossColor_valid (h v : Fin 3) (i : Fin 31) :
    evalColor h v (edgeSpec ⟨i.val, by omega⟩).1 ≠
      evalColor h v (edgeSpec ⟨i.val, by omega⟩).2 := by
  fin_cases h <;> fin_cases v <;> fin_cases i <;> decide

private def extCrossLoop (f : ℕ → Fin 3) (v : Fin 3) : ℕ → ℕ → ℕ → ℕ → Fin 3
  | 0, _, _, x => f x
  | d + 1, c, r, x =>
      if c ≤ x ∧ x < c + 16 then crossColor (f r) v (x - c)
      else extCrossLoop f v d (c + 16) (r + 1) x

private theorem extCrossLoop_old (f : ℕ → Fin 3) (v : Fin 3) :
    ∀ (d c r x : ℕ), x < c → extCrossLoop f v d c r x = f x
  | 0, _, _, _, _ => rfl
  | d + 1, c, r, x, hx => by
      simp only [extCrossLoop, show ¬ (c ≤ x ∧ x < c + 16) by omega, ↓reduceIte]
      exact extCrossLoop_old f v d (c + 16) (r + 1) x (by omega)

private theorem crossLoop_pv_succ (d c r pv : ℕ) :
    (crossLoop (d + 1) c r pv).2.1 = c + 16 * d + 4 := by
  induction d generalizing c r pv with
  | zero => simp [crossLoop]
  | succ d ih =>
    rw [crossLoop]
    dsimp only
    rw [ih]
    omega

private theorem extCrossLoop_pv_succ (f : ℕ → Fin 3) (v : Fin 3) :
    ∀ (d c r : ℕ), extCrossLoop f v (d + 1) c r (c + 16 * d + 4) = v
  | 0, c, r => by
      rw [extCrossLoop]
      split_ifs
      · have : c + 16 * 0 + 4 - c = 4 := by omega
        simp [this, crossColor]
      · omega
  | d + 1, c, r => by
      rw [extCrossLoop]
      split_ifs
      · omega
      · have heq : c + 16 * (d + 1) + 4 = (c + 16) + 16 * d + 4 := by omega
        rw [heq]
        exact extCrossLoop_pv_succ f v d (c + 16) (r + 1)

private theorem crossSpec_bounds (i : Fin 31) :
    let e := edgeSpec ⟨i.val, by omega⟩
    (e.1.1 = .c → e.1.2 < 16) ∧ (e.1.1 ≠ .c → e.1.2 = 0) ∧
    (e.2.1 = .c → e.2.2 < 16) ∧ (e.2.1 ≠ .c → e.2.2 = 0) := by
  fin_cases i <;> decide

private theorem extCrossLoop_edges_proper (f : ℕ → Fin 3) (v : Fin 3) (n : ℕ) :
    ∀ (d c r pv : ℕ) (g : ℕ → Fin 3), n ≤ c → r + d ≤ n → pv < c →
      (∀ x, x < n → g x = f x) → g pv = v →
      (∀ x, c ≤ x → x < c + 16 * d → g x = extCrossLoop f v d c r x) →
      ColProper g (crossLoop d c r pv).2.2
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp [ColProper, crossLoop]
  | d + 1, c, r, pv, g, hc, hr, hpv, hg_old, hg_pv, hg_new => by
      simp only [crossLoop]
      intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
        have hpt : ∀ p : Src × ℕ, (p.1 = .c → p.2 < 16) → (p.1 ≠ .c → p.2 = 0) →
            g (p.1.val c r pv + p.2) = evalColor (f r) v p := by
          intro ⟨s, o⟩ hc1 hc2
          cases s with
          | pv =>
            have ho : o = 0 := hc2 (by simp)
            subst ho; simpa [Src.val, evalColor] using hg_pv
          | r =>
            have ho : o = 0 := hc2 (by simp)
            subst ho; simpa [Src.val, evalColor] using hg_old r (by omega)
          | c =>
            have ho : o < 16 := hc1 rfl
            simp only [Src.val, evalColor]
            rw [hg_new (c + o) (by omega) (by omega), extCrossLoop]
            split_ifs
            · have : c + o - c = o := by omega
              rw [this]
            · omega
        obtain ⟨b1, b2, b3, b4⟩ := crossSpec_bounds i
        change g _ ≠ g _
        unfold evalSpec
        rw [hpt _ b1 b2, hpt _ b3 b4]
        exact crossColor_valid (f r) v i
      · refine extCrossLoop_edges_proper f v n d (c + 16) (r + 1) (c + 4) g
          (by omega) (by omega) (by omega) hg_old ?_ ?_ e he
        · rw [hg_new (c + 4) (by omega) (by omega), extCrossLoop]
          split_ifs
          · have : c + 4 - c = 4 := by omega
            simp [this, crossColor]
          · omega
        · intro x hx1 hx2
          rw [hg_new x (by omega) (by omega), extCrossLoop]
          split_ifs
          · omega
          · rfl

private def extOneEdge (f : ℕ → Fin 3) (c u v : ℕ) (x : ℕ) : Fin 3 :=
  if u = v then f x
  else
    let a := min u v
    let b := max u v
    let d := b - a - 1
    let c' := c + 16 * d
    if x < c + 16 * d then extCrossLoop f (f a) d c (a + 1) x
    else if x = c' then other₁ (f a)
    else if x = c' + 1 then other₂ (f a)
    else if x = c' + 2 then f a
    else f x

private theorem extOneEdge_old (f : ℕ → Fin 3) (c u v x : ℕ) (hx : x < c) :
    extOneEdge f c u v x = f x := by
  unfold extOneEdge
  split_ifs with h1
  · rfl
  · dsimp only
    split_ifs
    · exact extCrossLoop_old f (f (min u v)) _ c _ x hx
    all_goals omega

private theorem extOneEdge_proper {f : ℕ → Fin 3} {n c u v : ℕ} {g : ℕ → Fin 3}
    (hc : n ≤ c) (hu : u < n) (hv : v < n) (huv_col : f u ≠ f v)
    (hg_old : ∀ x, x < n → g x = f x)
    (hg_new : ∀ x, c ≤ x → x < (oneEdge c u v).1 → g x = extOneEdge f c u v x) :
    ColProper g (oneEdge c u v).2 := by
  unfold oneEdge
  split_ifs with heq
  · simp [ColProper]
  · set a := min u v
    set b := max u v
    set d := b - a - 1
    have hab : a < b := by omega
    have hfa_fb : f a ≠ f b := by
      rcases le_total u v with hle | hle
      · simpa [a, b, min_eq_left hle, max_eq_right hle] using huv_col
      · simpa [a, b, min_eq_right hle, max_eq_left hle] using huv_col.symm
    have hmid : (crossLoop d c (a + 1) a).1 = c + 16 * d := crossLoop_fst d c (a + 1) a
    have hone : (oneEdge c u v).1 = c + 16 * d + 3 := by
      unfold oneEdge; simp only [heq, ↓reduceIte]; rw [crossLoop_fst]
    intro e he
    rcases List.mem_append.1 he with he | he
    · refine extCrossLoop_edges_proper f (f a) n d c (a + 1) a g hc (by omega) (by omega)
        hg_old (hg_old a (by omega)) (fun x hx1 hx2 => ?_) e he
      rw [hg_new x hx1 (by omega)]
      unfold extOneEdge
      simp only [heq, ↓reduceIte, a, b, d, hx2]
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      have hq0 : g (c + 16 * d) = other₁ (f a) := by
        rw [hg_new (c + 16 * d) (by omega) (by omega)]
        unfold extOneEdge; simp [heq, a, b, d]
      have hq1 : g (c + 16 * d + 1) = other₂ (f a) := by
        rw [hg_new (c + 16 * d + 1) (by omega) (by omega)]
        unfold extOneEdge; simp [heq, a, b, d]
      have hq2 : g (c + 16 * d + 2) = f a := by
        rw [hg_new (c + 16 * d + 2) (by omega) (by omega)]
        unfold extOneEdge; simp [heq, a, b, d]
      have hpv : g (crossLoop d c (a + 1) a).2.1 = f a := by
        cases hd : d with
        | zero =>
          simp only [crossLoop]
          exact hg_old a (by omega)
        | succ d' =>
          have hpv_eq := crossLoop_pv_succ d' c (a + 1) a
          rw [hpv_eq, hg_new (c + 16 * d' + 4) (by omega) (by omega)]
          unfold extOneEdge
          have hlt : c + 16 * d' + 4 < c + 16 * (d' + 1) := by omega
          simp only [heq, ↓reduceIte, show max u v - min u v - 1 = d' + 1 from hd, hlt]
          exact extCrossLoop_pv_succ f (f a) d' c (a + 1)
      have hgb : g b = f b := hg_old b (by omega)
      have k1 : ∀ k : Fin 3, k ≠ other₁ k := by decide
      have k2 : ∀ k : Fin 3, k ≠ other₂ k := by decide
      have k3 : ∀ k : Fin 3, other₁ k ≠ other₂ k := by decide
      rw [hmid]
      fin_cases i
      · simp only [evalSpec, edgeSpec, Src.val, Nat.add_zero, hq0]
        rw [show (crossLoop (b - a - 1) c (a + 1) a).2.1 = (crossLoop d c (a + 1) a).2.1 from rfl,
          hpv]
        exact k1 _
      · simp only [evalSpec, edgeSpec, Src.val, Nat.add_zero, hq1]
        rw [show (crossLoop (b - a - 1) c (a + 1) a).2.1 = (crossLoop d c (a + 1) a).2.1 from rfl,
          hpv]
        exact k2 _
      · simp only [evalSpec, edgeSpec, Src.val, Nat.add_zero, hq0, hq1]; exact k3 _
      · simp only [evalSpec, edgeSpec, Src.val, Nat.add_zero, hq0, hq2]; exact (k1 _).symm
      · simp only [evalSpec, edgeSpec, Src.val, hq1, hq2]; exact (k2 _).symm
      · simp only [evalSpec, edgeSpec, Src.val, Nat.add_zero, hgb, hq2]; exact hfa_fb.symm

private def extAll (f : ℕ → Fin 3) : ℕ → List (ℕ × ℕ) → ℕ → Fin 3
  | _, [] => f
  | c, (u, v) :: es => fun x =>
      if x < (oneEdge c u v).1 then extOneEdge f c u v x
      else extAll f (oneEdge c u v).1 es x

private theorem extAll_old (f : ℕ → Fin 3) :
    ∀ (es : List (ℕ × ℕ)) (c x : ℕ), x < c → extAll f c es x = f x
  | [], _, _, _ => rfl
  | (u, v) :: es, c, x, hx => by
      have hc : c ≤ (oneEdge c u v).1 := by
        unfold oneEdge; split_ifs; · exact le_rfl
        · dsimp only; rw [crossLoop_fst]; omega
      simp only [extAll, show x < (oneEdge c u v).1 by omega, ite_true]
      exact extOneEdge_old f c u v x hx

private theorem extAll_proper (f : ℕ → Fin 3) (n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c → (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      ColProper f es → ColProper (extAll f c es) (allEdges c es).2
  | [], _, _, _, _ => by simp [ColProper, allEdges]
  | (u, v) :: es, c, hc, hb, hf => by
      have huv := hb (u, v) (by simp)
      dsimp only at huv
      have hc1 := (oneEdge_good hc huv.1 huv.2).1
      have hfu : f u ≠ f v := hf (u, v) (by simp)
      have h1 : ColProper (extAll f c ((u, v) :: es)) (oneEdge c u v).2 :=
        extOneEdge_proper hc huv.1 huv.2 hfu
          (fun x hx => extAll_old f _ c x (by omega))
          (fun x _ hx2 => by simp [extAll, hx2])
      have ih := extAll_proper f n es (oneEdge c u v).1 (by omega)
        (fun e he => hb e (List.mem_cons_of_mem _ he))
        (fun e he => hf e (List.mem_cons_of_mem _ he))
      have hpt : ∀ x, (x < n ∨ (oneEdge c u v).1 ≤ x) →
          extAll f c ((u, v) :: es) x = extAll f (oneEdge c u v).1 es x := by
        rintro x (hx | hx)
        · rw [extAll_old f _ c x (by omega), extAll_old f es _ x (by omega)]
        · simp [extAll, show ¬ x < (oneEdge c u v).1 by omega]
      have hend : ∀ e ∈ (allEdges (oneEdge c u v).1 es).2,
          (e.1 < n ∨ (oneEdge c u v).1 ≤ e.1) ∧ (e.2 < n ∨ (oneEdge c u v).1 ≤ e.2) := by
        clear h1 ih hpt
        suffices ∀ (es' : List (ℕ × ℕ)) (c' : ℕ), n ≤ c' → (∀ e ∈ es', e.1 < n ∧ e.2 < n) →
            ∀ e ∈ (allEdges c' es').2, (e.1 < n ∨ c' ≤ e.1) ∧ (e.2 < n ∨ c' ≤ e.2) from
          this es (oneEdge c u v).1 (by omega) (fun e he => hb e (List.mem_cons_of_mem _ he))
        intro es'
        induction es' with
        | nil => simp [allEdges]
        | cons p ps ihp =>
          intro c' hc' hbp e he
          have hp := hbp p (by simp)
          have hpc := (oneEdge_good hc' hp.1 hp.2).1
          rcases List.mem_append.1 he with he | he
          · have h2 := (oneEdge_good hc' hp.1 hp.2).2.2 e he
            refine ⟨?_, Or.inr h2.2.1⟩
            unfold oneEdge at he
            split_ifs at he with hpeq
            · simp at he
            · rcases List.mem_append.1 he with he | he
              · suffices ∀ (d' c₀ r₀ pv₀ : ℕ), c' ≤ c₀ → r₀ + d' ≤ n →
                    (pv₀ < n ∨ c' ≤ pv₀) →
                    ∀ e ∈ (crossLoop d' c₀ r₀ pv₀).2.2, e.1 < n ∨ c' ≤ e.1 from
                  this _ c' _ _ le_rfl (by omega) (Or.inl (by omega)) e he
                intro d'
                induction d' with
                | zero => simp [crossLoop]
                | succ d' ihd =>
                  intro c₀ r₀ pv₀ hc₀ hr₀ hpv₀ e he
                  rcases List.mem_append.1 he with he | he
                  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
                    fin_cases i <;> simp [evalSpec, edgeSpec, Src.val] <;> omega
                  · exact ihd (c₀ + 16) (r₀ + 1) (c₀ + 4) (by omega) (by omega)
                      (Or.inr (by omega)) e he
              · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
                have hmid := crossLoop_fst (max p.1 p.2 - min p.1 p.2 - 1) c' (min p.1 p.2 + 1)
                  (min p.1 p.2)
                have hpv_or : (crossLoop (max p.1 p.2 - min p.1 p.2 - 1) c' (min p.1 p.2 + 1)
                    (min p.1 p.2)).2.1 < n ∨ c' ≤ (crossLoop (max p.1 p.2 - min p.1 p.2 - 1) c'
                    (min p.1 p.2 + 1) (min p.1 p.2)).2.1 := by
                  cases hd : max p.1 p.2 - min p.1 p.2 - 1 with
                  | zero => left; simp [crossLoop]; omega
                  | succ d' => right; rw [crossLoop_pv_succ]; omega
                fin_cases i <;> simp [evalSpec, edgeSpec, Src.val] <;> omega
          · obtain ⟨ha, hb'⟩ := ihp (oneEdge c' p.1 p.2).1 (by omega)
              (fun x hx => hbp x (List.mem_cons_of_mem _ hx)) e he
            exact ⟨ha.imp id (fun h => by omega), hb'.imp id (fun h => by omega)⟩
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact h1 e he
      · obtain ⟨ha, hb'⟩ := hend e he
        rw [hpt e.1 ha, hpt e.2 hb']
        exact ih e he

private theorem colorable_target_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (Graph (target n es)).Colorable 3 ↔ (edgeGraph n es).Colorable 3 := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hne : ∀ e ∈ es, e.1 ≠ e.2 := fun e he => (hb e he).2.2
  obtain ⟨-, -, hm⟩ := allEdges_good n es n le_rfl hb'
  have ht : ∀ e ∈ (allEdges n es).2,
      e.1 < (allEdges n es).1 ∧ e.2 < (allEdges n es).1 ∧ e.1 ≠ e.2 :=
    fun e he => by obtain ⟨h1, -, h3⟩ := hm e he; exact ⟨by omega, h3, by omega⟩
  change (edgeGraph (allEdges n es).1 (allEdges n es).2).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper ht, colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, proper_of_allEdges g es n hne hg⟩
  · rintro ⟨f, hf⟩
    exact ⟨extAll f n es, extAll_proper f n es n le_rfl hb' hf⟩

private theorem graphColoringBZeroVPGDec_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hn : 3 ≤ n) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    graphColoringBZeroVPGDec (bitEncode (target n es)) = col3Dec (encodeE n es) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [graphColoringBZeroVPGDec, bitDecode_bitEncode, decide_eq_true_eq]
  change WellFormed (target n es) ∧ (Graph (target n es)).Colorable 3 ↔ _
  rw [colorable_target_iff hb]
  exact ⟨fun h => ⟨hb', h.2⟩, fun h => ⟨wellFormed_target hn hb', h.2⟩⟩

/-! ### Polynomial-time TM2 transducer (adapted from `GraphColoring.Hardness`) -/

section Transducer

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.PolynomialEncoding

private inductive Own | inp | cnt | uu | vv | rr | dd | pv | tmp | acc | pay | gb
  deriving DecidableEq

private instance instFintypeOwn : Fintype Own where
  elems := ⟨↑[Own.inp, .cnt, .uu, .vv, .rr, .dd, .pv, .tmp, .acc, .pay, .gb], by decide⟩
  complete := fun x => by cases x <;> decide

private inductive K | ss (k : EmitSS.K) | own (o : Own)
  deriving DecidableEq

private noncomputable instance instFintypeK : Fintype K := Fintype.ofEquiv (EmitSS.K ⊕ Own)
  { toFun := fun | .inl k => .ss k | .inr o => .own o
    invFun := fun | .ss k => .inl k | .own o => .inr o
    left_inv := fun x => by cases x <;> rfl
    right_inv := fun x => by cases x <;> rfl }

@[reducible] private def Γ : K → Type
  | .ss k => EmitSS.Γ k
  | .own _ => Bool

private instance instFintypeΓ : ∀ k : K, Fintype (Γ k)
  | .ss k => by cases k <;> infer_instance
  | .own _ => inferInstanceAs (Fintype Bool)

private def Src.stack : Src → Own
  | .c => .cnt
  | .r => .rr
  | .pv => .pv

private def siteSrc (j : Fin 75) : Src :=
  if h : j.val < 74 then
    let k : Fin 37 := ⟨j.val / 2, by omega⟩
    if j.val % 2 = 0 then (edgeSpec k).2.1 else (edgeSpec k).1.1
  else .c

private def siteOff (j : Fin 75) : ℕ :=
  if h : j.val < 74 then
    let k : Fin 37 := ⟨j.val / 2, by omega⟩
    if j.val % 2 = 0 then (edgeSpec k).2.2 else (edgeSpec k).1.2
  else 0

private def siteFramed (j : Fin 75) : Bool := j.val % 2 == 1 || j.val == 74

private inductive Lab
  | rdN | popN | top | rdU | popU | rdV | popV
  | cmp | cmpV | cmpU0 | mvUD | mvVD | clEqR | clEqP
  | cloop
  | cp1 (j : Fin 75) | cp2 (j : Fin 75) | off (j : Fin 75) | un (j : Fin 75) (l : UnaryNat.Lab)
  | fr (k : Fin 37)
  | clPv | cpPv1 | cpPv2 | incP | incC | incR
  | capClR | capClP | capInc
  | f1 | f2 | f3 | f4 | done
  deriving DecidableEq

private def nextLab (j : Fin 75) : Lab :=
  if h : j.val = 74 then .done
  else if j.val % 2 = 1 then .fr ⟨j.val / 2, by have := j.isLt; omega⟩
  else .cp1 ⟨j.val + 1, by have := j.isLt; omega⟩

private def nextFr (k : Fin 37) : Lab :=
  if k.val = 30 then .clPv
  else if k.val = 36 then .capClR
  else .cp1 ⟨2 * k.val + 2, by have := k.isLt; omega⟩

private def unLabel (j : Fin 75) (l : UnaryNat.Lab) : Lab :=
  if l = .done then nextLab j else .un j l

private def emb : SEmb EmitSS.Γ Γ where
  e := K.ss
  inj _ _ h := K.ss.inj h
  ι _ := Equiv.refl _

private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .rdN => moveB (.own .inp) (.own .cnt) dOne (fun _ => true) .rdN .popN
  | .popN => .pop (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .top) (.goto fun _ => .done)
  | .top => .peek (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdU) (.goto fun _ => .f1)
  | .rdU => moveB (.own .inp) (.own .uu) dOne (fun _ => true) .rdU .popU
  | .popU => .pop (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .rdV) (.goto fun _ => .done)
  | .rdV => moveB (.own .inp) (.own .vv) dOne (fun _ => true) .rdV .popV
  | .popV => .pop (.own .inp) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .cmp) (.goto fun _ => .done)
  | .cmp => .pop (.own .uu) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .cmpV) (.goto fun _ => .cmpU0)
  | .cmpV => .pop (.own .vv) (fun _ o => o.isSome) <|
      .branch id
        (.push (.own .rr) (fun _ => true) <| .push (.own .pv) (fun _ => true) <|
          .goto fun _ => .cmp)
        (.push (.own .rr) (fun _ => true) <| .goto fun _ => .mvUD)
  | .cmpU0 => .pop (.own .vv) (fun _ o => o.isSome) <|
      .branch id
        (.push (.own .rr) (fun _ => true) <| .goto fun _ => .mvVD)
        (.goto fun _ => .clEqR)
  | .mvUD => moveB (.own .uu) (.own .dd) some id .mvUD .cloop
  | .mvVD => moveB (.own .vv) (.own .dd) some id .mvVD .cloop
  | .clEqR => moveB (.own .rr) (.own .gb) some id .clEqR .clEqP
  | .clEqP => moveB (.own .pv) (.own .gb) some id .clEqP .top
  | .cloop => .pop (.own .dd) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .cp1 0) (.goto fun _ => .cp1 62)
  | .cp1 j => moveB (.own (siteSrc j).stack) (.own .tmp) some id (.cp1 j) (.cp2 j)
  | .cp2 j => splitB (.own .tmp) (.own (siteSrc j).stack) (.ss .A) some id (fun _ => EmitSS.U)
      (.cp2 j) (.off j)
  | .off j => emitR (.ss .A) (cnt EmitSS.U (siteOff j)) (.un j (.emit .hv))
  | .un j l => mapS emb (unLabel j) (UnaryNat.prog (siteFramed j) l)
  | .fr k => emitFrame (.ss .O) (.own .acc) some id (.fr k) (nextFr k)
  | .clPv => moveB (.own .pv) (.own .gb) some id .clPv .cpPv1
  | .cpPv1 => moveB (.own .cnt) (.own .tmp) some id .cpPv1 .cpPv2
  | .cpPv2 => splitB (.own .tmp) (.own .cnt) (.own .pv) some id id .cpPv2 .incP
  | .incP => emitR (.own .pv) (List.replicate 4 true) .incC
  | .incC => emitR (.own .cnt) (List.replicate 16 true) .incR
  | .incR => emitR (.own .rr) [true] .cloop
  | .capClR => moveB (.own .rr) (.own .gb) some id .capClR .capClP
  | .capClP => moveB (.own .pv) (.own .gb) some id .capClP .capInc
  | .capInc => emitR (.own .cnt) (List.replicate 3 true) .top
  | .f1 => emitR (.ss .O) (Computability.encodeNat 3) .f2
  | .f2 => moveB (.own .acc) (.own .pay) some id .f2 .f3
  | .f3 => emitFrame (.own .pay) (.own .acc) some id .f3 .f4
  | .f4 => moveB (.own .acc) (.ss .O) some id .f4 (.cp1 74)
  | .done => .halt

private theorem embeds (j : Fin 75) :
    Embeds emb (unLabel j) (UnaryNat.prog (siteFramed j)) prog := by
  intro l
  by_cases h : l = .done
  · subst h; exact Or.inr rfl
  · left; simp [unLabel, h, prog]

private def cfg (x : List Bool) (c u v r d pv : ℕ) (o acc pay g : List Bool) : ∀ k, List (Γ k)
  | .ss .O => o
  | .ss _ => []
  | .own .inp => x
  | .own .cnt => List.replicate c true
  | .own .uu => List.replicate u true
  | .own .vv => List.replicate v true
  | .own .rr => List.replicate r true
  | .own .dd => List.replicate d true
  | .own .pv => List.replicate pv true
  | .own .tmp => []
  | .own .acc => acc
  | .own .pay => pay
  | .own .gb => g

private theorem cfg_ext {S : ∀ k, List (Γ k)} {x : List Bool} {c u v r d pv : ℕ}
    {o acc pay g : List Bool}
    (hss : ∀ k, k ≠ EmitSS.K.O → S (.ss k) = []) (hO : S (.ss .O) = o)
    (hi : S (.own .inp) = x) (hc : S (.own .cnt) = List.replicate c true)
    (hu : S (.own .uu) = List.replicate u true) (hv : S (.own .vv) = List.replicate v true)
    (hr : S (.own .rr) = List.replicate r true) (hd : S (.own .dd) = List.replicate d true)
    (hpv : S (.own .pv) = List.replicate pv true) (ht : S (.own .tmp) = [])
    (ha : S (.own .acc) = acc) (hp : S (.own .pay) = pay) (hg : S (.own .gb) = g) :
    S = cfg x c u v r d pv o acc pay g := by
  funext k
  rcases k with k | q
  · by_cases hk : k = .O
    · subst hk; exact hO
    · rw [hss k hk]; cases k <;> first | rfl | exact absurd rfl hk
  · cases q <;> assumption

private theorem cfg_ss_ne (x : List Bool) (c u v r d pv : ℕ) (o acc pay g : List Bool)
    (k : EmitSS.K) (hk : k ≠ .O) : cfg x c u v r d pv o acc pay g (.ss k) = [] := by
  cases k <;> first | rfl | exact absurd rfl hk

private theorem cfg_src (s : Src) (x : List Bool) (c u v r d pv : ℕ) (o acc pay g : List Bool) :
    cfg x c u v r d pv o acc pay g (.own s.stack) = List.replicate (s.val c r pv) true := by
  cases s <;> simp [Src.stack, Src.val, cfg]

private def siteVal (j : Fin 75) (c r pv : ℕ) : ℕ := (siteSrc j).val c r pv + siteOff j

private def siteOut (j : Fin 75) (c r pv : ℕ) : List Bool :=
  if siteFramed j then delimit (Computability.encodeNat (siteVal j c r pv))
  else Computability.encodeNat (siteVal j c r pv)

private theorem edgeSpec_off_le (k : Fin 37) :
    (edgeSpec k).1.2 ≤ 15 ∧ (edgeSpec k).2.2 ≤ 15 := by
  fin_cases k <;> decide

private theorem siteOff_le (j : Fin 75) : siteOff j ≤ 15 := by
  unfold siteOff
  split_ifs with h1 h2
  · exact (edgeSpec_off_le ⟨j.val / 2, by omega⟩).2
  · exact (edgeSpec_off_le ⟨j.val / 2, by omega⟩).1
  · omega

private theorem siteVal_le (j : Fin 75) (c r pv : ℕ) : siteVal j c r pv ≤ c + r + pv + 15 := by
  have h1 := siteOff_le j
  have h2 : (siteSrc j).val c r pv ≤ c + r + pv := by
    cases siteSrc j <;> simp [Src.val] <;> omega
  unfold siteVal
  omega

private theorem siteOut_length_le (j : Fin 75) (c r pv : ℕ) :
    (siteOut j c r pv).length ≤ 2 * siteVal j c r pv + 1 := by
  have h := EmitSS.encodeNat_length_le (siteVal j c r pv)
  unfold siteOut
  split
  · simp only [length_delimit]; omega
  · omega

private theorem site_run (j : Fin 75) (x : List Bool) (c u v r d pv : ℕ)
    (o acc g : List Bool) (w : Bool) :
    ∃ w', RunLe prog (720 * siteVal j c r pv + 400)
      ⟨some (.cp1 j), w, cfg x c u v r d pv o acc [] g⟩
      ⟨some (nextLab j), w', cfg x c u v r d pv (siteOut j c r pv ++ o) acc [] g⟩ := by
  set s := (siteSrc j).val c r pv with hs
  have hsrc : (siteSrc j).stack ≠ Own.tmp := by cases siteSrc j <;> decide
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := prog) (self := Lab.cp1 j)
    (next := .cp2 j) (a := K.own (siteSrc j).stack) (b := .own .tmp) (d := some) (g := id) rfl
    (by simp [hsrc]) (List.replicate s true) (List.replicate s true) [] w
    (cfg x c u v r d pv o acc [] g) (by rw [cfg_src]; simp [hs]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := prog) (self := Lab.cp2 j)
    (next := .off j) (a := K.own .tmp) (b := .own (siteSrc j).stack) (c := .ss .A) (d := some)
    (gb := id) (gc := fun _ => EmitSS.U) rfl (by simp [Ne.symm hsrc]) (by simp) (by simp)
    id (fun _ => rfl) (List.replicate s true) [] w₁ S₁ rfl (by simpa [cfg] using h1b)
  have r₃ := emitR_run (M := prog) (self := Lab.off j) (next := .un j (.emit .hv))
    (k := K.ss .A) (ys := cnt EmitSS.U (siteOff j)) rfl false S₂
  set S₃ := update S₂ (K.ss .A) (cnt EmitSS.U (siteOff j) ++ S₂ (K.ss .A)) with hS₃
  have hA3 : S₃ (.ss .A) = cnt EmitSS.U (siteVal j c r pv) := by
    rw [hS₃, update_self, h2c, h1f _ (by simp) (by simp)]
    simp only [cfg, List.map_replicate, List.reverse_replicate, List.append_nil, cnt,
      List.replicate_append_replicate, siteVal]
    congr 1; omega
  have hss3 : ∀ k, k ≠ EmitSS.K.A → S₃ (.ss k) = cfg x c u v r d pv o acc [] g (.ss k) := by
    intro k hk
    rw [hS₃, update_of_ne (by simpa using hk), h2f _ (by simp) (by simp) (by simpa using hk),
      h1f _ (by simp) (by simp)]
  have hown3 : ∀ q, S₃ (.own q) = cfg x c u v r d pv o acc [] g (.own q) := by
    intro q
    rw [hS₃, update_of_ne (by simp)]
    by_cases hq : q = Own.tmp
    · subst hq; rw [h2a]; rfl
    by_cases hq' : q = (siteSrc j).stack
    · subst hq'; rw [h2b, h1a, cfg_src]; simp [hs]
    · rw [h2f _ (by simpa using hq) (by simpa using hq') (by simp),
        h1f _ (by simpa using hq') (by simpa using hq)]
  let Si : ∀ k, List (EmitSS.Γ k) := fun k => S₃ (.ss k)
  have hag : Agree emb Si S₃ := fun k => by change S₃ (.ss k) = (S₃ (.ss k)).map id; simp
  have hstart : unLabel j (.emit .hv) = .un j (.emit .hv) := by simp [unLabel]
  have hdone : unLabel j .done = nextLab j := by simp [unLabel]
  have finish : ∀ (w₂ : Bool) (U : ∀ k, List (EmitSS.Γ k)) (B : ℕ),
      RunLe (UnaryNat.prog (siteFramed j)) B ⟨some (.emit .hv), false, Si⟩
        ⟨some .done, w₂, U⟩ →
      U .O = siteOut j c r pv ++ o → (∀ k, k ≠ EmitSS.K.O → U k = []) →
      B ≤ 710 * siteVal j c r pv + 306 →
      ∃ w', RunLe prog (720 * siteVal j c r pv + 400)
        ⟨some (.cp1 j), w, cfg x c u v r d pv o acc [] g⟩
        ⟨some (nextLab j), w', cfg x c u v r d pv (siteOut j c r pv ++ o) acc [] g⟩ := by
    intro w₂ U B hr hUO hU hB
    obtain ⟨T, hT, hTa, hTf⟩ := runLe_embed (unLabel j) (embeds j) hr hag
    rw [hstart, hdone] at hT
    have hTss : ∀ k, T (.ss k) = U k := fun k => by
      have := hTa k; change T (.ss k) = (U k).map id at this; simpa using this
    have hTeq : T = cfg x c u v r d pv (siteOut j c r pv ++ o) acc [] g := by
      apply cfg_ext
      · intro k hk; rw [hTss, hU k hk]
      · rw [hTss, hUO]
      all_goals first
        | (rw [hTf _ (fun k => by simp [emb])]; exact hown3 _)
    subst hTeq
    refine ⟨w₂, ((((r₁.trans r₂).trans r₃).le le_rfl).trans hT).mono ?_⟩
    have : s ≤ siteVal j c r pv := by simp [siteVal, hs]
    simp only [List.length_replicate]
    omega
  cases hf : siteFramed j
  · obtain ⟨w₂, U, hr, hUO, hUA, hUH, hUT, hUX, hUf⟩ := UnaryNat.run_raw (siteVal j c r pv) o
      false Si hA3 ((hss3 .H (by decide)).trans rfl)
      ((hss3 .T (by decide)).trans rfl) ((hss3 .O (by decide)).trans rfl)
      ((hss3 .X (by decide)).trans rfl)
    rw [hf] at finish
    refine finish w₂ U _ hr (by simp [hUO, siteOut, hf]) (fun k hk => ?_) le_rfl
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    by_cases hkX : k = .X; · subst hkX; exact hUX
    rw [hUf k hkA hkH hkT hk hkX]
    exact (hss3 k hkA).trans (by cases k <;> first | rfl | exact absurd rfl hk)
  · obtain ⟨U, hr, hUO, hUA, hUH, hUT, hUf⟩ := UnaryNat.run_framed (siteVal j c r pv) o
      false Si hA3 ((hss3 .H (by decide)).trans rfl)
      ((hss3 .T (by decide)).trans rfl) ((hss3 .O (by decide)).trans rfl)
    rw [hf] at finish
    refine finish false U _ hr (by simp [hUO, siteOut, hf]) (fun k hk => ?_) (by omega)
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    rw [hUf k hkA hkH hkT hk]
    exact (hss3 k hkA).trans (by cases k <;> first | rfl | exact absurd rfl hk)

private theorem pair_run (k : Fin 37) (x : List Bool) (c u v r d pv : ℕ)
    (acc g : List Bool) (w : Bool) :
    ∃ w', RunLe prog (1450 * (c + r + pv + 15) + 810)
      ⟨some (.cp1 ⟨2 * k.val, by omega⟩), w, cfg x c u v r d pv [] acc [] g⟩
      ⟨some (nextFr k), w', cfg x c u v r d pv []
        ((pairBits (evalSpec c r pv k).1 (evalSpec c r pv k).2).reverse ++ acc) [] g⟩ := by
  have hk := k.isLt
  have heven : nextLab ⟨2 * k.val, by omega⟩ = .cp1 ⟨2 * k.val + 1, by omega⟩ := by
    simp only [nextLab]; split_ifs <;> first | omega | rfl
  have hodd : nextLab ⟨2 * k.val + 1, by omega⟩ = .fr k := by
    simp only [nextLab]; split_ifs <;> first | omega | (congr 1; ext; simp only; omega)
  obtain ⟨w₁, r₁⟩ := site_run ⟨2 * k.val, by omega⟩ x c u v r d pv [] acc g w
  rw [heven] at r₁
  obtain ⟨w₂, r₂⟩ := site_run ⟨2 * k.val + 1, by omega⟩ x c u v r d pv
    (siteOut ⟨2 * k.val, by omega⟩ c r pv ++ []) acc g w₁
  rw [hodd] at r₂
  set P := siteOut ⟨2 * k.val + 1, by omega⟩ c r pv ++ siteOut ⟨2 * k.val, by omega⟩ c r pv
  obtain ⟨S, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := prog) (self := Lab.fr k)
    (next := nextFr k) (a := K.ss .O) (b := .own .acc) (d := some) (g := id) rfl (by simp)
    id (fun _ => rfl) P [] w₂ (cfg x c u v r d pv
      (siteOut ⟨2 * k.val + 1, by omega⟩ c r pv ++
        (siteOut ⟨2 * k.val, by omega⟩ c r pv ++ [])) acc [] g) rfl (by simp [cfg, P])
  have hPeq : delimit P = pairBits (evalSpec c r pv k).1 (evalSpec c r pv k).2 := by
    have hf0 : siteFramed ⟨2 * k.val, by omega⟩ = false := by simp [siteFramed]; omega
    have hf1 : siteFramed ⟨2 * k.val + 1, by omega⟩ = true := by simp [siteFramed]
    have hv0 : siteVal ⟨2 * k.val, by omega⟩ c r pv = (evalSpec c r pv k).2 := by
      have hdiv : (2 * k.val) / 2 = k.val := by omega
      simp [siteVal, siteSrc, siteOff, evalSpec, show 2 * k.val < 74 by omega,
        show (2 * k.val) % 2 = 0 by omega, hdiv]
    have hv1 : siteVal ⟨2 * k.val + 1, by omega⟩ c r pv = (evalSpec c r pv k).1 := by
      have hdiv : (2 * k.val + 1) / 2 = k.val := by omega
      simp [siteVal, siteSrc, siteOff, evalSpec, show 2 * k.val + 1 < 74 by omega, hdiv]
    simp [P, siteOut, hf0, hf1, hv0, hv1, pairBits]
  have hS : S = cfg x c u v r d pv []
      ((pairBits (evalSpec c r pv k).1 (evalSpec c r pv k).2).reverse ++ acc) [] g := by
    apply cfg_ext
    · intro s hs; rw [h3f _ (by simpa using hs) (by simp)]
      exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ s hs
    · exact h3a
    all_goals first
      | (rw [h3f _ (by simp) (by simp)]; rfl)
      | (rw [h3b, hPeq]; simp [cfg])
  subst hS
  refine ⟨false, ((r₁.trans r₂).trans (r₃.le le_rfl)).mono ?_⟩
  have h1 := siteVal_le ⟨2 * k.val, by omega⟩ c r pv
  have h2 := siteVal_le ⟨2 * k.val + 1, by omega⟩ c r pv
  have h3 := siteOut_length_le ⟨2 * k.val, by omega⟩ c r pv
  have h4 := siteOut_length_le ⟨2 * k.val + 1, by omega⟩ c r pv
  have hPlen : P.length = (siteOut ⟨2 * k.val + 1, by omega⟩ c r pv).length +
      (siteOut ⟨2 * k.val, by omega⟩ c r pv).length := List.length_append
  omega

private def rangeBits (c r pv : ℕ) : (start len : ℕ) → start + len ≤ 37 → List Bool
  | _, 0, _ => []
  | s, m + 1, h =>
      let e := evalSpec c r pv ⟨s, by omega⟩
      pairBits e.1 e.2 ++ rangeBits c r pv (s + 1) m (by omega)

private theorem pairs_run_range (x : List Bool) (c u v r d pv : ℕ) (g : List Bool) :
    ∀ (len start : ℕ) (h : start + len ≤ 37), 0 < len →
      (∀ i < len - 1, start + i ≠ 30 ∧ start + i ≠ 36) → ∀ (acc : List Bool) (w : Bool),
      ∃ w', RunLe prog (len * (1450 * (c + r + pv + 15) + 810))
        ⟨some (.cp1 ⟨2 * start, by omega⟩), w, cfg x c u v r d pv [] acc [] g⟩
        ⟨some (nextFr ⟨start + len - 1, by omega⟩), w',
          cfg x c u v r d pv [] ((rangeBits c r pv start len h).reverse ++ acc) [] g⟩
  | 0, _, _, hpos, _, _, _ => absurd hpos (by omega)
  | 1, s, h, _, _, acc, w => by
      obtain ⟨w', hr⟩ := pair_run ⟨s, by omega⟩ x c u v r d pv acc g w
      have hidx : (⟨s + 1 - 1, by omega⟩ : Fin 37) = ⟨s, by omega⟩ := by ext; simp
      rw [hidx]
      refine ⟨w', ?_⟩
      simpa [rangeBits, List.append_nil, Nat.one_mul] using hr
  | m + 2, s, h, _, hmid, acc, w => by
      obtain ⟨w₁, r₁⟩ := pair_run ⟨s, by omega⟩ x c u v r d pv acc g w
      have hne := hmid 0 (by omega)
      have hnf : nextFr ⟨s, by omega⟩ = .cp1 ⟨2 * (s + 1), by omega⟩ := by
        simp only [nextFr, show s ≠ 30 by omega, show s ≠ 36 by omega, ite_false]
        congr 1
      rw [hnf] at r₁
      obtain ⟨w₂, r₂⟩ := pairs_run_range x c u v r d pv g (m + 1) (s + 1) (by omega) (by omega)
        (fun i hi => by
          have := hmid (i + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
        ((pairBits (evalSpec c r pv ⟨s, by omega⟩).1 (evalSpec c r pv ⟨s, by omega⟩).2).reverse ++
          acc) w₁
      have hidx : (⟨s + 1 + (m + 1) - 1, by omega⟩ : Fin 37) = ⟨s + (m + 2) - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx] at r₂
      have hstep : 1450 * (c + r + pv + 15) + 810 +
          (m + 1) * (1450 * (c + r + pv + 15) + 810) ≤
          (m + 2) * (1450 * (c + r + pv + 15) + 810) := by
        nlinarith
      refine ⟨w₂, (r₁.trans r₂).mono hstep |> fun hr => ?_⟩
      simpa [rangeBits, List.reverse_append, List.append_assoc] using hr

private def crossBits (c r pv : ℕ) : List Bool := rangeBits c r pv 0 31 (by omega)

private def capBits (c b pv : ℕ) : List Bool := rangeBits c b pv 31 6 (by omega)

private theorem pairBits_eq_delimit (p q : ℕ) :
    delimit (bitEncode (p, q)) = pairBits p q := by
  change delimit (delimit (bitEncode p) ++ bitEncode q) = _
  simp [BinaryNatEncoding.bitEncode_nat, pairBits]

private theorem bitEncode_append_edges (l₁ l₂ : List (ℕ × ℕ)) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  change ((l₁ ++ l₂).map bitEncode |>.map delimit).flatten =
    (l₁.map bitEncode |>.map delimit).flatten ++ (l₂.map bitEncode |>.map delimit).flatten
  simp

private theorem rangeBits_eq_bitEncode (c r pv : ℕ) :
    ∀ (len start : ℕ) (h : start + len ≤ 37),
      rangeBits c r pv start len h =
        bitEncode ((List.finRange len).map fun i => evalSpec c r pv ⟨start + i.val, by omega⟩)
  | 0, _, _ => rfl
  | m + 1, s, h => by
      have ih := rangeBits_eq_bitEncode c r pv m (s + 1) (by omega)
      have hfin : List.finRange (m + 1) =
          (0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ := List.finRange_succ
      rw [rangeBits, ih, hfin, List.map_cons, List.map_map]
      have hmap : ((List.finRange m).map ((fun i : Fin (m + 1) =>
          evalSpec c r pv ⟨s + i.val, by omega⟩) ∘ Fin.succ)) =
          (List.finRange m).map (fun i : Fin m => evalSpec c r pv ⟨s + 1 + i.val, by omega⟩) := by
        congr 1; funext i; simp only [Function.comp_def, Fin.val_succ]
        congr 1; ext; dsimp only; omega
      rw [hmap]
      set rest : List (ℕ × ℕ) :=
        (List.finRange m).map (fun i : Fin m => evalSpec c r pv ⟨s + 1 + i.val, by omega⟩)
      change pairBits _ _ ++ bitEncode rest =
        delimit (bitEncode (evalSpec c r pv ⟨s + 0, by omega⟩)) ++ bitEncode rest
      rw [pairBits_eq_delimit]
      simp

private theorem bitEncode_crossEdges (c r pv : ℕ) :
    bitEncode (crossEdges c r pv) = crossBits c r pv := by
  rw [crossBits, rangeBits_eq_bitEncode]
  congr 2

private theorem bitEncode_capEdges (c b pv : ℕ) :
    bitEncode (capEdges c b pv) = capBits c b pv :=
  (rangeBits_eq_bitEncode c b pv 6 31 (by omega)).symm

private theorem evalSpec_le (c r pv : ℕ) (k : Fin 37) :
    (evalSpec c r pv k).1 ≤ c + r + pv + 15 ∧ (evalSpec c r pv k).2 ≤ c + r + pv + 15 := by
  obtain ⟨h1, h2⟩ := edgeSpec_off_le k
  have hs1 : (edgeSpec k).1.1.val c r pv ≤ c + r + pv := by
    cases (edgeSpec k).1.1 <;> simp [Src.val] <;> omega
  have hs2 : (edgeSpec k).2.1.val c r pv ≤ c + r + pv := by
    cases (edgeSpec k).2.1 <;> simp [Src.val] <;> omega
  simp only [evalSpec]
  omega

private theorem rangeBits_length_le (c r pv : ℕ) :
    ∀ (len start : ℕ) (h : start + len ≤ 37),
      (rangeBits c r pv start len h).length ≤ len * (6 * (c + r + pv + 15) + 3)
  | 0, _, _ => by simp [rangeBits]
  | m + 1, s, h => by
      have ih := rangeBits_length_le c r pv m (s + 1) (by omega)
      have hp := pairBits_length_le (evalSpec c r pv ⟨s, by omega⟩).1
        (evalSpec c r pv ⟨s, by omega⟩).2
      obtain ⟨h1, h2⟩ := evalSpec_le c r pv ⟨s, by omega⟩
      simp only [rangeBits, List.length_append, Nat.succ_mul]
      linarith

private theorem crossBits_length_le (c r pv : ℕ) :
    (crossBits c r pv).length ≤ 200 * (c + r + pv + 16) := by
  have := rangeBits_length_le c r pv 31 0 (by omega)
  unfold crossBits; omega

private theorem capBits_length_le (c b pv : ℕ) :
    (capBits c b pv).length ≤ 40 * (c + b + pv + 16) := by
  have := rangeBits_length_le c b pv 6 31 (by omega)
  unfold capBits; omega

private theorem cfg_update_inp (x x' : List Bool) (c u v r d pv : ℕ) (o acc pay g : List Bool) :
    update (cfg x c u v r d pv o acc pay g) (.own .inp) x' = cfg x' c u v r d pv o acc pay g := by
  funext k; rcases k with k | q
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · cases q <;> simp [cfg]

private theorem cfg_update_cnt (x : List Bool) (c c' u v r d pv : ℕ) (o acc pay g : List Bool) :
    update (cfg x c u v r d pv o acc pay g) (.own .cnt) (List.replicate c' true) =
      cfg x c' u v r d pv o acc pay g := by
  funext k; rcases k with k | q
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · cases q <;> simp [cfg]

private theorem cfg_update_rr (x : List Bool) (c u v r r' d pv : ℕ) (o acc pay g : List Bool) :
    update (cfg x c u v r d pv o acc pay g) (.own .rr) (List.replicate r' true) =
      cfg x c u v r' d pv o acc pay g := by
  funext k; rcases k with k | q
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · cases q <;> simp [cfg]

private theorem cfg_update_pv (x : List Bool) (c u v r d pv pv' : ℕ) (o acc pay g : List Bool) :
    update (cfg x c u v r d pv o acc pay g) (.own .pv) (List.replicate pv' true) =
      cfg x c u v r d pv' o acc pay g := by
  funext k; rcases k with k | q
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · cases q <;> simp [cfg]

private theorem cfg_update_O (x : List Bool) (c u v r d pv : ℕ) (o o' acc pay g : List Bool) :
    update (cfg x c u v r d pv o acc pay g) (.ss .O) o' = cfg x c u v r d pv o' acc pay g := by
  funext k; rcases k with k | q
  · by_cases hk : k = .O
    · subst hk; simp [cfg]
    · rw [update_of_ne (by simpa using hk)]; cases k <;> first | rfl | exact absurd rfl hk
  · rw [update_of_ne (by simp)]; cases q <;> rfl

/-- One crossover iteration from `.cloop` with `d + 1` remaining steps. -/
private theorem cross_step_run (x : List Bool) (c r d pv : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' g', RunLe prog (46000 * (c + r + pv + 16))
      ⟨some .cloop, w, cfg x c 0 0 r (d + 1) pv [] acc [] g⟩
      ⟨some .cloop, w', cfg x (c + 16) 0 0 (r + 1) d (c + 4) []
        ((crossBits c r pv).reverse ++ acc) [] g'⟩ := by
  have r0 : Run prog 1 ⟨some .cloop, w, cfg x c 0 0 r (d + 1) pv [] acc [] g⟩
      ⟨some (.cp1 0), true, cfg x c 0 0 r d pv [] acc [] g⟩ := by
    apply Run.single
    simp only [prog, TM2.stepAux]
    have hdd : cfg x c 0 0 r (d + 1) pv [] acc [] g (.own .dd) =
        true :: List.replicate d true := rfl
    rw [hdd]
    simp only [List.head?_cons, List.tail_cons, Option.isSome_some, id_eq, Bool.cond_true]
    congr 1; funext k; rcases k with k | q
    · rw [update_of_ne (by simp)]; cases k <;> rfl
    · cases q <;> simp [cfg]
  obtain ⟨w₁, r₁⟩ := pairs_run_range x c 0 0 r d pv g 31 0 (by omega) (by omega)
    (fun i hi => by omega) acc true
  have hnf : nextFr ⟨0 + 31 - 1, by omega⟩ = .clPv := rfl
  rw [hnf] at r₁
  set acc1 := (crossBits c r pv).reverse ++ acc
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := prog) (self := Lab.clPv) (next := .cpPv1)
    (a := K.own .pv) (b := .own .gb) (d := some) (g := id) rfl (by simp)
    (List.replicate pv true) (List.replicate pv true) [] w₁
    (cfg x c 0 0 r d pv [] acc1 [] g) (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = cfg x c 0 0 r d 0 [] acc1 [] (List.replicate pv true ++ g) := by
    apply cfg_ext
    · intro k hk; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ k hk
    all_goals first
      | (simpa [cfg] using h2a)
      | (simpa [cfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; rfl)
  subst e₂
  set g' := List.replicate pv true ++ g
  obtain ⟨w₃, S₃, r₃, h3a, h3b, h3f⟩ := moveB_run (M := prog) (self := Lab.cpPv1) (next := .cpPv2)
    (a := K.own .cnt) (b := .own .tmp) (d := some) (g := id) rfl (by simp)
    (List.replicate c true) (List.replicate c true) [] w₂
    (cfg x c 0 0 r d 0 [] acc1 [] g') (by simp [cfg]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₄, r₄, h4a, h4b, h4c, h4f⟩ := splitB_run (M := prog) (self := Lab.cpPv2) (next := .incP)
    (a := K.own .tmp) (b := .own .cnt) (c := .own .pv) (d := some) (gb := id) (gc := id) rfl
    (by simp) (by simp) (by simp) id (fun _ => rfl) (List.replicate c true) [] w₃ S₃ rfl
    (by simpa [cfg] using h3b)
  have e₄ : S₄ = cfg x c 0 0 r d c [] acc1 [] g' := by
    apply cfg_ext
    · intro k hk
      rw [h4f _ (by simp) (by simp) (by simp), h3f _ (by simp) (by simp)]
      exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ k hk
    · rw [h4f _ (by simp) (by simp) (by simp), h3f _ (by simp) (by simp)]; rfl
    · rw [h4f _ (by simp) (by simp) (by simp), h3f _ (by simp) (by simp)]; rfl
    · rw [h4b, h3a]; simp
    · rw [h4f _ (by simp) (by simp) (by simp), h3f _ (by simp) (by simp)]; rfl
    · rw [h4f _ (by simp) (by simp) (by simp), h3f _ (by simp) (by simp)]; rfl
    · rw [h4f _ (by simp) (by simp) (by simp), h3f _ (by simp) (by simp)]; rfl
    · rw [h4f _ (by simp) (by simp) (by simp), h3f _ (by simp) (by simp)]; rfl
    · rw [h4c, h3f _ (by simp) (by simp)]; simp [cfg]
    · exact h4a
    · rw [h4f _ (by simp) (by simp) (by simp), h3f _ (by simp) (by simp)]; rfl
    · rw [h4f _ (by simp) (by simp) (by simp), h3f _ (by simp) (by simp)]; rfl
    · rw [h4f _ (by simp) (by simp) (by simp), h3f _ (by simp) (by simp)]; rfl
  subst e₄
  have r₅ := emitR_run (M := prog) (self := Lab.incP) (next := .incC)
    (k := K.own .pv) (ys := List.replicate 4 true) rfl false (cfg x c 0 0 r d c [] acc1 [] g')
  rw [show List.replicate 4 true ++ cfg x c 0 0 r d c [] acc1 [] g' (.own .pv) =
    List.replicate (c + 4) true from
      (List.replicate_add 4 c true).symm.trans (by rw [Nat.add_comm]), cfg_update_pv] at r₅
  have r₆ := emitR_run (M := prog) (self := Lab.incC) (next := .incR)
    (k := K.own .cnt) (ys := List.replicate 16 true) rfl false
    (cfg x c 0 0 r d (c + 4) [] acc1 [] g')
  rw [show List.replicate 16 true ++ cfg x c 0 0 r d (c + 4) [] acc1 [] g' (.own .cnt) =
    List.replicate (c + 16) true from
      (List.replicate_add 16 c true).symm.trans (by rw [Nat.add_comm]), cfg_update_cnt] at r₆
  have r₇ := emitR_run (M := prog) (self := Lab.incR) (next := .cloop)
    (k := K.own .rr) (ys := [true]) rfl false
    (cfg x (c + 16) 0 0 r d (c + 4) [] acc1 [] g')
  rw [show [true] ++ cfg x (c + 16) 0 0 r d (c + 4) [] acc1 [] g' (.own .rr) =
    List.replicate (r + 1) true by simp [cfg, List.replicate_succ], cfg_update_rr] at r₇
  refine ⟨false, g', ((r0.le le_rfl).trans r₁ |>.trans
    ((((((r₂.trans r₃).trans r₄).trans r₅).trans r₆).trans r₇).le le_rfl)).mono ?_⟩
  simp only [List.length_replicate]
  omega

/-- Cap step from `.cloop` when `d = 0`. -/
private theorem cap_step_run (x : List Bool) (c b pv : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' g', RunLe prog (10000 * (c + b + pv + 16))
      ⟨some .cloop, w, cfg x c 0 0 b 0 pv [] acc [] g⟩
      ⟨some .top, w', cfg x (c + 3) 0 0 0 0 0 [] ((capBits c b pv).reverse ++ acc) [] g'⟩ := by
  have r0 : Run prog 1 ⟨some .cloop, w, cfg x c 0 0 b 0 pv [] acc [] g⟩
      ⟨some (.cp1 62), false, cfg x c 0 0 b 0 pv [] acc [] g⟩ := by
    apply Run.single
    simp only [prog, TM2.stepAux]
    have hdd : cfg x c 0 0 b 0 pv [] acc [] g (.own .dd) = [] := rfl
    rw [hdd]
    simp only [List.head?_nil, List.tail_nil, Option.isSome_none, id_eq, Bool.cond_false]
    congr 1; funext k; rcases k with k | q
    · rw [update_of_ne (by simp)]
    · cases q <;> simp [cfg]
  obtain ⟨w₁, r₁⟩ := pairs_run_range x c 0 0 b 0 pv g 6 31 (by omega) (by omega)
    (fun i hi => by omega) acc false
  have hnf : nextFr ⟨31 + 6 - 1, by omega⟩ = .capClR := rfl
  rw [hnf] at r₁
  set acc1 := (capBits c b pv).reverse ++ acc
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := prog) (self := Lab.capClR)
    (next := .capClP) (a := K.own .rr) (b := .own .gb) (d := some) (g := id) rfl (by simp)
    (List.replicate b true) (List.replicate b true) [] w₁
    (cfg x c 0 0 b 0 pv [] acc1 [] g) (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = cfg x c 0 0 0 0 pv [] acc1 [] (List.replicate b true ++ g) := by
    apply cfg_ext
    · intro k hk; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ k hk
    all_goals first
      | (simpa [cfg] using h2a)
      | (simpa [cfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; rfl)
  subst e₂
  obtain ⟨w₃, S₃, r₃, h3a, h3b, h3f⟩ := moveB_run (M := prog) (self := Lab.capClP)
    (next := .capInc) (a := K.own .pv) (b := .own .gb) (d := some) (g := id) rfl (by simp)
    (List.replicate pv true) (List.replicate pv true) [] w₂
    (cfg x c 0 0 0 0 pv [] acc1 [] (List.replicate b true ++ g))
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₃ : S₃ = cfg x c 0 0 0 0 0 [] acc1 []
      (List.replicate pv true ++ (List.replicate b true ++ g)) := by
    apply cfg_ext
    · intro k hk; rw [h3f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ k hk
    all_goals first
      | (simpa [cfg] using h3a)
      | (simpa [cfg] using h3b)
      | (rw [h3f _ (by simp) (by simp)]; rfl)
  subst e₃
  set g' := List.replicate pv true ++ (List.replicate b true ++ g)
  have r₄ := emitR_run (M := prog) (self := Lab.capInc) (next := .top)
    (k := K.own .cnt) (ys := List.replicate 3 true) rfl w₃ (cfg x c 0 0 0 0 0 [] acc1 [] g')
  rw [show List.replicate 3 true ++ cfg x c 0 0 0 0 0 [] acc1 [] g' (.own .cnt) =
    List.replicate (c + 3) true from
      (List.replicate_add 3 c true).symm.trans (by rw [Nat.add_comm]), cfg_update_cnt] at r₄
  refine ⟨w₃, g', ((r0.le le_rfl).trans r₁ |>.trans (((r₂.trans r₃).trans r₄).le le_rfl)).mono ?_⟩
  simp only [List.length_replicate]
  omega

/-- Compare and subtract `u, v` starting with offset `k` already accumulated on `rr` and `pv`. -/
private theorem cmp_run (x : List Bool) (c : ℕ) (acc : List Bool) :
    ∀ (u v k : ℕ) (g : List Bool) (w : Bool),
      if u = v then
        ∃ w' g', RunLe prog (4 * u + 2 * k + 4)
          ⟨some .cmp, w, cfg x c u v k 0 k [] acc [] g⟩
          ⟨some .top, w', cfg x c 0 0 0 0 0 [] acc [] g'⟩
      else
        ∃ w', RunLe prog (2 * (u + v) + 4)
          ⟨some .cmp, w, cfg x c u v k 0 k [] acc [] g⟩
          ⟨some .cloop, w', cfg x c 0 0 (k + min u v + 1) (max u v - min u v - 1)
            (k + min u v) [] acc [] g⟩
  | 0, 0, k, g, w => by
      simp only [↓reduceIte]
      have r0 : Run prog 1 ⟨some .cmp, w, cfg x c 0 0 k 0 k [] acc [] g⟩
          ⟨some .cmpU0, false, cfg x c 0 0 k 0 k [] acc [] g⟩ := by
        apply Run.single; simp only [prog, TM2.stepAux]
        have : cfg x c 0 0 k 0 k [] acc [] g (.own .uu) = [] := rfl
        rw [this]
        simp only [List.head?_nil, List.tail_nil, Option.isSome_none, id_eq, Bool.cond_false]
        congr 1; funext s; rcases s with s | q
        · rw [update_of_ne (by simp)]
        · cases q <;> simp [cfg]
      have r1 : Run prog 1 ⟨some .cmpU0, false, cfg x c 0 0 k 0 k [] acc [] g⟩
          ⟨some .clEqR, false, cfg x c 0 0 k 0 k [] acc [] g⟩ := by
        apply Run.single; simp only [prog, TM2.stepAux]
        have : cfg x c 0 0 k 0 k [] acc [] g (.own .vv) = [] := rfl
        rw [this]
        simp only [List.head?_nil, List.tail_nil, Option.isSome_none, id_eq, Bool.cond_false]
        congr 1; funext s; rcases s with s | q
        · rw [update_of_ne (by simp)]
        · cases q <;> simp [cfg]
      obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := prog) (self := Lab.clEqR)
        (next := .clEqP) (a := K.own .rr) (b := .own .gb) (d := some) (g := id) rfl (by simp)
        (List.replicate k true) (List.replicate k true) [] false
        (cfg x c 0 0 k 0 k [] acc [] g) (by simp [cfg]) (by simp [IsBitBlock]) rfl
      have e₂ : S₂ = cfg x c 0 0 0 0 k [] acc [] (List.replicate k true ++ g) := by
        apply cfg_ext
        · intro s hs; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ s hs
        all_goals first
          | (simpa [cfg] using h2a)
          | (simpa [cfg] using h2b)
          | (rw [h2f _ (by simp) (by simp)]; rfl)
      subst e₂
      obtain ⟨w₃, S₃, r₃, h3a, h3b, h3f⟩ := moveB_run (M := prog) (self := Lab.clEqP)
        (next := .top) (a := K.own .pv) (b := .own .gb) (d := some) (g := id) rfl (by simp)
        (List.replicate k true) (List.replicate k true) [] w₂
        (cfg x c 0 0 0 0 k [] acc [] (List.replicate k true ++ g))
        (by simp [cfg]) (by simp [IsBitBlock]) rfl
      have e₃ : S₃ = cfg x c 0 0 0 0 0 [] acc []
          (List.replicate k true ++ (List.replicate k true ++ g)) := by
        apply cfg_ext
        · intro s hs; rw [h3f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ s hs
        all_goals first
          | (simpa [cfg] using h3a)
          | (simpa [cfg] using h3b)
          | (rw [h3f _ (by simp) (by simp)]; rfl)
      subst e₃
      exact ⟨w₃, _, (((r0.trans r1).trans r₂).trans r₃).le (by simp; omega)⟩
  | 0, v' + 1, k, g, w => by
      simp only [show ¬ (0 : ℕ) = v' + 1 by omega, ↓reduceIte, Nat.zero_min, Nat.zero_max,
        Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel]
      have r0 : Run prog 1 ⟨some .cmp, w, cfg x c 0 (v' + 1) k 0 k [] acc [] g⟩
          ⟨some .cmpU0, false, cfg x c 0 (v' + 1) k 0 k [] acc [] g⟩ := by
        apply Run.single; simp only [prog, TM2.stepAux]
        have : cfg x c 0 (v' + 1) k 0 k [] acc [] g (.own .uu) = [] := rfl
        rw [this]
        simp only [List.head?_nil, List.tail_nil, Option.isSome_none, id_eq, Bool.cond_false]
        congr 1; funext s; rcases s with s | q
        · rw [update_of_ne (by simp)]
        · cases q <;> simp [cfg]
      have r1 : Run prog 1 ⟨some .cmpU0, false, cfg x c 0 (v' + 1) k 0 k [] acc [] g⟩
          ⟨some .mvVD, true, cfg x c 0 v' (k + 1) 0 k [] acc [] g⟩ := by
        apply Run.single; simp only [prog, TM2.stepAux]
        have hvv : cfg x c 0 (v' + 1) k 0 k [] acc [] g (.own .vv) =
            true :: List.replicate v' true := rfl
        rw [hvv]
        simp only [List.head?_cons, List.tail_cons, Option.isSome_some, id_eq, Bool.cond_true]
        congr 1; funext s; rcases s with s | q
        · rw [update_of_ne (by simp), update_of_ne (by simp)]; cases s <;> rfl
        · cases q <;> simp [cfg, List.replicate_succ]
      obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := prog) (self := Lab.mvVD)
        (next := .cloop) (a := K.own .vv) (b := .own .dd) (d := some) (g := id) rfl (by simp)
        (List.replicate v' true) (List.replicate v' true) [] true
        (cfg x c 0 v' (k + 1) 0 k [] acc [] g) (by simp [cfg]) (by simp [IsBitBlock]) rfl
      have e₂ : S₂ = cfg x c 0 0 (k + 1) v' k [] acc [] g := by
        apply cfg_ext
        · intro s hs; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ s hs
        all_goals first
          | (simpa [cfg] using h2a)
          | (simpa [cfg] using h2b)
          | (rw [h2f _ (by simp) (by simp)]; rfl)
      subst e₂
      exact ⟨w₂, ((r0.trans r1).trans r₂).le (by simp; omega)⟩
  | u' + 1, 0, k, g, w => by
      simp only [show ¬ (u' + 1 : ℕ) = 0 by omega, ↓reduceIte, Nat.min_zero, Nat.max_zero,
        Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel]
      have r0 : Run prog 1 ⟨some .cmp, w, cfg x c (u' + 1) 0 k 0 k [] acc [] g⟩
          ⟨some .cmpV, true, cfg x c u' 0 k 0 k [] acc [] g⟩ := by
        apply Run.single; simp only [prog, TM2.stepAux]
        have huu : cfg x c (u' + 1) 0 k 0 k [] acc [] g (.own .uu) =
            true :: List.replicate u' true := rfl
        rw [huu]
        simp only [List.head?_cons, List.tail_cons, Option.isSome_some, id_eq, Bool.cond_true]
        congr 1; funext s; rcases s with s | q
        · rw [update_of_ne (by simp)]; cases s <;> rfl
        · cases q <;> simp [cfg]
      have r1 : Run prog 1 ⟨some .cmpV, true, cfg x c u' 0 k 0 k [] acc [] g⟩
          ⟨some .mvUD, false, cfg x c u' 0 (k + 1) 0 k [] acc [] g⟩ := by
        apply Run.single; simp only [prog, TM2.stepAux]
        have hvv : cfg x c u' 0 k 0 k [] acc [] g (.own .vv) = [] := rfl
        rw [hvv]
        simp only [List.head?_nil, List.tail_nil, Option.isSome_none, id_eq, Bool.cond_false]
        congr 1; funext s; rcases s with s | q
        · rw [update_of_ne (by simp), update_of_ne (by simp)]; cases s <;> rfl
        · cases q <;> simp [cfg, List.replicate_succ]
      obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := prog) (self := Lab.mvUD)
        (next := .cloop) (a := K.own .uu) (b := .own .dd) (d := some) (g := id) rfl (by simp)
        (List.replicate u' true) (List.replicate u' true) [] false
        (cfg x c u' 0 (k + 1) 0 k [] acc [] g) (by simp [cfg]) (by simp [IsBitBlock]) rfl
      have e₂ : S₂ = cfg x c 0 0 (k + 1) u' k [] acc [] g := by
        apply cfg_ext
        · intro s hs; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ s hs
        all_goals first
          | (simpa [cfg] using h2a)
          | (simpa [cfg] using h2b)
          | (rw [h2f _ (by simp) (by simp)]; rfl)
      subst e₂
      exact ⟨w₂, ((r0.trans r1).trans r₂).le (by simp; omega)⟩
  | u' + 1, v' + 1, k, g, w => by
      have r0 : Run prog 1 ⟨some .cmp, w, cfg x c (u' + 1) (v' + 1) k 0 k [] acc [] g⟩
          ⟨some .cmpV, true, cfg x c u' (v' + 1) k 0 k [] acc [] g⟩ := by
        apply Run.single; simp only [prog, TM2.stepAux]
        have huu : cfg x c (u' + 1) (v' + 1) k 0 k [] acc [] g (.own .uu) =
            true :: List.replicate u' true := rfl
        rw [huu]
        simp only [List.head?_cons, List.tail_cons, Option.isSome_some, id_eq, Bool.cond_true]
        congr 1; funext s; rcases s with s | q
        · rw [update_of_ne (by simp)]; cases s <;> rfl
        · cases q <;> simp [cfg]
      have r1 : Run prog 1 ⟨some .cmpV, true, cfg x c u' (v' + 1) k 0 k [] acc [] g⟩
          ⟨some .cmp, true, cfg x c u' v' (k + 1) 0 (k + 1) [] acc [] g⟩ := by
        apply Run.single; simp only [prog, TM2.stepAux]
        have hvv : cfg x c u' (v' + 1) k 0 k [] acc [] g (.own .vv) =
            true :: List.replicate v' true := rfl
        rw [hvv]
        simp only [List.head?_cons, List.tail_cons, Option.isSome_some, id_eq, Bool.cond_true]
        congr 1; funext s; rcases s with s | q
        · rw [update_of_ne (by simp), update_of_ne (by simp), update_of_ne (by simp)]
          cases s <;> rfl
        · cases q <;> simp [cfg, List.replicate_succ]
      have ih := cmp_run x c acc u' v' (k + 1) g true
      by_cases heq : u' = v'
      · subst heq
        simp only [↓reduceIte] at ih ⊢
        obtain ⟨w', g', r₂⟩ := ih
        refine ⟨w', g', (((r0.trans r1).le (le_refl 2)).trans r₂).mono ?_⟩
        omega
      · simp only [heq, show ¬ u' + 1 = v' + 1 by omega, ↓reduceIte] at ih ⊢
        obtain ⟨w', r₂⟩ := ih
        have h1 : k + 1 + min u' v' + 1 = k + min (u' + 1) (v' + 1) + 1 := by omega
        have h2 : max u' v' - min u' v' - 1 =
            max (u' + 1) (v' + 1) - min (u' + 1) (v' + 1) - 1 := by
          omega
        have h3 : k + 1 + min u' v' = k + min (u' + 1) (v' + 1) := by omega
        rw [h1, h2, h3] at r₂
        refine ⟨w', (((r0.trans r1).le (le_refl 2)).trans r₂).mono ?_⟩
        omega

private def crossLoopBits : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × List Bool
  | 0, c, _, pv => (c, pv, [])
  | d + 1, c, r, pv =>
      let res := crossLoopBits d (c + 16) (r + 1) (c + 4)
      (res.1, res.2.1, crossBits c r pv ++ res.2.2)

private theorem crossLoopBits_eq (d c r pv : ℕ) :
    crossLoopBits d c r pv =
      ((crossLoop d c r pv).1, (crossLoop d c r pv).2.1, bitEncode (crossLoop d c r pv).2.2) := by
  induction d generalizing c r pv with
  | zero => simp [crossLoopBits, crossLoop]; rfl
  | succ d ih =>
    rw [crossLoopBits, crossLoop, ih]
    simp only [bitEncode_append_edges, bitEncode_crossEdges]

private theorem crossLoopBits_length_le :
    ∀ (d c r pv B : ℕ), c + 16 * d ≤ B → r + d ≤ B → pv ≤ B →
      (crossLoopBits d c r pv).2.2.length ≤ d * (200 * (3 * B + 16))
  | 0, _, _, _, _, _, _, _ => by simp [crossLoopBits]
  | d + 1, c, r, pv, B, hc, hr, hpv => by
      have h1 := crossBits_length_le c r pv
      have ih := crossLoopBits_length_le d (c + 16) (r + 1) (c + 4) B
        (by omega) (by omega) (by omega)
      change (crossBits c r pv ++ (crossLoopBits d (c + 16) (r + 1) (c + 4)).2.2).length ≤ _
      rw [List.length_append, Nat.succ_mul]
      omega

private theorem crossLoop_run (x : List Bool) :
    ∀ (d c r pv B : ℕ) (acc g : List Bool) (w : Bool),
      c + 16 * d ≤ B → r + d ≤ B → pv ≤ B →
      ∃ w' g', RunLe prog (d * (46000 * (3 * B + 16)))
        ⟨some .cloop, w, cfg x c 0 0 r d pv [] acc [] g⟩
        ⟨some .cloop, w', cfg x (crossLoopBits d c r pv).1 0 0 (r + d) 0
          (crossLoopBits d c r pv).2.1 [] ((crossLoopBits d c r pv).2.2.reverse ++ acc) [] g'⟩
  | 0, c, r, pv, _, acc, g, w, _, _, _ =>
      ⟨w, g, ⟨0, Nat.zero_le _, by simp [crossLoopBits, Run]⟩⟩
  | d + 1, c, r, pv, B, acc, g, w, hc, hr, hpv => by
      obtain ⟨w₁, g₁, r₁⟩ := cross_step_run x c r d pv acc g w
      obtain ⟨w₂, g₂, r₂⟩ := crossLoop_run x d (c + 16) (r + 1) (c + 4) B
        ((crossBits c r pv).reverse ++ acc) g₁ w₁ (by omega) (by omega) (by omega)
      have hstep : 46000 * (c + r + pv + 16) + d * (46000 * (3 * B + 16)) ≤
          (d + 1) * (46000 * (3 * B + 16)) := by
        rw [Nat.succ_mul]
        have : 46000 * (c + r + pv + 16) ≤ 46000 * (3 * B + 16) := by omega
        linarith
      refine ⟨w₂, g₂, ?_⟩
      have hrr : r + 1 + d = r + (d + 1) := by omega
      rw [hrr] at r₂
      simpa [crossLoopBits, List.reverse_append, List.append_assoc] using (r₁.trans r₂).mono hstep

private def oneEdgeBits (c u v : ℕ) : ℕ × List Bool :=
  if u = v then (c, [])
  else
    let a := min u v
    let b := max u v
    let mid := crossLoopBits (b - a - 1) c (a + 1) a
    (mid.1 + 3, mid.2.2 ++ capBits mid.1 b mid.2.1)

private theorem oneEdgeBits_eq (c u v : ℕ) :
    oneEdgeBits c u v = ((oneEdge c u v).1, bitEncode (oneEdge c u v).2) := by
  unfold oneEdgeBits oneEdge
  split_ifs with heq
  · rfl
  · simp only [crossLoopBits_eq, bitEncode_append_edges, bitEncode_capEdges]

private theorem oneEdgeBits_fst_le (c u v : ℕ) :
    (oneEdgeBits c u v).1 ≤ c + 16 * (u + v) + 3 := by
  rw [oneEdgeBits_eq]
  unfold oneEdge
  split_ifs with heq
  · omega
  · dsimp only
    rw [crossLoop_fst]
    omega

private theorem oneEdgeBits_length_le (c u v : ℕ) :
    (oneEdgeBits c u v).2.length ≤ 700 * (c + 16 * (u + v) + 20) * (u + v + 2) := by
  unfold oneEdgeBits
  split_ifs with heq
  · simp
  · set a := min u v
    set b := max u v
    set d := b - a - 1
    set B := c + 16 * (u + v) + 16
    have hab : a < b := by omega
    have hmid_c : (crossLoopBits d c (a + 1) a).1 = c + 16 * d := by
      rw [crossLoopBits_eq, crossLoop_fst]
    have hmid_pv : (crossLoopBits d c (a + 1) a).2.1 ≤ B := by
      rw [crossLoopBits_eq]
      cases hd : d with
      | zero => simp [crossLoop]; omega
      | succ d' => rw [crossLoop_pv_succ]; omega
    have h1 := crossLoopBits_length_le d c (a + 1) a B (by omega) (by omega) (by omega)
    have h2 := capBits_length_le (crossLoopBits d c (a + 1) a).1 b
      (crossLoopBits d c (a + 1) a).2.1
    simp only [List.length_append]
    have hq1 : d * (200 * (3 * B + 16)) ≤ (u + v) * (200 * (3 * B + 16)) :=
      Nat.mul_le_mul_right _ (by omega)
    have hq2 : (u + v) * (200 * (3 * B + 16)) + 40 * (c + 16 * d + b + B + 16) ≤
        700 * (c + 16 * (u + v) + 20) * (u + v + 2) := by
      have : 3 * B + 16 ≤ 3 * (c + 16 * (u + v) + 20) + 4 := by omega
      have : c + 16 * d + b + B + 16 ≤ 3 * (c + 16 * (u + v) + 20) := by omega
      nlinarith
    have hq3 : 40 * ((crossLoopBits d c (a + 1) a).1 + b + (crossLoopBits d c (a + 1) a).2.1 + 16) ≤
        40 * (c + 16 * d + b + B + 16) := by
      rw [hmid_c]
      exact Nat.mul_le_mul_left 40 (by omega)
    calc (crossLoopBits d c (a + 1) a).2.2.length +
          (capBits (crossLoopBits d c (a + 1) a).1 b (crossLoopBits d c (a + 1) a).2.1).length
        ≤ d * (200 * (3 * B + 16)) +
            40 * ((crossLoopBits d c (a + 1) a).1 + b + (crossLoopBits d c (a + 1) a).2.1 + 16) :=
          Nat.add_le_add h1 h2
      _ ≤ (u + v) * (200 * (3 * B + 16)) + 40 * (c + 16 * d + b + B + 16) :=
          Nat.add_le_add hq1 hq3
      _ ≤ 700 * (c + 16 * (u + v) + 20) * (u + v + 2) := hq2

private theorem pop_step (self yes : Lab) (hp : prog self = .pop (.own .inp) (fun _ o => o.isSome)
      (.branch id (.goto fun _ => yes) (.goto fun _ => .done)))
    (x : List Bool) (c u v r d pv : ℕ) (o acc pay g : List Bool) (w b : Bool) (rest : List Bool)
    (hx : x = b :: rest) :
    Run prog 1 ⟨some self, w, cfg x c u v r d pv o acc pay g⟩
      ⟨some yes, true, cfg rest c u v r d pv o acc pay g⟩ := by
  apply Run.single
  subst hx
  rw [← cfg_update_inp (b :: rest) rest]
  simp only [hp, TM2.stepAux]
  rw [show cfg (b :: rest) c u v r d pv o acc pay g (.own .inp) = b :: rest from rfl]
  simp

private theorem pop_fail (self yes : Lab) (hp : prog self = .pop (.own .inp) (fun _ o => o.isSome)
      (.branch id (.goto fun _ => yes) (.goto fun _ => .done)))
    (c u v r d pv : ℕ) (o acc pay g : List Bool) (w : Bool) :
    Run prog 1 ⟨some self, w, cfg [] c u v r d pv o acc pay g⟩
      ⟨some .done, false, cfg [] c u v r d pv o acc pay g⟩ := by
  apply Run.single
  conv_rhs => rw [← cfg_update_inp [] []]
  simp only [hp, TM2.stepAux]
  rw [show cfg [] c u v r d pv o acc pay g (.own .inp) = [] from rfl]
  simp

private theorem top_step (x : List Bool) (hx : x ≠ []) (c : ℕ) (acc g : List Bool) (w : Bool) :
    Run prog 1 ⟨some .top, w, cfg x c 0 0 0 0 0 [] acc [] g⟩
      ⟨some .rdU, true, cfg x c 0 0 0 0 0 [] acc [] g⟩ := by
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil hx
  exact Run.single (by simp [prog, TM2.stepAux, cfg])

private theorem top_empty (c : ℕ) (acc g : List Bool) (w : Bool) :
    Run prog 1 ⟨some .top, w, cfg [] c 0 0 0 0 0 [] acc [] g⟩
      ⟨some .f1, false, cfg [] c 0 0 0 0 0 [] acc [] g⟩ :=
  Run.single (by simp [prog, TM2.stepAux, cfg])

private theorem rdU_run (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest) (c : ℕ)
    (acc g : List Bool) (w : Bool) :
    ∃ w', Run prog (n + 1)
      ⟨some .rdU, w, cfg (List.replicate n true ++ rest) c 0 0 0 0 0 [] acc [] g⟩
      ⟨some .popU, w', cfg rest c n 0 0 0 0 [] acc [] g⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := prog) (self := Lab.rdU) (next := .popU)
    (a := K.own .inp) (b := .own .uu) (d := dOne) (g := fun _ => true) rfl (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) c 0 0 0 0 0 [] acc [] g) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest c n 0 0 0 0 [] acc [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

private theorem rdV_run (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest) (c u : ℕ)
    (acc g : List Bool) (w : Bool) :
    ∃ w', Run prog (n + 1)
      ⟨some .rdV, w, cfg (List.replicate n true ++ rest) c u 0 0 0 0 [] acc [] g⟩
      ⟨some .popV, w', cfg rest c u n 0 0 0 [] acc [] g⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := prog) (self := Lab.rdV) (next := .popV)
    (a := K.own .inp) (b := .own .vv) (d := dOne) (g := fun _ => true) rfl (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) c u 0 0 0 0 [] acc [] g) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest c u n 0 0 0 [] acc [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

private theorem rdN_run (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest) (w : Bool) :
    ∃ w', Run prog (n + 1)
      ⟨some .rdN, w, cfg (List.replicate n true ++ rest) 0 0 0 0 0 0 [] [] [] []⟩
      ⟨some .popN, w', cfg rest n 0 0 0 0 0 [] [] [] []⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := prog) (self := Lab.rdN) (next := .popN)
    (a := K.own .inp) (b := .own .cnt) (d := dOne) (g := fun _ => true) rfl (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) 0 0 0 0 0 0 [] [] [] []) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest n 0 0 0 0 0 [] [] [] [] := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

/-- One complete source edge `(u, v)` from `.top` back to `.top`. -/
private theorem edge_run (u v : ℕ) (rest : List Bool) (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' g', RunLe prog (200000 * (c + 16 * (u + v) + 20) * (u + v + 2))
      ⟨some .top, w,
        cfg (List.replicate u true ++ false :: (List.replicate v true ++ false :: rest))
          c 0 0 0 0 0 [] acc [] g⟩
      ⟨some .top, w', cfg rest (oneEdgeBits c u v).1 0 0 0 0 0 []
        ((oneEdgeBits c u v).2.reverse ++ acc) [] g'⟩ := by
  have r₀ := top_step (List.replicate u true ++ false :: (List.replicate v true ++ false :: rest))
    (by simp) c acc g w
  obtain ⟨w₁, r₁⟩ := rdU_run u (false :: (List.replicate v true ++ false :: rest)) rfl c acc g true
  have r₂ := pop_step .popU .rdV rfl (false :: (List.replicate v true ++ false :: rest))
    c u 0 0 0 0 [] acc [] g w₁ false _ rfl
  obtain ⟨w₃, r₃⟩ := rdV_run v (false :: rest) rfl c u acc g true
  have r₄ := pop_step .popV .cmp rfl (false :: rest) c u v 0 0 0 [] acc [] g w₃ false _ rfl
  have rpre := ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl
  have hcmp := cmp_run rest c acc u v 0 g true
  by_cases heq : u = v
  · subst heq
    simp only [↓reduceIte] at hcmp
    obtain ⟨w₅, g₅, r₅⟩ := hcmp
    refine ⟨w₅, g₅, ?_⟩
    have hstep : 1 + (u + 1) + 1 + (u + 1) + 1 + (4 * u + 2 * 0 + 4) ≤
        200000 * (c + 16 * (u + u) + 20) * (u + u + 2) := by nlinarith
    simpa [oneEdgeBits] using (rpre.trans r₅).mono hstep
  · simp only [heq, ↓reduceIte, Nat.zero_add] at hcmp
    obtain ⟨w₅, r₅⟩ := hcmp
    set a := min u v
    set b := max u v
    set d := b - a - 1
    set B := c + 16 * (u + v) + 16
    have hab : a < b := by omega
    obtain ⟨w₆, g₆, r₆⟩ := crossLoop_run rest d c (a + 1) a B acc g w₅
      (by omega) (by omega) (by omega)
    have hba : a + 1 + d = b := by omega
    rw [hba] at r₆
    set mid := crossLoopBits d c (a + 1) a
    obtain ⟨w₇, g₇, r₇⟩ := cap_step_run rest mid.1 b mid.2.1 (mid.2.2.reverse ++ acc) g₆ w₆
    have hmid_c : mid.1 = c + 16 * d := by
      rw [show mid = crossLoopBits d c (a + 1) a from rfl, crossLoopBits_eq, crossLoop_fst]
    have hmid_pv : mid.2.1 ≤ B := by
      rw [show mid = crossLoopBits d c (a + 1) a from rfl, crossLoopBits_eq]
      cases hd : d with
      | zero => simp [crossLoop]; omega
      | succ d' => rw [crossLoop_pv_succ]; omega
    have hstep : 1 + (u + 1) + 1 + (v + 1) + 1 + (2 * (u + v) + 4) +
        d * (46000 * (3 * B + 16)) + 10000 * (mid.1 + b + mid.2.1 + 16) ≤
        200000 * (c + 16 * (u + v) + 20) * (u + v + 2) := by
      have hq1 : d * (46000 * (3 * B + 16)) ≤ (u + v) * (46000 * (3 * B + 16)) :=
        Nat.mul_le_mul_right _ (by omega)
      have hB : 3 * B + 16 ≤ 3 * (c + 16 * (u + v) + 20) + 4 := by omega
      have hcap : mid.1 + b + mid.2.1 + 16 ≤ 3 * (c + 16 * (u + v) + 20) := by omega
      nlinarith
    refine ⟨w₇, g₇, ?_⟩
    simpa [oneEdgeBits, heq, a, b, d, mid, List.reverse_append, List.append_assoc] using
      (((rpre.trans r₅).trans r₆).trans r₇).mono hstep

private theorem final_run (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' T, RunLe prog (4 * acc.length + 720 * c + 410)
      ⟨some .top, w, cfg [] c 0 0 0 0 0 [] acc [] g⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = delimit (Computability.encodeNat c) ++ delimit acc.reverse ++
        Computability.encodeNat 3 := by
  have r₀ := top_empty c acc g w
  have r₁ := emitR_run (M := prog) (self := Lab.f1) (next := .f2) (k := K.ss .O)
    (ys := Computability.encodeNat 3) rfl false (cfg [] c 0 0 0 0 0 [] acc [] g)
  rw [cfg_update_O] at r₁
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := prog) (self := Lab.f2) (next := .f3)
    (a := K.own .acc) (b := .own .pay) (d := some) (g := id) rfl (by simp) acc acc [] false
    (cfg [] c 0 0 0 0 0 (Computability.encodeNat 3 ++ []) acc [] g) (by simp [cfg])
    (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = cfg [] c 0 0 0 0 0 (Computability.encodeNat 3) [] acc.reverse g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h2a)
      | (simpa [cfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; simp [cfg])
  subst e₂
  obtain ⟨S₃, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := prog) (self := Lab.f3) (next := .f4)
    (a := K.own .pay) (b := .own .acc) (d := some) (g := id) rfl (by simp) id (fun _ => rfl)
    acc.reverse [] w₂ (cfg [] c 0 0 0 0 0 (Computability.encodeNat 3) [] acc.reverse g) rfl
    (by simp [cfg])
  have e₃ : S₃ = cfg [] c 0 0 0 0 0 (Computability.encodeNat 3)
      (delimit acc.reverse).reverse [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h3f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h3a)
      | (simpa [cfg] using h3b)
      | (rw [h3f _ (by simp) (by simp)]; simp [cfg])
  subst e₃
  obtain ⟨w₄, S₄, r₄, h4a, h4b, h4f⟩ := moveB_run (M := prog) (self := Lab.f4) (next := .cp1 74)
    (a := K.own .acc) (b := .ss .O) (d := some) (g := id) rfl (by simp)
    (delimit acc.reverse).reverse (delimit acc.reverse).reverse [] false
    (cfg [] c 0 0 0 0 0 (Computability.encodeNat 3) (delimit acc.reverse).reverse [] g)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₄ : S₄ = cfg [] c 0 0 0 0 0 (delimit acc.reverse ++ Computability.encodeNat 3) [] [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h4f _ (by simp) (by simpa using hk)]
         exact cfg_ss_ne _ _ _ _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h4a)
      | (simpa [cfg] using h4b)
      | (rw [h4f _ (by simp) (by simp)]; simp [cfg])
  subst e₄
  obtain ⟨w₅, r₅⟩ := site_run 74 [] c 0 0 0 0 0 (delimit acc.reverse ++ Computability.encodeNat 3)
    [] g w₄
  have hn : nextLab 74 = .done := rfl
  rw [hn] at r₅
  refine ⟨w₅, _, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.trans r₅ |>.mono ?_,
    ?_⟩
  · have : siteVal 74 c 0 0 = c := by simp [siteVal, siteSrc, siteOff, Src.val]
    simp only [List.length_reverse, length_delimit, this]
    omega
  · have : siteOut 74 c 0 0 = delimit (Computability.encodeNat c) := by
      simp [siteOut, siteFramed, siteVal, siteSrc, siteOff, Src.val]
    simp [cfg, this]

/-! ### The function computed by the transducer -/

private def edgesF (c : ℕ) (x : List Bool) : Option (ℕ × List Bool) :=
  if x = [] then some (c, []) else
  match h₁ : x.dropWhile id with
  | [] => none
  | _ :: r =>
    match h₂ : r.dropWhile id with
    | [] => none
    | _ :: t =>
      have : t.length < x.length := by
        have a := List.length_dropWhile_le id x
        have b := List.length_dropWhile_le id r
        rw [h₁] at a; rw [h₂] at b
        simp only [List.length_cons] at a b
        omega
      let p := oneEdgeBits c (ones x) (ones r)
      (edgesF p.1 t).map fun q => (q.1, p.2 ++ q.2)
termination_by x.length

private theorem edgesF_nil {c : ℕ} : edgesF c [] = some (c, []) := by
  rw [edgesF]; simp

private theorem edgesF_none₁ {c : ℕ} {x : List Bool} (hx : x ≠ []) (h₁ : x.dropWhile id = []) :
    edgesF c x = none := by
  rw [edgesF]; simp only [hx, ite_false]
  split
  · rfl
  · rename_i h; rw [h₁] at h; cases h

private theorem edgesF_none₂ {c : ℕ} {x r : List Bool} {b : Bool} (hx : x ≠ [])
    (h₁ : x.dropWhile id = b :: r) (h₂ : r.dropWhile id = []) : edgesF c x = none := by
  rw [edgesF]; simp only [hx, ite_false]
  split
  · rfl
  · rename_i r' h
    rw [h₁] at h
    obtain ⟨-, rfl⟩ := List.cons.inj h
    split
    · rfl
    · rename_i h'; rw [h₂] at h'; cases h'

private theorem edgesF_cons {c : ℕ} {x r t : List Bool} {b b' : Bool} (hx : x ≠ [])
    (h₁ : x.dropWhile id = b :: r) (h₂ : r.dropWhile id = b' :: t) :
    edgesF c x =
      (edgesF (oneEdgeBits c (ones x) (ones r)).1 t).map fun q =>
        (q.1, (oneEdgeBits c (ones x) (ones r)).2 ++ q.2) := by
  rw [edgesF]; simp only [hx, ite_false]
  split
  · rename_i h; rw [h₁] at h; cases h
  · rename_i r' h
    rw [h₁] at h
    obtain ⟨-, rfl⟩ := List.cons.inj h
    split
    · rename_i h'; rw [h₂] at h'; cases h'
    · rename_i t' h'
      rw [h₂] at h'
      obtain ⟨-, rfl⟩ := List.cons.inj h'
      rfl

private def loopOut (c : ℕ) (acc x : List Bool) : List Bool :=
  match edgesF c x with
  | none => []
  | some (N, be) => delimit (Computability.encodeNat N) ++ delimit (acc.reverse ++ be) ++
      Computability.encodeNat 3

private def convF (x : List Bool) : List Bool :=
  match x.dropWhile id with
  | [] => []
  | _ :: r => loopOut (ones x) [] r

private def bnd (c L A : ℕ) : ℕ :=
  300000 * (c + 18 * L + 20) * (L + 1) + 4 * A + 1000

private theorem bnd_step (c c' u v L A G : ℕ) (hc' : c' ≤ c + 16 * (u + v) + 3)
    (hG : G ≤ 700 * (c + 16 * (u + v) + 20) * (u + v + 2)) :
    200000 * (c + 16 * (u + v) + 20) * (u + v + 2) + bnd c' L (G + A) ≤
      bnd c (L + u + v + 2) A := by
  unfold bnd
  have h1 : c' + 18 * L + 20 ≤ c + 18 * (L + u + v + 2) + 20 := by omega
  have h2 : c + 16 * (u + v) + 20 ≤ c + 18 * (L + u + v + 2) + 20 := by omega
  nlinarith

private theorem loop_run (x : List Bool) (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' T, RunLe prog (bnd c x.length acc.length)
      ⟨some .top, w, cfg x c 0 0 0 0 0 [] acc [] g⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = loopOut c acc x := by
  by_cases hx : x = []
  · subst hx
    obtain ⟨w', T, r, hT⟩ := final_run c acc g w
    refine ⟨w', T, r.mono ?_, ?_⟩
    · simp only [bnd, List.length_nil]; nlinarith
    · rw [hT, loopOut, edgesF_nil]; simp
  have hsplit := ones_split x
  have r₀ := top_step x hx c acc g w
  cases h₁ : x.dropWhile id with
  | nil =>
    rw [h₁, List.append_nil] at hsplit
    obtain ⟨w₁, r₁⟩ := rdU_run (ones x) [] rfl c acc g true
    rw [List.append_nil, ← hsplit] at r₁
    have r₂ := pop_fail .popU .rdV rfl c (ones x) 0 0 0 0 [] acc [] g w₁
    refine ⟨false, _, ((r₀.trans r₁).trans r₂).le le_rfl |>.mono ?_, ?_⟩
    · have : ones x ≤ x.length := by rw [length_split x]; omega
      simp only [bnd]; nlinarith
    · simp [loopOut, edgesF_none₁ hx h₁, cfg]
  | cons b r =>
    have hb := head_false h₁
    subst hb
    rw [h₁] at hsplit
    have hrsplit := ones_split r
    cases h₂ : r.dropWhile id with
    | nil =>
      rw [h₂, List.append_nil] at hrsplit
      obtain ⟨w₁, r₁⟩ := rdU_run (ones x) (false :: r) (by simp [EndsBitBlock, dOne]) c acc g true
      rw [← hsplit] at r₁
      have r₂ := pop_step .popU .rdV rfl (false :: r) c (ones x) 0 0 0 0 [] acc [] g w₁ false r rfl
      obtain ⟨w₃, r₃⟩ := rdV_run (ones r) [] rfl c (ones x) acc g true
      rw [List.append_nil, ← hrsplit] at r₃
      have r₄ := pop_fail .popV .cmp rfl c (ones x) (ones r) 0 0 0 [] acc [] g w₃
      refine ⟨false, _, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.mono ?_, ?_⟩
      · have : ones x + ones r ≤ x.length := by
          have := length_split x; have := length_split r
          rw [h₁] at *; simp at *; omega
        simp only [bnd]; nlinarith
      · simp [loopOut, edgesF_none₂ hx h₁ h₂, cfg]
    | cons b' t =>
      have hb' := head_false h₂
      subst hb'
      rw [h₂] at hrsplit
      have hxlen : x.length = t.length + ones x + ones r + 2 := by
        have a := length_split x; have b := length_split r
        rw [h₁] at a; rw [h₂] at b
        simp only [List.length_cons] at a b
        omega
      obtain ⟨w₁, g₁, r₁⟩ := edge_run (ones x) (ones r) t c acc g w
      rw [← hrsplit, ← hsplit] at r₁
      have hlt : t.length < x.length := by omega
      obtain ⟨w₂, T, r₂, hT⟩ := loop_run t (oneEdgeBits c (ones x) (ones r)).1
        ((oneEdgeBits c (ones x) (ones r)).2.reverse ++ acc) g₁ w₁
      refine ⟨w₂, T, (r₁.trans r₂).mono ?_, ?_⟩
      · simp only [List.length_append, List.length_reverse]
        rw [hxlen]
        exact bnd_step c (oneEdgeBits c (ones x) (ones r)).1 (ones x) (ones r) t.length acc.length
          (oneEdgeBits c (ones x) (ones r)).2.length (oneEdgeBits_fst_le _ _ _)
          (oneEdgeBits_length_le _ _ _)
      · rw [hT, loopOut, loopOut, edgesF_cons hx h₁ h₂]
        cases edgesF (oneEdgeBits c (ones x) (ones r)).1 t with
        | none => rfl
        | some p => simp [List.reverse_append, List.append_assoc]
termination_by x.length

private theorem start_run (x : List Bool) :
    ∃ w' T, RunLe prog (10000000 * (x.length + 1) ^ 2)
      ⟨some .rdN, false, cfg x 0 0 0 0 0 0 [] [] [] []⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = convF x := by
  have hsplit := ones_split x
  cases h : x.dropWhile id with
  | nil =>
    rw [h, List.append_nil] at hsplit
    obtain ⟨w₁, r₁⟩ := rdN_run (ones x) [] rfl false
    rw [List.append_nil, ← hsplit] at r₁
    have r₂ := pop_fail .popN .top rfl (ones x) 0 0 0 0 0 [] [] [] [] w₁
    refine ⟨false, _, (r₁.trans r₂).le le_rfl |>.mono ?_, ?_⟩
    · have : ones x ≤ x.length := by rw [length_split x]; omega
      nlinarith
    · simp [convF, h, cfg]
  | cons b r =>
    have hb := head_false h
    subst hb
    rw [h] at hsplit
    obtain ⟨w₁, r₁⟩ := rdN_run (ones x) (false :: r) (by simp [EndsBitBlock, dOne]) false
    rw [← hsplit] at r₁
    have r₂ := pop_step .popN .top rfl (false :: r) (ones x) 0 0 0 0 0 [] [] [] [] w₁ false r rfl
    obtain ⟨w₂, T, r₃, hT⟩ := loop_run r (ones x) [] [] true
    refine ⟨w₂, T, (((r₁.trans r₂).le le_rfl).trans r₃).mono ?_, ?_⟩
    · have hx : x.length = ones x + r.length + 1 := by
        have := length_split x; rw [h] at this; simp at this; omega
      simp only [bnd, List.length_nil]
      nlinarith
    · rw [hT]; simp [convF, h]

private noncomputable instance instFintypeLab : Fintype Lab := Fintype.ofList
  ([.rdN, .popN, .top, .rdU, .popU, .rdV, .popV, .cmp, .cmpV, .cmpU0, .mvUD, .mvVD,
    .clEqR, .clEqP, .cloop, .clPv, .cpPv1, .cpPv2, .incP, .incC, .incR,
    .capClR, .capClP, .capInc, .f1, .f2, .f3, .f4, .done] ++
    (List.finRange 75).map .cp1 ++ (List.finRange 75).map .cp2 ++ (List.finRange 75).map .off ++
    (List.finRange 37).map .fr ++
    ((List.finRange 75).flatMap fun j => (Finset.univ : Finset UnaryNat.Lab).toList.map (.un j)))
  (by intro l; cases l <;> simp)

private noncomputable abbrev comp : Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

private theorem init_eq (x : List Bool) :
    update (β := fun k => List (Γ k)) (fun _ => []) (K.own .inp) (x.map id) =
      cfg x 0 0 0 0 0 0 [] [] [] [] := by
  funext k
  rcases k with k | q
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · cases q <;> simp [cfg]

private theorem isPolyTime_convF : IsPolyTime convF := by
  apply Host.isPolyTime_reduction (c := comp) (cX := K.own .inp) (cO := K.ss .O)
    (gX := id) (start := Lab.rdN) (done := Lab.done) (Equiv.refl Bool) convF
    (Polynomial.C 10000000 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  obtain ⟨w, T, r, hT⟩ := start_run x
  refine ⟨w, T, ?_, ?_⟩
  · rw [init_eq]
    simpa using r
  · change T (.ss .O) = (convF x).map id
    simpa using hT

private theorem edgesF_edgeBits :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ),
      edgesF c (edgeBits es) = some ((allEdges c es).1, bitEncode (allEdges c es).2)
  | [], c => by simp [edgeBits, edgesF_nil, allEdges]; rfl
  | (u, v) :: es, c => by
      have hx : edgeBits ((u, v) :: es) =
          List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits es) := by
        simp [edgeBits, List.append_assoc]
      rw [hx, edgesF_cons (by simp) (dropWhile_unary _ _) (dropWhile_unary _ _),
        ones_unary, ones_unary, oneEdgeBits_eq, edgesF_edgeBits es (oneEdge c u v).1]
      simp only [Option.map_some, allEdges, bitEncode_append_edges]

private theorem convF_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    convF (encodeE n es) = bitEncode (target n es) := by
  rw [encodeE_eq, convF, dropWhile_unary]
  simp only [loopOut, ones_unary, edgesF_edgeBits, List.reverse_nil, List.nil_append]
  unfold target
  rw [show bitEncode (((allEdges n es).1, (allEdges n es).2, 3) : GraphColoringInstance) =
    delimit (bitEncode (allEdges n es).1) ++ (delimit (bitEncode (allEdges n es).2) ++
      bitEncode (3 : ℕ)) from rfl]
  simp only [BinaryNatEncoding.bitEncode_nat, List.append_assoc]

end Transducer

/-! ### Final reduction from SAT -/

private theorem reduceCol_range_three (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    refine ⟨_, _, rfl, (colGood_colSt φ).three_le, fun e he => ?_⟩
    exact (colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  · exact ⟨_, _, rfl, by omega, by decide⟩

/-- **SAT reduces to GRAPH K-COLORABILITY ON B₀-VPG GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string, including undecodable and malformed inputs.

Sources:
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT4] (not read; unverified), the problem
  restricted here.
- [A. Asinowski, E. Cohen, M. C. Golumbic, V. Limouzy, M. Lipshteyn, and M. Stern, *Vertex
  Intersection Graphs of Paths on a Grid*
  (Theorem 8, p. 143, and Figure 8, p. 144)][asinowski2012vpg],
  NP-hardness on $B_0$-VPG graphs for each $m \ge 3$, by a reduction from circle-graph coloring; the
  reduction from SAT through 3-COLOR with $m = 3$ and the bitstring encoding are derived here. -/
public theorem satDec_polyManyOneRed_graphColoringBZeroVPG :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphColoringBZeroVPGDec :=
  ⟨convF ∘ reduceCol, IsPolyTime.comp isPolyTime_reduceCol isPolyTime_convF, fun x => by
    rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
    obtain ⟨n, es, h, hn, hb⟩ := reduceCol_range_three x
    rw [h, convF_encodeE]
    exact (graphColoringBZeroVPGDec_target hn hb).symm⟩

end MetaMathlibExt.Complexity.NPComplete.GraphColoringBZeroVPG
