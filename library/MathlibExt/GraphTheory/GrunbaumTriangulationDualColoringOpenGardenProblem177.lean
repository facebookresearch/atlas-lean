/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases

/-!
# Grünbaum's conjecture on duals of triangulations

We refute Grünbaum's conjecture using the rotation system of Kochol's 74-vertex snark.
The rotation tables certify that its dual is a connected, simple, loopless triangulation.
A finite search over the colors on edges between processed and unprocessed triangles rules
out a proper three-edge-coloring of the snark.

Source: Open Problem Garden, Grunbaum's Conjecture (node 177; B. Grünbaum),
http://www.openproblemgarden.org/op/grunbaums_conjecture.

Counterexample: M. Kochol, *3-Regular Non 3-Edge-Colorable Graphs with Polyhedral Embeddings
in Orientable Surfaces*, Graph Drawing 2008, LNCS 5417 (2009), Fig. 6, p. 322.


## Attribution
Source: Open Problem Garden, Grunbaum's Conjecture (node 177; B. Grünbaum),
http://www.openproblemgarden.org/op/grunbaums_conjecture. UnsolvedMath record UM-00003314
(`OPG-177`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.GrunbaumTriangulationDualColoringOpenGardenProblem177Wanted

variable {D : Type}

/-- A simple loopless triangulation of a closed orientable surface, as an oriented combinatorial map
on the dart type `D`: `α` reverses each edge (a fixed-point-free involution), `σ` rotates the darts
around their common vertex, the surface is connected, every face (cycle of `φ = σ ∘ α`) is a
triangle, and the graph of vertices (cycles of `σ`) and edges (pairs `{d, α d}`) has no loops and no
multiple edges. The predicate does not require `D` to be finite; `grunbaumConjecture` adds
`[Fintype D]`. -/
def IsSimpleTriangulation (α σ : Equiv.Perm D) : Prop :=
  (∀ d, α (α d) = d) ∧ (∀ d, α d ≠ d) ∧
    (∀ d d' : D, ∃ τ ∈ Subgroup.closure ({α, σ} : Set (Equiv.Perm D)), τ d = d') ∧
    (∀ d, σ (α (σ (α (σ (α d))))) = d ∧ σ (α d) ≠ d) ∧
    (∀ (d : D) (k : ℕ), (σ ^ k) d ≠ α d) ∧
    ∀ d d' : D, (∃ k : ℕ, (σ ^ k) d = d') → (∃ k : ℕ, (σ ^ k) (α d) = α d') → d = d'

/-- The dual (cubic) graph, whose vertices are the faces and whose edges are the edges `{d, α d}`
(joining the faces on their two sides), is `3`-edge-colorable, tested on consecutive face darts:
there is a colouring `c` of the edges by `Fin 3` with `c (φ d) ≠ c d` for every dart `d`, where
`φ = σ ∘ α`. When every face is a triangle, as for `IsSimpleTriangulation`, this says that the three
edges around every face have distinct colours (a dual loop admits no such colouring); on faces of
other lengths that reading can fail, since the test compares consecutive darts only. -/
def DualThreeEdgeColorable (α σ : Equiv.Perm D) : Prop :=
  ∃ c : D → Fin 3, (∀ d, c (α d) = c d) ∧ ∀ d, c (σ (α d)) ≠ c d

/-- Grünbaum's conjecture: the dual of every simple loopless triangulation of a closed orientable
surface is `3`-edge-colorable. -/
def grunbaumConjecture : Prop :=
  ∀ (D : Type) [Fintype D] (α σ : Equiv.Perm D), IsSimpleTriangulation α σ →
    DualThreeEdgeColorable α σ

set_option maxRecDepth 8192

private abbrev Dart := Fin 222
private abbrev Vertex := Fin 74

-- Darts 3v, 3v+1, and 3v+2 leave vertex v in cyclic order in the embedded snark.
private def reverseDart (d : Dart) : Dart :=
  (#[27, 30, 183, 6, 32, 123, 3, 141, 9, 8, 33, 12, 11, 36, 15,
    14, 39, 18, 17, 153, 21, 20, 105, 78, 28, 216, 48, 0, 24, 99,
    1, 42, 4, 10, 144, 44, 13, 45, 156, 16, 108, 150, 31, 51, 35,
    37, 138, 106, 26, 192, 96, 43, 75, 139, 57, 84, 177, 54, 198, 60,
    59, 87, 63, 62, 90, 66, 65, 93, 69, 68, 210, 72, 71, 171, 159,
    52, 101, 102, 23, 110, 81, 80, 85, 189, 55, 82, 111, 61, 201, 113,
    64, 114, 213, 67, 174, 207, 50, 117, 100, 29, 98, 76, 77, 119, 120,
    22, 47, 125, 40, 126, 79, 86, 129, 89, 91, 195, 172, 97, 132, 103,
    104, 135, 162, 5, 147, 107, 109, 158, 165, 112, 168, 196, 118, 161, 136,
    121, 134, 219, 46, 53, 142, 7, 140, 145, 34, 143, 148, 124, 146, 151,
    41, 149, 154, 19, 152, 157, 38, 155, 127, 74, 176, 133, 122, 184, 186,
    128, 188, 169, 130, 167, 193, 73, 116, 179, 94, 180, 160, 56, 204, 173,
    175, 215, 218, 2, 163, 221, 164, 191, 166, 83, 194, 187, 49, 170, 190,
    115, 131, 199, 58, 197, 202, 88, 200, 205, 178, 203, 208, 95, 206, 211,
    70, 209, 214, 92, 212, 181, 25, 220, 182, 137, 217, 185] : Array Dart)[d.val]!

private theorem reverseDart_involutive : Function.Involutive reverseDart := by
  have h : ∀ d, reverseDart (reverseDart d) = d := by decide +kernel
  exact h

private def edgeFlip : Equiv.Perm Dart :=
  { toFun := reverseDart
    invFun := reverseDart
    left_inv := reverseDart_involutive
    right_inv := reverseDart_involutive }

private theorem edgeFlip_involutive (d : Dart) : edgeFlip (edgeFlip d) = d :=
  reverseDart_involutive d

private def nextDart (d : Dart) : Dart :=
  Fin.ofNat 222 (3 * (d.val / 3) + (d.val + 1) % 3)

private def prevDart (d : Dart) : Dart :=
  Fin.ofNat 222 (3 * (d.val / 3) + (d.val + 2) % 3)

private def faceTurn : Equiv.Perm Dart :=
  { toFun := nextDart
    invFun := prevDart
    left_inv := by
      have h : ∀ d, prevDart (nextDart d) = d := by decide +kernel
      exact h
    right_inv := by
      have h : ∀ d, nextDart (prevDart d) = d := by decide +kernel
      exact h }

private def vertexTurn : Equiv.Perm Dart := faceTurn * edgeFlip

private theorem vertexTurn_edgeFlip (d : Dart) :
    vertexTurn (edgeFlip d) = faceTurn d := by
  rw [vertexTurn, Equiv.Perm.mul_apply, edgeFlip_involutive]

-- Each label is constant along a vertex cycle of the triangulation.
private def vertexLabel (d : Dart) : Fin 29 :=
  (#[0, 1, 2, 3, 2, 4, 2, 3, 5, 2, 5, 6, 2, 6, 7, 2, 7, 8,
    2, 8, 9, 2, 9, 10, 11, 0, 12, 1, 0, 11, 2, 1, 4, 6, 5, 4,
    7, 6, 9, 8, 7, 10, 4, 1, 6, 9, 6, 3, 11, 12, 13, 6, 1, 14,
    15, 13, 16, 13, 15, 17, 13, 17, 18, 13, 18, 19, 13, 19, 20, 13, 20, 21,
    13, 21, 22, 14, 1, 23, 2, 10, 24, 2, 24, 13, 16, 13, 24, 18, 17, 16,
    19, 18, 21, 20, 19, 22, 11, 13, 23, 1, 11, 23, 14, 23, 25, 10, 9, 3,
    10, 7, 24, 16, 24, 18, 21, 18, 15, 23, 13, 25, 14, 25, 26, 3, 4, 10,
    24, 7, 14, 18, 24, 12, 25, 13, 27, 26, 25, 27, 3, 6, 14, 5, 3, 14,
    4, 5, 14, 10, 4, 14, 8, 10, 14, 9, 8, 14, 7, 9, 14, 13, 22, 27,
    14, 26, 2, 24, 14, 28, 12, 24, 28, 22, 21, 15, 22, 19, 27, 15, 16, 22,
    27, 19, 12, 0, 2, 26, 14, 2, 28, 2, 13, 28, 13, 12, 28, 15, 18, 12,
    17, 15, 12, 16, 17, 12, 22, 16, 12, 20, 22, 12, 21, 20, 12, 19, 21, 12,
    12, 0, 27, 26, 27, 0] : Array (Fin 29))[d.val]!

private theorem vertexLabel_turn : ∀ d, vertexLabel (vertexTurn d) = vertexLabel d := by
  decide +kernel

private theorem vertexLabel_pow (k : ℕ) (d : Dart) :
    vertexLabel ((vertexTurn ^ k) d) = vertexLabel d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, vertexLabel_turn, ih]

private def endpoints (d : Dart) : Fin 29 × Fin 29 :=
  (vertexLabel d, vertexLabel (edgeFlip d))

private theorem distinct_endpoints : ∀ d : Dart, (endpoints d).1 ≠ (endpoints d).2 := by
  decide +kernel

private def endpointCode (d : Dart) : ℕ :=
  29 * (endpoints d).1.val + (endpoints d).2.val

private def endpointCodes : List ℕ := (List.finRange 222).map endpointCode

private theorem endpointCodes_nodup : endpointCodes.Nodup := by
  decide +kernel

private theorem endpoints_injective (d e : Dart) (he : endpoints d = endpoints e) : d = e := by
  refine List.inj_on_of_nodup_map endpointCodes_nodup (List.mem_finRange d)
    (List.mem_finRange e) ?_
  exact congrArg (fun p : Fin 29 × Fin 29 => 29 * p.1.val + p.2.val) he

private abbrev rotationGroup : Subgroup (Equiv.Perm Dart) :=
  Subgroup.closure ({edgeFlip, vertexTurn} : Set (Equiv.Perm Dart))

-- The port of the parent edge toward vertex zero in a spanning tree of the dual.
private def parentPort (v : ℕ) : ℕ :=
  (#[0, 1, 0, 1, 0, 0, 2, 1, 0, 0, 0, 2, 1, 2, 0, 1, 0, 0, 1, 0, 2, 1, 1,
    1, 2, 1, 0, 2, 1, 2, 2, 1, 2, 0, 0, 2, 1, 1, 0, 0, 2, 0, 2, 1, 2, 2,
    1, 0, 0, 0, 1, 1, 2, 2, 1, 1, 2, 0, 1, 0, 2, 0, 0, 2, 0, 1, 1, 2, 2,
    0, 2, 2, 0, 2] : Array ℕ)[v]!

private def towardRoot (d : Dart) : Equiv.Perm Dart :=
  if d = 0 then 1 else
    if d.val % 3 = parentPort (d.val / 3) then edgeFlip else faceTurn

private theorem towardRoot_mem (d : Dart) : towardRoot d ∈ rotationGroup := by
  have hα : edgeFlip ∈ rotationGroup := Subgroup.subset_closure (by simp)
  have hσ : vertexTurn ∈ rotationGroup := Subgroup.subset_closure (by simp)
  have hφ : faceTurn ∈ rotationGroup := by
    have he : vertexTurn * edgeFlip = faceTurn := Equiv.ext vertexTurn_edgeFlip
    rw [← he]
    exact rotationGroup.mul_mem hσ hα
  unfold towardRoot
  split
  · exact rotationGroup.one_mem
  · split
    · exact hα
    · exact hφ

private def rootStep (d : Dart) : Dart := towardRoot d d

private theorem rootStep_iter (n : ℕ) (d : Dart) :
    ∃ τ ∈ rotationGroup, τ d = rootStep^[n] d := by
  induction n with
  | zero => exact ⟨1, rotationGroup.one_mem, rfl⟩
  | succ n ih =>
    obtain ⟨τ, ht, hd⟩ := ih
    refine ⟨towardRoot (τ d) * τ, rotationGroup.mul_mem (towardRoot_mem _) ht, ?_⟩
    rw [Equiv.Perm.mul_apply, hd, Function.iterate_succ_apply']
    rfl

private theorem rootStep_reaches_zero : ∀ d : Dart, rootStep^[24] d = 0 := by
  decide +kernel

private theorem dart_transitive (d e : Dart) : ∃ τ ∈ rotationGroup, τ d = e := by
  obtain ⟨τ, ht, hd⟩ := rootStep_iter 24 d
  obtain ⟨υ, hu, he⟩ := rootStep_iter 24 e
  refine ⟨υ⁻¹ * τ, rotationGroup.mul_mem (rotationGroup.inv_mem hu) ht, ?_⟩
  rw [Equiv.Perm.mul_apply, hd, rootStep_reaches_zero, ← rootStep_reaches_zero e, ← he]
  exact υ.symm_apply_apply e

private theorem face_triangle :
    ∀ d : Dart, faceTurn (faceTurn (faceTurn d)) = d ∧ faceTurn d ≠ d := by
  decide +kernel

private theorem simpleTriangulation : IsSimpleTriangulation edgeFlip vertexTurn := by
  refine ⟨edgeFlip_involutive, ?_, dart_transitive, ?_, ?_, ?_⟩
  · intro d h
    exact distinct_endpoints d (congrArg vertexLabel h.symm)
  · simpa only [vertexTurn_edgeFlip] using face_triangle
  · intro d k h
    exact distinct_endpoints d ((vertexLabel_pow k d).symm.trans (congrArg vertexLabel h))
  · rintro d e ⟨k, hk⟩ ⟨l, hl⟩
    exact endpoints_injective d e (Prod.ext
      ((vertexLabel_pow k d).symm.trans (congrArg vertexLabel hk))
      ((vertexLabel_pow l (edgeFlip d)).symm.trans (congrArg vertexLabel hl)))

private def dartAt (v : Vertex) (i : Fin 3) : Dart := Fin.ofNat 222 (3 * v.val + i.val)

private theorem faceTurn_dartAt : ∀ (v : Vertex) (i : Fin 3),
    faceTurn (dartAt v i) = dartAt v (i + 1) := by
  decide +kernel

private def edgeAt (d : Dart) : Dart := min d (edgeFlip d)

private abbrev Color := Fin 3
private abbrev Row := List (Dart × Color)

private def colorTriples : List (Color × Color × Color) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

private theorem mem_colorTriples : ∀ a b c : Color,
    a ≠ b → b ≠ c → c ≠ a → (a, b, c) ∈ colorTriples := by decide

private def starRows (v : Vertex) : List Row :=
  colorTriples.map fun (a, b, c) =>
    [(edgeAt (dartAt v 0), a), (edgeAt (dartAt v 1), b), (edgeAt (dartAt v 2), c)]

private def Consistent (c : Dart → Color) (r : Row) : Prop :=
  ∀ p ∈ r, c p.1 = p.2

private def agrees (r s : Row) : Bool :=
  s.all fun x => r.all fun y => x.1 != y.1 || x.2 == y.2

-- Once a star meets a previously seen edge, both ends have been checked.
private def advance (r s : Row) : Row :=
  r.filter (fun x => !(s.any fun y => y.1 == x.1)) ++
    s.filter (fun x => !(r.any fun y => y.1 == x.1))

private theorem agrees_of_consistent {c : Dart → Color} {r s : Row}
    (hr : Consistent c r) (hs : Consistent c s) : agrees r s = true := by
  simp only [agrees, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  intro x hx y hy
  by_cases h : x.1 = y.1
  · exact Or.inr ((hs x hx).symm.trans ((congrArg c h).trans (hr y hy)))
  · exact Or.inl h

private theorem advance_consistent {c : Dart → Color} {r s : Row}
    (hr : Consistent c r) (hs : Consistent c s) : Consistent c (advance r s) := by
  intro p hp
  simp only [advance, List.mem_append, List.mem_filter] at hp
  exact hp.elim (fun h => hr p h.1) (fun h => hs p h.1)

private def rowColor (r : Row) (i : ℕ) : Color := (r[i]?.map Prod.snd).getD 0

private def rowPermutation (r : Row) : Equiv.Perm Color :=
  let first := rowColor r 0
  let p := Equiv.swap first 0
  match r.find? (fun x => x.2 != first) with
  | none => p
  | some x => p.trans (Equiv.swap (p x.2) 1)

-- Relabel the first color to zero and the next distinct color to one.
private def normalizeRow (r : Row) : Row :=
  r.map fun (d, i) => (d, rowPermutation r i)

private theorem normalize_consistent {c : Dart → Color} {r : Row} (hr : Consistent c r) :
    Consistent (fun d => rowPermutation r (c d)) (normalizeRow r) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact congrArg (rowPermutation r) (hr q hq)

-- Partition by colors before removing duplicates to keep the comparisons local.
private def dedupRows : ℕ → List Row → List Row
  | 0, rs => rs.eraseDups
  | _ + 1, [] => []
  | _ + 1, [r] => [r]
  | k + 1, r :: s :: rs => (List.finRange 3).flatMap fun i =>
      dedupRows k ((r :: s :: rs).filter fun t => rowColor t k == i)

private theorem mem_dedupRows (k : ℕ) {r : Row} {rs : List Row} (h : r ∈ rs) :
    r ∈ dedupRows k rs := by
  induction k generalizing rs with
  | zero => exact List.mem_eraseDups.mpr h
  | succ k ih =>
    cases rs with
    | nil => exact h
    | cons x xs =>
      cases xs with
      | nil => exact h
      | cons y ys =>
        apply List.mem_flatMap.mpr
        refine ⟨rowColor r k, List.mem_finRange _, ih ?_⟩
        exact List.mem_filter.mpr ⟨h, beq_self_eq_true _⟩

private def stepRows (rs : List Row) (v : Vertex) : List Row :=
  let next := rs.flatMap fun r =>
    ((starRows v).filter (agrees r)).map (fun s => normalizeRow (advance r s))
  dedupRows 10 next

private def HasRow (c : Dart → Color) (rs : List Row) : Prop :=
  ∃ r ∈ rs, ∃ π : Equiv.Perm Color, Consistent (fun d => π (c d)) r

private theorem stepRows_contains {c : Dart → Color} {rs : List Row} {v : Vertex} {r s : Row}
    {π : Equiv.Perm Color} (hr : r ∈ rs) (hs : s ∈ starRows v)
    (hcr : Consistent (fun d => π (c d)) r) (hcs : Consistent (fun d => π (c d)) s) :
    HasRow c (stepRows rs v) := by
  refine ⟨normalizeRow (advance r s), ?_, π.trans (rowPermutation (advance r s)),
    normalize_consistent (advance_consistent hcr hcs)⟩
  unfold stepRows
  apply mem_dedupRows
  exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr
    ⟨s, List.mem_filter.mpr ⟨hs, agrees_of_consistent hcr hcs⟩, rfl⟩⟩

private theorem fold_contains {c : Dart → Color}
    (hstars : ∀ (π : Equiv.Perm Color) v, ∃ s ∈ starRows v, Consistent (fun d => π (c d)) s)
    (vs : List Vertex) (rs : List Row) (h : HasRow c rs) :
    HasRow c (vs.foldl stepRows rs) := by
  induction vs generalizing rs with
  | nil => exact h
  | cons v vs ih =>
    obtain ⟨r, hr, π, hcr⟩ := h
    obtain ⟨s, hs, hcs⟩ := hstars π v
    exact ih _ (stepRows_contains hr hs hcr hcs)

-- Consecutive blocks of triangles in the order used by the coloring search.
private def blockVertices (i : ℕ) : List Vertex :=
  (#[[21, 30, 22, 23, 70, 71, 69, 31, 60],
    [58, 24, 53, 38, 57, 59, 68, 65, 67],
    [66, 19, 20, 18, 29, 37, 28, 43, 72],
    [73, 44, 45, 39, 40, 34, 61],
    [54, 32, 25, 33, 8],
    [9, 16, 0, 64, 56, 62],
    [63, 55, 27, 26, 42, 36, 7, 13, 5],
    [6, 51, 50, 52, 12, 4, 15, 35, 49, 41],
    [10, 1, 17, 46, 14, 2, 47, 3, 48, 11]] : Array (List Vertex))[i]!

-- Each checkpoint gives the exposed edges and the possible rows as base-three color codes.
private def checkpoint (i : ℕ) : List Row :=
  let (edges, codes) := (#[([],
      [0]),
    ([62, 91, 71, 206, 94, 175, 182],
      [309, 387, 417, 495, 561, 567, 579, 597, 705, 711, 795, 873,
        903, 1251, 1305, 1323, 1467, 1533, 1539, 1551, 1569, 1677, 1683, 1737,
        1791, 1809]),
    ([62, 182, 133, 56, 131, 197, 88, 200],
      [810, 822, 840, 846, 912, 948, 954, 972, 984, 1002, 1008, 1236,
        1272, 1278, 1560, 1602, 1632, 1650, 1656, 1722, 1764, 1866, 1872, 1956,
        1974, 1980, 2028, 2034, 2268, 2280, 2298, 2304, 2370, 2406, 2412, 2430,
        2442, 2460, 2466, 2694, 2730, 2736, 3774, 3792, 3810, 3816, 3846, 3882,
        3936, 3954, 4080, 4086, 4134, 4140, 4170, 4206, 4242, 4248, 4476, 4518,
        4548, 4566, 4572, 4638, 4680, 4782, 4788, 4872, 4890, 4896, 4944, 4950,
        5232, 5250, 5268, 5274, 5304, 5340, 5394, 5412, 5538, 5544, 5592, 5598,
        5628, 5664, 5700, 5706]),
    ([133, 82, 130, 25, 217],
      [57, 63, 165, 171]),
    ([82, 130, 25, 97, 122, 77, 2, 163],
      [804, 912, 1128, 1182, 1452, 1524, 1560, 1758, 1830, 1866, 1902, 1974,
        2028, 2154, 2172, 2262, 2370, 2586, 2640, 2910, 3666, 3792, 3810, 3846,
        3936, 4026, 4170, 4224, 4314, 4350, 4440, 4476, 4674, 4746, 4782, 4818,
        4890, 4944, 5070, 5088, 5124, 5250, 5268, 5304, 5394, 5484, 5628, 5682,
        5772, 5808]),
    ([82, 130, 2, 164, 50, 52, 29, 24, 26],
      [2235, 2253, 2289, 2487, 2595, 2631, 2667, 2757, 2793, 2829, 3063, 3081,
        3117, 3153, 3207, 3261, 3297, 3405, 3441, 3477, 3729, 3765, 3855, 3891,
        3927, 4071, 4197, 4269, 4413, 4449, 4467, 4629, 4647, 4881, 5313, 5385,
        5421, 5439, 5457, 5529, 5637, 5961, 6033, 6069, 6123, 6249, 6411, 6429,
        6501, 6609, 6627, 6663, 6861, 6969, 7005, 7041, 7131, 7167, 7203, 7437,
        7455, 7491, 7527, 7581, 7635, 7671, 7779, 7815, 7851, 8103, 8139, 8229,
        8265, 8301, 8445, 8571, 8643, 10947, 10965, 11019, 11091, 11145, 11361, 11523,
        11757, 11775, 11937, 11991, 12063, 12279, 12495, 12585, 12657, 12801, 12873, 12891,
        12909, 13089, 13161, 13197, 13215, 13377, 13395, 13629, 14061, 14133, 14169, 14187,
        14205, 14277, 14385, 14709, 14781, 14817, 14871, 14997, 15159, 15177, 15249, 15321,
        15339, 15393, 15465, 15519, 15735, 15897, 16131, 16149, 16311, 16365, 16437, 16653,
        16869, 16959, 17031, 17175, 17247, 17265, 17283, 17463]),
    ([82, 52, 1, 190, 167, 187, 166],
      [309, 381, 387, 489, 495, 513, 525, 705, 711, 795, 867, 873,
        1227, 1245, 1251, 1323, 1335, 1371, 1425, 1443, 1461, 1467, 1485, 1497,
        1677, 1683, 1701, 1713, 1731, 1737, 1809, 1821, 1857, 1911, 1929]),
    ([52, 1, 127, 20, 22, 41, 14, 17],
      [756, 810, 1008, 1062, 1602, 1656, 1980, 2034, 2214, 2268, 2466, 2520,
        4032, 4086, 4158, 4212, 4518, 4572, 4896, 4950, 5490, 5544, 5616, 5670]),
    ([52, 1, 11, 46, 146, 5],
      [90, 108, 252, 270, 468, 630]),
    ([],
      [])]
      : Array (List Dart × List ℕ))[i]!
  codes.map fun code => edges.zipIdx |>.map fun (d, k) => (d, Fin.ofNat 3 (code / 3 ^ k))

set_option maxHeartbeats 0 in
-- Each block rechecks its coloring table by kernel reduction.
private theorem checkpoint_verified (i : Fin 9) :
    (blockVertices i.val).foldl stepRows (checkpoint i.val) = checkpoint (i.val + 1) := by
  fin_cases i <;> decide +kernel

private theorem dualNotColorable : ¬ DualThreeEdgeColorable edgeFlip vertexTurn := by
  rintro ⟨c, hflip, hturn⟩
  have hφ (d : Dart) : c (faceTurn d) ≠ c d := by
    simpa only [vertexTurn_edgeFlip] using hturn d
  have hpaint (d : Dart) : c (edgeAt d) = c d := by
    unfold edgeAt
    by_cases h : d ≤ edgeFlip d
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h), hflip]
  have hstars (π : Equiv.Perm Color) (v : Vertex) :
      ∃ s ∈ starRows v, Consistent (fun d => π (c d)) s := by
    have h (i : Fin 3) := π.injective.ne (hφ (dartAt v i))
    simp only [faceTurn_dartAt] at h
    have hm := mem_colorTriples _ _ _ (h 0).symm (h 1).symm (h 2).symm
    refine ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, ?_⟩
    simp only [Consistent, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl) <;> exact congrArg π (hpaint _)
  have hvalid (n : ℕ) (hn : n ≤ 9) : HasRow c (checkpoint n) := by
    induction n with
    | zero => exact ⟨[], by decide, 1, by simp [Consistent]⟩
    | succ n ih =>
      have hblock := checkpoint_verified ⟨n, hn⟩
      change (blockVertices n).foldl stepRows (checkpoint n) = checkpoint (n + 1) at hblock
      rw [← hblock]
      exact fold_contains hstars _ _ (ih (Nat.le_of_lt hn))
  obtain ⟨r, hr, _⟩ := hvalid 9 (by decide)
  exact List.not_mem_nil hr

/--
Resolved false: Kochol constructs, on every orientable surface of genus at least `5`, infinitely
many `3`-regular graphs that are not `3`-edge-colorable and have a polyhedral embedding (its dual is
a simple graph). The dual of such an embedding is a simple loopless triangulation whose dual is the
snark itself, so it is a counterexample. Source: Open Problem Garden, Grunbaum's Conjecture (node
177; B. Grünbaum), http://www.openproblemgarden.org/op/grunbaums_conjecture; resolution: M. Kochol,
Polyhedral embeddings of snarks in orientable surfaces, Proc. Amer. Math. Soc. 137 (2009),
1613-1619, abstract: an embedding of a 3-regular graph is polyhedral if its dual is a simple graph;
negative solution to the conjecture that every 3-regular graph with a polyhedral embedding in an
orientable surface is 3-edge-colorable: for each orientable surface of genus at least 5 there are
infinitely many 3-regular non-3-edge-colorable graphs with a polyhedral embedding in the surface,
https://doi.org/10.1090/S0002-9939-08-09698-6.
-/
public theorem grunbaumConjecture_refuted : ¬ grunbaumConjecture
    := by
  intro h
  exact dualNotColorable (h Dart edgeFlip vertexTurn simpleTriangulation)

end MathlibExt.GraphTheory.GrunbaumTriangulationDualColoringOpenGardenProblem177Wanted
