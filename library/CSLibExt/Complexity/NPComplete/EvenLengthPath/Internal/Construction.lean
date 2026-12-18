/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EvenLengthPathDefs
public import CSLibExt.Computability.Complexity.Karp.ColorComplete
import Mathlib.Tactic.FinCases

/-!
# Construction and soundness for the directed EVEN LENGTH PATH hardness reduction

Internal construction module for `CSLibExt.Complexity.NPComplete.EvenLengthPathHardness`.
Defines the binary vertex identifiers, bipartite bipartition, switch-grid arc templates,
well-formedness, parity-bridge splitting, switch lemma (analogue of Fortune, Hopcroft, and
Wyllie 1978, Cornell TR 78-342, Lemma 2, p. 6), and backward soundness (`colProper_of_feasible`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.EvenLengthPath.Internal

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp

/-! ### Vertex tags, binary vertex identifiers, and bipartition colors -/

-- Structural roles of vertices in the bipartite switch-grid graph.
public inductive VTag : Type
  | W | X | Y | Z
  | vhub | ehub
  | ghub (c : Fin 3)
  | mid (c : Fin 3)
  | emid (a : Fin 3)
  | swB | swC | swA
  | swU (side : Bool)
  | swW (side : Bool)
  | swZ (side : Bool)
  | swV (side : Bool)
  deriving DecidableEq

-- Numerical code in `Fin 26` for each vertex tag.
@[expose] public def VTag.idx : VTag → Fin 26
  | .W => 0 | .X => 1 | .Y => 2 | .Z => 3
  | .vhub => 4 | .ehub => 5
  | .ghub 0 => 6 | .ghub 1 => 7 | .ghub 2 => 8
  | .mid 0 => 9 | .mid 1 => 10 | .mid 2 => 11
  | .emid 0 => 12 | .emid 1 => 13 | .emid 2 => 14
  | .swB => 15 | .swC => 16 | .swA => 17
  | .swU false => 18 | .swU true => 19
  | .swW false => 20 | .swW true => 21
  | .swZ false => 22 | .swZ true => 23
  | .swV false => 24 | .swV true => 25

private theorem VTag.idx_inj : Function.Injective VTag.idx := by
  intro t₁ t₂ h
  cases t₁ with
  | ghub c₁ | mid c₁ | emid c₁ =>
    fin_cases c₁ <;> cases t₂ with
    | ghub c₂ | mid c₂ | emid c₂ => fin_cases c₂ <;> simp_all [VTag.idx]
    | swU b₂ | swW b₂ | swZ b₂ | swV b₂ => cases b₂ <;> simp_all [VTag.idx]
    | _ => simp_all [VTag.idx]
  | swU b₁ | swW b₁ | swZ b₁ | swV b₁ =>
    cases b₁ <;> cases t₂ with
    | ghub c₂ | mid c₂ | emid c₂ => fin_cases c₂ <;> simp_all [VTag.idx]
    | swU b₂ | swW b₂ | swZ b₂ | swV b₂ => cases b₂ <;> simp_all [VTag.idx]
    | _ => simp_all [VTag.idx]
  | _ =>
    cases t₂ with
    | ghub c₂ | mid c₂ | emid c₂ => fin_cases c₂ <;> simp_all [VTag.idx]
    | swU b₂ | swW b₂ | swZ b₂ | swV b₂ => cases b₂ <;> simp_all [VTag.idx]
    | _ => simp_all [VTag.idx]

-- Five-bit LSB-first code of a vertex tag.
@[expose] public def tagBits (t : VTag) : List Bool :=
  let k := t.idx.val
  [k % 2 == 1, (k / 2) % 2 == 1, (k / 4) % 2 == 1, (k / 8) % 2 == 1, (k / 16) % 2 == 1]

private theorem tagBits_length (t : VTag) : (tagBits t).length = 5 := rfl

private theorem tagBits_inj : Function.Injective tagBits := by
  intro t₁ t₂ h
  apply VTag.idx_inj
  have hfin : ∀ x y : Fin 26,
      [x.val % 2 == 1, (x.val / 2) % 2 == 1, (x.val / 4) % 2 == 1,
        (x.val / 8) % 2 == 1, (x.val / 16) % 2 == 1] =
      [y.val % 2 == 1, (y.val / 2) % 2 == 1, (y.val / 4) % 2 == 1,
        (y.val / 8) % 2 == 1, (y.val / 16) % 2 == 1] → x = y := by
    decide
  exact hfin t₁.idx t₂.idx h

-- Canonical binary bit representation of vertex `(t, a, b)`. It always ends in `true`, so it is
-- the exact `Computability.encodeNat` code of `vid t a b`.
@[expose] public def vidBits (t : VTag) (a b : ℕ) : List Bool :=
  tagBits t ++ List.replicate a false ++ [true] ++ List.replicate b false ++ [true]

private theorem vidBits_length (t : VTag) (a b : ℕ) :
    (vidBits t a b).length = a + b + 7 := by
  simp [vidBits, tagBits_length]
  omega

-- Natural-number identifier of vertex `(t, a, b)`.
public def vid (t : VTag) (a b : ℕ) : ℕ :=
  Computability.decodeNat (vidBits t a b)

private theorem encodeNat_decodeNat_append_true (s : List Bool) :
    Computability.encodeNat (Computability.decodeNat (s ++ [true])) = s ++ [true] := by
  rw [Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff]
  right
  simp

public theorem bitEncode_vid (t : VTag) (a b : ℕ) :
    bitEncode (vid t a b) = vidBits t a b := by
  change Computability.encodeNat (Computability.decodeNat (vidBits t a b)) = vidBits t a b
  simpa [vidBits, List.append_assoc] using
    encodeNat_decodeNat_append_true (tagBits t ++ List.replicate a false ++ [true] ++
      List.replicate b false)

private theorem replicate_false_true_inj {a₁ a₂ : ℕ} {r₁ r₂ : List Bool}
    (h : List.replicate a₁ false ++ true :: r₁ = List.replicate a₂ false ++ true :: r₂) :
    a₁ = a₂ ∧ r₁ = r₂ := by
  induction a₁ generalizing a₂ with
  | zero =>
    cases a₂ with
    | zero => simpa using h
    | succ a₂ => simp [List.replicate_succ] at h
  | succ a₁ ih =>
    cases a₂ with
    | zero => simp [List.replicate_succ] at h
    | succ a₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

public theorem vid_inj {t₁ t₂ : VTag} {a₁ a₂ b₁ b₂ : ℕ}
    (h : vid t₁ a₁ b₁ = vid t₂ a₂ b₂) : t₁ = t₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hb := congrArg bitEncode h
  rw [bitEncode_vid, bitEncode_vid] at hb
  have ht : tagBits t₁ = tagBits t₂ := by
    have htake := congrArg (List.take 5) hb
    simp only [vidBits, List.append_assoc] at htake
    rwa [List.take_left' (tagBits_length t₁), List.take_left' (tagBits_length t₂)] at htake
  obtain rfl := tagBits_inj ht
  have hdrop := congrArg (List.drop 5) hb
  simp only [vidBits, List.append_assoc] at hdrop
  rw [List.drop_left' (tagBits_length t₁), List.drop_left' (tagBits_length t₁)] at hdrop
  simp only [List.cons_append] at hdrop
  obtain ⟨rfl, hr⟩ := replicate_false_true_inj hdrop
  obtain ⟨rfl, _⟩ := replicate_false_true_inj hr
  exact ⟨rfl, rfl, rfl⟩

private theorem vid_lt_two_pow (t : VTag) (a b : ℕ) :
    vid t a b < 2 ^ (a + b + 7) := by
  have hsz : (vid t a b).size = a + b + 7 := by
    rw [← MetaMathlibExt.BinaryNatEncoding.length_bitEncode, bitEncode_vid, vidBits_length]
  rw [← hsz]
  exact Nat.size_le.mp le_rfl

attribute [irreducible] vid

-- Bipartition color of each vertex tag (`false` = 0, `true` = 1). Every arc in the graph flips
-- this color except the unique bridge arc `X → Y`.
private def tagColor : VTag → Bool
  | .W => true
  | .X => false
  | .Y => false
  | .Z => false
  | .vhub => false
  | .ehub => true
  | .ghub _ => true
  | .mid _ => false
  | .emid _ => false
  | .swB => true
  | .swC => false
  | .swA => true
  | .swU _ => true
  | .swW _ => false
  | .swZ _ => true
  | .swV _ => false

-- Bipartition color lifted to all natural-number vertex identifiers.
private noncomputable def colorOf (v : ℕ) : Bool := by
  classical
  exact if h : ∃ t a b, vid t a b = v then tagColor h.choose else false

private theorem colorOf_vid (t : VTag) (a b : ℕ) : colorOf (vid t a b) = tagColor t := by
  classical
  have hex : ∃ t' a' b', vid t' a' b' = vid t a b := ⟨t, a, b, rfl⟩
  simp only [colorOf, dite_eq_left hex]
  obtain ⟨_, _, hv⟩ := hex.choose_spec
  exact congrArg tagColor (vid_inj hv).1

/-! ### Grid cells and arc templates -/

-- The six Boolean flags attached to cell `(u, j)` in the edge-by-vertex grid.
public structure GridFlags where
  firstEdge : Bool
  lastEdge : Bool
  firstVert : Bool
  lastVert : Bool
  isU : Bool
  isV : Bool
  deriving DecidableEq

-- One cell `(u, j)` of the grid, carrying its six flags.
public structure GridCell where
  u : ℕ
  j : ℕ
  flags : GridFlags
  deriving DecidableEq

-- The `n` cells emitted for edge `j` with endpoints `(u_j, v_j)`.
@[expose] public def edgeCells (n m j u_j v_j : ℕ) : List GridCell :=
  (List.range n).map fun u =>
    { u := u, j := j, flags :=
        { firstEdge := decide (j = 0)
          lastEdge := decide (j + 1 = m)
          firstVert := decide (u = 0)
          lastVert := decide (u + 1 = n)
          isU := decide (u = u_j)
          isV := decide (u = v_j) } }

-- All `m * n` grid cells for a graph `(n, es)`.
@[expose] public def allCells (n : ℕ) (es : List (ℕ × ℕ)) : List GridCell :=
  (List.range es.length).flatMap fun j =>
    let e := es.getD j (0, 0)
    edgeCells n es.length j e.1 e.2

-- Filter condition determining which grid cells trigger a template.
public inductive Guard : Type
  | all
  | firstEdge
  | lastEdge
  | firstVert
  | firstVertNotLastE
  | firstEdgeFirstVert
  | lastEdgeFirstVert
  | firstEdgeLastVert
  | isU
  | isV
  | bypass
  deriving DecidableEq

@[expose] public def Guard.matches : Guard → GridFlags → Bool
  | .all, _ => true
  | .firstEdge, f => f.firstEdge
  | .lastEdge, f => f.lastEdge
  | .firstVert, f => f.firstVert
  | .firstVertNotLastE, f => f.firstVert && !f.lastEdge
  | .firstEdgeFirstVert, f => f.firstEdge && f.firstVert
  | .lastEdgeFirstVert, f => f.lastEdge && f.firstVert
  | .firstEdgeLastVert, f => f.firstEdge && f.lastVert
  | .isU, f => f.isU && !f.isV
  | .isV, f => !f.isU && f.isV
  | .bypass, f => !f.isU && !f.isV

-- Coordinate expression evaluated against either `u` (for `a`) or `j` (for `b`).
public inductive Coord : Type
  | const (k : ℕ)
  | var
  | varSucc
  deriving DecidableEq

@[expose] public def Coord.eval : Coord → ℕ → ℕ
  | .const k, _ => k
  | .var, x => x
  | .varSucc, x => x + 1

-- One uniform arc template instantiated over matching grid cells.
public structure Template where
  guard : Guard
  t₁ : VTag
  a₁ : Coord
  b₁ : Coord
  t₂ : VTag
  a₂ : Coord
  b₂ : Coord
  deriving DecidableEq

@[expose] public def Template.eval (τ : Template) (u j : ℕ) : ℕ × ℕ :=
  (vid τ.t₁ (τ.a₁.eval u) (τ.b₁.eval j), vid τ.t₂ (τ.a₂.eval u) (τ.b₂.eval j))

-- The 17 templates of switch `sub ∈ {0, ..., 8}` within edge `j`.
@[expose] public def switchTemplates (sub : ℕ) : List Template :=
  let nextSub : ℕ := if sub < 8 then sub + 1 else 0
  let nextJ : Coord := if sub < 8 then .var else .varSucc
  let acTemplate : Template :=
    if sub < 8 then
      ⟨.firstVert, .swA, .const (sub + 1), .var, .swC, .const sub, .var⟩
    else
      ⟨.firstVertNotLastE, .swA, .const 0, .varSucc, .swC, .const 8, .var⟩
  [ ⟨.firstVert, .swC, .const sub, .var, .swU false, .const sub, .var⟩,
    ⟨.firstVert, .swC, .const sub, .var, .swU true, .const sub, .var⟩,
    ⟨.firstVert, .swU false, .const sub, .var, .swW false, .const sub, .var⟩,
    ⟨.firstVert, .swU true, .const sub, .var, .swW true, .const sub, .var⟩,
    ⟨.firstVert, .swW false, .const sub, .var, .swA, .const sub, .var⟩,
    ⟨.firstVert, .swW true, .const sub, .var, .swA, .const sub, .var⟩,
    ⟨.firstVert, .swB, .const sub, .var, .swW false, .const sub, .var⟩,
    ⟨.firstVert, .swB, .const sub, .var, .swW true, .const sub, .var⟩,
    ⟨.firstVert, .swW false, .const sub, .var, .swZ false, .const sub, .var⟩,
    ⟨.firstVert, .swW true, .const sub, .var, .swZ true, .const sub, .var⟩,
    ⟨.firstVert, .swZ false, .const sub, .var, .swV true, .const sub, .var⟩,
    ⟨.firstVert, .swZ true, .const sub, .var, .swV false, .const sub, .var⟩,
    ⟨.firstVert, .swV false, .const sub, .var, .swU false, .const sub, .var⟩,
    ⟨.firstVert, .swV true, .const sub, .var, .swU true, .const sub, .var⟩,
    ⟨.firstVert, .swV false, .const sub, .var, .swB, .const nextSub, nextJ⟩,
    ⟨.firstVert, .swV true, .const sub, .var, .swB, .const nextSub, nextJ⟩,
    acTemplate ]

-- The 5 templates of edge branch `a : Fin 3` connecting `ehub j` to `ehub (j + 1)` via
-- Channel 1 (`side = true`) of switches `3a, 3a + 1, 3a + 2`.
@[expose] public def edgeBranchTemplates (a : Fin 3) : List Template :=
  let s0 := 3 * a.val
  let s1 := 3 * a.val + 1
  let s2 := 3 * a.val + 2
  [ ⟨.firstVert, .ehub, .const 0, .var, .swV true, .const s0, .var⟩,
    ⟨.firstVert, .swU true, .const s0, .var, .swV true, .const s1, .var⟩,
    ⟨.firstVert, .swU true, .const s1, .var, .swV true, .const s2, .var⟩,
    ⟨.firstVert, .swU true, .const s2, .var, .emid a, .const 0, .var⟩,
    ⟨.firstVert, .emid a, .const 0, .var, .ehub, .const 0, .varSucc⟩ ]

-- Base templates (boundary, vertex hubs, midpoints, grid roles) outside switches and edge
-- branches.
@[expose] public def baseTemplates : List Template :=
  -- Boundary and parity-bridge arcs (7 templates)
  [ ⟨.firstEdgeFirstVert, .swA, .const 0, .const 0, .X, .const 0, .const 0⟩,
    ⟨.firstEdgeFirstVert, .X, .const 0, .const 0, .Y, .const 0, .const 0⟩,
    ⟨.firstEdgeFirstVert, .Y, .const 0, .const 0, .swB, .const 0, .const 0⟩,
    ⟨.lastEdgeFirstVert, .W, .const 0, .const 0, .swC, .const 8, .var⟩,
    ⟨.lastEdgeFirstVert, .swB, .const 0, .varSucc, .vhub, .const 0, .const 0⟩,
    ⟨.firstEdgeLastVert, .vhub, .varSucc, .const 0, .ehub, .const 0, .const 0⟩,
    ⟨.lastEdgeFirstVert, .ehub, .const 0, .varSucc, .Z, .const 0, .const 0⟩,
    -- Vertex hub entry and exit arcs (6 templates)
    ⟨.firstEdge, .vhub, .var, .const 0, .ghub 0, .var, .const 0⟩,
    ⟨.firstEdge, .vhub, .var, .const 0, .ghub 1, .var, .const 0⟩,
    ⟨.firstEdge, .vhub, .var, .const 0, .ghub 2, .var, .const 0⟩,
    ⟨.lastEdge, .ghub 0, .var, .varSucc, .vhub, .varSucc, .const 0⟩,
    ⟨.lastEdge, .ghub 1, .var, .varSucc, .vhub, .varSucc, .const 0⟩,
    ⟨.lastEdge, .ghub 2, .var, .varSucc, .vhub, .varSucc, .const 0⟩,
    -- Midpoint exit arcs, present for every `(u, j)` (3 templates)
    ⟨.all, .mid 0, .var, .var, .ghub 0, .var, .varSucc⟩,
    ⟨.all, .mid 1, .var, .var, .ghub 1, .var, .varSucc⟩,
    ⟨.all, .mid 2, .var, .var, .ghub 2, .var, .varSucc⟩,
    -- Bypass arcs when `u ≠ u_j` and `u ≠ v_j` (3 templates)
    ⟨.bypass, .ghub 0, .var, .var, .mid 0, .var, .var⟩,
    ⟨.bypass, .ghub 1, .var, .var, .mid 1, .var, .var⟩,
    ⟨.bypass, .ghub 2, .var, .var, .mid 2, .var, .var⟩,
    -- Left endpoint (`u = u_j`): Channel 0 of switches `(4, 6)`, `(0, 7)`, `(1, 3)` (9 templates)
    ⟨.isU, .ghub 0, .var, .var, .swV false, .const 4, .var⟩,
    ⟨.isU, .swU false, .const 4, .var, .swV false, .const 6, .var⟩,
    ⟨.isU, .swU false, .const 6, .var, .mid 0, .var, .var⟩,
    ⟨.isU, .ghub 1, .var, .var, .swV false, .const 0, .var⟩,
    ⟨.isU, .swU false, .const 0, .var, .swV false, .const 7, .var⟩,
    ⟨.isU, .swU false, .const 7, .var, .mid 1, .var, .var⟩,
    ⟨.isU, .ghub 2, .var, .var, .swV false, .const 1, .var⟩,
    ⟨.isU, .swU false, .const 1, .var, .swV false, .const 3, .var⟩,
    ⟨.isU, .swU false, .const 3, .var, .mid 2, .var, .var⟩,
    -- Right endpoint (`u = v_j`): Channel 0 of switches `2`, `5`, `8` (6 templates)
    ⟨.isV, .ghub 0, .var, .var, .swV false, .const 2, .var⟩,
    ⟨.isV, .swU false, .const 2, .var, .mid 0, .var, .var⟩,
    ⟨.isV, .ghub 1, .var, .var, .swV false, .const 5, .var⟩,
    ⟨.isV, .swU false, .const 5, .var, .mid 1, .var, .var⟩,
    ⟨.isV, .ghub 2, .var, .var, .swV false, .const 8, .var⟩,
    ⟨.isV, .swU false, .const 8, .var, .mid 2, .var, .var⟩ ]

-- The complete finite list of arc templates generating the bipartite switch-grid graph.
@[expose] public def allTemplates : List Template :=
  baseTemplates ++
  ((List.range 9).flatMap switchTemplates) ++
  edgeBranchTemplates 0 ++ edgeBranchTemplates 1 ++ edgeBranchTemplates 2

-- Arcs generated by a single template across all cells of `(n, es)`.
@[expose] public def templateArcs (τ : Template) (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((allCells n es).filter fun c => τ.guard.matches c.flags).map fun c => τ.eval c.u c.j

-- Full arc list of the bipartite switch-grid graph for `(n, es)`.
@[expose] public def allArcs (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  allTemplates.flatMap fun τ => templateArcs τ n es

-- Vertex-count upper bound `2 ^ (|encodeE n es| + 24)`.
@[expose] public def boundN (n : ℕ) (es : List (ℕ × ℕ)) : ℕ :=
  2 ^ ((encodeE n es).length + 24)

-- The EVEN LENGTH PATH instance built from a 3-COLOR graph `(n, es)`.
@[expose] public def evenInstance (n : ℕ) (es : List (ℕ × ℕ)) : EvenLengthPathInstance :=
  (boundN n es, allArcs n es, vid .W 0 0, vid .Z 0 0)

/-! ### Well-formedness and bipartition properties -/

-- Decidable check that two templates can never emit the same arc.
private def templatesDisjoint (τ₁ τ₂ : Template) : Bool :=
  τ₁.t₁ != τ₂.t₁ || τ₁.t₂ != τ₂.t₂ ||
    (match τ₁.a₁, τ₂.a₁ with
      | .const k₁, .const k₂ => k₁ != k₂
      | _, _ => false) ||
    (match τ₁.a₂, τ₂.a₂ with
      | .const k₁, .const k₂ => k₁ != k₂
      | _, _ => false)

-- Decidable check that a template's constant coordinates are at most `8`, its endpoints have
-- distinct tags, and it either flips `tagColor` or is the unique bridge `X → Y`.
private def coordOk : Coord → Bool
  | .const k => k ≤ 8
  | _ => true

private def templateOk (τ : Template) : Bool :=
  coordOk τ.a₁ && coordOk τ.b₁ && coordOk τ.a₂ && coordOk τ.b₂ &&
    (τ.t₁ != τ.t₂) &&
    ((tagColor τ.t₁ != tagColor τ.t₂) ||
      (τ.t₁ == .X && τ.t₂ == .Y && τ.a₁ == .const 0 && τ.b₁ == .const 0 &&
        τ.a₂ == .const 0 && τ.b₂ == .const 0))

private theorem allTemplates_ok : ∀ τ ∈ allTemplates, templateOk τ = true := by
  have h : allTemplates.all templateOk = true := by decide
  simpa [List.all_eq_true] using h

private def pairwiseBool {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (r x) && pairwiseBool r xs

private theorem pairwise_of_pairwiseBool {α : Type} {r : α → α → Bool} :
    ∀ {l : List α}, pairwiseBool r l = true → l.Pairwise fun a b => r a b = true
  | [], _ => .nil
  | x :: xs, h => by
    simp only [pairwiseBool, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons h.1 (pairwise_of_pairwiseBool h.2)

private theorem allTemplates_pairwise_disjoint :
    allTemplates.Pairwise fun τ₁ τ₂ => templatesDisjoint τ₁ τ₂ = true :=
  pairwise_of_pairwiseBool (by decide)

private theorem template_eval_ne_of_disjoint {τ₁ τ₂ : Template}
    (hd : templatesDisjoint τ₁ τ₂ = true) (u₁ j₁ u₂ j₂ : ℕ) :
    τ₁.eval u₁ j₁ ≠ τ₂.eval u₂ j₂ := by
  intro heq
  simp only [Template.eval, Prod.mk.injEq] at heq
  obtain ⟨ht1, ha1, _⟩ := vid_inj heq.1
  obtain ⟨ht2, ha2, _⟩ := vid_inj heq.2
  simp only [templatesDisjoint, ht1, ht2, bne_self_eq_false, Bool.false_or] at hd
  cases h1 : τ₁.a₁ <;> cases h2 : τ₂.a₁ <;> cases h3 : τ₁.a₂ <;> cases h4 : τ₂.a₂ <;>
    simp_all [Coord.eval]

-- Decidable check that a coordinate depends on its variable argument.
private def Coord.isVar : Coord → Bool
  | .const _ => false
  | .var => true
  | .varSucc => true

-- Decidable check that each template's evaluation is injective on the cells matching its guard.
private def usesU (τ : Template) : Bool :=
  τ.a₁.isVar || τ.a₂.isVar

private def usesJ (τ : Template) : Bool :=
  τ.b₁.isVar || τ.b₂.isVar

private def templateInjOk (τ : Template) : Bool :=
  match τ.guard with
  | .firstEdgeFirstVert | .lastEdgeFirstVert | .firstEdgeLastVert => true
  | .firstEdge | .lastEdge => usesU τ
  | .firstVert | .firstVertNotLastE | .isU | .isV => usesJ τ
  | .all | .bypass => usesU τ && usesJ τ

private theorem allTemplates_injOk : ∀ τ ∈ allTemplates, templateInjOk τ = true := by
  have h : allTemplates.all templateInjOk = true := by decide
  simpa [List.all_eq_true] using h

private theorem edgeCells_nodup_u (n m j u_j v_j : ℕ) :
    ((edgeCells n m j u_j v_j).map fun c => (c.u, c.j)).Nodup := by
  rw [edgeCells, List.map_map]
  exact List.nodup_range.map fun a b h => by simpa using h

private theorem mem_edgeCells_iff {n m j u_j v_j : ℕ} {c : GridCell} :
    c ∈ edgeCells n m j u_j v_j ↔
      ∃ u < n, c =
        { u := u, j := j, flags :=
            { firstEdge := decide (j = 0)
              lastEdge := decide (j + 1 = m)
              firstVert := decide (u = 0)
              lastVert := decide (u + 1 = n)
              isU := decide (u = u_j)
              isV := decide (u = v_j) } } := by
  simp [edgeCells, eq_comm]

private theorem allCells_nodup_uj (n : ℕ) (es : List (ℕ × ℕ)) :
    ((allCells n es).map fun c => (c.u, c.j)).Nodup := by
  rw [allCells, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun j _ => edgeCells_nodup_u n es.length j _ _, ?_⟩
  refine List.nodup_range.imp_of_mem fun {j₁ j₂} _ _ hne p hp₁ hp₂ => ?_
  simp only [List.mem_map] at hp₁ hp₂
  obtain ⟨c₁, hc₁, rfl⟩ := hp₁
  obtain ⟨c₂, hc₂, heq⟩ := hp₂
  obtain ⟨_, _, rfl⟩ := mem_edgeCells_iff.1 hc₁
  obtain ⟨_, _, rfl⟩ := mem_edgeCells_iff.1 hc₂
  exact hne (congrArg Prod.snd heq).symm

private theorem mem_allCells {n : ℕ} {es : List (ℕ × ℕ)} {c : GridCell}
    (hc : c ∈ allCells n es) :
    c.u < n ∧ c.j < es.length ∧
      c.flags =
        { firstEdge := decide (c.j = 0)
          lastEdge := decide (c.j + 1 = es.length)
          firstVert := decide (c.u = 0)
          lastVert := decide (c.u + 1 = n)
          isU := decide (c.u = (es.getD c.j (0, 0)).1)
          isV := decide (c.u = (es.getD c.j (0, 0)).2) } := by
  rw [allCells, List.mem_flatMap] at hc
  obtain ⟨j, hj, hce⟩ := hc
  rw [List.mem_range] at hj
  obtain ⟨u, hu, rfl⟩ := mem_edgeCells_iff.1 hce
  exact ⟨hu, hj, rfl⟩

private theorem coord_eval_inj {c : Coord} {x₁ x₂ : ℕ}
    (hv : c.isVar = true) (h : c.eval x₁ = c.eval x₂) :
    x₁ = x₂ := by
  cases c with
  | const _ => simp [Coord.isVar] at hv
  | var => simpa [Coord.eval] using h
  | varSucc => simp [Coord.eval] at h; omega

private theorem templateArcs_nodup {τ : Template} (hτ : templateInjOk τ = true)
    (n : ℕ) (es : List (ℕ × ℕ)) : (templateArcs τ n es).Nodup := by
  unfold templateArcs
  set L := (allCells n es).filter fun c => τ.guard.matches c.flags
  have hsub : ∀ c ∈ L, c ∈ allCells n es ∧ τ.guard.matches c.flags = true := by
    intro c hc; simpa [L] using hc
  have hnd : (L.map fun c => (c.u, c.j)).Nodup := by
    have hsubL : L.Sublist (allCells n es) := List.filter_sublist
    exact (allCells_nodup_uj n es).sublist (hsubL.map _)
  have hinj : ∀ c₁ ∈ L, ∀ c₂ ∈ L, τ.eval c₁.u c₁.j = τ.eval c₂.u c₂.j →
      (c₁.u, c₁.j) = (c₂.u, c₂.j) := by
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨hc₁m, hg₁⟩ := hsub c₁ hc₁
    obtain ⟨hc₂m, hg₂⟩ := hsub c₂ hc₂
    obtain ⟨_, _, hf₁⟩ := mem_allCells hc₁m
    obtain ⟨_, _, hf₂⟩ := mem_allCells hc₂m
    simp only [Template.eval, Prod.mk.injEq] at heq
    obtain ⟨_, ha1, hb1⟩ := vid_inj heq.1
    obtain ⟨_, ha2, hb2⟩ := vid_inj heq.2
    have hU : usesU τ = true → c₁.u = c₂.u := by
      intro hu
      simp only [usesU, Bool.or_eq_true] at hu
      rcases hu with h1 | h2
      · exact coord_eval_inj h1 ha1
      · exact coord_eval_inj h2 ha2
    have hJ : usesJ τ = true → c₁.j = c₂.j := by
      intro hj
      simp only [usesJ, Bool.or_eq_true] at hj
      rcases hj with h1 | h2
      · exact coord_eval_inj h1 hb1
      · exact coord_eval_inj h2 hb2
    cases hg : τ.guard <;>
      simp only [templateInjOk, Guard.matches, hg, hf₁, hf₂, Bool.and_eq_true,
        decide_eq_true_eq] at hτ hg₁ hg₂
    · exact Prod.ext (hU hτ.1) (hJ hτ.2)
    · exact Prod.ext (hU hτ) (by omega)
    · exact Prod.ext (hU hτ) (by omega)
    · exact Prod.ext (by omega) (hJ hτ)
    · exact Prod.ext (by omega) (hJ hτ)
    · exact Prod.ext (by omega) (by omega)
    · exact Prod.ext (by omega) (by omega)
    · exact Prod.ext (by omega) (by omega)
    · have hj := hJ hτ
      have hu : c₁.u = c₂.u := by rw [hg₁.1, hg₂.1, hj]
      exact Prod.ext hu hj
    · have hj := hJ hτ
      have hu : c₁.u = c₂.u := by rw [hg₁.2, hg₂.2, hj]
      exact Prod.ext hu hj
    · exact Prod.ext (hU hτ.1) (hJ hτ.2)
  clear hsub
  have aux : ∀ (M : List GridCell),
      (M.map fun c => (c.u, c.j)).Nodup →
      (∀ c₁ ∈ M, ∀ c₂ ∈ M, τ.eval c₁.u c₁.j = τ.eval c₂.u c₂.j →
        (c₁.u, c₁.j) = (c₂.u, c₂.j)) →
      (M.map fun c => τ.eval c.u c.j).Nodup := by
    intro M
    induction M with
    | nil => intro _ _; simp
    | cons c cs ih =>
      intro hndM hinjM
      simp only [List.map_cons, List.nodup_cons] at hndM ⊢
      refine ⟨?_, ih hndM.2 fun c₁ h₁ c₂ h₂ => hinjM c₁ (List.mem_cons_of_mem _ h₁)
        c₂ (List.mem_cons_of_mem _ h₂)⟩
      intro hm
      obtain ⟨c', hc', heq⟩ := List.mem_map.1 hm
      have hpair := hinjM c' (List.mem_cons_of_mem _ hc') c (by simp) heq
      exact hndM.1 (List.mem_map.2 ⟨c', hc', hpair⟩)
  exact aux L hnd hinj

private theorem allArcs_nodup (n : ℕ) (es : List (ℕ × ℕ)) : (allArcs n es).Nodup := by
  rw [allArcs, List.nodup_flatMap]
  refine ⟨fun τ hτ => templateArcs_nodup (allTemplates_injOk τ hτ) n es, ?_⟩
  refine allTemplates_pairwise_disjoint.imp fun {τ₁ τ₂} hd a ha₁ ha₂ => ?_
  simp only [templateArcs, List.mem_map, List.mem_filter] at ha₁ ha₂
  obtain ⟨c₁, _, rfl⟩ := ha₁
  obtain ⟨c₂, _, heq⟩ := ha₂
  exact template_eval_ne_of_disjoint hd _ _ _ _ heq.symm

private theorem length_encodeE_ge (n : ℕ) (es : List (ℕ × ℕ)) :
    n + es.length + 1 ≤ (encodeE n es).length := by
  rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
  suffices h : es.length ≤ (edgeBits es).length by omega
  induction es with
  | nil => simp [edgeBits]
  | cons e es ih =>
    simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_cons] at ih ⊢
    omega

private theorem coord_eval_le_add {c : Coord} (hc : coordOk c = true) {x b : ℕ} (hx : x < b) :
    c.eval x ≤ b + 8 := by
  cases c with
  | const k => simp only [coordOk, decide_eq_true_eq] at hc; simp [Coord.eval]; omega
  | var => simp [Coord.eval]; omega
  | varSucc => simp [Coord.eval]; omega

public theorem evenInstance_wellFormed (n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (evenInstance n es) := by
  have hlen := length_encodeE_ge n es
  refine ⟨allArcs_nodup n es, ?_, ?_, ?_⟩
  · intro a ha
    dsimp only [evenInstance, boundN] at ha ⊢
    rw [allArcs, List.mem_flatMap] at ha
    obtain ⟨τ, hτ, ha⟩ := ha
    simp only [templateArcs, List.mem_map, List.mem_filter] at ha
    obtain ⟨c, ⟨hc, _⟩, rfl⟩ := ha
    obtain ⟨hu, hj, _⟩ := mem_allCells hc
    have hok := allTemplates_ok τ hτ
    simp only [templateOk, Bool.and_eq_true, bne_iff_ne] at hok
    obtain ⟨⟨⟨⟨⟨ha1, hb1⟩, ha2⟩, hb2⟩, hne⟩, _⟩ := hok
    have h1 := coord_eval_le_add ha1 hu
    have h2 := coord_eval_le_add hb1 hj
    have h3 := coord_eval_le_add ha2 hu
    have h4 := coord_eval_le_add hb2 hj
    refine ⟨?_, ?_, ?_⟩
    · calc
        vid τ.t₁ (τ.a₁.eval c.u) (τ.b₁.eval c.j) < 2 ^ (τ.a₁.eval c.u + τ.b₁.eval c.j + 7) :=
          vid_lt_two_pow _ _ _
        _ ≤ 2 ^ ((encodeE n es).length + 24) :=
          Nat.pow_le_pow_right (by decide) (by omega)
    · calc
        vid τ.t₂ (τ.a₂.eval c.u) (τ.b₂.eval c.j) < 2 ^ (τ.a₂.eval c.u + τ.b₂.eval c.j + 7) :=
          vid_lt_two_pow _ _ _
        _ ≤ 2 ^ ((encodeE n es).length + 24) :=
          Nat.pow_le_pow_right (by decide) (by omega)
    · intro heq
      exact hne (vid_inj heq).1
  · calc
      vid .W 0 0 < 2 ^ (0 + 0 + 7) := vid_lt_two_pow _ _ _
      _ ≤ 2 ^ ((encodeE n es).length + 24) := Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      vid .Z 0 0 < 2 ^ (0 + 0 + 7) := vid_lt_two_pow _ _ _
      _ ≤ 2 ^ ((encodeE n es).length + 24) := Nat.pow_le_pow_right (by decide) (by omega)

-- Every arc in `allArcs n es` flips `colorOf`, except the unique parity bridge `(X, Y)`.
private theorem colorOf_arc {n : ℕ} {es : List (ℕ × ℕ)} {u v : ℕ}
    (h : (u, v) ∈ allArcs n es) :
    colorOf u ≠ colorOf v ∨ (u = vid .X 0 0 ∧ v = vid .Y 0 0) := by
  rw [allArcs, List.mem_flatMap] at h
  obtain ⟨τ, hτ, h⟩ := h
  simp only [templateArcs, List.mem_map, List.mem_filter] at h
  obtain ⟨c, _, heq⟩ := h
  simp only [Template.eval, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hok := allTemplates_ok τ hτ
  simp only [templateOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hok
  rcases hok.2 with hflip | ⟨⟨⟨⟨⟨ht1, ht2⟩, ha1⟩, hb1⟩, ha2⟩, hb2⟩
  · left
    simpa [colorOf_vid] using hflip
  · right
    simp [ht1, ht2, ha1, hb1, ha2, hb2, Coord.eval]

/-! ### Bipartite parity splitting and adjacency characterizations -/

-- Arc relation on natural-number vertex identifiers for `(n, es)`.
@[expose] public def Arc (n : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u, v) ∈ allArcs n es

-- Lifting a `Fin`-indexed path to a `ℕ`-indexed path and back.
public theorem feasible_iff_natPath (n : ℕ) (es : List (ℕ × ℕ)) :
    EvenLengthPathFeasible (evenInstance n es) ↔
      ∃ q : List ℕ, q.IsChainFromTo (Arc n es) (vid .W 0 0) (vid .Z 0 0) ∧
        q.Nodup ∧ Even (q.length - 1) := by
  have hwf := evenInstance_wellFormed n es
  obtain ⟨_, hlt, hW, hZ⟩ := hwf
  constructor
  · rintro ⟨s, t, hs, ht, p, hc, hnd, hev⟩
    refine ⟨p.map Fin.val, ?_, hnd.map Fin.val_injective, by simpa using hev⟩
    refine ⟨?_, by simp [hc.ne_nil], ?_, ?_⟩
    · rw [List.isChain_map]
      exact hc.isChain
    · rw [List.head_map, hc.head_eq]; exact hs
    · rw [List.getLast_map, hc.getLast_eq]; exact ht
  · rintro ⟨q, hc, hnd, hev⟩
    have hqlt : ∀ v ∈ q, v < boundN n es := by
      intro v hv
      rcases q with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · exact (hc.ne_nil rfl).elim
      · simp only [List.mem_singleton] at hv
        rw [hv]
        have ha : a = vid .W 0 0 := by simpa using hc.head_eq
        rw [ha]; exact hW
      · have haux : ∀ (a b : ℕ) (rest : List ℕ), (a :: b :: rest).IsChain (Arc n es) →
            ∀ v ∈ a :: b :: rest, ∃ w, Arc n es v w ∨ Arc n es w v := by
          intro a b rest
          induction rest generalizing a b with
          | nil =>
            intro hch v hv
            simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact ⟨b, Or.inl hch⟩
            · exact ⟨a, Or.inr hch⟩
          | cons c rest ih =>
            intro hch v hv
            obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hch
            rcases List.mem_cons.1 hv with rfl | hv'
            · exact ⟨b, Or.inl h1⟩
            · exact ih b c h2 v hv'
        obtain ⟨w, hvw | hwv⟩ := haux a b rest hc.isChain v hv
        · exact (hlt (v, w) hvw).1
        · exact (hlt (w, v) hwv).2.1
    refine ⟨⟨vid .W 0 0, hW⟩, ⟨vid .Z 0 0, hZ⟩, rfl, rfl,
      q.pmap (fun x hx => (⟨x, hx⟩ : Fin (evenInstance n es).1)) hqlt, ?_, ?_, ?_⟩
    · have hneP : q.pmap (fun x hx => (⟨x, hx⟩ : Fin (evenInstance n es).1)) hqlt ≠ [] := by
        cases q with
        | nil => exact (hc.ne_nil rfl).elim
        | cons _ _ => simp [List.pmap]
      refine ⟨?_, hneP, ?_, ?_⟩
      · have haux : ∀ (l : List ℕ) (hl : ∀ v ∈ l, v < (evenInstance n es).1),
            l.IsChain (Arc n es) →
            (l.pmap (fun x hx => (⟨x, hx⟩ : Fin (evenInstance n es).1)) hl).IsChain
              (Graph (evenInstance n es)).Adj := by
          intro l
          induction l with
          | nil => intro _ _; exact List.IsChain.nil
          | cons x xs ih =>
            intro hl hch
            cases xs with
            | nil => exact List.isChain_singleton _
            | cons y ys =>
              obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hch
              exact List.isChain_cons_cons.2
                ⟨h1, ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)) h2⟩
        exact haux q hqlt hc.isChain
      · cases q with
        | nil => exact (hc.ne_nil rfl).elim
        | cons x xs =>
          ext
          simpa [List.pmap] using hc.head_eq
      · have hgl : ∀ (l : List ℕ) (hl : ∀ v ∈ l, v < (evenInstance n es).1) (hne : l ≠ []),
            (l.pmap (fun x hx => (⟨x, hx⟩ : Fin (evenInstance n es).1)) hl).getLast
              (by cases l with | nil => exact (hne rfl).elim | cons _ _ => simp [List.pmap]) =
            ⟨l.getLast hne, hl _ (List.getLast_mem hne)⟩ := by
          intro l
          induction l with
          | nil => intro _ hne; exact (hne rfl).elim
          | cons x xs ih =>
            intro hl _
            cases xs with
            | nil => rfl
            | cons y ys =>
              simpa [List.pmap] using ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
                (List.cons_ne_nil y ys)
        rw [hgl q hqlt hc.ne_nil]
        ext
        exact hc.getLast_eq
    · exact hnd.pmap fun _ _ _ _ h => congrArg Fin.val h
    · have hlen : (q.pmap (fun x hx => (⟨x, hx⟩ : Fin (evenInstance n es).1)) hqlt).length =
          q.length := List.length_pmap
      rw [hlen]
      exact hev

-- If a chain contains no consecutive `(X, Y)` step, every step flips `colorOf`, so the endpoint
-- colors determine the parity of the number of arcs.
private theorem colorOf_of_no_bridge {n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ} {l : List ℕ}
    (hc : l.IsChainFromTo (Arc n es) a b)
    (hnb : ∀ l₁ l₂, l ≠ l₁ ++ vid .X 0 0 :: vid .Y 0 0 :: l₂) :
    colorOf b = xor (colorOf a) (decide (Odd (l.length - 1))) := by
  induction hc using List.IsChainFromTo.head_induction_on with
  | h_refl => simp
  | @h_head a b c chain hab hc ih =>
    have hne : ¬ (a = vid .X 0 0 ∧ b = vid .Y 0 0) := by
      rintro ⟨rfl, rfl⟩
      rcases hc.ne_nil with hne'
      cases hc' : chain with
      | nil => exact hne' hc'
      | cons x xs =>
        have hx : x = vid .Y 0 0 := by simpa [hc'] using hc.head_eq
        subst hx
        exact hnb [] xs (by simp [hc'])
    have hflip : colorOf a ≠ colorOf b := (colorOf_arc hab).resolve_right hne
    have hnb' : ∀ l₁ l₂, chain ≠ l₁ ++ vid .X 0 0 :: vid .Y 0 0 :: l₂ := fun l₁ l₂ heq =>
      hnb (a :: l₁) l₂ (by simp [heq])
    have hih := ih hnb'
    have hpos : 0 < chain.length := hc.length_pos
    have hlen : (a :: chain).length - 1 = (chain.length - 1) + 1 := by simp; omega
    rw [hih, hlen]
    cases ha : colorOf a <;> cases hb : colorOf b
    · exact (hflip (ha.trans hb.symm)).elim
    · by_cases ho : Odd (chain.length - 1)
      · have hne' : ¬ Odd ((chain.length - 1) + 1) := by
          obtain ⟨k, hk⟩ := ho; intro ⟨m, hm⟩; omega
        simp [ho, hne']
      · have ho' : Odd ((chain.length - 1) + 1) := by
          rw [Nat.not_odd_iff_even] at ho; obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩
        simp [ho, ho']
    · by_cases ho : Odd (chain.length - 1)
      · have hne' : ¬ Odd ((chain.length - 1) + 1) := by
          obtain ⟨k, hk⟩ := ho; intro ⟨m, hm⟩; omega
        simp [ho, hne']
      · have ho' : Odd ((chain.length - 1) + 1) := by
          rw [Nat.not_odd_iff_even] at ho; obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩
        simp [ho, ho']
    · exact (hflip (ha.trans hb.symm)).elim

-- Splitting a chain at a consecutive pair `(x, y)`.
private theorem split_chain_at_pair {r : ℕ → ℕ → Prop} {a b x y : ℕ} {l₁ l₂ : List ℕ}
    (hc : (l₁ ++ x :: y :: l₂).IsChainFromTo r a b) :
    (l₁ ++ [x]).IsChainFromTo r a x ∧ (y :: l₂).IsChainFromTo r y b := by
  have h1 : (l₁ ++ [x]).IsChain r := by
    have heq : l₁ ++ x :: y :: l₂ = (l₁ ++ [x]) ++ (y :: l₂) := by simp
    rw [heq] at hc
    exact (List.isChain_append.1 hc.isChain).1
  have h2 : (y :: l₂).IsChain r := by
    have heq : l₁ ++ x :: y :: l₂ = (l₁ ++ [x]) ++ (y :: l₂) := by simp
    rw [heq] at hc
    exact (List.isChain_append.1 hc.isChain).2.1
  refine ⟨⟨h1, by simp, ?_, by simp⟩, ⟨h2, by simp, rfl, ?_⟩⟩
  · cases l₁ with
    | nil => simpa using hc.head_eq
    | cons z zs => simpa using hc.head_eq
  · have := hc.getLast_eq
    rwa [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x _),
      List.getLast_cons (List.cons_ne_nil y _)] at this

-- Existence of a simple even-length path from `W` to `Z` is equivalent to two vertex-disjoint
-- simple paths `W ⇝ X` and `Y ⇝ Z`.
public theorem natPath_iff_disjoint_paths {n : ℕ} {es : List (ℕ × ℕ)}
    (hn : 0 < n) (hm : 0 < es.length) :
    (∃ q : List ℕ, q.IsChainFromTo (Arc n es) (vid .W 0 0) (vid .Z 0 0) ∧
        q.Nodup ∧ Even (q.length - 1)) ↔
      ∃ P₁ P₂ : List ℕ,
        P₁.IsChainFromTo (Arc n es) (vid .W 0 0) (vid .X 0 0) ∧ P₁.Nodup ∧
        P₂.IsChainFromTo (Arc n es) (vid .Y 0 0) (vid .Z 0 0) ∧ P₂.Nodup ∧
        ∀ v ∈ P₁, v ∉ P₂ := by
  constructor
  · rintro ⟨q, hc, hnd, hev⟩
    have hex : ∃ l₁ l₂, q = l₁ ++ vid .X 0 0 :: vid .Y 0 0 :: l₂ := by
      by_contra hno
      push Not at hno
      have hcol := colorOf_of_no_bridge hc hno
      rw [colorOf_vid, colorOf_vid] at hcol
      have hnotodd : ¬ Odd (q.length - 1) := by
        obtain ⟨k, hk⟩ := hev; intro ⟨m, hm'⟩; omega
      simp [tagColor, hnotodd] at hcol
    obtain ⟨l₁, l₂, rfl⟩ := hex
    obtain ⟨hc₁, hc₂⟩ := split_chain_at_pair hc
    have heq : l₁ ++ vid .X 0 0 :: vid .Y 0 0 :: l₂ = (l₁ ++ [vid .X 0 0]) ++ (vid .Y 0 0 :: l₂) :=
      by simp
    rw [heq, List.nodup_append] at hnd
    exact ⟨l₁ ++ [vid .X 0 0], vid .Y 0 0 :: l₂, hc₁, hnd.1, hc₂, hnd.2.1,
      fun v hv1 hv2 => hnd.2.2 v hv1 v hv2 rfl⟩
  · rintro ⟨P₁, P₂, hc₁, hnd₁, hc₂, hnd₂, hdisj⟩
    have hXY : Arc n es (vid .X 0 0) (vid .Y 0 0) := by
      rw [Arc, allArcs, List.mem_flatMap]
      refine ⟨⟨.firstEdgeFirstVert, .X, .const 0, .const 0, .Y, .const 0, .const 0⟩,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (by simp [baseTemplates])))), ?_⟩
      simp only [templateArcs, List.mem_map, List.mem_filter]
      refine ⟨{ u := 0, j := 0, flags :=
          { firstEdge := true, lastEdge := decide (1 = es.length),
            firstVert := true, lastVert := decide (1 = n),
            isU := decide (0 = (es.getD 0 (0, 0)).1),
            isV := decide (0 = (es.getD 0 (0, 0)).2) } }, ⟨?_, rfl⟩, rfl⟩
      rw [allCells, List.mem_flatMap]
      exact ⟨0, List.mem_range.2 hm, mem_edgeCells_iff.2 ⟨0, hn, by simp⟩⟩
    have hnb₁ : ∀ l₁ l₂, P₁ ≠ l₁ ++ vid .X 0 0 :: vid .Y 0 0 :: l₂ := by
      intro l₁ l₂ heq
      have hY : vid .Y 0 0 ∈ P₁ := by rw [heq]; simp
      have hY2 : vid .Y 0 0 ∈ P₂ := hc₂.head_eq ▸ List.head_mem hc₂.ne_nil
      exact hdisj _ hY hY2
    have hnb₂ : ∀ l₁ l₂, P₂ ≠ l₁ ++ vid .X 0 0 :: vid .Y 0 0 :: l₂ := by
      intro l₁ l₂ heq
      have hX : vid .X 0 0 ∈ P₂ := by rw [heq]; simp
      have hX1 : vid .X 0 0 ∈ P₁ := hc₁.getLast_eq ▸ List.getLast_mem hc₁.ne_nil
      exact hdisj _ hX1 hX
    have hcol₁ := colorOf_of_no_bridge hc₁ hnb₁
    have hcol₂ := colorOf_of_no_bridge hc₂ hnb₂
    rw [colorOf_vid, colorOf_vid] at hcol₁ hcol₂
    have hodd₁ : Odd (P₁.length - 1) := by
      by_contra ho; simp [tagColor, ho] at hcol₁
    have hev₂ : Even (P₂.length - 1) := by
      rw [← Nat.not_odd_iff_even]
      intro ho; simp [tagColor, ho] at hcol₂
    refine ⟨P₁ ++ P₂, ?_, ?_, ?_⟩
    · refine ⟨List.isChain_append.2 ⟨hc₁.isChain, hc₂.isChain, fun x hx y hy => ?_⟩,
        List.append_ne_nil_of_left_ne_nil hc₁.ne_nil _,
        (List.head_append_left hc₁.ne_nil).trans hc₁.head_eq,
        (List.getLast_append_of_ne_nil _ hc₂.ne_nil).trans hc₂.getLast_eq⟩
      have hx' : x = vid .X 0 0 := by
        rw [List.getLast?_eq_some_getLast hc₁.ne_nil, Option.mem_def, Option.some.injEq] at hx
        exact hx.symm.trans hc₁.getLast_eq
      have hy' : y = vid .Y 0 0 := by
        rw [List.head?_eq_some_head hc₂.ne_nil, Option.mem_def, Option.some.injEq] at hy
        exact hy.symm.trans hc₂.head_eq
      rw [hx', hy']
      exact hXY
    · exact List.nodup_append.2 ⟨hnd₁, hnd₂, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
    · have hp₁ := hc₁.length_pos
      have hp₂ := hc₂.length_pos
      obtain ⟨k₁, hk₁⟩ := hodd₁
      obtain ⟨k₂, hk₂⟩ := hev₂
      refine ⟨k₁ + k₂ + 1, ?_⟩
      rw [List.length_append]
      omega

-- General predecessor and successor helpers on a simple chain.
private def AdjIn (p : List ℕ) (u v : ℕ) : Prop :=
  ∃ l₁ l₂, p = l₁ ++ u :: v :: l₂

private theorem adjIn_mem_left {p : List ℕ} {u v : ℕ} (h : AdjIn p u v) : u ∈ p := by
  obtain ⟨l₁, l₂, rfl⟩ := h; simp

private theorem adjIn_mem_right {p : List ℕ} {u v : ℕ} (h : AdjIn p u v) : v ∈ p := by
  obtain ⟨l₁, l₂, rfl⟩ := h; simp

private theorem adjIn_arc {r : ℕ → ℕ → Prop} {p : List ℕ} {u v : ℕ}
    (hc : p.IsChain r) (h : AdjIn p u v) : r u v := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  exact (List.isChain_cons_cons.1 (List.isChain_append.1 hc).2.1).1

private theorem exists_pred_adjIn {r : ℕ → ℕ → Prop} {a b v : ℕ} {p : List ℕ}
    (hc : p.IsChainFromTo r a b) (hv : v ∈ p) (hne : v ≠ a) :
    ∃ u, AdjIn p u v := by
  induction hc using List.IsChainFromTo.head_induction_on with
  | h_refl =>
    simp only [List.mem_singleton] at hv
    exact (hne hv).elim
  | @h_head x y z chain _ hc ih =>
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact (hne rfl).elim
    · by_cases hvy : v = y
      · subst hvy
        cases hch : chain with
        | nil => exact (hc.ne_nil hch).elim
        | cons w ws =>
          have hw : w = v := by simpa [hch] using hc.head_eq
          subst hw
          exact ⟨x, [], ws, rfl⟩
      · obtain ⟨u, l₁, l₂, heq⟩ := ih hv' hvy
        exact ⟨u, x :: l₁, l₂, by simp [heq]⟩

private theorem exists_succ_adjIn {r : ℕ → ℕ → Prop} {a b u : ℕ} {p : List ℕ}
    (hc : p.IsChainFromTo r a b) (hu : u ∈ p) (hne : u ≠ b) :
    ∃ v, AdjIn p u v := by
  induction hc using List.IsChainFromTo.head_induction_on with
  | h_refl =>
    simp only [List.mem_singleton] at hu
    exact (hne hu).elim
  | @h_head x y z chain _ hc ih =>
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu'
    · cases hch : chain with
      | nil => exact (hc.ne_nil hch).elim
      | cons w ws =>
        have hw : w = y := by simpa [hch] using hc.head_eq
        subst hw
        exact ⟨w, [], ws, rfl⟩
    · obtain ⟨v, l₁, l₂, heq⟩ := ih hu' hne
      exact ⟨v, x :: l₁, l₂, by simp [heq]⟩

private theorem pred_unique_of_nodup {p : List ℕ} (hnd : p.Nodup) {u₁ u₂ v : ℕ}
    (h₁ : AdjIn p u₁ v) (h₂ : AdjIn p u₂ v) : u₁ = u₂ := by
  obtain ⟨l₁, r₁, heq₁⟩ := h₁
  obtain ⟨l₂, r₂, heq₂⟩ := h₂
  have hlt1 : l₁.length + 1 < p.length := by rw [heq₁]; simp
  have hlt2 : l₂.length + 1 < p.length := by rw [heq₂]; simp
  have h1 : p[l₁.length + 1]'hlt1 = v := by simp [heq₁]
  have h2 : p[l₂.length + 1]'hlt2 = v := by simp [heq₂]
  have hidx : (⟨l₁.length + 1, hlt1⟩ : Fin p.length) = ⟨l₂.length + 1, hlt2⟩ :=
    (List.nodup_iff_injective_getElem.1 hnd) (h1.trans h2.symm)
  have hlen : l₁.length = l₂.length := by
    have hval : l₁.length + 1 = l₂.length + 1 := congrArg Fin.val hidx
    omega
  have hu1 : p[l₁.length]'(by omega) = u₁ := by simp [heq₁]
  have hu2 : p[l₂.length]'(by omega) = u₂ := by simp [heq₂]
  rw [← hu1, ← hu2]
  congr

/-! ### Exact adjacency characterizations via decidable template predicates -/

private theorem arc_exists_template {n : ℕ} {es : List (ℕ × ℕ)} {u v : ℕ}
    (h : Arc n es u v) :
    ∃ τ ∈ allTemplates, ∃ c ∈ allCells n es,
      τ.guard.matches c.flags = true ∧ τ.eval c.u c.j = (u, v) := by
  rw [Arc, allArcs, List.mem_flatMap] at h
  obtain ⟨τ, hτ, hm⟩ := h
  simp only [templateArcs, List.mem_map, List.mem_filter] at hm
  obtain ⟨c, ⟨hc, hgm⟩, heq⟩ := hm
  exact ⟨τ, hτ, c, hc, hgm, heq⟩

public theorem arc_of_template {n : ℕ} {es : List (ℕ × ℕ)} {τ : Template}
    (hτ : τ ∈ allTemplates) {u j : ℕ} (hu : u < n) (hj : j < es.length)
    (hgm : τ.guard.matches
      { firstEdge := decide (j = 0)
        lastEdge := decide (j + 1 = es.length)
        firstVert := decide (u = 0)
        lastVert := decide (u + 1 = n)
        isU := decide (u = (es.getD j (0, 0)).1)
        isV := decide (u = (es.getD j (0, 0)).2) } = true) :
    Arc n es (vid τ.t₁ (τ.a₁.eval u) (τ.b₁.eval j))
      (vid τ.t₂ (τ.a₂.eval u) (τ.b₂.eval j)) := by
  rw [Arc, allArcs, List.mem_flatMap]
  refine ⟨τ, hτ, ?_⟩
  simp only [templateArcs, List.mem_map, List.mem_filter]
  refine ⟨{ u := u, j := j, flags :=
      { firstEdge := decide (j = 0)
        lastEdge := decide (j + 1 = es.length)
        firstVert := decide (u = 0)
        lastVert := decide (u + 1 = n)
        isU := decide (u = (es.getD j (0, 0)).1)
        isV := decide (u = (es.getD j (0, 0)).2) } }, ⟨?_, hgm⟩, rfl⟩
  rw [allCells, List.mem_flatMap]
  exact ⟨j, List.mem_range.2 hj, mem_edgeCells_iff.2 ⟨u, hu, rfl⟩⟩

private theorem arc_src_elim {n : ℕ} {es : List (ℕ × ℕ)} {t : VTag} {a b v : ℕ}
    (P : Template → Bool) (hall : allTemplates.all (fun τ => !(τ.t₁ == t) || P τ) = true)
    (h : Arc n es (vid t a b) v) :
    ∃ (τ : Template) (c : GridCell), c.u < n ∧ c.j < es.length ∧
      c.flags = {
        firstEdge := decide (c.j = 0), lastEdge := decide (c.j + 1 = es.length),
        firstVert := decide (c.u = 0), lastVert := decide (c.u + 1 = n),
        isU := decide (c.u = (es.getD c.j (0, 0)).1),
        isV := decide (c.u = (es.getD c.j (0, 0)).2) } ∧
      τ.guard.matches c.flags = true ∧
      τ.a₁.eval c.u = a ∧ τ.b₁.eval c.j = b ∧
      vid τ.t₂ (τ.a₂.eval c.u) (τ.b₂.eval c.j) = v ∧ P τ = true := by
  obtain ⟨τ, hτ, c, hc, hgm, heq⟩ := arc_exists_template h
  obtain ⟨hu, hj, hfl⟩ := mem_allCells hc
  simp only [Template.eval, Prod.mk.injEq] at heq
  obtain ⟨ht1, ha1, hb1⟩ := vid_inj heq.1
  have h1 := List.all_eq_true.1 hall τ hτ
  simp only [ht1, beq_self_eq_true, Bool.not_true, Bool.false_or] at h1
  exact ⟨τ, c, hu, hj, hfl, hgm, ha1, hb1, heq.2, h1⟩

private theorem arc_dst_elim {n : ℕ} {es : List (ℕ × ℕ)} {t : VTag} {a b u : ℕ}
    (P : Template → Bool) (hall : allTemplates.all (fun τ => !(τ.t₂ == t) || P τ) = true)
    (h : Arc n es u (vid t a b)) :
    ∃ (τ : Template) (c : GridCell), c.u < n ∧ c.j < es.length ∧
      c.flags = {
        firstEdge := decide (c.j = 0), lastEdge := decide (c.j + 1 = es.length),
        firstVert := decide (c.u = 0), lastVert := decide (c.u + 1 = n),
        isU := decide (c.u = (es.getD c.j (0, 0)).1),
        isV := decide (c.u = (es.getD c.j (0, 0)).2) } ∧
      τ.guard.matches c.flags = true ∧
      τ.a₂.eval c.u = a ∧ τ.b₂.eval c.j = b ∧
      vid τ.t₁ (τ.a₁.eval c.u) (τ.b₁.eval c.j) = u ∧ P τ = true := by
  obtain ⟨τ, hτ, c, hc, hgm, heq⟩ := arc_exists_template h
  obtain ⟨hu, hj, hfl⟩ := mem_allCells hc
  simp only [Template.eval, Prod.mk.injEq] at heq
  obtain ⟨ht2, ha2, hb2⟩ := vid_inj heq.2
  have h1 := List.all_eq_true.1 hall τ hτ
  simp only [ht2, beq_self_eq_true, Bool.not_true, Bool.false_or] at h1
  exact ⟨τ, c, hu, hj, hfl, hgm, ha2, hb2, heq.1, h1⟩

private theorem in_X {n : ℕ} {es : List (ℕ × ℕ)} {u : ℕ}
    (h : Arc n es u (vid .X 0 0)) : u = vid .swA 0 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, hu, h1⟩ :=
    arc_dst_elim (fun τ => τ.t₁ == .swA && τ.a₁ == .const 0 && τ.b₁ == .const 0) (by decide) h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  rw [← hu, h1.1.1, h1.1.2, h1.2]; rfl

private theorem out_Y {n : ℕ} {es : List (ℕ × ℕ)} {v : ℕ}
    (h : Arc n es (vid .Y 0 0) v) : v = vid .swB 0 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, hv, h1⟩ :=
    arc_src_elim (fun τ => τ.t₂ == .swB && τ.a₂ == .const 0 && τ.b₂ == .const 0) (by decide) h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  rw [← hv, h1.1.1, h1.1.2, h1.2]; rfl

private theorem in_swA {n : ℕ} {es : List (ℕ × ℕ)} {u sub j : ℕ}
    (h : Arc n es u (vid .swA sub j)) :
    u = vid (.swW false) sub j ∨ u = vid (.swW true) sub j := by
  obtain ⟨_, _, _, _, _, _, ha2, hb2, hu, h1⟩ := arc_dst_elim
    (fun τ => (τ.t₁ == .swW false || τ.t₁ == .swW true) && τ.a₁ == τ.a₂ && τ.b₁ == τ.b₂)
    (by decide) h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  rw [← hu, h1.1.2, h1.2, ha2, hb2]
  rcases h1.1.1 with h' | h' <;> simp [h']

private theorem out_swB_lt {n : ℕ} {es : List (ℕ × ℕ)} {v sub j : ℕ} (hj : j < es.length)
    (h : Arc n es (vid .swB sub j) v) :
    v = vid (.swW false) sub j ∨ v = vid (.swW true) sub j := by
  obtain ⟨_, _, _, _, hfl, hgm, ha1, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => ((τ.t₂ == .swW false || τ.t₂ == .swW true) && τ.a₂ == τ.a₁ && τ.b₂ == τ.b₁) ||
      (τ.guard == .lastEdgeFirstVert && τ.b₁ == .varSucc)) (by decide) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨⟨ht2, ha2⟩, hb2⟩ | ⟨hg, hbv⟩
  · rw [← hv, ha2, hb2, ha1, hb1]; rcases ht2 with h' | h' <;> simp [h']
  · rw [hg, hfl] at hgm; simp only [Guard.matches, Bool.and_eq_true, decide_eq_true_eq] at hgm
    rw [hbv] at hb1; simp only [Coord.eval] at hb1; omega

private theorem out_swB_end {n : ℕ} {es : List (ℕ × ℕ)} {v : ℕ}
    (h : Arc n es (vid .swB 0 es.length) v) : v = vid .vhub 0 0 := by
  obtain ⟨_, _, _, hcj, _, _, _, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => τ.b₁ == .var || (τ.t₂ == .vhub && τ.a₂ == .const 0 && τ.b₂ == .const 0))
    (by decide) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with hbv | ⟨⟨ht2, ha2⟩, hb2⟩
  · rw [hbv] at hb1; simp only [Coord.eval] at hb1; omega
  · rw [← hv, ht2, ha2, hb2]; rfl

private theorem out_swW {n : ℕ} {es : List (ℕ × ℕ)} {side : Bool} {v sub j : ℕ}
    (h : Arc n es (vid (.swW side) sub j) v) :
    v = vid .swA sub j ∨ v = vid (.swZ side) sub j := by
  obtain ⟨_, _, _, _, _, _, ha1, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => (τ.t₂ == .swA || τ.t₂ == .swZ side) && τ.a₂ == τ.a₁ && τ.b₂ == τ.b₁)
    (by cases side <;> decide) h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  rw [← hv, h1.1.2, h1.2, ha1, hb1]
  rcases h1.1.1 with h' | h' <;> simp [h']

private theorem in_swW {n : ℕ} {es : List (ℕ × ℕ)} {side : Bool} {u sub j : ℕ}
    (h : Arc n es u (vid (.swW side) sub j)) :
    u = vid (.swU side) sub j ∨ u = vid .swB sub j := by
  obtain ⟨_, _, _, _, _, _, ha2, hb2, hu, h1⟩ := arc_dst_elim
    (fun τ => (τ.t₁ == .swU side || τ.t₁ == .swB) && τ.a₁ == τ.a₂ && τ.b₁ == τ.b₂)
    (by cases side <;> decide) h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  rw [← hu, h1.1.2, h1.2, ha2, hb2]
  rcases h1.1.1 with h' | h' <;> simp [h']

private theorem out_swZ {n : ℕ} {es : List (ℕ × ℕ)} {side : Bool} {v sub j : ℕ}
    (h : Arc n es (vid (.swZ side) sub j) v) : v = vid (.swV (!side)) sub j := by
  obtain ⟨_, _, _, _, _, _, ha1, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => τ.t₂ == .swV (!side) && τ.a₂ == τ.a₁ && τ.b₂ == τ.b₁)
    (by cases side <;> decide) h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  rw [← hv, h1.1.1, h1.1.2, h1.2, ha1, hb1]

private theorem in_swU {n : ℕ} {es : List (ℕ × ℕ)} {side : Bool} {u sub j : ℕ}
    (h : Arc n es u (vid (.swU side) sub j)) :
    u = vid .swC sub j ∨ u = vid (.swV side) sub j := by
  obtain ⟨_, _, _, _, _, _, ha2, hb2, hu, h1⟩ := arc_dst_elim
    (fun τ => (τ.t₁ == .swC || τ.t₁ == .swV side) && τ.a₁ == τ.a₂ && τ.b₁ == τ.b₂)
    (by cases side <;> decide) h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  rw [← hu, h1.1.2, h1.2, ha2, hb2]
  rcases h1.1.1 with h' | h' <;> simp [h']

@[expose] public def nextSub (sub : ℕ) : ℕ := if sub < 8 then sub + 1 else 0
@[expose] public def nextJ (sub j : ℕ) : ℕ := if sub < 8 then j else j + 1

private theorem out_swV {n : ℕ} {es : List (ℕ × ℕ)} {side : Bool} {v sub j : ℕ}
    (h : Arc n es (vid (.swV side) sub j) v) :
    v = vid (.swU side) sub j ∨ v = vid .swB (nextSub sub) (nextJ sub j) := by
  obtain ⟨τ, _, _, _, _, _, ha1, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => (τ.t₂ == .swU side && τ.a₂ == τ.a₁ && τ.b₂ == τ.b₁) ||
      (τ.t₂ == .swB && τ.b₁ == .var &&
        match τ.a₁ with
        | .const k => k < 9 && τ.a₂ == .const (nextSub k) &&
            τ.b₂ == (if k < 8 then .var else .varSucc)
        | _ => false)) (by cases side <;> decide) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨⟨ht2, ha2⟩, hb2⟩ | ⟨⟨ht2, hbv⟩, hm⟩
  · left; rw [← hv, ht2, ha2, hb2, ha1, hb1]
  · right
    cases ha : τ.a₁ with
    | const k =>
      simp only [ha, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      rw [ha] at ha1; rw [hbv] at hb1; simp only [Coord.eval] at ha1 hb1
      rw [← hv, ht2, hm.1.2, hm.2, ← ha1, ← hb1]
      split_ifs with hlt <;> simp [Coord.eval, nextJ, hlt]
    | var | varSucc => simp [ha] at hm

private theorem in_swC_lt {n : ℕ} {es : List (ℕ × ℕ)} {u sub j : ℕ}
    (hlt : sub < 8 ∨ j + 1 < es.length) (h : Arc n es u (vid .swC sub j)) :
    u = vid .swA (nextSub sub) (nextJ sub j) := by
  obtain ⟨τ, _, _, _, hfl, hgm, ha2, hb2, hu, h1⟩ := arc_dst_elim
    (fun τ => (τ.t₁ == .swA && τ.b₂ == .var &&
        match τ.a₂ with
        | .const k => k < 9 && τ.a₁ == .const (nextSub k) &&
            τ.b₁ == (if k < 8 then .var else .varSucc)
        | _ => false) ||
      (τ.guard == .lastEdgeFirstVert && τ.a₂ == .const 8 && τ.b₂ == .var)) (by decide) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨⟨ht1, hbv⟩, hm⟩ | ⟨⟨hg, ha8⟩, hbv⟩
  · cases ha : τ.a₂ with
    | const k =>
      simp only [ha, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      rw [ha] at ha2; rw [hbv] at hb2; simp only [Coord.eval] at ha2 hb2
      rw [← hu, ht1, hm.1.2, hm.2, ← ha2, ← hb2]
      split_ifs with hk <;> simp [Coord.eval, nextJ, hk]
    | var | varSucc => simp [ha] at hm
  · rw [hg, hfl] at hgm; simp only [Guard.matches, Bool.and_eq_true, decide_eq_true_eq] at hgm
    rw [ha8] at ha2; rw [hbv] at hb2; simp only [Coord.eval] at ha2 hb2; omega

/-! ### Switch Lemma (analogue of Fortune-Hopcroft-Wyllie Lemma 2) and chain induction -/

private theorem switch_step {n : ℕ} {es : List (ℕ × ℕ)} {P₁ P₂ : List ℕ}
    (hc₁ : P₁.IsChainFromTo (Arc n es) (vid .W 0 0) (vid .X 0 0))
    (hc₂ : P₂.IsChainFromTo (Arc n es) (vid .Y 0 0) (vid .Z 0 0))
    (hdisj : ∀ v ∈ P₁, v ∉ P₂) {sub j : ℕ} (hj : j < es.length)
    (hA : vid .swA sub j ∈ P₁) (hB : vid .swB sub j ∈ P₂) :
    ∃ b : Bool,
      vid (.swU b) sub j ∈ P₁ ∧
      AdjIn P₂ (vid .swB sub j) (vid (.swW (!b)) sub j) ∧
      AdjIn P₂ (vid (.swW (!b)) sub j) (vid (.swZ (!b)) sub j) ∧
      AdjIn P₂ (vid (.swZ (!b)) sub j) (vid (.swV b) sub j) ∧
      AdjIn P₂ (vid (.swV b) sub j) (vid .swB (nextSub sub) (nextJ sub j)) ∧
      ((sub < 8 ∨ j + 1 < es.length) → vid .swA (nextSub sub) (nextJ sub j) ∈ P₁) := by
  have ne_vid {t₁ t₂ : VTag} (h : t₁ ≠ t₂) (a₁ b₁ a₂ b₂ : ℕ) :
      vid t₁ a₁ b₁ ≠ vid t₂ a₂ b₂ := fun heq => h (vid_inj heq).1
  -- Step 1: predecessor of swA in P₁ is swW b
  obtain ⟨uA, huA⟩ := exists_pred_adjIn hc₁ hA (ne_vid (by decide) _ _ _ _)
  have huA' := in_swA (adjIn_arc hc₁.isChain huA)
  have hexB : ∃ b : Bool, vid (.swW b) sub j ∈ P₁ := by
    rcases huA' with rfl | rfl
    · exact ⟨false, adjIn_mem_left huA⟩
    · exact ⟨true, adjIn_mem_left huA⟩
  obtain ⟨b, hWb⟩ := hexB
  -- Step 2: successor of swB in P₂ is swW (!b)
  obtain ⟨vB, hvB⟩ := exists_succ_adjIn hc₂ hB (ne_vid (by decide) _ _ _ _)
  have hvB' := out_swB_lt hj (adjIn_arc hc₂.isChain hvB)
  have hBW : AdjIn P₂ (vid .swB sub j) (vid (.swW (!b)) sub j) := by
    cases b with
    | false =>
      rcases hvB' with rfl | rfl
      · exact (hdisj _ hWb (adjIn_mem_right hvB)).elim
      · exact hvB
    | true =>
      rcases hvB' with rfl | rfl
      · exact hvB
      · exact (hdisj _ hWb (adjIn_mem_right hvB)).elim
  -- Step 3: successor of swW (!b) in P₂ is swZ (!b)
  obtain ⟨vW, hvW⟩ := exists_succ_adjIn hc₂ (adjIn_mem_right hBW) (ne_vid (by simp) _ _ _ _)
  have hWZ : AdjIn P₂ (vid (.swW (!b)) sub j) (vid (.swZ (!b)) sub j) := by
    rcases out_swW (adjIn_arc hc₂.isChain hvW) with hEq | hEq
    · exact (hdisj _ hA (hEq ▸ adjIn_mem_right hvW)).elim
    · exact hEq ▸ hvW
  -- Step 4: successor of swZ (!b) in P₂ is swV b
  obtain ⟨vZ, hvZ⟩ := exists_succ_adjIn hc₂ (adjIn_mem_right hWZ) (ne_vid (by simp) _ _ _ _)
  have hZV : AdjIn P₂ (vid (.swZ (!b)) sub j) (vid (.swV b) sub j) := by
    have hEq := out_swZ (adjIn_arc hc₂.isChain hvZ)
    simp only [Bool.not_not] at hEq
    exact hEq ▸ hvZ
  -- Step 5: predecessor of swW b in P₁ is swU b
  obtain ⟨uW, huW⟩ := exists_pred_adjIn hc₁ hWb (ne_vid (by simp) _ _ _ _)
  have hUb : vid (.swU b) sub j ∈ P₁ := by
    rcases in_swW (adjIn_arc hc₁.isChain huW) with hEq | hEq
    · exact hEq ▸ adjIn_mem_left huW
    · exact (hdisj _ (hEq ▸ adjIn_mem_left huW) hB).elim
  -- Step 6: predecessor of swU b in P₁ is swC
  obtain ⟨uU, huU⟩ := exists_pred_adjIn hc₁ hUb (ne_vid (by simp) _ _ _ _)
  have hC : vid .swC sub j ∈ P₁ := by
    rcases in_swU (adjIn_arc hc₁.isChain huU) with hEq | hEq
    · exact hEq ▸ adjIn_mem_left huU
    · exact (hdisj _ (hEq ▸ adjIn_mem_left huU) (adjIn_mem_right hZV)).elim
  -- Step 7: successor of swV b in P₂ is swB nextSub nextJ
  obtain ⟨vV, hvV⟩ := exists_succ_adjIn hc₂ (adjIn_mem_right hZV) (ne_vid (by simp) _ _ _ _)
  have hVB : AdjIn P₂ (vid (.swV b) sub j) (vid .swB (nextSub sub) (nextJ sub j)) := by
    rcases out_swV (adjIn_arc hc₂.isChain hvV) with hEq | hEq
    · exact (hdisj _ hUb (hEq ▸ adjIn_mem_right hvV)).elim
    · exact hEq ▸ hvV
  -- Step 8: predecessor of swC in P₁ (if not last switch) is swA nextSub nextJ
  refine ⟨b, hUb, hBW, hWZ, hZV, hVB, fun hlt => ?_⟩
  obtain ⟨uC, huC⟩ := exists_pred_adjIn hc₁ hC (ne_vid (by simp) _ _ _ _)
  have hEq := in_swC_lt hlt (adjIn_arc hc₁.isChain huC)
  exact hEq ▸ adjIn_mem_left huC

-- Induction along all `9m` switches: every switch is locked with a bit `b`, and `P₂` reaches
-- `vhub 0 0`.
private theorem switch_chain_locked {n : ℕ} {es : List (ℕ × ℕ)} {P₁ P₂ : List ℕ}
    (hc₁ : P₁.IsChainFromTo (Arc n es) (vid .W 0 0) (vid .X 0 0))
    (hc₂ : P₂.IsChainFromTo (Arc n es) (vid .Y 0 0) (vid .Z 0 0))
    (hdisj : ∀ v ∈ P₁, v ∉ P₂) :
    (∀ k < 9 * es.length,
      ∃ b : Bool,
        vid (.swU b) (k % 9) (k / 9) ∈ P₁ ∧
        AdjIn P₂ (vid .swB (k % 9) (k / 9)) (vid (.swW (!b)) (k % 9) (k / 9)) ∧
        AdjIn P₂ (vid (.swW (!b)) (k % 9) (k / 9)) (vid (.swZ (!b)) (k % 9) (k / 9)) ∧
        AdjIn P₂ (vid (.swZ (!b)) (k % 9) (k / 9)) (vid (.swV b) (k % 9) (k / 9)) ∧
        AdjIn P₂ (vid (.swV b) (k % 9) (k / 9))
          (vid .swB (nextSub (k % 9)) (nextJ (k % 9) (k / 9)))) ∧
    vid .vhub 0 0 ∈ P₂ := by
  have ne_vid {t₁ t₂ : VTag} (h : t₁ ≠ t₂) (a₁ b₁ a₂ b₂ : ℕ) :
      vid t₁ a₁ b₁ ≠ vid t₂ a₂ b₂ := fun heq => h (vid_inj heq).1
  have hA0 : vid .swA 0 0 ∈ P₁ := by
    have hX : vid .X 0 0 ∈ P₁ := hc₁.getLast_eq ▸ List.getLast_mem hc₁.ne_nil
    obtain ⟨u, hu⟩ := exists_pred_adjIn hc₁ hX (ne_vid (by simp) _ _ _ _)
    exact in_X (adjIn_arc hc₁.isChain hu) ▸ adjIn_mem_left hu
  have hB0 : vid .swB 0 0 ∈ P₂ := by
    have hY : vid .Y 0 0 ∈ P₂ := hc₂.head_eq ▸ List.head_mem hc₂.ne_nil
    obtain ⟨v, hv⟩ := exists_succ_adjIn hc₂ hY (ne_vid (by simp) _ _ _ _)
    exact out_Y (adjIn_arc hc₂.isChain hv) ▸ adjIn_mem_right hv
  have hnext : ∀ k, (nextSub (k % 9), nextJ (k % 9) (k / 9)) = ((k + 1) % 9, (k + 1) / 9) := by
    intro k
    unfold nextSub nextJ
    split_ifs with hlt <;> ext <;> omega
  have hAB : ∀ k ≤ 9 * es.length,
      vid .swB (k % 9) (k / 9) ∈ P₂ ∧ (k < 9 * es.length → vid .swA (k % 9) (k / 9) ∈ P₁) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hB0, fun _ => hA0⟩
    | succ k ih =>
      intro hk
      obtain ⟨hBk, hAk⟩ := ih (by omega)
      have hlt : k < 9 * es.length := by omega
      obtain ⟨b, _, _, _, _, hVB, hAnext⟩ :=
        switch_step hc₁ hc₂ hdisj (by omega) (hAk hlt) hBk
      have hn := hnext k
      have hsubEq : nextSub (k % 9) = (k + 1) % 9 := congrArg Prod.fst hn
      have hjEq : nextJ (k % 9) (k / 9) = (k + 1) / 9 := congrArg Prod.snd hn
      refine ⟨hsubEq ▸ hjEq ▸ adjIn_mem_right hVB, fun hk' => ?_⟩
      have hcond : k % 9 < 8 ∨ k / 9 + 1 < es.length := by omega
      exact hsubEq ▸ hjEq ▸ hAnext hcond
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨hBk, hAk⟩ := hAB k (by omega)
    obtain ⟨b, hU, hBW, hWZ, hZV, hVB, _⟩ :=
      switch_step hc₁ hc₂ hdisj (by omega) (hAk hk) hBk
    exact ⟨b, hU, hBW, hWZ, hZV, hVB⟩
  · have hBend : vid .swB 0 es.length ∈ P₂ := by
      have h := (hAB (9 * es.length) le_rfl).1
      simpa [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 9)] using h
    obtain ⟨v, hv⟩ := exists_succ_adjIn hc₂ hBend (ne_vid (by simp) _ _ _ _)
    exact out_swB_end (adjIn_arc hc₂.isChain hv) ▸ adjIn_mem_right hv

/-! ### DAG traversal and backward soundness (`EvenLengthPathFeasible → ColProper`) -/

-- Unique external DAG exit of `swU false sub j` (Channel 0).
private def swUFalseExt (es : List (ℕ × ℕ)) (sub j : ℕ) : ℕ :=
  let e := es.getD j (0, 0)
  match sub with
  | 4 => vid (.swV false) 6 j
  | 0 => vid (.swV false) 7 j
  | 1 => vid (.swV false) 3 j
  | 6 => vid (.mid 0) e.1 j
  | 7 => vid (.mid 1) e.1 j
  | 3 => vid (.mid 2) e.1 j
  | 2 => vid (.mid 0) e.2 j
  | 5 => vid (.mid 1) e.2 j
  | _ => vid (.mid 2) e.2 j

-- Unique external DAG exit of `swU true sub j` (Channel 1).
private def swUTrueExt (sub j : ℕ) : ℕ :=
  match sub with
  | 0 => vid (.swV true) 1 j
  | 1 => vid (.swV true) 2 j
  | 2 => vid (.emid 0) 0 j
  | 3 => vid (.swV true) 4 j
  | 4 => vid (.swV true) 5 j
  | 5 => vid (.emid 1) 0 j
  | 6 => vid (.swV true) 7 j
  | 7 => vid (.swV true) 8 j
  | _ => vid (.emid 2) 0 j

-- External exit of `swU false sub j` (Channel 0).
private theorem out_swU_false {n : ℕ} {es : List (ℕ × ℕ)} {sub j v : ℕ}
    (h : Arc n es (vid (.swU false) sub j) v) :
    v = vid (.swW false) sub j ∨ v = swUFalseExt es sub j := by
  obtain ⟨_, _, _, _, hfl, hgm, ha1, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => (τ.t₂ == .swW false && τ.a₂ == τ.a₁ && τ.b₂ == τ.b₁) ||
      (τ.b₁ == .var && τ.b₂ == .var &&
        ((τ.a₁ == .const 4 && τ.t₂ == .swV false && τ.a₂ == .const 6) ||
         (τ.a₁ == .const 0 && τ.t₂ == .swV false && τ.a₂ == .const 7) ||
         (τ.a₁ == .const 1 && τ.t₂ == .swV false && τ.a₂ == .const 3) ||
         (τ.guard == .isU && τ.a₂ == .var &&
           ((τ.a₁ == .const 6 && τ.t₂ == .mid 0) ||
            (τ.a₁ == .const 7 && τ.t₂ == .mid 1) ||
            (τ.a₁ == .const 3 && τ.t₂ == .mid 2))) ||
         (τ.guard == .isV && τ.a₂ == .var &&
           ((τ.a₁ == .const 2 && τ.t₂ == .mid 0) ||
            (τ.a₁ == .const 5 && τ.t₂ == .mid 1) ||
            (τ.a₁ == .const 8 && τ.t₂ == .mid 2)))))) (by decide) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨⟨ht2, ha2⟩, hb2⟩ | ⟨⟨hb1v, hb2v⟩, hrest⟩
  · left; rw [← hv, ht2, ha2, hb2, ha1, hb1]
  · right
    rw [hb1v] at hb1; simp only [Coord.eval] at hb1
    rcases hrest with (((⟨⟨ha, ht2⟩, ha2⟩ | ⟨⟨ha, ht2⟩, ha2⟩) | ⟨⟨ha, ht2⟩, ha2⟩) |
        ⟨⟨hg, ha2⟩, hmid⟩) | ⟨⟨hg, ha2⟩, hmid⟩
    · rw [ha] at ha1; simp only [Coord.eval] at ha1; rw [← hv, ht2, ha2, hb2v, hb1, ← ha1]; rfl
    · rw [ha] at ha1; simp only [Coord.eval] at ha1; rw [← hv, ht2, ha2, hb2v, hb1, ← ha1]; rfl
    · rw [ha] at ha1; simp only [Coord.eval] at ha1; rw [← hv, ht2, ha2, hb2v, hb1, ← ha1]; rfl
    · rw [hg, hfl] at hgm; simp only [Guard.matches, Bool.and_eq_true, decide_eq_true_eq] at hgm
      rcases hmid with (⟨ha, ht2⟩ | ⟨ha, ht2⟩) | ⟨ha, ht2⟩ <;>
        (rw [ha] at ha1; simp only [Coord.eval] at ha1; rw [← hv, ht2, ha2, hb2v, hb1, ← ha1]
         simpa [swUFalseExt, Coord.eval, hb1] using congrArg (fun x => vid _ x j) hgm.1)
    · rw [hg, hfl] at hgm; simp only [Guard.matches, Bool.and_eq_true, decide_eq_true_eq] at hgm
      rcases hmid with (⟨ha, ht2⟩ | ⟨ha, ht2⟩) | ⟨ha, ht2⟩ <;>
        (rw [ha] at ha1; simp only [Coord.eval] at ha1; rw [← hv, ht2, ha2, hb2v, hb1, ← ha1]
         simpa [swUFalseExt, Coord.eval, hb1] using congrArg (fun x => vid _ x j) hgm.2)

-- External exit of `swU true sub j` (Channel 1).
private theorem out_swU_true {n : ℕ} {es : List (ℕ × ℕ)} {sub j v : ℕ}
    (h : Arc n es (vid (.swU true) sub j) v) :
    v = vid (.swW true) sub j ∨ v = swUTrueExt sub j := by
  obtain ⟨_, _, _, _, _, _, ha1, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => (τ.t₂ == .swW true && τ.a₂ == τ.a₁ && τ.b₂ == τ.b₁) ||
      (τ.b₁ == .var && τ.b₂ == .var &&
        ((τ.a₁ == .const 0 && τ.t₂ == .swV true && τ.a₂ == .const 1) ||
         (τ.a₁ == .const 1 && τ.t₂ == .swV true && τ.a₂ == .const 2) ||
         (τ.a₁ == .const 2 && τ.t₂ == .emid 0 && τ.a₂ == .const 0) ||
         (τ.a₁ == .const 3 && τ.t₂ == .swV true && τ.a₂ == .const 4) ||
         (τ.a₁ == .const 4 && τ.t₂ == .swV true && τ.a₂ == .const 5) ||
         (τ.a₁ == .const 5 && τ.t₂ == .emid 1 && τ.a₂ == .const 0) ||
         (τ.a₁ == .const 6 && τ.t₂ == .swV true && τ.a₂ == .const 7) ||
         (τ.a₁ == .const 7 && τ.t₂ == .swV true && τ.a₂ == .const 8) ||
         (τ.a₁ == .const 8 && τ.t₂ == .emid 2 && τ.a₂ == .const 0)))) (by decide) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨⟨ht2, ha2⟩, hb2⟩ | ⟨⟨hb1v, hb2v⟩, hrest⟩
  · left; rw [← hv, ht2, ha2, hb2, ha1, hb1]
  · right
    rw [hb1v] at hb1; simp only [Coord.eval] at hb1
    rcases hrest with (((((((⟨⟨ha, ht2⟩, ha2⟩ | ⟨⟨ha, ht2⟩, ha2⟩) | ⟨⟨ha, ht2⟩, ha2⟩) |
        ⟨⟨ha, ht2⟩, ha2⟩) | ⟨⟨ha, ht2⟩, ha2⟩) | ⟨⟨ha, ht2⟩, ha2⟩) | ⟨⟨ha, ht2⟩, ha2⟩) |
        ⟨⟨ha, ht2⟩, ha2⟩) | ⟨⟨ha, ht2⟩, ha2⟩ <;>
      (rw [ha] at ha1; simp only [Coord.eval] at ha1; rw [← hv, ht2, ha2, hb2v, hb1, ← ha1]; rfl)

private theorem out_vhub {n : ℕ} {es : List (ℕ × ℕ)} {u v : ℕ}
    (h : Arc n es (vid .vhub u 0) v) :
    (u < n ∧ ∃ c : Fin 3, v = vid (.ghub c) u 0) ∨ (u = n ∧ v = vid .ehub 0 0) := by
  obtain ⟨_, _, hu, _, hfl, hgm, ha1, _, hv, h1⟩ := arc_src_elim
    (fun τ => ((τ.t₂ == .ghub 0 || τ.t₂ == .ghub 1 || τ.t₂ == .ghub 2) &&
        τ.a₁ == .var && τ.a₂ == .var && τ.b₂ == .const 0) ||
      (τ.guard == .firstEdgeLastVert && τ.a₁ == .varSucc && τ.t₂ == .ehub &&
        τ.a₂ == .const 0 && τ.b₂ == .const 0)) (by decide) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨⟨⟨ht2, ha1v⟩, ha2v⟩, hb2⟩ | ⟨⟨⟨⟨hg, ha1v⟩, ht2⟩, ha2⟩, hb2⟩
  · left; rw [ha1v] at ha1; simp only [Coord.eval] at ha1; refine ⟨ha1 ▸ hu, ?_⟩
    rcases ht2 with (h' | h') | h'
    · exact ⟨0, by rw [← hv, h', ha2v, hb2, ha1]; rfl⟩
    · exact ⟨1, by rw [← hv, h', ha2v, hb2, ha1]; rfl⟩
    · exact ⟨2, by rw [← hv, h', ha2v, hb2, ha1]; rfl⟩
  · right; rw [hg, hfl] at hgm
    simp only [Guard.matches, Bool.and_eq_true, decide_eq_true_eq] at hgm
    rw [ha1v] at ha1; simp only [Coord.eval] at ha1
    exact ⟨by omega, by rw [← hv, ht2, ha2, hb2]; rfl⟩

private theorem out_mid {n : ℕ} {es : List (ℕ × ℕ)} {c : Fin 3} {u j v : ℕ}
    (h : Arc n es (vid (.mid c) u j) v) : v = vid (.ghub c) u (j + 1) := by
  obtain ⟨_, _, _, _, _, _, ha1, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => τ.t₂ == .ghub c && τ.a₁ == .var && τ.a₂ == .var && τ.b₁ == .var && τ.b₂ == .varSucc)
    (by fin_cases c <;> decide) h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨⟨ht2, ha1v⟩, ha2v⟩, hb1v⟩, hb2v⟩ := h1
  rw [ha1v] at ha1; rw [hb1v] at hb1; simp only [Coord.eval] at ha1 hb1
  rw [← hv, ht2, ha2v, hb2v, ha1, hb1]; rfl

private theorem out_ghub_end {n : ℕ} {es : List (ℕ × ℕ)} {c : Fin 3} {u v : ℕ}
    (h : Arc n es (vid (.ghub c) u es.length) v) : v = vid .vhub (u + 1) 0 := by
  obtain ⟨_, _, _, hcj, _, _, ha1, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => τ.b₁ == .var ||
      (τ.t₂ == .vhub && τ.a₁ == .var && τ.a₂ == .varSucc && τ.b₂ == .const 0))
    (by fin_cases c <;> decide) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with hbv | ⟨⟨⟨ht2, ha1v⟩, ha2v⟩, hb2⟩
  · rw [hbv] at hb1; simp only [Coord.eval] at hb1; omega
  · rw [ha1v] at ha1; simp only [Coord.eval] at ha1; rw [← hv, ht2, ha2v, hb2, ha1]; rfl

@[expose] public def leftFirst : Fin 3 → ℕ
  | 0 => 4 | 1 => 0 | 2 => 1

@[expose] public def leftSecond : Fin 3 → ℕ
  | 0 => 6 | 1 => 7 | 2 => 3

@[expose] public def rightSw : Fin 3 → ℕ
  | 0 => 2 | 1 => 5 | 2 => 8

private theorem out_ghub_lt {n : ℕ} {es : List (ℕ × ℕ)} {c : Fin 3} {u j v : ℕ}
    (hj : j < es.length) (h : Arc n es (vid (.ghub c) u j) v) :
    (u = (es.getD j (0, 0)).1 ∧ v = vid (.swV false) (leftFirst c) j) ∨
    (u = (es.getD j (0, 0)).2 ∧ v = vid (.swV false) (rightSw c) j) ∨
    (u ≠ (es.getD j (0, 0)).1 ∧ u ≠ (es.getD j (0, 0)).2 ∧ v = vid (.mid c) u j) := by
  obtain ⟨_, _, _, _, hfl, hgm, ha1, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => (τ.guard == .lastEdge && τ.b₁ == .varSucc) ||
      (τ.a₁ == .var && τ.b₁ == .var && τ.b₂ == .var &&
        ((τ.guard == .bypass && τ.t₂ == .mid c && τ.a₂ == .var) ||
         (τ.guard == .isU && τ.t₂ == .swV false && τ.a₂ == .const (leftFirst c)) ||
         (τ.guard == .isV && τ.t₂ == .swV false && τ.a₂ == .const (rightSw c)))))
    (by fin_cases c <;> decide) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨hg, hbv⟩ | ⟨⟨⟨ha1v, hb1v⟩, hb2v⟩, hrest⟩
  · rw [hg, hfl] at hgm; simp only [Guard.matches, decide_eq_true_eq] at hgm
    rw [hbv] at hb1; simp only [Coord.eval] at hb1; omega
  · rw [ha1v] at ha1; rw [hb1v] at hb1; simp only [Coord.eval] at ha1 hb1
    rcases hrest with (⟨⟨hg, ht2⟩, ha2⟩ | ⟨⟨hg, ht2⟩, ha2⟩) | ⟨⟨hg, ht2⟩, ha2⟩
    · right; right; rw [hg, hfl] at hgm
      simp only [Guard.matches, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hgm
      rw [ha1, hb1] at hgm
      exact ⟨hgm.1, hgm.2, by rw [← hv, ht2, ha2, hb2v, ha1, hb1]; rfl⟩
    · left; rw [hg, hfl] at hgm
      simp only [Guard.matches, Bool.and_eq_true, decide_eq_true_eq] at hgm; rw [ha1, hb1] at hgm
      exact ⟨hgm.1, by rw [← hv, ht2, ha2, hb2v, hb1]; rfl⟩
    · right; left; rw [hg, hfl] at hgm
      simp only [Guard.matches, Bool.and_eq_true, decide_eq_true_eq] at hgm; rw [ha1, hb1] at hgm
      exact ⟨hgm.2, by rw [← hv, ht2, ha2, hb2v, hb1]; rfl⟩

private theorem out_ehub_lt {n : ℕ} {es : List (ℕ × ℕ)} {j v : ℕ} (hj : j < es.length)
    (h : Arc n es (vid .ehub 0 j) v) :
    ∃ a : Fin 3, v = vid (.swV true) (3 * a.val) j := by
  obtain ⟨_, _, _, _, hfl, hgm, _, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => (τ.guard == .lastEdgeFirstVert && τ.b₁ == .varSucc) ||
      (τ.b₁ == .var && τ.t₂ == .swV true && τ.b₂ == .var &&
        (τ.a₂ == .const 0 || τ.a₂ == .const 3 || τ.a₂ == .const 6))) (by decide) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨hg, hbv⟩ | ⟨⟨⟨hb1v, ht2⟩, hb2v⟩, ha2⟩
  · rw [hg, hfl] at hgm; simp only [Guard.matches, Bool.and_eq_true, decide_eq_true_eq] at hgm
    rw [hbv] at hb1; simp only [Coord.eval] at hb1; omega
  · rw [hb1v] at hb1; simp only [Coord.eval] at hb1
    rcases ha2 with (h' | h') | h'
    · exact ⟨0, by rw [← hv, ht2, h', hb2v, hb1]; rfl⟩
    · exact ⟨1, by rw [← hv, ht2, h', hb2v, hb1]; rfl⟩
    · exact ⟨2, by rw [← hv, ht2, h', hb2v, hb1]; rfl⟩

private theorem out_emid {n : ℕ} {es : List (ℕ × ℕ)} {a : Fin 3} {j v : ℕ}
    (h : Arc n es (vid (.emid a) 0 j) v) : v = vid .ehub 0 (j + 1) := by
  obtain ⟨_, _, _, _, _, _, _, hb1, hv, h1⟩ := arc_src_elim
    (fun τ => τ.t₂ == .ehub && τ.a₂ == .const 0 && τ.b₁ == .var && τ.b₂ == .varSucc)
    (by fin_cases a <;> decide) h
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨ht2, ha2⟩, hb1v⟩, hb2v⟩ := h1
  rw [hb1v] at hb1; simp only [Coord.eval] at hb1; rw [← hv, ht2, ha2, hb2v, hb1]; rfl

-- Channel traversal lemma: if `P₂` enters `swV side sub j` from a non-`swZ` vertex, then switch
-- `(sub, j)` must have bit `!side`, and `P₂` must traverse `swV side → swU side → ext`, where
-- `ext` is an out-neighbor of `swU side` other than `swW side`.
private theorem channel_traverse {n : ℕ} {es : List (ℕ × ℕ)} {P₂ : List ℕ}
    {swBit : ℕ → ℕ → Bool}
    (hc₂ : P₂.IsChainFromTo (Arc n es) (vid .Y 0 0) (vid .Z 0 0)) (hnd₂ : P₂.Nodup)
    (hlock : ∀ sub < 9, ∀ j < es.length,
      AdjIn P₂ (vid .swB sub j) (vid (.swW (!(swBit sub j))) sub j) ∧
      AdjIn P₂ (vid (.swZ (!(swBit sub j))) sub j) (vid (.swV (swBit sub j)) sub j) ∧
      AdjIn P₂ (vid (.swV (swBit sub j)) sub j) (vid .swB (nextSub sub) (nextJ sub j)))
    {side : Bool} {sub j d : ℕ} (hsub : sub < 9) (hj : j < es.length)
    (hd : AdjIn P₂ d (vid (.swV side) sub j))
    (hdne : ∀ s, d ≠ vid (.swZ s) sub j) :
    swBit sub j = !side ∧
    ∃ ext, AdjIn P₂ (vid (.swU side) sub j) ext ∧ ext ≠ vid (.swW side) sub j := by
  have ne_vid {t₁ t₂ : VTag} (h : t₁ ≠ t₂) (a₁ b₁ a₂ b₂ : ℕ) :
      vid t₁ a₁ b₁ ≠ vid t₂ a₂ b₂ := fun heq => h (vid_inj heq).1
  obtain ⟨hBW, hZV, hVB⟩ := hlock sub hsub j hj
  have hbit : swBit sub j = !side := by
    by_contra hne
    have heq : swBit sub j = side := by cases h1 : swBit sub j <;> cases side <;> simp_all
    rw [heq] at hZV
    exact hdne (!side) (pred_unique_of_nodup hnd₂ hd hZV)
  refine ⟨hbit, ?_⟩
  obtain ⟨vV, hvV⟩ := exists_succ_adjIn hc₂ (adjIn_mem_right hd) (ne_vid (by simp) _ _ _ _)
  have hVU : AdjIn P₂ (vid (.swV side) sub j) (vid (.swU side) sub j) := by
    rcases out_swV (adjIn_arc hc₂.isChain hvV) with hEq | hEq
    · exact hEq ▸ hvV
    · have hsame := pred_unique_of_nodup hnd₂ (hEq ▸ hvV) hVB
      have hts := (vid_inj hsame).1
      rw [hbit] at hts
      cases side <;> simp at hts
  obtain ⟨ext, hext⟩ := exists_succ_adjIn hc₂ (adjIn_mem_right hVU) (ne_vid (by simp) _ _ _ _)
  refine ⟨ext, hext, fun hEq => ?_⟩
  rw [hbit, Bool.not_not] at hBW
  have hsame := pred_unique_of_nodup hnd₂ (hEq ▸ hext) hBW
  exact absurd (vid_inj hsame).1 (by simp)

-- Pure `Fin 3` consistency check: if vertex `u₁` opens `leftFirst c₁, leftSecond c₁`, vertex
-- `u₂` opens `rightSw c₂`, and edge branch `a` closes `3a, 3a+1, 3a+2`, then `c₁ ≠ c₂`.
private theorem fin3_proper_of_swBit {f : ℕ → Bool} {a c₁ c₂ : Fin 3}
    (hL1 : f (leftFirst c₁) = true) (hL2 : f (leftSecond c₁) = true)
    (hR : f (rightSw c₂) = true)
    (ha0 : f (3 * a.val) = false) (ha1 : f (3 * a.val + 1) = false)
    (ha2 : f (3 * a.val + 2) = false) : c₁ ≠ c₂ := by
  intro heq
  subst heq
  fin_cases a <;> fin_cases c₁ <;>
    simp only [leftFirst, leftSecond, rightSw] at hL1 hL2 hR ha0 ha1 ha2 <;>
    (first
      | exact Bool.false_ne_true (ha0.symm.trans hL1)
      | exact Bool.false_ne_true (ha0.symm.trans hL2)
      | exact Bool.false_ne_true (ha1.symm.trans hL1)
      | exact Bool.false_ne_true (ha1.symm.trans hL2)
      | exact Bool.false_ne_true (ha2.symm.trans hR))

-- Backward soundness: if `(evenInstance n es)` has a simple even-length path, then `(n, es)` is
-- 3-colorable.
public theorem colProper_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hn : 0 < n) (hm : 0 < es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hf : EvenLengthPathFeasible (evenInstance n es)) :
    ∃ c : ℕ → Fin 3, ColProper c es := by
  classical
  have ne_vid {t₁ t₂ : VTag} (h : t₁ ≠ t₂) (a₁ b₁ a₂ b₂ : ℕ) :
      vid t₁ a₁ b₁ ≠ vid t₂ a₂ b₂ := fun heq => h (vid_inj heq).1
  obtain ⟨P₁, P₂, hc₁, hnd₁, hc₂, hnd₂, hdisj⟩ :=
    (natPath_iff_disjoint_paths hn hm).1 ((feasible_iff_natPath n es).1 hf)
  obtain ⟨hchain, hvhub0⟩ := switch_chain_locked hc₁ hc₂ hdisj
  let swBit : ℕ → ℕ → Bool := fun sub j =>
    if h : 9 * j + sub < 9 * es.length then (hchain (9 * j + sub) h).choose else false
  have hlock : ∀ sub < 9, ∀ j < es.length,
      AdjIn P₂ (vid .swB sub j) (vid (.swW (!(swBit sub j))) sub j) ∧
      AdjIn P₂ (vid (.swZ (!(swBit sub j))) sub j) (vid (.swV (swBit sub j)) sub j) ∧
      AdjIn P₂ (vid (.swV (swBit sub j)) sub j) (vid .swB (nextSub sub) (nextJ sub j)) := by
    intro sub hsub j hj
    have hk : 9 * j + sub < 9 * es.length := by omega
    have hspec := (hchain (9 * j + sub) hk).choose_spec
    have hmod : (9 * j + sub) % 9 = sub := by omega
    have hdiv : (9 * j + sub) / 9 = j := by omega
    simp only [swBit, dite_eq_left hk]
    generalize (hchain (9 * j + sub) hk).choose = b at hspec ⊢
    rw [hmod, hdiv] at hspec
    exact ⟨hspec.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩
  -- Traverse one row `(u, col)` across all columns `j = 0 .. m`
  have row_run : ∀ (u : ℕ) (col : Fin 3), u < n → vid (.ghub col) u 0 ∈ P₂ →
      vid (.ghub col) u es.length ∈ P₂ ∧
      ∀ j < es.length,
        (u = (es.getD j (0, 0)).1 →
          swBit (leftFirst col) j = true ∧ swBit (leftSecond col) j = true) ∧
        (u = (es.getD j (0, 0)).2 → swBit (rightSw col) j = true) := by
    intro u col hu hstart
    have hstep : ∀ j ≤ es.length,
        vid (.ghub col) u j ∈ P₂ ∧
        ∀ j' < j,
          (u = (es.getD j' (0, 0)).1 →
            swBit (leftFirst col) j' = true ∧ swBit (leftSecond col) j' = true) ∧
          (u = (es.getD j' (0, 0)).2 → swBit (rightSw col) j' = true) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨hstart, fun _ h => (Nat.not_lt_zero _ h).elim⟩
      | succ j ih =>
        intro hjle
        have hj : j < es.length := by omega
        obtain ⟨hgj, hprev⟩ := ih (by omega)
        have hemem : es.getD j (0, 0) ∈ es := by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        have hne_uv : (es.getD j (0, 0)).1 ≠ (es.getD j (0, 0)).2 := (hb _ hemem).2.2
        obtain ⟨v, hv⟩ := exists_succ_adjIn hc₂ hgj (ne_vid (by simp) _ _ _ _)
        have hmid_and_bits : vid (.mid col) u j ∈ P₂ ∧
            (u = (es.getD j (0, 0)).1 →
              swBit (leftFirst col) j = true ∧ swBit (leftSecond col) j = true) ∧
            (u = (es.getD j (0, 0)).2 → swBit (rightSw col) j = true) := by
          rcases out_ghub_lt hj (adjIn_arc hc₂.isChain hv) with
            ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hnu1, hnu2, hv3⟩
          · -- Left endpoint `u = u_j`: traverse two Channel-0 switches
            have hsub1 : leftFirst col < 9 := by fin_cases col <;> decide
            have hsub2 : leftSecond col < 9 := by fin_cases col <;> decide
            obtain ⟨hb1, ext1, hext1, hext1ne⟩ := channel_traverse hc₂ hnd₂ hlock hsub1 hj
              (hv1 ▸ hv) (fun _ => ne_vid (by simp) _ _ _ _)
            have hv1' : ext1 = vid (.swV false) (leftSecond col) j := by
              have ho := (out_swU_false (adjIn_arc hc₂.isChain hext1)).resolve_left hext1ne
              have he : swUFalseExt es (leftFirst col) j = vid (.swV false) (leftSecond col) j := by
                fin_cases col <;> rfl
              exact ho.trans he
            obtain ⟨hb2, ext2, hext2, hext2ne⟩ := channel_traverse hc₂ hnd₂ hlock hsub2 hj
              (hv1' ▸ hext1) (fun _ => ne_vid (by simp) _ _ _ _)
            have hv2' : ext2 = vid (.mid col) u j := by
              have ho := (out_swU_false (adjIn_arc hc₂.isChain hext2)).resolve_left hext2ne
              have he : swUFalseExt es (leftSecond col) j =
                  vid (.mid col) (es.getD j (0, 0)).1 j := by
                fin_cases col <;> rfl
              exact ho.trans (hu1 ▸ he)
            exact ⟨hv2' ▸ adjIn_mem_right hext2, fun _ => ⟨hb1, hb2⟩,
              fun hu2 => (hne_uv (hu1.symm.trans hu2)).elim⟩
          · -- Right endpoint `u = v_j`: traverse one Channel-0 switch
            have hsubR : rightSw col < 9 := by fin_cases col <;> decide
            obtain ⟨hbR, extR, hextR, hextRne⟩ := channel_traverse hc₂ hnd₂ hlock hsubR hj
              (hv2 ▸ hv) (fun _ => ne_vid (by simp) _ _ _ _)
            have hvR' : extR = vid (.mid col) u j := by
              have ho := (out_swU_false (adjIn_arc hc₂.isChain hextR)).resolve_left hextRne
              have he : swUFalseExt es (rightSw col) j =
                  vid (.mid col) (es.getD j (0, 0)).2 j := by
                fin_cases col <;> rfl
              exact ho.trans (hu2 ▸ he)
            exact ⟨hvR' ▸ adjIn_mem_right hextR,
              fun hu1 => (hne_uv (hu1.symm.trans hu2)).elim, fun _ => hbR⟩
          · -- Bypass
            exact ⟨hv3 ▸ adjIn_mem_right hv,
              fun hu1 => (hnu1 hu1).elim, fun hu2 => (hnu2 hu2).elim⟩
        obtain ⟨vm, hvm⟩ := exists_succ_adjIn hc₂ hmid_and_bits.1 (ne_vid (by simp) _ _ _ _)
        have hgj1 : vid (.ghub col) u (j + 1) ∈ P₂ :=
          out_mid (adjIn_arc hc₂.isChain hvm) ▸ adjIn_mem_right hvm
        refine ⟨hgj1, fun j' hj' => ?_⟩
        by_cases hjeq : j' = j
        · subst hjeq; exact hmid_and_bits.2
        · exact hprev j' (by omega)
    exact hstep es.length le_rfl
  -- Walk vertex hubs `0 .. n`, choosing a color `c u` for each `u < n`
  have vert_walk : ∀ k ≤ n,
      vid .vhub k 0 ∈ P₂ ∧
      ∀ u < k, ∃ col : Fin 3, ∀ j < es.length,
        (u = (es.getD j (0, 0)).1 →
          swBit (leftFirst col) j = true ∧ swBit (leftSecond col) j = true) ∧
        (u = (es.getD j (0, 0)).2 → swBit (rightSw col) j = true) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hvhub0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      intro hkle
      obtain ⟨hvk, hprev⟩ := ih (by omega)
      obtain ⟨v, hv⟩ := exists_succ_adjIn hc₂ hvk (ne_vid (by simp) _ _ _ _)
      rcases out_vhub (adjIn_arc hc₂.isChain hv) with ⟨_, col, hvcol⟩ | ⟨heq, _⟩
      · obtain ⟨hgend, hbits⟩ := row_run k col (by omega) (hvcol ▸ adjIn_mem_right hv)
        obtain ⟨vn, hvn⟩ := exists_succ_adjIn hc₂ hgend (ne_vid (by simp) _ _ _ _)
        have hvk1 : vid .vhub (k + 1) 0 ∈ P₂ :=
          out_ghub_end (adjIn_arc hc₂.isChain hvn) ▸ adjIn_mem_right hvn
        refine ⟨hvk1, fun u hu => ?_⟩
        by_cases hueq : u = k
        · subst hueq; exact ⟨col, hbits⟩
        · exact hprev u (by omega)
      · omega
  obtain ⟨hvn, hcolors⟩ := vert_walk n le_rfl
  -- Step from `vhub n 0` to `ehub 0 0`
  have hehub0 : vid .ehub 0 0 ∈ P₂ := by
    obtain ⟨v, hv⟩ := exists_succ_adjIn hc₂ hvn (ne_vid (by simp) _ _ _ _)
    rcases out_vhub (adjIn_arc hc₂.isChain hv) with ⟨hlt, _⟩ | ⟨_, hv'⟩
    · exact absurd hlt (Nat.lt_irrefl n)
    · exact hv' ▸ adjIn_mem_right hv
  -- Walk edge hubs `0 .. m`, recording a witness color `a` for each edge `j < m`
  have edge_walk : ∀ j ≤ es.length,
      vid .ehub 0 j ∈ P₂ ∧
      ∀ j' < j, ∃ a : Fin 3,
        swBit (3 * a.val) j' = false ∧
        swBit (3 * a.val + 1) j' = false ∧
        swBit (3 * a.val + 2) j' = false := by
    intro j
    induction j with
    | zero => intro _; exact ⟨hehub0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ j ih =>
      intro hjle
      have hj : j < es.length := by omega
      obtain ⟨hej, hprev⟩ := ih (by omega)
      obtain ⟨v0, hv0⟩ := exists_succ_adjIn hc₂ hej (ne_vid (by simp) _ _ _ _)
      obtain ⟨a, hva⟩ := out_ehub_lt hj (adjIn_arc hc₂.isChain hv0)
      have hs0 : 3 * a.val < 9 := by omega
      have hs1 : 3 * a.val + 1 < 9 := by omega
      have hs2 : 3 * a.val + 2 < 9 := by omega
      obtain ⟨hb0, ext0, hext0, hext0ne⟩ := channel_traverse hc₂ hnd₂ hlock hs0 hj
        (hva ▸ hv0) (fun _ => ne_vid (by simp) _ _ _ _)
      have hv1 : ext0 = vid (.swV true) (3 * a.val + 1) j := by
        have ho := (out_swU_true (adjIn_arc hc₂.isChain hext0)).resolve_left hext0ne
        have he : swUTrueExt (3 * a.val) j = vid (.swV true) (3 * a.val + 1) j := by
          fin_cases a <;> rfl
        exact ho.trans he
      obtain ⟨hb1, ext1, hext1, hext1ne⟩ := channel_traverse hc₂ hnd₂ hlock hs1 hj
        (hv1 ▸ hext0) (fun _ => ne_vid (by simp) _ _ _ _)
      have hv2 : ext1 = vid (.swV true) (3 * a.val + 2) j := by
        have ho := (out_swU_true (adjIn_arc hc₂.isChain hext1)).resolve_left hext1ne
        have he : swUTrueExt (3 * a.val + 1) j = vid (.swV true) (3 * a.val + 2) j := by
          fin_cases a <;> rfl
        exact ho.trans he
      obtain ⟨hb2, ext2, hext2, hext2ne⟩ := channel_traverse hc₂ hnd₂ hlock hs2 hj
        (hv2 ▸ hext1) (fun _ => ne_vid (by simp) _ _ _ _)
      have hv3 : ext2 = vid (.emid a) 0 j := by
        have ho := (out_swU_true (adjIn_arc hc₂.isChain hext2)).resolve_left hext2ne
        have he : swUTrueExt (3 * a.val + 2) j = vid (.emid a) 0 j := by
          fin_cases a <;> rfl
        exact ho.trans he
      obtain ⟨ve, hve⟩ := exists_succ_adjIn hc₂ (hv3 ▸ adjIn_mem_right hext2)
        (ne_vid (by simp) _ _ _ _)
      have hej1 : vid .ehub 0 (j + 1) ∈ P₂ :=
        out_emid (adjIn_arc hc₂.isChain hve) ▸ adjIn_mem_right hve
      refine ⟨hej1, fun j' hj' => ?_⟩
      by_cases hjeq : j' = j
      · subst hjeq; exact ⟨a, hb0, hb1, hb2⟩
      · exact hprev j' (by omega)
  obtain ⟨_, hedge⟩ := edge_walk es.length le_rfl
  -- Assemble the proper 3-coloring
  let col : ℕ → Fin 3 := fun u =>
    if hu : u < n then (hcolors u hu).choose else 0
  refine ⟨col, fun e he => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hget : es.getD j (0, 0) = es[j] := List.getD_eq_getElem _ _ hj
  obtain ⟨hu1, hu2, _⟩ := hb es[j] (List.getElem_mem hj)
  obtain ⟨a, ha0, ha1, ha2⟩ := hedge j hj
  have hc1 := (hcolors es[j].1 hu1).choose_spec j hj
  have hc2 := (hcolors es[j].2 hu2).choose_spec j hj
  rw [hget] at hc1 hc2
  have hL := hc1.1 rfl
  have hR := hc2.2 rfl
  simp only [col, dite_eq_left hu1, dite_eq_left hu2]
  exact fin3_proper_of_swBit (f := fun s => swBit s j) hL.1 hL.2 hR ha0 ha1 ha2


end MetaMathlibExt.Complexity.NPComplete.EvenLengthPath.Internal
