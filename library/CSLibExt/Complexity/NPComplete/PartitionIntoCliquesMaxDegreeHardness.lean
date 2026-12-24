/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# SAT reduces to PARTITION INTO CLIQUES on graphs of maximum degree at most k

This module proves that SAT reduces to PARTITION INTO CLIQUES on graphs of maximum degree at most
`k`, for every fixed `k ≥ 3`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding

-- Method: VERTEX COVER maps to the line graph of a triangle-free graph that replaces each vertex
-- by a path and each edge by a path of length three; that line graph has maximum degree at most
-- `3`.

/-! ### The construction -/

private abbrev Vert := ℕ × ℕ × ℕ

-- Each of the first `r` vertices becomes a path of `2 * m + 1` vertices `(0, v, j)`.
private def pathEdges (r m : ℕ) : List (Vert × Vert) :=
  (List.range r).flatMap fun v => (List.range (2 * m)).map fun j => ((0, v, j), (0, v, j + 1))

-- Edge `t = (u, w)` becomes a path of length three from `(0, u, 2 t)` to `(0, w, 2 t)`.
private def gadgetEdges (E : List (ℕ × ℕ)) : List (Vert × Vert) :=
  E.zipIdx.flatMap fun et =>
    [((0, et.1.1, 2 * et.2), (1, et.2, 0)), ((1, et.2, 0), (1, et.2, 1)),
      ((1, et.2, 1), (0, et.1.2, 2 * et.2))]

private def rootEdges (r : ℕ) (E : List (ℕ × ℕ)) : List (Vert × Vert) :=
  pathEdges r E.length ++ gadgetEdges E

private def touches (e f : Vert × Vert) : Bool :=
  decide (e.1 = f.1) || decide (e.1 = f.2) || decide (e.2 = f.1) || decide (e.2 = f.2)

private def lineCell (ep fq : (Vert × Vert) × ℕ) : List (ℕ × ℕ) :=
  if decide (ep.2 < fq.2) && touches ep.1 fq.1 then [(ep.2, fq.2)] else []

private def lineRow (G : List (Vert × Vert)) (ep : (Vert × Vert) × ℕ) : List (ℕ × ℕ) :=
  G.zipIdx.flatMap (lineCell ep)

-- The line graph of an edge list, on the positions of the edges.
private def lineEdges (G : List (Vert × Vert)) : List (ℕ × ℕ) :=
  G.zipIdx.flatMap (lineRow G)

-- `c` caps the number of paths, so that the map is polynomial in its input.
private def gadgetC (c n : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : PartitionIntoCliquesInstance :=
  if n < k then (0, [], 0) else if E.length = 0 then (1, [], 1) else
    ((rootEdges (min n c) E).length, lineEdges (rootEdges (min n c) E),
      k + n * E.length + E.length)

/-! ### Polynomial time -/

private abbrev Inp := List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ

private theorem len_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode a).length ≤ (bitEncode (a, b)).length := by
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  omega

private theorem len_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode b).length ≤ (bitEncode (a, b)).length := by
  rw [PolyRaw.encode_pair, List.length_append]
  omega

private theorem polyVertEq : PolyRaw (fun p : Vert × Vert => decide (p.1 = p.2)) := by
  have h₁ : PolyRaw (fun p : Vert × Vert => decide (p.1.1 = p.2.1)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst)
      (PolyRaw.comp PolyRaw.snd PolyRaw.fst)) PolyRaw.natEq
  have h₂ : PolyRaw (fun p : Vert × Vert => decide (p.1.2.1 = p.2.2.1)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd_fst)
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd_fst)) PolyRaw.natEq
  have h₃ : PolyRaw (fun p : Vert × Vert => decide (p.1.2.2 = p.2.2.2)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd_snd)
      (PolyRaw.comp PolyRaw.snd PolyRaw.snd_snd)) PolyRaw.natEq
  refine (PolyRaw.boolOp and h₁ (PolyRaw.boolOp and h₂ h₃)).congr fun p => ?_
  obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := p
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [ha, hb, hc]

private theorem polyTouches :
    PolyRaw (fun p : (Vert × Vert) × (Vert × Vert) => touches p.1 p.2) := by
  have eq (f g : (Vert × Vert) × (Vert × Vert) → Vert) (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun p => decide (f p = g p)) := PolyRaw.comp (PolyRaw.pair hf hg) polyVertEq
  have a1 : PolyRaw (fun p : (Vert × Vert) × (Vert × Vert) => p.1.1) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have a2 : PolyRaw (fun p : (Vert × Vert) × (Vert × Vert) => p.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have b1 : PolyRaw (fun p : (Vert × Vert) × (Vert × Vert) => p.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have b2 : PolyRaw (fun p : (Vert × Vert) × (Vert × Vert) => p.2.2) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  exact (PolyRaw.boolOp or (PolyRaw.boolOp or (PolyRaw.boolOp or (eq _ _ a1 b1) (eq _ _ a1 b2))
    (eq _ _ a2 b1)) (eq _ _ a2 b2)).congr fun p => rfl

private abbrev Q := (List (Vert × Vert) × ((Vert × Vert) × ℕ)) × ((Vert × Vert) × ℕ)

private theorem polyLineEdges : PolyRaw (fun G : List (Vert × Vert) => lineEdges G) := by
  have q1 : PolyRaw (fun q : Q => q.1) := PolyRaw.fst
  have q2 : PolyRaw (fun q : Q => q.2) := PolyRaw.snd
  have q12 : PolyRaw (fun q : Q => q.1.2) := PolyRaw.comp (f := fun q : Q => q.1)
    (g := fun b => b.2) q1 PolyRaw.snd
  have q121 : PolyRaw (fun q : Q => q.1.2.1) := PolyRaw.comp (f := fun q : Q => q.1.2)
    (g := fun b => b.1) q12 PolyRaw.fst
  have q122 : PolyRaw (fun q : Q => q.1.2.2) := PolyRaw.comp (f := fun q : Q => q.1.2)
    (g := fun b => b.2) q12 PolyRaw.snd
  have q21 : PolyRaw (fun q : Q => q.2.1) := PolyRaw.comp (f := fun q : Q => q.2)
    (g := fun b => b.1) q2 PolyRaw.fst
  have q22 : PolyRaw (fun q : Q => q.2.2) := PolyRaw.comp (f := fun q : Q => q.2)
    (g := fun b => b.2) q2 PolyRaw.snd
  have hlt : PolyRaw (fun q : Q => decide (q.1.2.2 < q.2.2)) :=
    PolyRaw.comp (f := fun q : Q => (q.1.2.2, q.2.2)) (g := fun p : ℕ × ℕ => decide (p.1 < p.2))
      (PolyRaw.pair q122 q22) PolyRaw.natLt
  have htc : PolyRaw (fun q : Q => touches q.1.2.1 q.2.1) :=
    PolyRaw.comp (f := fun q : Q => (q.1.2.1, q.2.1))
      (g := fun p : (Vert × Vert) × (Vert × Vert) => touches p.1 p.2)
      (PolyRaw.pair q121 q21) polyTouches
  have hc : PolyRaw (fun q : Q => decide (q.1.2.2 < q.2.2) && touches q.1.2.1 q.2.1) :=
    PolyRaw.boolOp and hlt htc
  have hv : PolyRaw (fun q : Q => [(q.1.2.2, q.2.2)]) :=
    PolyRaw.singleton (PolyRaw.pair q122 q22)
  have hz : PolyRaw (fun p : List (Vert × Vert) × ((Vert × Vert) × ℕ) => p.1.zipIdx) :=
    PolyRaw.comp (f := fun p : List (Vert × Vert) × ((Vert × Vert) × ℕ) => p.1)
      (g := fun G : List (Vert × Vert) => G.zipIdx) PolyRaw.fst PolyRaw.zipIdx
  have hite : PolyRaw (fun q : Q => lineCell q.1.2 q.2) :=
    (PolyRaw.ite hc hv PolyRaw.nil).congr fun _ => rfl
  have hin : PolyRaw (fun p : List (Vert × Vert) × ((Vert × Vert) × ℕ) => lineRow p.1 p.2) :=
    (PolyRaw.listFlatMap (h := fun p : List (Vert × Vert) × ((Vert × Vert) × ℕ) => p.1.zipIdx)
      (f := fun p fq => lineCell p.2 fq) hz hite).congr fun _ => rfl
  have hG : PolyRaw (fun G : List (Vert × Vert) => G.zipIdx) := PolyRaw.zipIdx
  exact (PolyRaw.listFlatMap (h := fun G : List (Vert × Vert) => G.zipIdx)
    (f := lineRow) hG hin).congr fun _ => rfl

private theorem projN : PolyRaw (fun a : Inp => a.2.1) :=
  PolyRaw.comp (f := fun a : Inp => a.2) (g := fun b => b.1) PolyRaw.snd PolyRaw.fst

private theorem projE : PolyRaw (fun a : Inp => a.2.2.1) :=
  PolyRaw.comp (f := fun a : Inp => a.2) (g := fun b => b.2.1) PolyRaw.snd PolyRaw.snd_fst

private theorem projK : PolyRaw (fun a : Inp => a.2.2.2.1) :=
  PolyRaw.comp (f := fun a : Inp => a.2.2) (g := fun b => b.2.1)
    (PolyRaw.comp (f := fun a : Inp => a.2) (g := fun b => b.2) PolyRaw.snd PolyRaw.snd)
    PolyRaw.snd_fst

private theorem polyPathEdges : PolyRaw (fun a : Inp =>
    pathEdges (min a.2.1 a.1.length) a.2.2.1.length) := by
  have hn : PolyRaw (fun a : Inp => a.2.1) := projN
  have hl : PolyRaw (fun a : Inp => a.1.length) :=
    PolyRaw.comp (f := fun a : Inp => a.1) (g := fun l : List Bool => l.length) PolyRaw.fst
      PolyRaw.length
  have hr : PolyRaw (fun a : Inp => min a.2.1 a.1.length) :=
    (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hn hl) PolyRaw.natLt) hn hl).congr fun a => by
      by_cases h : a.2.1 < a.1.length
      · simp [h, Nat.min_eq_left h.le]
      · simp [h, Nat.min_eq_right (not_lt.mp h)]
  have hR : PolyRaw (fun a : Inp => List.range (min a.2.1 a.1.length)) :=
    PolyRaw.range hr Polynomial.X fun a => by
      obtain ⟨x, rest⟩ := a
      have h₁ := PolyRaw.length_le_encode_list x
      have h₂ := len_fst x rest
      simp only [Polynomial.eval_X]
      omega
  have hE : PolyRaw (fun a : Inp => a.2.2.1) := projE
  have hE' : PolyRaw (fun p : Inp × ℕ => p.1.2.2.1) :=
    PolyRaw.comp (f := fun p : Inp × ℕ => p.1) (g := fun a : Inp => a.2.2.1) PolyRaw.fst hE
  have hm' : PolyRaw (fun p : Inp × ℕ => p.1.2.2.1.length) :=
    PolyRaw.comp (f := fun p : Inp × ℕ => p.1.2.2.1) (g := fun l : List (ℕ × ℕ) => l.length) hE'
      PolyRaw.length
  have hm2 : PolyRaw (fun p : Inp × ℕ => 2 * p.1.2.2.1.length) :=
    PolyRaw.natMul (PolyRaw.const 2) hm'
  have hJ : PolyRaw (fun p : Inp × ℕ => List.range (2 * p.1.2.2.1.length)) :=
    PolyRaw.range hm2 (Polynomial.C 2 * Polynomial.X) fun p => by
      obtain ⟨⟨x, n, E, k, c⟩, v⟩ := p
      have h₁ := PolyRaw.length_le_encode_list E
      have h₂ := len_fst E (k, c)
      have h₃ := len_snd n (E, k, c)
      have h₄ := len_snd x (n, E, k, c)
      have h₅ := len_fst (x, n, E, k, c) v
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  have hqv : PolyRaw (fun q : (Inp × ℕ) × ℕ => q.1.2) :=
    PolyRaw.comp (f := fun q : (Inp × ℕ) × ℕ => q.1) (g := fun p : Inp × ℕ => p.2) PolyRaw.fst
      PolyRaw.snd
  have hqj : PolyRaw (fun q : (Inp × ℕ) × ℕ => q.2) := PolyRaw.snd
  have hqj' : PolyRaw (fun q : (Inp × ℕ) × ℕ => q.2 + 1) :=
    PolyRaw.comp (f := fun q : (Inp × ℕ) × ℕ => q.2) (g := fun j : ℕ => j + 1) hqj PolyRaw.succ
  have hv : PolyRaw (fun q : (Inp × ℕ) × ℕ => (((0 : ℕ), q.1.2, q.2), ((0 : ℕ), q.1.2, q.2 + 1))) :=
    PolyRaw.pair (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair hqv hqj))
      (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair hqv hqj'))
  exact PolyRaw.listFlatMap (h := fun a : Inp => List.range (min a.2.1 a.1.length))
    (f := fun a v => (List.range (2 * a.2.2.1.length)).map fun j => ((0, v, j), (0, v, j + 1)))
    hR (PolyRaw.listMap (h := fun p : Inp × ℕ => List.range (2 * p.1.2.2.1.length))
      (f := fun p j => ((0, p.2, j), (0, p.2, j + 1))) hJ hv)

private theorem polyGadgetEdges : PolyRaw (fun E : List (ℕ × ℕ) => gadgetEdges E) := by
  have het : PolyRaw (fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2) :=
    PolyRaw.snd (α := List (ℕ × ℕ))
  have he : PolyRaw (fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1) :=
    PolyRaw.comp (f := fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2) (g := fun b => b.1) het
      PolyRaw.fst
  have ht : PolyRaw (fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.2) :=
    PolyRaw.comp (f := fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2) (g := fun b => b.2) het
      PolyRaw.snd
  have h2t : PolyRaw (fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => 2 * p.2.2) :=
    PolyRaw.natMul (PolyRaw.const 2) ht
  have hu : PolyRaw (fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1.1) :=
    PolyRaw.comp (f := fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1) (g := fun b => b.1) he
      PolyRaw.fst
  have hw : PolyRaw (fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1.2) :=
    PolyRaw.comp (f := fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1) (g := fun b => b.2) he
      PolyRaw.snd
  have va : PolyRaw (fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => ((1 : ℕ), p.2.2, (0 : ℕ))) :=
    PolyRaw.pair (PolyRaw.const 1) (PolyRaw.pair ht (PolyRaw.const 0))
  have vb : PolyRaw (fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => ((1 : ℕ), p.2.2, (1 : ℕ))) :=
    PolyRaw.pair (PolyRaw.const 1) (PolyRaw.pair ht (PolyRaw.const 1))
  have vu : PolyRaw (fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => ((0 : ℕ), p.2.1.1, 2 * p.2.2)) :=
    PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair hu h2t)
  have vw : PolyRaw (fun p : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => ((0 : ℕ), p.2.1.2, 2 * p.2.2)) :=
    PolyRaw.pair (PolyRaw.const 0) (PolyRaw.pair hw h2t)
  exact PolyRaw.listFlatMap (h := fun E : List (ℕ × ℕ) => E.zipIdx)
    (f := fun _ et => [((0, et.1.1, 2 * et.2), (1, et.2, 0)), ((1, et.2, 0), (1, et.2, 1)),
      ((1, et.2, 1), (0, et.1.2, 2 * et.2))]) PolyRaw.zipIdx
    (PolyRaw.cons (PolyRaw.pair vu va) (PolyRaw.cons (PolyRaw.pair va vb)
      (PolyRaw.singleton (PolyRaw.pair vb vw))))

private theorem polyGadget :
    PolyRaw (fun a : Inp => gadgetC a.1.length a.2.1 a.2.2.1 a.2.2.2.1) := by
  have hn : PolyRaw (fun a : Inp => a.2.1) := projN
  have hE : PolyRaw (fun a : Inp => a.2.2.1) := projE
  have hk : PolyRaw (fun a : Inp => a.2.2.2.1) := projK
  have hm : PolyRaw (fun a : Inp => a.2.2.1.length) :=
    PolyRaw.comp (f := fun a : Inp => a.2.2.1) (g := fun l : List (ℕ × ℕ) => l.length) hE
      PolyRaw.length
  have hG : PolyRaw (fun a : Inp => rootEdges (min a.2.1 a.1.length) a.2.2.1) :=
    PolyRaw.append polyPathEdges (PolyRaw.comp (f := fun a : Inp => a.2.2.1)
      (g := fun E => gadgetEdges E) hE polyGadgetEdges)
  have hmain : PolyRaw (fun a : Inp => ((rootEdges (min a.2.1 a.1.length) a.2.2.1).length,
      lineEdges (rootEdges (min a.2.1 a.1.length) a.2.2.1),
      a.2.2.2.1 + a.2.1 * a.2.2.1.length + a.2.2.1.length)) :=
    PolyRaw.pair (PolyRaw.comp (f := fun a : Inp => rootEdges (min a.2.1 a.1.length) a.2.2.1)
      (g := fun G : List (Vert × Vert) => G.length) hG PolyRaw.length)
      (PolyRaw.pair (PolyRaw.comp (f := fun a : Inp => rootEdges (min a.2.1 a.1.length) a.2.2.1)
        (g := fun G => lineEdges G) hG polyLineEdges)
        (PolyRaw.natAdd (PolyRaw.natAdd hk (PolyRaw.natMul hn hm)) hm))
  have hlt : PolyRaw (fun a : Inp => decide (a.2.1 < a.2.2.2.1)) :=
    PolyRaw.comp (f := fun a : Inp => (a.2.1, a.2.2.2.1)) (g := fun p : ℕ × ℕ => decide (p.1 < p.2))
      (PolyRaw.pair hn hk) PolyRaw.natLt
  have heq : PolyRaw (fun a : Inp => decide (a.2.2.1.length = 0)) :=
    PolyRaw.comp (f := fun a : Inp => (a.2.2.1.length, 0))
      (g := fun p : ℕ × ℕ => decide (p.1 = p.2)) (PolyRaw.pair hm (PolyRaw.const 0)) PolyRaw.natEq
  refine (PolyRaw.ite hlt
    (PolyRaw.const ((0, [], 0) : PartitionIntoCliquesInstance))
    (PolyRaw.ite heq
      (PolyRaw.const ((1, [], 1) : PartitionIntoCliquesInstance)) hmain)).congr fun a => ?_
  simp only [gadgetC]
  by_cases h₁ : a.2.1 < a.2.2.2.1
  · simp [h₁]
  · by_cases h₂ : a.2.2.1.length = 0 <;> simp [h₁, h₂]


/-! ### Line graphs of edge lists -/

private def Ends (z : Vert) (e : Vert × Vert) : Prop := z = e.1 ∨ z = e.2

private instance (z : Vert) (e : Vert × Vert) : Decidable (Ends z e) := by
  unfold Ends; infer_instance

private theorem touches_iff (e f : Vert × Vert) :
    touches e f = true ↔ ∃ z, Ends z e ∧ Ends z f := by
  obtain ⟨a, b⟩ := e
  obtain ⟨c, d⟩ := f
  simp only [touches, Ends, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨a, Or.inl rfl, Or.inl h⟩
    · exact ⟨a, Or.inl rfl, Or.inr h⟩
    · exact ⟨b, Or.inr rfl, Or.inl h⟩
    · exact ⟨b, Or.inr rfl, Or.inr h⟩
  · rintro ⟨z, h1 | h1, h2 | h2⟩ <;> subst h1 <;> simp_all

private theorem touches_comm (e f : Vert × Vert) : touches e f = touches f e := by
  rw [Bool.eq_iff_iff, touches_iff, touches_iff]
  exact ⟨fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩, fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩⟩

private theorem mem_lineEdges {G : List (Vert × Vert)} {p q : ℕ} :
    (p, q) ∈ lineEdges G ↔
      ∃ (hp : p < G.length) (hq : q < G.length), p < q ∧ touches G[p] G[q] = true := by
  simp only [lineEdges, lineRow, lineCell, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨e, p'⟩, hep, ⟨f, q'⟩, hfq, hmem⟩
    by_cases hc : (decide (p' < q') && touches e f) = true
    · rw [ite_eq_left hc, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hp, he⟩ := List.getElem?_eq_some_iff.mp hep
      obtain ⟨hq, hf⟩ := List.getElem?_eq_some_iff.mp hfq
      refine ⟨hp, hq, hc.1, ?_⟩
      simp only at he hf
      rw [he, hf]
      exact hc.2
    · rw [ite_eq_right hc] at hmem
      simp at hmem
  · rintro ⟨hp, hq, hlt, ht⟩
    refine ⟨⟨G[p], p⟩, by simp [hp], ⟨G[q], q⟩, by simp [hq], ?_⟩
    simp [hlt, ht]

private theorem lineEdges_nodup (G : List (Vert × Vert)) : (lineEdges G).Nodup := by
  rw [lineEdges, List.nodup_flatMap]
  refine ⟨fun ep _ => ?_,
    (List.pairwise_map.mp (List.nodup_zipIdx_map_snd G)).imp fun {a b} hab => ?_⟩
  · rw [lineRow, List.nodup_flatMap]
    refine ⟨fun fq _ => ?_,
      (List.pairwise_map.mp (List.nodup_zipIdx_map_snd G)).imp fun {a b} hab => ?_⟩
    · unfold lineCell
      split <;> simp
    · intro x hx1 hx2
      unfold lineCell at hx1 hx2
      split at hx1 <;> split at hx2 <;> simp_all
  · intro x hx1 hx2
    simp only [lineRow, List.mem_flatMap] at hx1 hx2
    obtain ⟨c, -, hc⟩ := hx1
    obtain ⟨d, -, hd⟩ := hx2
    unfold lineCell at hc hd
    split at hc <;> split at hd <;> simp_all

private theorem adj_lineGraph {G : List (Vert × Vert)} {a b : Fin G.length} :
    (Cslib.Complexity.Karp.edgeGraph G.length (lineEdges G)).Adj a b ↔
      a ≠ b ∧ touches G[a.1] G[b.1] = true := by
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_lineEdges]
  constructor
  · rintro ⟨hne, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, by rw [touches_comm]; exact h⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact Or.inl ⟨a.2, b.2, hlt, h⟩
    · exact Or.inr ⟨b.2, a.2, hlt, by rw [touches_comm]; exact h⟩

-- No three vertices are pairwise joined by edges of the list.
private def TriangleFree (G : List (Vert × Vert)) : Prop :=
  ∀ e₁ ∈ G, ∀ e₂ ∈ G, ∀ e₃ ∈ G, ∀ x y z : Vert, x ≠ y → y ≠ z → x ≠ z →
    Ends x e₁ → Ends y e₁ → Ends y e₂ → Ends z e₂ → Ends x e₃ → Ends z e₃ → False

-- In a triangle-free graph, edges that pairwise share an endpoint all share one endpoint.
private theorem star {G : List (Vert × Vert)} (hprop : ∀ e ∈ G, e.1 ≠ e.2)
    (htf : TriangleFree G) (C : Set (Fin G.length))
    (hpw : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → touches G[a.1] G[b.1] = true)
    (a₀ : Fin G.length) (ha₀ : a₀ ∈ C) : ∃ z, ∀ b ∈ C, Ends z G[b.1] := by
  have hxa : Ends G[a₀.1].1 G[a₀.1] := Or.inl rfl
  have hya : Ends G[a₀.1].2 G[a₀.1] := Or.inr rfl
  by_cases hx : ∀ b ∈ C, Ends G[a₀.1].1 G[b.1]
  · exact ⟨_, hx⟩
  by_cases hy : ∀ b ∈ C, Ends G[a₀.1].2 G[b.1]
  · exact ⟨_, hy⟩
  simp only [not_forall, exists_prop] at hx hy
  obtain ⟨q, hq, hqx⟩ := hx
  obtain ⟨r, hr, hry⟩ := hy
  have hqa : q ≠ a₀ := by rintro rfl; exact hqx hxa
  have hra : r ≠ a₀ := by rintro rfl; exact hry hya
  obtain ⟨z₁, hz₁a, hz₁q⟩ := (touches_iff _ _).mp (hpw a₀ ha₀ q hq hqa.symm)
  have hqy : Ends G[a₀.1].2 G[q.1] := by
    rcases hz₁a with h | h
    · exact absurd (h ▸ hz₁q) hqx
    · exact h ▸ hz₁q
  obtain ⟨z₂, hz₂a, hz₂r⟩ := (touches_iff _ _).mp (hpw a₀ ha₀ r hr hra.symm)
  have hrx : Ends G[a₀.1].1 G[r.1] := by
    rcases hz₂a with h | h
    · exact h ▸ hz₂r
    · exact absurd (h ▸ hz₂r) hry
  have hqr : q ≠ r := by rintro rfl; exact hqx hrx
  obtain ⟨z, hzq, hzr⟩ := (touches_iff _ _).mp (hpw q hq r hr hqr)
  have hzx : z ≠ G[a₀.1].1 := by rintro rfl; exact hqx hzq
  have hzy : z ≠ G[a₀.1].2 := by rintro rfl; exact hry hzr
  exact (htf _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _) _ _ z
    (hprop _ (List.getElem_mem _)) hzy.symm hzx.symm hxa hya hqy hzq hrx hzr).elim

-- Partitions of the line graph into cliques are vertex covers of the graph.
private theorem feasible_iff {G : List (Vert × Vert)} (hprop : ∀ e ∈ G, e.1 ≠ e.2)
    (htf : TriangleFree G) (K : ℕ) :
    PartitionIntoCliquesFeasible (G.length, lineEdges G, K) ↔
      ∃ S : Finset Vert, S.card ≤ K ∧ ∀ e ∈ G, e.1 ∈ S ∨ e.2 ∈ S := by
  classical
  constructor
  · rintro ⟨k, hk, c, hc⟩
    have hstar (v : Fin G.length) : ∃ z, ∀ b : Fin G.length, c b = c v → Ends z G[b.1] :=
      star hprop htf {b | c b = c v}
        (fun a ha b hb hab => (adj_lineGraph.mp (hc (c v) ha hb hab)).2) v rfl
    let w : Fin k → Vert := fun j => if h : ∃ v, c v = j then (hstar h.choose).choose else (0, 0, 0)
    refine ⟨Finset.univ.image w, Finset.card_image_le.trans (by simpa using hk), fun e he => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hex : ∃ v', c v' = c ⟨i, hi⟩ := ⟨⟨i, hi⟩, rfl⟩
    have hends : Ends (w (c ⟨i, hi⟩)) G[i] := by
      simp only [w, dite_eq_left hex]
      exact (hstar hex.choose).choose_spec ⟨i, hi⟩ hex.choose_spec.symm
    rcases hends with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨c ⟨i, hi⟩, Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨c ⟨i, hi⟩, Finset.mem_univ _, h⟩)
  · rintro ⟨S, hS, hcov⟩
    let f : Fin G.length → S := fun v =>
      if h : G[v.1].1 ∈ S then ⟨_, h⟩
      else ⟨G[v.1].2, (hcov _ (List.getElem_mem _)).resolve_left h⟩
    have hf (v : Fin G.length) : Ends (f v).1 G[v.1] := by
      simp only [f]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨S.card, hS, fun v => S.equivFin (f v), fun j a ha b hb hab => ?_⟩
    have hfab : f a = f b := S.equivFin.injective (ha.trans hb.symm)
    exact adj_lineGraph.mpr ⟨hab, (touches_iff _ _).mpr ⟨(f a).1, hf a, hfab ▸ hf b⟩⟩

/-! ### The structure of the gadget graph -/

private theorem mem_pathEdges {r m : ℕ} {e : Vert × Vert} :
    e ∈ pathEdges r m ↔ ∃ v < r, ∃ j < 2 * m, e = ((0, v, j), (0, v, j + 1)) := by
  simp only [pathEdges, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨v, hv, j, hj, rfl⟩
    exact ⟨v, hv, j, hj, rfl⟩
  · rintro ⟨v, hv, j, hj, rfl⟩
    exact ⟨v, hv, j, hj, rfl⟩

private theorem mem_gadgetEdges {E : List (ℕ × ℕ)} {e : Vert × Vert} :
    e ∈ gadgetEdges E ↔ ∃ t u w, E[t]? = some (u, w) ∧
      (e = ((0, u, 2 * t), (1, t, 0)) ∨ e = ((1, t, 0), (1, t, 1)) ∨
        e = ((1, t, 1), (0, w, 2 * t))) := by
  simp only [gadgetEdges, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨⟨u, w⟩, t⟩, h, he⟩
    exact ⟨t, u, w, h, he⟩
  · rintro ⟨t, u, w, h, he⟩
    exact ⟨⟨⟨u, w⟩, t⟩, h, he⟩

private theorem mem_rootEdges {r : ℕ} {E : List (ℕ × ℕ)} {e : Vert × Vert} :
    e ∈ rootEdges r E ↔ (∃ v < r, ∃ j < 2 * E.length, e = ((0, v, j), (0, v, j + 1))) ∨
      ∃ t u w, E[t]? = some (u, w) ∧ (e = ((0, u, 2 * t), (1, t, 0)) ∨
        e = ((1, t, 0), (1, t, 1)) ∨ e = ((1, t, 1), (0, w, 2 * t))) := by
  rw [rootEdges, List.mem_append, mem_pathEdges, mem_gadgetEdges]

private theorem rootEdges_proper {r : ℕ} {E : List (ℕ × ℕ)} :
    ∀ e ∈ rootEdges r E, e.1 ≠ e.2 := by
  intro e he
  rcases mem_rootEdges.mp he with ⟨v, -, j, -, rfl⟩ | ⟨t, u, w, -, rfl | rfl | rfl⟩ <;> simp

private theorem rootEdges_nodup {r : ℕ} {E : List (ℕ × ℕ)} : (rootEdges r E).Nodup := by
  rw [rootEdges, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [pathEdges, List.nodup_flatMap]
    refine ⟨fun v _ => List.nodup_range.map fun j j' h => ?_,
      List.nodup_range.imp fun {a b} hab => ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact h.1.2.2
    · intro x hx1 hx2
      simp only [List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨j, -, rfl⟩ := hx1
      obtain ⟨j', -, h⟩ := hx2
      simp only [Prod.mk.injEq] at h
      exact hab h.1.2.1.symm
  · rw [gadgetEdges, List.nodup_flatMap]
    refine ⟨fun et _ => by simp,
      (List.pairwise_map.mp (List.nodup_zipIdx_map_snd E)).imp fun {a b} hab => ?_⟩
    intro x hx1 hx2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> omega
  · intro a ha b hb hab
    subst hab
    rcases mem_pathEdges.mp ha with ⟨v, -, j, -, rfl⟩
    rcases mem_gadgetEdges.mp hb with ⟨t, u, w, -, h | h | h⟩ <;> simp at h

private theorem length_rootEdges (r : ℕ) (E : List (ℕ × ℕ)) :
    (rootEdges r E).length = r * (2 * E.length) + 3 * E.length := by
  simp [rootEdges, pathEdges, gadgetEdges, List.length_flatMap, mul_comm]

-- `x` and `y` lie on a common edge.
private def Nb (G : List (Vert × Vert)) (x y : Vert) : Prop := ∃ e ∈ G, Ends x e ∧ Ends y e

private theorem Nb.symm {G : List (Vert × Vert)} {x y : Vert} (h : Nb G x y) : Nb G y x :=
  let ⟨e, he, hx, hy⟩ := h
  ⟨e, he, hy, hx⟩

private theorem ends_shape {r : ℕ} {E : List (ℕ × ℕ)} {x : Vert} {e : Vert × Vert}
    (he : e ∈ rootEdges r E) (hx : Ends x e) : x.1 = 0 ∨ ∃ t, x = (1, t, 0) ∨ x = (1, t, 1) := by
  rcases mem_rootEdges.mp he with ⟨v, -, j, -, rfl⟩ | ⟨t, u, w, -, rfl | rfl | rfl⟩ <;>
    rcases hx with rfl | rfl <;>
    first
    | exact Or.inl rfl
    | exact Or.inr ⟨_, Or.inl rfl⟩
    | exact Or.inr ⟨_, Or.inr rfl⟩

private theorem nb_a {r : ℕ} {E : List (ℕ × ℕ)} {t : ℕ} {y : Vert}
    (h : Nb (rootEdges r E) (1, t, 0) y) (hne : ((1, t, 0) : Vert) ≠ y) :
    ∃ u w, E[t]? = some (u, w) ∧ (y = (0, u, 2 * t) ∨ y = (1, t, 1)) := by
  obtain ⟨e, he, hx, hy⟩ := h
  rcases mem_rootEdges.mp he with ⟨v, -, j, -, rfl⟩ | ⟨t', u, w, ht', rfl | rfl | rfl⟩ <;>
    rcases hx with hx | hx <;> rcases hy with rfl | rfl <;> simp_all

private theorem nb_b {r : ℕ} {E : List (ℕ × ℕ)} {t : ℕ} {y : Vert}
    (h : Nb (rootEdges r E) (1, t, 1) y) (hne : ((1, t, 1) : Vert) ≠ y) :
    ∃ u w, E[t]? = some (u, w) ∧ (y = (1, t, 0) ∨ y = (0, w, 2 * t)) := by
  obtain ⟨e, he, hx, hy⟩ := h
  rcases mem_rootEdges.mp he with ⟨v, -, j, -, rfl⟩ | ⟨t', u, w, ht', rfl | rfl | rfl⟩ <;>
    rcases hx with hx | hx <;> rcases hy with rfl | rfl <;> simp_all

private theorem nb_path {r : ℕ} {E : List (ℕ × ℕ)} {x y : Vert} (h : Nb (rootEdges r E) x y)
    (hne : x ≠ y) (hx0 : x.1 = 0) (hy0 : y.1 = 0) :
    x.2.1 = y.2.1 ∧ (x.2.2 + 1 = y.2.2 ∨ y.2.2 + 1 = x.2.2) := by
  obtain ⟨e, he, hx, hy⟩ := h
  rcases mem_rootEdges.mp he with ⟨v, -, j, -, rfl⟩ | ⟨t', u, w, ht', rfl | rfl | rfl⟩ <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

-- No triangle passes through a vertex of an edge gadget.
private theorem tri_one {r : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2) {x y z : Vert}
    (hxy : Nb (rootEdges r E) x y) (hxz : Nb (rootEdges r E) x z) (hyz : Nb (rootEdges r E) y z)
    (hnxy : x ≠ y) (hnxz : x ≠ z) (hnyz : y ≠ z) (hx : x.1 ≠ 0) : False := by
  obtain ⟨e, he, hxe, -⟩ := id hxy
  rcases ends_shape he hxe with h0 | ⟨t, rfl | rfl⟩
  · exact hx h0
  · obtain ⟨u, w, h1, hy⟩ := nb_a hxy hnxy
    obtain ⟨u', w', h2, hz⟩ := nb_a hxz hnxz
    rw [h1, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have huw : u < w := hE (u, w) (List.mem_of_getElem? h1)
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact hnyz rfl
    · obtain ⟨u'', w'', h3, hy'⟩ := nb_b hyz.symm (Ne.symm hnyz)
      rw [h1, Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      rcases hy' with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
    · obtain ⟨u'', w'', h3, hz'⟩ := nb_b hyz (hnyz)
      rw [h1, Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      rcases hz' with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
    · exact hnyz rfl
  · obtain ⟨u, w, h1, hy⟩ := nb_b hxy hnxy
    obtain ⟨u', w', h2, hz⟩ := nb_b hxz hnxz
    rw [h1, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have huw : u < w := hE (u, w) (List.mem_of_getElem? h1)
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact hnyz rfl
    · obtain ⟨u'', w'', h3, hz'⟩ := nb_a hyz hnyz
      rw [h1, Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      rcases hz' with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
    · obtain ⟨u'', w'', h3, hy'⟩ := nb_a hyz.symm (Ne.symm hnyz)
      rw [h1, Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      rcases hy' with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
    · exact hnyz rfl

private theorem rootEdges_triangleFree {r : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2) :
    TriangleFree (rootEdges r E) := by
  intro e₁ he₁ e₂ he₂ e₃ he₃ x y z hxy hyz hxz hx1 hy1 hy2 hz2 hx3 hz3
  have Nxy : Nb _ x y := ⟨e₁, he₁, hx1, hy1⟩
  have Nyz : Nb _ y z := ⟨e₂, he₂, hy2, hz2⟩
  have Nxz : Nb _ x z := ⟨e₃, he₃, hx3, hz3⟩
  by_cases hx : x.1 = 0
  · by_cases hy : y.1 = 0
    · by_cases hz : z.1 = 0
      · obtain ⟨a1, b1⟩ := nb_path Nxy hxy hx hy
        obtain ⟨a2, b2⟩ := nb_path Nyz hyz hy hz
        obtain ⟨a3, b3⟩ := nb_path Nxz hxz hx hz
        omega
      · exact tri_one hE Nxz.symm Nyz.symm Nxy (Ne.symm hxz) (Ne.symm hyz) hxy hz
    · exact tri_one hE Nxy.symm Nyz Nxz (Ne.symm hxy) hyz hxz hy
  · exact tri_one hE Nxy Nxz Nyz hxy hxz hyz hx

/-! ### Vertex covers of the gadget graph -/

-- A cover of `G` gives a cover of the gadget graph with `n m + m` more vertices.
private theorem cover_of_vc {n k : ℕ} {E : List (ℕ × ℕ)} (hk : k ≤ n) {s : Finset ℕ}
    (hs : s.card = k) (hsn : s ⊆ Finset.range n) (hcov : ∀ e ∈ E, e.1 ∈ s ∨ e.2 ∈ s) :
    ∃ S : Finset Vert, S.card ≤ k + n * E.length + E.length ∧
      ∀ e ∈ rootEdges n E, e.1 ∈ S ∨ e.2 ∈ S := by
  classical
  let uOf : ℕ → ℕ := fun t => (E.getD t (0, 0)).1
  let S1 : Finset Vert := (s ×ˢ Finset.range (E.length + 1)).image fun p => (0, p.1, 2 * p.2)
  let S2 : Finset Vert :=
    ((Finset.range n \ s) ×ˢ Finset.range E.length).image fun p => (0, p.1, 2 * p.2 + 1)
  let S3 : Finset Vert :=
    (Finset.range E.length).image fun t => if uOf t ∈ s then (1, t, 1) else (1, t, 0)
  have m1 {v i : ℕ} (hv : v ∈ s) (hi : i ≤ E.length) : ((0, v, 2 * i) : Vert) ∈ S1 ∪ S2 ∪ S3 :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(v, i), Finset.mem_product.mpr ⟨hv, Finset.mem_range.mpr (by omega)⟩, rfl⟩))
  have m2 {v i : ℕ} (hv : v < n) (hvs : v ∉ s) (hi : i < E.length) :
      ((0, v, 2 * i + 1) : Vert) ∈ S1 ∪ S2 ∪ S3 :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(v, i), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv, hvs⟩,
        Finset.mem_range.mpr hi⟩, rfl⟩))
  have m3 {t : ℕ} (ht : t < E.length) :
      (if uOf t ∈ s then ((1, t, 1) : Vert) else (1, t, 0)) ∈ S1 ∪ S2 ∪ S3 :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩)
  refine ⟨S1 ∪ S2 ∪ S3, ?_, fun e he => ?_⟩
  · have h1 : S1.card ≤ k * (E.length + 1) := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, hs, Finset.card_range]
    have h2 : S2.card ≤ (n - k) * E.length := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_range, Finset.card_sdiff_of_subset hsn,
        Finset.card_range, hs]
    have h3 : S3.card ≤ E.length := Finset.card_image_le.trans (by rw [Finset.card_range])
    have h4 := Finset.card_union_le (S1 ∪ S2) S3
    have h5 := Finset.card_union_le S1 S2
    have h6 : k * (E.length + 1) + (n - k) * E.length + E.length = k + n * E.length + E.length := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left]
      ring
    omega
  · rcases mem_rootEdges.mp he with ⟨v, hv, j, hj, rfl⟩ | ⟨t, u, w, ht, rfl | rfl | rfl⟩
    · obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
      · by_cases hvs : v ∈ s
        · exact Or.inl (m1 hvs (by omega))
        · exact Or.inr (m2 hv hvs (by omega))
      · by_cases hvs : v ∈ s
        · refine Or.inr ?_
          have h := m1 (i := i + 1) hvs (by omega)
          rwa [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at h
        · exact Or.inl (m2 hv hvs (by omega))
    · have htm := (List.getElem?_eq_some_iff.mp ht).1
      have hut : uOf t = u := by simp [uOf, List.getD_eq_getElem?_getD, ht]
      by_cases hus : u ∈ s
      · exact Or.inl (m1 hus htm.le)
      · have h := m3 htm
        rw [hut, ite_eq_right hus] at h
        exact Or.inr h
    · have htm := (List.getElem?_eq_some_iff.mp ht).1
      have hut : uOf t = u := by simp [uOf, List.getD_eq_getElem?_getD, ht]
      by_cases hus : u ∈ s
      · have h := m3 htm
        rw [hut, ite_eq_left hus] at h
        exact Or.inr h
      · have h := m3 htm
        rw [hut, ite_eq_right hus] at h
        exact Or.inl h
    · have htm := (List.getElem?_eq_some_iff.mp ht).1
      have hut : uOf t = u := by simp [uOf, List.getD_eq_getElem?_getD, ht]
      by_cases hus : u ∈ s
      · have h := m3 htm
        rw [hut, ite_eq_left hus] at h
        exact Or.inl h
      · have hws : w ∈ s := (hcov (u, w) (List.mem_of_getElem? ht)).resolve_left hus
        exact Or.inr (m1 hws htm.le)

-- A set meeting each of a family of pairwise disjoint pairs has at least as many elements.
private theorem card_le_of_matching (I : Finset ℕ) (a b : ℕ → Vert) (T : Finset Vert)
    (hcov : ∀ i ∈ I, a i ∈ T ∨ b i ∈ T)
    (hinj : ∀ i ∈ I, ∀ i' ∈ I, (a i = a i' ∨ a i = b i' ∨ b i = a i' ∨ b i = b i') → i = i') :
    I.card ≤ T.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun i => if a i ∈ T then a i else b i)
    (fun i hi => ?_) (fun i hi i' hi' h => ?_)
  · simp only
    split
    · assumption
    · exact (hcov i hi).resolve_left ‹_›
  · simp only at h
    split at h <;> split at h <;> exact hinj i hi i' hi' (by tauto)

-- A cover of the gadget graph gives a cover of `G` with `n m + m` fewer vertices.
private theorem vc_of_cover {n k : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n)
    {S : Finset Vert} (hS : S.card ≤ k + n * E.length + E.length)
    (hcov : ∀ e ∈ rootEdges n E, e.1 ∈ S ∨ e.2 ∈ S) :
    ∃ s : Finset ℕ, s.card ≤ k ∧ s ⊆ Finset.range n ∧ ∀ e ∈ E, e.1 ∈ s ∨ e.2 ∈ s := by
  classical
  let P : ℕ → Finset Vert := fun v => S.filter fun x => x.1 = 0 ∧ x.2.1 = v
  let Q : ℕ → Finset Vert := fun t => S.filter fun x => x.1 = 1 ∧ x.2.1 = t
  have memP {v : ℕ} {x : Vert} : x ∈ P v ↔ x ∈ S ∧ x.1 = 0 ∧ x.2.1 = v := Finset.mem_filter
  have memQ {t : ℕ} {x : Vert} : x ∈ Q t ↔ x ∈ S ∧ x.1 = 1 ∧ x.2.1 = t := Finset.mem_filter
  have hpath (v : ℕ) (hv : v < n) (j : ℕ) (hj : j < 2 * E.length) :
      ((0, v, j) : Vert) ∈ S ∨ ((0, v, j + 1) : Vert) ∈ S :=
    hcov _ (mem_rootEdges.mpr (Or.inl ⟨v, hv, j, hj, rfl⟩))
  have hgad {t u w : ℕ} (ht : E[t]? = some (u, w)) :
      (((0, u, 2 * t) : Vert) ∈ S ∨ ((1, t, 0) : Vert) ∈ S) ∧
        (((1, t, 0) : Vert) ∈ S ∨ ((1, t, 1) : Vert) ∈ S) ∧
        (((1, t, 1) : Vert) ∈ S ∨ ((0, w, 2 * t) : Vert) ∈ S) :=
    ⟨hcov _ (mem_rootEdges.mpr (Or.inr ⟨t, u, w, ht, Or.inl rfl⟩)),
      hcov _ (mem_rootEdges.mpr (Or.inr ⟨t, u, w, ht, Or.inr (Or.inl rfl)⟩)),
      hcov _ (mem_rootEdges.mpr (Or.inr ⟨t, u, w, ht, Or.inr (Or.inr rfl)⟩))⟩
  -- Each path needs `m` vertices.
  have hP (v : ℕ) (hv : v < n) : E.length ≤ (P v).card := by
    have h := card_le_of_matching (Finset.range E.length) (fun i => (0, v, 2 * i))
      (fun i => (0, v, 2 * i + 1)) (P v) (fun i hi => ?_) (fun i _ i' _ h => ?_)
    · simpa using h
    · rw [Finset.mem_range] at hi
      rcases hpath v hv (2 * i) (by omega) with h | h
      · exact Or.inl (memP.mpr ⟨h, rfl, rfl⟩)
      · exact Or.inr (memP.mpr ⟨h, rfl, rfl⟩)
    · simp only [Prod.mk.injEq] at h
      omega
  -- A path with exactly `m` vertices in the cover misses its even positions.
  have hlight (v : ℕ) (hv : v < n) (hPv : (P v).card ≤ E.length) (t : ℕ) (ht : t ≤ E.length) :
      ((0, v, 2 * t) : Vert) ∉ S := by
    intro hmem
    have hmemP : ((0, v, 2 * t) : Vert) ∈ P v := memP.mpr ⟨hmem, rfl, rfl⟩
    have h := card_le_of_matching (Finset.range E.length)
      (fun i => if i < t then (0, v, 2 * i) else (0, v, 2 * i + 1))
      (fun i => if i < t then (0, v, 2 * i + 1) else (0, v, 2 * i + 2))
      ((P v).erase (0, v, 2 * t)) (fun i hi => ?_) (fun i _ i' _ h => ?_)
    · rw [Finset.card_range, Finset.card_erase_of_mem hmemP] at h
      have hpos : 0 < (P v).card := Finset.card_pos.mpr ⟨_, hmemP⟩
      omega
    · rw [Finset.mem_range] at hi
      by_cases hit : i < t
      · simp only [hit, ↓reduceIte]
        rcases hpath v hv (2 * i) (by omega) with h | h
        · refine Or.inl (Finset.mem_erase.mpr ⟨?_, memP.mpr ⟨h, rfl, rfl⟩⟩)
          simp only [ne_eq, Prod.mk.injEq, true_and]
          omega
        · refine Or.inr (Finset.mem_erase.mpr ⟨?_, memP.mpr ⟨h, rfl, rfl⟩⟩)
          simp only [ne_eq, Prod.mk.injEq, true_and]
          omega
      · simp only [hit, ↓reduceIte]
        rcases hpath v hv (2 * i + 1) (by omega) with h | h
        · refine Or.inl (Finset.mem_erase.mpr ⟨?_, memP.mpr ⟨h, rfl, rfl⟩⟩)
          simp only [ne_eq, Prod.mk.injEq, true_and]
          omega
        · refine Or.inr (Finset.mem_erase.mpr ⟨?_, memP.mpr ⟨h, rfl, rfl⟩⟩)
          simp only [ne_eq, Prod.mk.injEq, true_and]
          omega
    · by_cases hit : i < t <;> by_cases hit' : i' < t <;>
        simp only [hit, hit', ↓reduceIte, Prod.mk.injEq, true_and] at h <;> omega
  -- Each edge gadget needs one vertex, and two when both ends are light.
  have hQ1 (t : ℕ) (ht : t < E.length) : 1 ≤ (Q t).card := by
    obtain ⟨-, h, -⟩ := hgad (List.getElem?_eq_getElem ht)
    rcases h with h | h
    · exact Finset.card_pos.mpr ⟨_, memQ.mpr ⟨h, rfl, rfl⟩⟩
    · exact Finset.card_pos.mpr ⟨_, memQ.mpr ⟨h, rfl, rfl⟩⟩
  have hQ2 (t : ℕ) (ht : t < E.length) (hu : (P E[t].1).card ≤ E.length)
      (hw : (P E[t].2).card ≤ E.length) : 2 ≤ (Q t).card := by
    have hmem : E[t] ∈ E := List.getElem_mem ht
    obtain ⟨h1, -, h3⟩ := hgad (List.getElem?_eq_getElem ht)
    have ha := h1.resolve_left (hlight _ ((hE _ hmem).1.trans (hE _ hmem).2) hu t ht.le)
    have hb := h3.resolve_right (hlight _ (hE _ hmem).2 hw t ht.le)
    have hsub : ({(1, t, 0), (1, t, 1)} : Finset Vert) ⊆ Q t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact memQ.mpr ⟨ha, rfl, rfl⟩
      · exact memQ.mpr ⟨hb, rfl, rfl⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (by simp)] at this
  -- The fibers over path and gadget indices are disjoint parts of the cover.
  have hsum : ∑ v ∈ Finset.range n, (P v).card + ∑ t ∈ Finset.range E.length, (Q t).card ≤
      S.card := by
    let A := S.filter fun x => x.1 = 0 ∧ x.2.1 < n
    let B := S.filter fun x => x.1 = 1 ∧ x.2.1 < E.length
    have hA : ∑ v ∈ Finset.range n, (P v).card = A.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Vert => x.2.1) (t := Finset.range n)
        (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.2)]
      refine Finset.sum_congr rfl fun v hv => congrArg Finset.card ?_
      ext x
      simp only [P, A, Finset.mem_filter, Finset.mem_range] at hv ⊢
      constructor
      · rintro ⟨hx, h0, rfl⟩
        exact ⟨⟨hx, h0, hv⟩, rfl⟩
      · rintro ⟨⟨hx, h0, -⟩, rfl⟩
        exact ⟨hx, h0, rfl⟩
    have hB : ∑ t ∈ Finset.range E.length, (Q t).card = B.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Vert => x.2.1)
        (t := Finset.range E.length)
        (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.2)]
      refine Finset.sum_congr rfl fun t ht => congrArg Finset.card ?_
      ext x
      simp only [Q, B, Finset.mem_filter, Finset.mem_range] at ht ⊢
      constructor
      · rintro ⟨hx, h1, rfl⟩
        exact ⟨⟨hx, h1, ht⟩, rfl⟩
      · rintro ⟨⟨hx, h1, -⟩, rfl⟩
        exact ⟨hx, h1, rfl⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      have h0 := (Finset.mem_filter.mp hxA).2.1
      have h1 := (Finset.mem_filter.mp hxB).2.1
      omega
    rw [hA, hB, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  -- Count the heavy paths and the edges with two light ends.
  let heavy := (Finset.range n).filter fun v => E.length < (P v).card
  let L := (Finset.range E.length).filter fun t =>
    (P (E.getD t (0, 0)).1).card ≤ E.length ∧ (P (E.getD t (0, 0)).2).card ≤ E.length
  have hsumP : n * E.length + heavy.card ≤ ∑ v ∈ Finset.range n, (P v).card := by
    have h : ∑ v ∈ Finset.range n, (E.length + if E.length < (P v).card then 1 else 0) =
        n * E.length + heavy.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Finset.sum_boole, Nat.cast_id]
    rw [← h]
    refine Finset.sum_le_sum fun v hv => ?_
    split
    · omega
    · simpa using hP v (Finset.mem_range.mp hv)
  have hsumQ : E.length + L.card ≤ ∑ t ∈ Finset.range E.length, (Q t).card := by
    have h : ∑ t ∈ Finset.range E.length, (1 + if t ∈ L then 1 else 0) = E.length + L.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    rw [← h]
    refine Finset.sum_le_sum fun t ht => ?_
    have htm := Finset.mem_range.mp ht
    split
    · rename_i htL
      have hd : E.getD t (0, 0) = E[t] := List.getD_eq_getElem _ _ htm
      obtain ⟨-, hu, hw⟩ := Finset.mem_filter.mp htL
      rw [hd] at hu hw
      exact hQ2 t htm hu hw
    · simpa using hQ1 t htm
  refine ⟨heavy ∪ L.image fun t => (E.getD t (0, 0)).1, ?_, ?_, ?_⟩
  · have h1 := Finset.card_union_le heavy (L.image fun t => (E.getD t (0, 0)).1)
    have h2 : (L.image fun t => (E.getD t (0, 0)).1).card ≤ L.card := Finset.card_image_le
    omega
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (Finset.mem_filter.mp hv).1
    · obtain ⟨t, htL, rfl⟩ := Finset.mem_image.mp hv
      have htm := Finset.mem_range.mp (Finset.mem_filter.mp htL).1
      have hd : E.getD t (0, 0) = E[t] := List.getD_eq_getElem _ _ htm
      rw [hd, Finset.mem_range]
      have h := hE _ (List.getElem_mem htm)
      omega
  · intro e he
    obtain ⟨t, htm, rfl⟩ := List.getElem_of_mem he
    have hd : E.getD t (0, 0) = E[t] := List.getD_eq_getElem _ _ htm
    have hlt := hE _ he
    by_cases hu : E.length < (P E[t].1).card
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hlt.1.trans hlt.2), hu⟩))
    by_cases hw : E.length < (P E[t].2).card
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hlt.2, hw⟩))
    refine Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ?_, by rw [hd]⟩))
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htm, ?_⟩
    rw [hd]
    exact ⟨not_lt.mp hu, not_lt.mp hw⟩

/-! ### Degrees in the line graph -/

-- The positions of the edges at a vertex.
private def inc (G : List (Vert × Vert)) (z : Vert) : Finset (Fin G.length) :=
  Finset.univ.filter fun q => Ends z G[q.1]

private theorem card_inc_le {G : List (Vert × Vert)} (hG : G.Nodup) (z : Vert)
    (T : Finset (Vert × Vert)) (hT : ∀ e ∈ G, Ends z e → e ∈ T) : (inc G z).card ≤ T.card := by
  refine Finset.card_le_card_of_injOn (fun q => G[q.1]) (fun q hq => ?_) (fun q _ q' _ h => ?_)
  · exact hT _ (List.getElem_mem _) (Finset.mem_filter.mp hq).2
  · exact Fin.ext (hG.getElem_inj_iff.mp h)

private theorem inc_odd {r : ℕ} {E : List (ℕ × ℕ)} (v j : ℕ) (hj : j % 2 = 1) :
    (inc (rootEdges r E) (0, v, j)).card ≤ 2 := by
  refine (card_inc_le rootEdges_nodup _ {((0, v, j), (0, v, j + 1)), ((0, v, j - 1), (0, v, j))}
    fun e he hz => ?_).trans Finset.card_le_two
  rcases mem_rootEdges.mp he with ⟨v', -, j', -, rfl⟩ | ⟨t, u, w, -, rfl | rfl | rfl⟩
  · rcases hz with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨-, rfl, rfl⟩ := h <;> simp
  all_goals rcases hz with h | h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem inc_even {r : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2) (v j : ℕ) :
    (inc (rootEdges r E) (0, v, j)).card ≤ 3 := by
  let g : Vert × Vert := if (E.getD (j / 2) (0, 0)).1 = v then ((0, v, j), (1, j / 2, 0))
    else ((1, j / 2, 1), (0, v, j))
  refine (card_inc_le rootEdges_nodup _
    {((0, v, j), (0, v, j + 1)), ((0, v, j - 1), (0, v, j)), g} fun e he hz => ?_).trans
    Finset.card_le_three
  rcases mem_rootEdges.mp he with ⟨v', -, j', -, rfl⟩ | ⟨t, u, w, ht, rfl | rfl | rfl⟩
  · rcases hz with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨-, rfl, rfl⟩ := h <;> simp
  · rcases hz with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have hg : g = ((0, v, 2 * t), (1, t, 0)) := by
        simp [g, ht]
      simp [hg]
    · simp at h
  · rcases hz with h | h <;> simp at h
  · rcases hz with h | h
    · simp at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have huw : u < v := hE (u, v) (List.mem_of_getElem? ht)
      have hg : g = ((1, t, 1), (0, v, 2 * t)) := by
        simp [g, ht, huw.ne]
      simp [hg]

private theorem inc_gad {r : ℕ} {E : List (ℕ × ℕ)} (t b : ℕ) :
    (inc (rootEdges r E) (1, t, b)).card ≤ 2 := by
  let u := (E.getD t (0, 0)).1
  let w := (E.getD t (0, 0)).2
  let T : Finset (Vert × Vert) := if b = 0 then {((0, u, 2 * t), (1, t, 0)), ((1, t, 0), (1, t, 1))}
    else {((1, t, 0), (1, t, 1)), ((1, t, 1), (0, w, 2 * t))}
  have hT : T.card ≤ 2 := by
    simp only [T]
    split <;> exact Finset.card_le_two
  refine (card_inc_le rootEdges_nodup _ T fun e he hz => ?_).trans hT
  rcases mem_rootEdges.mp he with ⟨v', -, j', -, rfl⟩ | ⟨t', u', w', ht, rfl | rfl | rfl⟩
  · rcases hz with h | h <;> simp at h
  · rcases hz with h | h
    · simp at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have hu : u = u' := by simp [u, ht]
      simp [T, hu]
  · rcases hz with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨-, rfl, rfl⟩ := h <;>
      simp [T]
  · rcases hz with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have hw : w = w' := by simp [w, ht]
      simp [T, hw]
    · simp at h

private theorem inc_sum_le {r : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2)
    (p : Fin (rootEdges r E).length) :
    (inc (rootEdges r E) (rootEdges r E)[p.1].1).card +
      (inc (rootEdges r E) (rootEdges r E)[p.1].2).card ≤ 5 := by
  rcases mem_rootEdges.mp (List.getElem_mem p.2) with ⟨v, -, j, -, h⟩ | ⟨t, u, w, -, h | h | h⟩ <;>
    rw [h] <;> dsimp only
  · rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · have h1 := inc_even (r := r) hE v j
      have h2 := inc_odd (r := r) (E := E) v (j + 1) (by omega)
      omega
    · have h1 := inc_odd (r := r) (E := E) v j hj
      have h2 := inc_even (r := r) hE v (j + 1)
      omega
  · have h1 := inc_even (r := r) hE u (2 * t)
    have h2 := inc_gad (r := r) (E := E) t 0
    omega
  · have h1 := inc_gad (r := r) (E := E) t 0
    have h2 := inc_gad (r := r) (E := E) t 1
    omega
  · have h1 := inc_gad (r := r) (E := E) t 1
    have h2 := inc_even (r := r) hE w (2 * t)
    omega

-- Every vertex of the line graph has degree at most `3`.
private theorem degree_le {r : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < e.2)
    (p : Fin (rootEdges r E).length)
    [Fintype ((Cslib.Complexity.Karp.edgeGraph _ (lineEdges (rootEdges r E))).neighborSet p)] :
    (Cslib.Complexity.Karp.edgeGraph _ (lineEdges (rootEdges r E))).degree p ≤ 3 := by
  classical
  have hsub : (Cslib.Complexity.Karp.edgeGraph _ (lineEdges (rootEdges r E))).neighborFinset p ⊆
      (inc (rootEdges r E) (rootEdges r E)[p.1].1).erase p ∪
        (inc (rootEdges r E) (rootEdges r E)[p.1].2).erase p := by
    intro q hq
    rw [SimpleGraph.mem_neighborFinset, adj_lineGraph] at hq
    obtain ⟨hne, ht⟩ := hq
    obtain ⟨z, hzp, hzq⟩ := (touches_iff _ _).mp ht
    rcases hzp with rfl | rfl
    · exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzq⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzq⟩⟩)
  have hpx : p ∈ inc (rootEdges r E) (rootEdges r E)[p.1].1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have hpy : p ∈ inc (rootEdges r E) (rootEdges r E)[p.1].2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
  have h5 := inc_sum_le hE p
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((inc (rootEdges r E) (rootEdges r E)[p.1].1).erase p)
    ((inc (rootEdges r E) (rootEdges r E)[p.1].2).erase p)
  rw [Finset.card_erase_of_mem hpx, Finset.card_erase_of_mem hpy] at h2
  have h3 : 0 < (inc (rootEdges r E) (rootEdges r E)[p.1].1).card := Finset.card_pos.mpr ⟨p, hpx⟩
  have h4 : 0 < (inc (rootEdges r E) (rootEdges r E)[p.1].2).card := Finset.card_pos.mpr ⟨p, hpy⟩
  omega

/-! ### Correctness -/

open Cslib.Complexity.Karp (vertexCoverDec decodeKG encodeKG toGraph adjBits adjBits_comm pairs
  decodeKG_eq_some_iff kgDec_encodeKG_eq_true kgDec_of_decodeKG_eq_none)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits cliqueToDensest
  mem_edges edge_increasing)

private theorem toGraph_adj_iff {n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (a b : Fin n) : (toGraph n bits).Adj a b ↔
      (a.1, b.1) ∈ edgesOfBits n bits ∨ (b.1, a.1) ∈ edgesOfBits n bits := by
  constructor
  · rintro ⟨hne, hadj⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact Or.inl ((mem_edges hb h b.2).mpr hadj)
    · refine Or.inr ((mem_edges hb h a.2).mpr ?_)
      rw [adjBits_comm n bits b a]
      exact hadj
  · rintro (h | h)
    · have hlt := (edge_increasing h).1
      exact ⟨Fin.ne_of_val_ne hlt.ne, (mem_edges hb hlt b.2).mp h⟩
    · have hlt := (edge_increasing h).1
      refine ⟨Fin.ne_of_val_ne hlt.ne', ?_⟩
      rw [← adjBits_comm n bits b a]
      exact (mem_edges hb hlt a.2).mp h

private theorem yes_instance (k₀ : ℕ) :
    WellFormed k₀ ((1, [], 1) : PartitionIntoCliquesInstance) ∧
      PartitionIntoCliquesFeasible ((1, [], 1) : PartitionIntoCliquesInstance) := by
  classical
  refine ⟨⟨by simp [PartitionIntoCliques.WellFormed], fun v => ?_⟩,
    ⟨1, le_rfl, fun _ => 0, fun _ a _ b _ hab => absurd (Subsingleton.elim a b) hab⟩⟩
  have h := (Graph ((1, [], 1) : PartitionIntoCliquesInstance)).degree_lt_card_verts v
  simp only [Fintype.card_fin] at h
  omega

-- The decision is preserved on decoded VERTEX COVER instances.
private theorem main_iff {n k k₀ : ℕ} (hk₀ : 3 ≤ k₀) {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) (H : SimpleGraph (Fin n))
    (hH : ∀ a b : Fin n, H.Adj a b ↔ (a.1, b.1) ∈ E ∨ (b.1, a.1) ∈ E) :
    (∃ s : Finset (Fin n), s.card = k ∧ H.IsVertexCover (s : Set (Fin n))) ↔
      (WellFormed k₀ (gadgetC n n E k) ∧ PartitionIntoCliquesFeasible (gadgetC n n E k)) := by
  classical
  by_cases hnk : n < k
  · simp only [gadgetC, hnk, ↓reduceIte]
    constructor
    · rintro ⟨s, hs, -⟩
      have h := s.card_le_univ
      simp only [Fintype.card_fin] at h
      omega
    · rintro ⟨⟨⟨-, h, -⟩, -⟩, -⟩
      exact absurd h (lt_irrefl 0)
  by_cases hm : E.length = 0
  · have hE0 : E = [] := List.length_eq_zero_iff.mp hm
    simp only [gadgetC, hnk, hm, ↓reduceIte]
    refine iff_of_true ?_ (yes_instance k₀)
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := k) (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
    refine ⟨s, hs, fun a b hab => ?_⟩
    rw [hH, hE0] at hab
    simp at hab
  have hm1 : 1 ≤ E.length := Nat.one_le_iff_ne_zero.mpr hm
  have hEl : ∀ e ∈ E, e.1 < e.2 := fun e he => (hE e he).1
  simp only [gadgetC, hnk, hm, ↓reduceIte, min_self]
  rw [feasible_iff rootEdges_proper (rootEdges_triangleFree hEl)]
  have hWF : WellFormed k₀ ((rootEdges n E).length, lineEdges (rootEdges n E),
      k + n * E.length + E.length) := by
    refine ⟨⟨⟨lineEdges_nodup _, fun e he => ?_⟩, by dsimp only; omega, ?_⟩,
      fun v => (degree_le hEl v).trans hk₀⟩
    · obtain ⟨p, q⟩ := e
      obtain ⟨hp, hq, hpq, -⟩ := mem_lineEdges.mp he
      refine ⟨hp, hq, hpq.ne, fun h => ?_⟩
      obtain ⟨-, -, hqp, -⟩ := mem_lineEdges.mp h
      omega
    · dsimp only
      rw [length_rootEdges]
      have h1 : n ≤ n * E.length := Nat.le_mul_of_pos_right n hm1
      have h2 : n * (2 * E.length) = 2 * (n * E.length) := by ring
      omega
  rw [and_iff_right hWF]
  constructor
  · rintro ⟨s, hs, hcov⟩
    refine cover_of_vc (not_lt.mp hnk) (s := s.map Fin.valEmbedding) (by simp [hs])
      (fun v hv => ?_) (fun e he => ?_)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_range.mpr a.2
    · have h := hE e he
      rcases hcov ((hH ⟨e.1, h.1.trans h.2⟩ ⟨e.2, h.2⟩).mpr (Or.inl he)) with h1 | h1
      · exact Or.inl (Finset.mem_map.mpr ⟨_, h1, rfl⟩)
      · exact Or.inr (Finset.mem_map.mpr ⟨_, h1, rfl⟩)
  · rintro ⟨S, hS, hcov⟩
    obtain ⟨s, hs, -, hcovN⟩ := vc_of_cover hE hS hcov
    let s' : Finset (Fin n) := Finset.univ.filter fun a => a.1 ∈ s
    have hs' : s'.card ≤ k := (Finset.card_le_card_of_injOn Fin.val
      (fun a ha => (Finset.mem_filter.mp ha).2) (fun a _ b _ h => Fin.ext h)).trans hs
    have hcov' : H.IsVertexCover (s' : Set (Fin n)) := by
      intro a b hab
      simp only [s', Finset.coe_filter, Finset.mem_univ, true_and]
      rcases (hH a b).mp hab with h | h
      · exact hcovN _ h
      · exact (hcovN _ h).symm
    obtain ⟨t, hst, -, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s') hs'
      (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
    exact ⟨t, ht, hcov'.subset (Finset.coe_subset.mpr hst)⟩

open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyIte polyIsEmpty polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private theorem vertexCoverDec_polyManyOneRed (k₀ : ℕ) (hk₀ : 3 ≤ k₀) :
    Cslib.Complexity.PolyManyOneRed vertexCoverDec (partitionIntoCliquesMaxDegreeDec k₀) := by
  classical
  obtain ⟨F, hF, hFe⟩ := polyGadget
  have hno : partitionIntoCliquesMaxDegreeDec k₀
      (bitEncode ((0, [], 0) : PartitionIntoCliquesInstance)) = false := by
    simp [partitionIntoCliquesMaxDegreeDec, bitDecode_bitEncode, WellFormed,
      PartitionIntoCliques.WellFormed]
  refine ⟨fun x => if (cliqueToDensest x).isEmpty then
      bitEncode ((0, [], 0) : PartitionIntoCliquesInstance)
    else F (delimit (bitEncode x) ++ cliqueToDensest x),
    polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst _)
      ((polyPack polyEncode isPolyTime_cliqueToDensest).comp hF), fun x => ?_⟩
  cases hx : decodeKG x with
  | none =>
    have hc : cliqueToDensest x = [] := by simp [cliqueToDensest, hx]
    simp only [hc, List.isEmpty_nil, ↓reduceIte, hno]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    have hxe := decodeKG_eq_some_iff.mp hx
    by_cases hb : bits.length = (pairs n).length
    · have hc : cliqueToDensest x = bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
        simp [cliqueToDensest, hx, hb]
      have hlen : 0 < (cliqueToDensest x).length := by
        rw [hc, PolyRaw.encode_pair, List.length_append, length_delimit]
        omega
      have hne : (cliqueToDensest x).isEmpty = false := by
        cases h : cliqueToDensest x with
        | nil => rw [h] at hlen; simp at hlen
        | cons => rfl
      have hnx : n ≤ x.length := by
        rw [hxe]
        simp [encodeKG]
        omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [hc, ← PolyRaw.encode_pair, hFe]
      have hg : gadgetC x.length n (edgesOfBits n bits) k =
          gadgetC n n (edgesOfBits n bits) k := by
        simp only [gadgetC, Nat.min_eq_left hnx, min_self]
      simp only [hg, partitionIntoCliquesMaxDegreeDec, bitDecode_bitEncode]
      rw [hxe, Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, decide_eq_true_iff,
        and_iff_right hb]
      exact main_iff hk₀ (fun e he => ⟨(edge_increasing he).1, (edge_increasing he).2⟩)
        (toGraph n bits) (toGraph_adj_iff hb)
    · have hc : cliqueToDensest x = [] := by simp [cliqueToDensest, hx, hb]
      simp only [hc, List.isEmpty_nil, ↓reduceIte, hno]
      rw [hxe, vertexCoverDec, Bool.eq_false_iff, ne_eq, kgDec_encodeKG_eq_true]
      exact fun h => hb h.1

/-- **SAT reduces to PARTITION INTO CLIQUES on graphs of maximum degree at most `k` for every
fixed `k ≥ 3`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), Table 1; Cerioli, Faria, Ferreira,
Martinhon, Protti and Reed (2008); Garey and Johnson (1979), [GT15]. -/
public theorem satDec_polyManyOneRed_partitionIntoCliquesMaxDegree (k : ℕ) (_hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (partitionIntoCliquesMaxDegreeDec k) :=
  ((Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans
    Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec).trans
    Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec).trans
    (vertexCoverDec_polyManyOneRed k _hk)

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree
