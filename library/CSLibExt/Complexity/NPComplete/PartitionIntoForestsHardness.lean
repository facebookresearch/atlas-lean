/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoForestsDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import Mathlib.Data.List.TakeWhile

/-!
# SAT reduces to PARTITION INTO FORESTS

This module proves
`PartitionIntoForests.satDec_polyManyOneRed_partitionIntoForests` (in
`MetaMathlibExt.Complexity.NPComplete`): SAT has a polynomial-time many-one reduction to PARTITION
INTO FORESTS.

The reduction is derived here. It composes the SAT-to-3-COLOR reduction
`Cslib.Complexity.Karp.reduceCol` with a streaming edge-gadget transducer outputting a PARTITION
INTO FORESTS instance with bound `K = 3`. For each source edge `(u, v)` of a loop-free graph
`(n, es)`, the transducer allocates 12 fresh vertices `c, ..., c + 11` forming a complete
tripartite graph `K_{4,4,4}` with parts `{c, ..., c + 3}`, `{c + 4, ..., c + 7}` and
`{c + 8, ..., c + 11}` (48 edges), and joins both `u` and `v` to all 12 vertices (24 edges, for 72
edges in total per source edge). Three isolated vertices are added at the end so the vertex count
`n + 12 * es.length + 3` satisfies `3 ≤ |V|` unconditionally. Every gadget edge `(a, b)` satisfies
`b < a` and `c ≤ a < c + 12`, so the output edge list is well formed even when the source edge
list repeats an edge.

Correctness:
* Given a proper 3-coloring `f` of the source graph, assign color `f u` to `{c, ..., c + 3}`,
  color `f v` to `{c + 4, ..., c + 7}`, and the remaining third color to `{c + 8, ..., c + 11}` in
  the gadget of `(u, v)`. No internal edge of `K_{4,4,4}` is monochromatic, and each gadget vertex
  is monochromatic with at most one endpoint of its source edge, so every color class induces a
  star forest (hence is acyclic).
* Conversely, in any partition of the output graph into at most 3 forests, if `u` and `v` share a
  color `j₀` on an edge `(u, v)`, then at most one vertex of the `K_{4,4,4}` gadget can have color
  `j₀` (two such vertices form a 4-cycle with `u` and `v`), and neither of the two remaining colors
  can appear at least twice in two distinct parts (forming a 4-cycle in `K_{4,4,4}`), contradicting
  that each of the three parts has size 4. Thus the restriction to the original vertices is a
  proper 3-coloring.

The transducer is a multi-stack `TM2` machine adapted from the edge-gadget transducers in
`CSLibExt.Complexity.NPComplete.GraphColoring.Hardness` and
`CSLibExt.Complexity.NPComplete.CutCover`, reusing the stacks, configurations and unary-to-binary
converter helpers of `GraphColoring.Transducer`.

Sources:
For the underlying NP-hardness result:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT14] PARTITION INTO FORESTS
(not read; unverified);
S. L. Hakimi and E. F. Schmeichel, "A note on the vertex arboricity of a graph", SIAM Journal on
Discrete Mathematics 2 (1989), 64-67, doi:10.1137/0402007 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests

section Helpers

namespace Gadget

open Cslib.Complexity.Karp

/-- Offset of the first component of gadget pair `k` (`0 ≤ k < 72`) above the vertex counter `c`.
Pairs `0..11` join the 12 gadget vertices to `u`, pairs `12..23` join them to `v`, pairs `24..39`
connect part 1 to part 0, pairs `40..55` connect part 2 to part 0, and pairs `56..71` connect
part 2 to part 1. -/
private def fstOff (k : ℕ) : ℕ :=
  if k < 12 then k
  else if k < 24 then k - 12
  else if k < 40 then 4 + (k - 24) % 4
  else if k < 56 then 8 + (k - 40) % 4
  else if k < 72 then 8 + (k - 56) % 4
  else 0

/-- Source of the second component of gadget pair `k`. -/
private def sndSrc (k : ℕ) : GraphColoring.Transducer.Src :=
  if k < 12 then .u
  else if k < 24 then .v
  else .c

/-- Offset of the second component of gadget pair `k`. -/
private def sndOff (k : ℕ) : ℕ :=
  if k < 24 then 0
  else if k < 40 then (k - 24) / 4
  else if k < 56 then (k - 40) / 4
  else if k < 72 then 4 + (k - 56) / 4
  else 0

/-- Gadget edge `k` for the edge `(u, v)` with fresh vertices `c, ..., c + 11`. -/
private def gadgetF (u v c k : ℕ) : ℕ × ℕ :=
  (c + fstOff k, (sndSrc k).val c u v + sndOff k)

/-- The 72 edges replacing an edge `(u, v)` on the fresh vertices `c, ..., c + 11`. -/
private def gadget (u v c : ℕ) : List (ℕ × ℕ) :=
  (List.range' 0 72).map (gadgetF u v c)

/-- The gadgets of an edge list, twelve fresh vertices per edge, from `c` on. -/
private def gad : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | c, (u, v) :: es => gadget u v c ++ gad (c + 12) es

/-- The PARTITION INTO FORESTS instance produced from a graph `(n, es)`: `n + 12 * |es| + 3`
vertices, the gadget edges, and `K = 3`. -/
private def target (n : ℕ) (es : List (ℕ × ℕ)) : PartitionIntoForestsInstance :=
  (n + 12 * es.length + 3, gad n es, 3)

private theorem fstOff_le (k : ℕ) : fstOff k ≤ 11 := by
  unfold fstOff
  split_ifs <;> omega

private theorem sndOff_le (k : ℕ) : sndOff k ≤ 11 := by
  unfold sndOff
  split_ifs <;> omega

private theorem gadgetF_props {n u v c k : ℕ} (hc : n ≤ c) (hu : u < n) (hv : v < n)
    (hk : k < 72) :
    (gadgetF u v c k).2 < (gadgetF u v c k).1 ∧
      c ≤ (gadgetF u v c k).1 ∧ (gadgetF u v c k).1 < c + 12 ∧
      (c ≤ (gadgetF u v c k).2 ∨ (gadgetF u v c k).2 < n) := by
  unfold gadgetF fstOff sndSrc sndOff
  split_ifs <;> simp [GraphColoring.Transducer.Src.val] <;> omega

private theorem gadgetF_inj {u v c k₁ k₂ : ℕ} (hu : u < c) (hv : v < c) (huv : u ≠ v)
    (hk₁ : k₁ < 72) (hk₂ : k₂ < 72) (h : gadgetF u v c k₁ = gadgetF u v c k₂) : k₁ = k₂ := by
  unfold gadgetF fstOff sndSrc sndOff at h
  simp only [Prod.mk.injEq] at h
  split_ifs at h <;> simp [GraphColoring.Transducer.Src.val] at h <;> omega

private theorem gadget_nodup {u v c : ℕ} (hu : u < c) (hv : v < c) (huv : u ≠ v) :
    (gadget u v c).Nodup := by
  unfold gadget
  refine List.Nodup.map_on (fun k₁ hk₁ k₂ hk₂ h => ?_) List.nodup_range'
  simp only [List.mem_range'] at hk₁ hk₂
  exact gadgetF_inj hu hv huv (by omega) (by omega) h

private theorem gadget_props {n u v c : ℕ} (hc : n ≤ c) (hu : u < n) (hv : v < n) :
    ∀ e ∈ gadget u v c, e.2 < e.1 ∧ c ≤ e.1 ∧ e.1 < c + 12 ∧ (c ≤ e.2 ∨ e.2 < n) := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
  simp only [List.mem_range'] at hk
  exact gadgetF_props hc hu hv (by omega)

/-- Structural invariant of the gadget edge list. -/
private theorem gad_good (n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c → (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      (gad c es).Nodup ∧ ∀ e ∈ gad c es, e.2 < e.1 ∧ c ≤ e.1 ∧ e.1 < c + 12 * es.length ∧
        (c ≤ e.2 ∨ e.2 < n)
  | [], c, _, _ => by simp [gad]
  | (u, v) :: es, c, hc, hb => by
    have huv := hb (u, v) (by simp)
    simp only at huv
    obtain ⟨ihn, ihm⟩ := gad_good n es (c + 12) (by omega)
      (fun e he => hb e (List.mem_cons_of_mem _ he))
    have hp := gadget_props hc huv.1 huv.2.1
    refine ⟨?_, fun e he => ?_⟩
    · rw [gad, List.nodup_append]
      refine ⟨gadget_nodup (by omega) (by omega) huv.2.2, ihn, fun a ha b hb' hab => ?_⟩
      subst hab
      have h1 := (ihm a hb').2.1
      have h2 := (hp a ha).2.2.1
      omega
    · rw [gad, List.mem_append] at he
      simp only [List.length_cons]
      rcases he with he | he
      · have := hp e he
        omega
      · obtain ⟨h1, h2, h3, h4⟩ := ihm e he
        exact ⟨h1, by omega, by omega, by omega⟩

/-- The produced instance is well formed. -/
private theorem wellFormed_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : WellFormed (target n es) := by
  obtain ⟨hn, hm⟩ := gad_good n es n le_rfl hb
  refine ⟨⟨hn, fun e he => ?_⟩, by change 0 < 3; omega, by change 3 ≤ n + 12 * es.length + 3; omega⟩
  obtain ⟨h1, -, h2, -⟩ := hm e he
  change e.1 < n + 12 * es.length + 3 ∧ e.2 < n + 12 * es.length + 3 ∧ e.1 ≠ e.2 ∧
    (e.2, e.1) ∉ gad n es
  refine ⟨by omega, by omega, by omega, fun hr => ?_⟩
  have := (hm _ hr).1
  simp only at this
  omega

private theorem mem_gadget_u (u v c r : ℕ) (hr : r < 12) : (c + r, u) ∈ gadget u v c := by
  refine List.mem_map.2 ⟨r, List.mem_range'.2 ⟨r, by omega, by omega⟩, ?_⟩
  have h2 : r < 24 := by omega
  unfold gadgetF fstOff sndSrc sndOff
  simp [hr, h2, GraphColoring.Transducer.Src.val]

private theorem mem_gadget_v (u v c r : ℕ) (hr : r < 12) : (c + r, v) ∈ gadget u v c := by
  refine List.mem_map.2 ⟨12 + r, List.mem_range'.2 ⟨12 + r, by omega, by omega⟩, ?_⟩
  have h1 : ¬ 12 + r < 12 := by omega
  have h2 : 12 + r < 24 := by omega
  unfold gadgetF fstOff sndSrc sndOff
  simp [h1, h2, GraphColoring.Transducer.Src.val]

private theorem mem_gadget_part (u v c p₁ p₂ a b : ℕ) (hp₁ : p₁ < 3) (hp₂ : p₂ < 3)
    (hlt : p₁ < p₂) (ha : a < 4) (hb : b < 4) :
    (c + 4 * p₂ + b, c + 4 * p₁ + a) ∈ gadget u v c := by
  have cases_p : (p₁ = 0 ∧ p₂ = 1) ∨ (p₁ = 0 ∧ p₂ = 2) ∨ (p₁ = 1 ∧ p₂ = 2) := by omega
  rcases cases_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine List.mem_map.2
      ⟨24 + 4 * a + b, List.mem_range'.2 ⟨24 + 4 * a + b, by omega, by omega⟩, ?_⟩
    unfold gadgetF fstOff sndSrc sndOff
    split_ifs <;> simp [GraphColoring.Transducer.Src.val] <;> omega
  · refine List.mem_map.2
      ⟨40 + 4 * a + b, List.mem_range'.2 ⟨40 + 4 * a + b, by omega, by omega⟩, ?_⟩
    unfold gadgetF fstOff sndSrc sndOff
    split_ifs <;> simp [GraphColoring.Transducer.Src.val] <;> omega
  · refine List.mem_map.2
      ⟨56 + 4 * a + b, List.mem_range'.2 ⟨56 + 4 * a + b, by omega, by omega⟩, ?_⟩
    unfold gadgetF fstOff sndSrc sndOff
    split_ifs <;> simp [GraphColoring.Transducer.Src.val] <;> omega

/-- For `a ≠ b` in `Fin 3`, `-(a + b)` is the unique color different from both.
On equal inputs it returns `a`. -/
private def thirdColor (a b : Fin 3) : Fin 3 := -(a + b)

private theorem thirdColor_ne : ∀ a b : Fin 3, a ≠ b →
    thirdColor a b ≠ a ∧ thirdColor a b ≠ b := by
  decide

/-- Extend a 3-coloring of the original vertices to the `K_{4,4,4}` gadget vertices of each edge:
part 0 gets `f u`, part 1 gets `f v`, and part 2 gets the remaining color. -/
private def ext (f : ℕ → Fin 3) : ℕ → List (ℕ × ℕ) → ℕ → Fin 3
  | _, [] => f
  | c, (u, v) :: es => fun x =>
      if c ≤ x ∧ x < c + 4 then f u
      else if c + 4 ≤ x ∧ x < c + 8 then f v
      else if c + 8 ≤ x ∧ x < c + 12 then thirdColor (f u) (f v)
      else ext f (c + 12) es x

/-- Under the extension of a proper coloring, the unique same-color original neighbor
of each gadget vertex in parts 0 and 1. -/
private def parent : ℕ → List (ℕ × ℕ) → ℕ → ℕ
  | _, [] => fun x => x
  | c, (u, v) :: es => fun x =>
      if c ≤ x ∧ x < c + 4 then u
      else if c + 4 ≤ x ∧ x < c + 8 then v
      else parent (c + 12) es x

private theorem ext_lt (f : ℕ → Fin 3) :
    ∀ (es : List (ℕ × ℕ)) (c x : ℕ), x < c → ext f c es x = f x
  | [], _, _, _ => rfl
  | (_, _) :: es, c, x, hx => by
    simp only [ext, show ¬ (c ≤ x ∧ x < c + 4) by omega,
      show ¬ (c + 4 ≤ x ∧ x < c + 8) by omega, show ¬ (c + 8 ≤ x ∧ x < c + 12) by omega, ite_false]
    exact ext_lt f es (c + 12) x (by omega)

/-- Under the extended coloring of a proper 3-coloring, every monochromatic gadget edge joins a
gadget vertex `e.1 ≥ n` to its unique original parent `e.2 < n`. -/
private theorem mono_edge_star (f : ℕ → Fin 3) (n : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ), n ≤ c → (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      ColProper f es →
      ∀ e ∈ gad c es, ext f c es e.1 = ext f c es e.2 →
        e.2 < n ∧ n ≤ e.1 ∧ parent c es e.1 = e.2
  | [], _, _, _, _ => by simp [gad]
  | (u, v) :: es, c, hc, hb, hf => by
    have huv := hb (u, v) (by simp)
    simp only at huv
    have hfuv : f u ≠ f v := hf (u, v) (by simp)
    obtain ⟨h3u, h3v⟩ := thirdColor_ne (f u) (f v) hfuv
    have ih := mono_edge_star f n es (c + 12) (by omega)
      (fun e he => hb e (List.mem_cons_of_mem _ he))
      (fun e he => hf e (List.mem_cons_of_mem _ he))
    have htail_ext : ∀ x, (x < n ∨ c + 12 ≤ x) →
        ext f c ((u, v) :: es) x = ext f (c + 12) es x := by
      rintro x (hx | hx)
      · rw [ext_lt f ((u, v) :: es) c x (by omega), ext_lt f es (c + 12) x (by omega)]
      · simp only [ext, show ¬ (c ≤ x ∧ x < c + 4) by omega,
          show ¬ (c + 4 ≤ x ∧ x < c + 8) by omega, show ¬ (c + 8 ≤ x ∧ x < c + 12) by omega,
          ite_false]
    have htail_par : ∀ x, c + 12 ≤ x → parent c ((u, v) :: es) x = parent (c + 12) es x := by
      intro x hx
      simp only [parent, show ¬ (c ≤ x ∧ x < c + 4) by omega,
        show ¬ (c + 4 ≤ x ∧ x < c + 8) by omega, ite_false]
    intro e he hcol
    rw [gad, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
      simp only [List.mem_range'] at hk
      have hfu : ext f c ((u, v) :: es) u = f u := ext_lt f _ c u (by omega)
      have hfv : ext f c ((u, v) :: es) v = f v := ext_lt f _ c v (by omega)
      by_cases h1 : k < 12
      · have hge : gadgetF u v c k = (c + k, u) := by
          unfold gadgetF fstOff sndSrc sndOff
          simp [h1, show k < 24 by omega, GraphColoring.Transducer.Src.val]
        rw [hge] at hcol ⊢
        simp only [hfu] at hcol
        by_cases ha : k < 4
        · refine ⟨huv.1, by omega, ?_⟩
          simp [parent, show c ≤ c + k ∧ c + k < c + 4 by omega]
        · by_cases hb' : k < 8
          · simp only [ext, show ¬ (c ≤ c + k ∧ c + k < c + 4) by omega,
              show c + 4 ≤ c + k ∧ c + k < c + 8 by omega, ite_false] at hcol
            exact absurd hcol.symm hfuv
          · simp only [ext, show ¬ (c ≤ c + k ∧ c + k < c + 4) by omega,
              show ¬ (c + 4 ≤ c + k ∧ c + k < c + 8) by omega,
              show c + 8 ≤ c + k ∧ c + k < c + 12 by omega, ite_false] at hcol
            exact absurd hcol h3u
      · by_cases h2 : k < 24
        · have hge : gadgetF u v c k = (c + (k - 12), v) := by
            unfold gadgetF fstOff sndSrc sndOff; simp [h1, h2, GraphColoring.Transducer.Src.val]
          rw [hge] at hcol ⊢
          simp only [hfv] at hcol
          by_cases ha : k - 12 < 4
          · simp only [ext, show c ≤ c + (k - 12) ∧ c + (k - 12) < c + 4 by omega] at hcol
            exact absurd hcol hfuv
          · by_cases hb' : k - 12 < 8
            · refine ⟨huv.2.1, by omega, ?_⟩
              have hno : ¬ (c ≤ c + (k - 12) ∧ c + (k - 12) < c + 4) := by omega
              have hyes : c + 4 ≤ c + (k - 12) ∧ c + (k - 12) < c + 8 := by omega
              dsimp only [parent]
              rw [ite_eq_right (fun h => absurd h hno), ite_eq_left hyes]
            · simp only [ext, show ¬ (c ≤ c + (k - 12) ∧ c + (k - 12) < c + 4) by omega,
                show ¬ (c + 4 ≤ c + (k - 12) ∧ c + (k - 12) < c + 8) by omega,
                show c + 8 ≤ c + (k - 12) ∧ c + (k - 12) < c + 12 by omega, ite_false] at hcol
              exact absurd hcol h3v
        · by_cases h3 : k < 40
          · have hge : gadgetF u v c k = (c + (4 + (k - 24) % 4), c + (k - 24) / 4) := by
              unfold gadgetF fstOff sndSrc sndOff
              simp [h1, h2, h3, GraphColoring.Transducer.Src.val]
            rw [hge] at hcol
            simp only [ext,
              show ¬ (c ≤ c + (4 + (k - 24) % 4) ∧ c + (4 + (k - 24) % 4) < c + 4) by omega,
              show c + 4 ≤ c + (4 + (k - 24) % 4) ∧ c + (4 + (k - 24) % 4) < c + 8 by omega,
              show c ≤ c + (k - 24) / 4 ∧ c + (k - 24) / 4 < c + 4 by omega, ite_false] at hcol
            exact absurd hcol.symm hfuv
          · by_cases h4 : k < 56
            · have hge : gadgetF u v c k = (c + (8 + (k - 40) % 4), c + (k - 40) / 4) := by
                unfold gadgetF fstOff sndSrc sndOff
                simp [h1, h2, h3, h4, GraphColoring.Transducer.Src.val]
              rw [hge] at hcol
              simp only [ext,
                show ¬ (c ≤ c + (8 + (k - 40) % 4) ∧ c + (8 + (k - 40) % 4) < c + 4) by omega,
                show ¬ (c + 4 ≤ c + (8 + (k - 40) % 4) ∧ c + (8 + (k - 40) % 4) < c + 8) by omega,
                show c + 8 ≤ c + (8 + (k - 40) % 4) ∧ c + (8 + (k - 40) % 4) < c + 12 by omega,
                show c ≤ c + (k - 40) / 4 ∧ c + (k - 40) / 4 < c + 4 by omega, ite_false] at hcol
              exact absurd hcol h3u
            · have h5 : k < 72 := by omega
              have hge : gadgetF u v c k = (c + (8 + (k - 56) % 4), c + (4 + (k - 56) / 4)) := by
                unfold gadgetF fstOff sndSrc sndOff
                simp [h1, h2, h3, h4, h5, GraphColoring.Transducer.Src.val]
              rw [hge] at hcol
              simp only [ext,
                show ¬ (c ≤ c + (8 + (k - 56) % 4) ∧ c + (8 + (k - 56) % 4) < c + 4) by omega,
                show ¬ (c + 4 ≤ c + (8 + (k - 56) % 4) ∧ c + (8 + (k - 56) % 4) < c + 8) by omega,
                show c + 8 ≤ c + (8 + (k - 56) % 4) ∧ c + (8 + (k - 56) % 4) < c + 12 by omega,
                show ¬ (c ≤ c + (4 + (k - 56) / 4) ∧ c + (4 + (k - 56) / 4) < c + 4) by omega,
                show c + 4 ≤ c + (4 + (k - 56) / 4) ∧ c + (4 + (k - 56) / 4) < c + 8 by omega,
                ite_false] at hcol
              exact absurd hcol h3v
    · obtain ⟨-, h1, -, h2⟩ := (gad_good n es (c + 12) (by omega)
        (fun e' he' => hb e' (List.mem_cons_of_mem _ he'))).2 e he
      rw [htail_ext e.1 (Or.inr h1), htail_ext e.2 (by omega)] at hcol
      obtain ⟨r1, r2, r3⟩ := ih e he hcol
      exact ⟨r1, r2, by rw [htail_par e.1 h1]; exact r3⟩

/-- A bipartite graph with the centers as one side and every vertex of the other side
of degree at most one is acyclic. -/
private theorem isAcyclic_of_starForest {V : Type*} {H : SimpleGraph V} (isCenter : V → Prop)
    (hcross : ∀ u v, H.Adj u v → (isCenter u ∧ ¬ isCenter v) ∨ (isCenter v ∧ ¬ isCenter u))
    (huniq : ∀ y, ¬ isCenter y → ∀ u v, H.Adj y u → H.Adj y v → u = v) : H.IsAcyclic := by
  classical
  have no_leaf_cycle : ∀ ⦃v : V⦄ (p : H.Walk v v), p.IsCycle → ¬ isCenter v → False := by
    intro v p hp hv
    exact hp.snd_ne_penultimate
      (huniq v hv _ _ (p.adj_snd hp.not_nil) (p.adj_penultimate hp.not_nil).symm)
  intro v p hp
  by_cases hv : isCenter v
  · cases p with
    | nil => exact hp.not_nil .nil
    | @cons _ w _ hadj q =>
      have hw : ¬ isCenter w := by
        rcases hcross v w hadj with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd hv h
      have hmem : w ∈ (SimpleGraph.Walk.cons hadj q).support :=
        List.mem_cons_of_mem _ q.start_mem_support
      exact no_leaf_cycle ((SimpleGraph.Walk.cons hadj q).rotate w hmem)
        ((SimpleGraph.Walk.isCycle_rotate hmem).2 hp) hw
  · exact no_leaf_cycle p hp hv

/-- A graph containing a 4-cycle is not acyclic. -/
private theorem not_acyclic_of_c4 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : ¬ G.IsAcyclic := fun h => by
  have e := (h.subsingleton_path a c).elim
    ⟨.cons hab (.cons hbc .nil), by
      rw [SimpleGraph.Walk.isPath_def]; simp [hab.ne, hbc.ne, hac]⟩
    ⟨.cons hda.symm (.cons hcd.symm .nil), by
      rw [SimpleGraph.Walk.isPath_def]; simp [hda.ne.symm, hcd.ne.symm, hac]⟩
  have hs := congrArg (fun p : G.Path a c => p.1.support) e
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.cons.injEq, true_and,
    and_true] at hs
  exact hbd hs

/-- Pigeonhole step on the 3 parts of size 4 of `K_{4,4,4}`: if color `j₀` appears at most once
in the whole gadget and no color appears twice in two distinct parts, a contradiction follows. -/
private theorem pigeonhole_k444 (j₀ : Fin 3) (col : Fin 3 → Fin 4 → Fin 3)
    (h0 : ∀ p₁ t₁ p₂ t₂, (p₁, t₁) ≠ (p₂, t₂) → col p₁ t₁ = j₀ → col p₂ t₂ ≠ j₀)
    (h2 : ∀ j (p₁ p₂ : Fin 3), p₁ < p₂ →
      ∀ a₁ a₂ b₁ b₂ : Fin 4, a₁ ≠ a₂ → b₁ ≠ b₂ →
        col p₁ a₁ = j → col p₁ a₂ = j → col p₂ b₁ = j → col p₂ b₂ ≠ j) : False := by
  let S (p j : Fin 3) : Finset (Fin 4) := Finset.univ.filter fun t => col p t = j
  let j₁ : Fin 3 := j₀ + 1
  let j₂ : Fin 3 := j₀ + 2
  have hpart : ∀ p : Fin 3, 2 ≤ (S p j₁).card ∨ 2 ≤ (S p j₂).card := by
    intro p
    have hle1 : (S p j₀).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro t₁ ht₁ t₂ ht₂
      by_contra hne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact h0 p t₁ p t₂ (fun h => hne (Prod.mk.inj h).2) ht₁ ht₂
    have hcov : (Finset.univ : Finset (Fin 4)) ⊆ S p j₀ ∪ (S p j₁ ∪ S p j₂) := by
      intro t _
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, j₁, j₂]
      have hfin3 : ∀ x y : Fin 3, x = y ∨ x = y + 1 ∨ x = y + 2 := by decide
      exact hfin3 (col p t) j₀
    have hcard : 4 ≤ (S p j₀).card + (S p j₁).card + (S p j₂).card := by
      have h1 := Finset.card_le_card hcov
      have h2' := Finset.card_union_le (S p j₀) (S p j₁ ∪ S p j₂)
      have h3' := Finset.card_union_le (S p j₁) (S p j₂)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    omega
  have contra_pair : ∀ (j p₁ p₂ : Fin 3), p₁ < p₂ →
      2 ≤ (S p₁ j).card → 2 ≤ (S p₂ j).card → False := by
    intro j p₁ p₂ hlt hc₁ hc₂
    obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ := Finset.one_lt_card.1 (by omega : 1 < (S p₁ j).card)
    obtain ⟨b₁, hb₁, b₂, hb₂, hb⟩ := Finset.one_lt_card.1 (by omega : 1 < (S p₂ j).card)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂ hb₁ hb₂
    exact h2 j p₁ p₂ hlt a₁ a₂ b₁ b₂ ha hb ha₁ ha₂ hb₁ hb₂
  rcases hpart 0 with h01 | h02 <;> rcases hpart 1 with h11 | h12 <;> rcases hpart 2 with h21 | h22
  · exact contra_pair j₁ 0 1 (by decide) h01 h11
  · exact contra_pair j₁ 0 1 (by decide) h01 h11
  · exact contra_pair j₁ 0 2 (by decide) h01 h21
  · exact contra_pair j₂ 1 2 (by decide) h12 h22
  · exact contra_pair j₁ 1 2 (by decide) h11 h21
  · exact contra_pair j₂ 0 2 (by decide) h02 h22
  · exact contra_pair j₂ 0 1 (by decide) h02 h12
  · exact contra_pair j₂ 0 1 (by decide) h02 h12

/-- Any partition of the gadget graph into three forests restricts to a proper 3-coloring of the
source edge list. -/
private theorem proper_of_forests {N n : ℕ} {allEs : List (ℕ × ℕ)} (c : Fin N → Fin 3)
    (hac : ∀ j, ((edgeGraph N allEs).induce {v | c v = j}).IsAcyclic) :
    ∀ (es : List (ℕ × ℕ)) (base : ℕ), n ≤ base → base + 12 * es.length ≤ N →
      (∀ e ∈ gad base es, e ∈ allEs) → (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      ColProper (fun x => if h : x < N then c ⟨x, h⟩ else 0) es
  | [], _, _, _, _, _ => by simp [ColProper]
  | (u, v) :: es, base, hbase, hN, hsub, hb => by
    have huv := hb (u, v) (by simp)
    simp only at huv
    simp only [List.length_cons] at hN
    have hgad_sub : ∀ e ∈ gadget u v base, e ∈ allEs := fun e he =>
      hsub e (by rw [gad]; exact List.mem_append_left _ he)
    have hne_uv : c ⟨u, by omega⟩ ≠ c ⟨v, by omega⟩ := by
      intro heq
      set j₀ := c ⟨u, by omega⟩
      have hcv : c ⟨v, by omega⟩ = j₀ := heq.symm
      let mkW (p : Fin 3) (t : Fin 4) : Fin N := ⟨base + 4 * p.val + t.val, by
        have := p.isLt; have := t.isLt; omega⟩
      have hadj_all : ∀ {x y : Fin N}, (x : ℕ) ≠ (y : ℕ) →
          ((x : ℕ), (y : ℕ)) ∈ allEs ∨ ((y : ℕ), (x : ℕ)) ∈ allEs →
            (edgeGraph N allEs).Adj x y := by
        intro x y hxy hmem
        exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hxy (congrArg Fin.val h), hmem⟩
      apply pigeonhole_k444 j₀ (fun p t => c (mkW p t))
      · intro p₁ t₁ p₂ t₂ hne h1 h2
        have hlt1 : 4 * p₁.val + t₁.val < 12 := by have := p₁.isLt; have := t₁.isLt; omega
        have hlt2 : 4 * p₂.val + t₂.val < 12 := by have := p₂.isLt; have := t₂.isLt; omega
        have hwne : (mkW p₁ t₁ : ℕ) ≠ (mkW p₂ t₂ : ℕ) := by
          intro h
          apply hne
          have h1' : 4 * p₁.val + t₁.val = 4 * p₂.val + t₂.val := by
            simp only [mkW] at h; omega
          have hp : p₁ = p₂ := Fin.ext (by have := t₁.isLt; have := t₂.isLt; omega)
          have ht : t₁ = t₂ := Fin.ext (by have := t₁.isLt; have := t₂.isLt; omega)
          exact Prod.ext hp ht
        have hu1 : (edgeGraph N allEs).Adj ⟨u, by omega⟩ (mkW p₁ t₁) :=
          hadj_all (by simp only [mkW]; omega) (Or.inr (by
            simpa [mkW, Nat.add_assoc] using hgad_sub _ (mem_gadget_u u v base _ hlt1)))
        have h1v : (edgeGraph N allEs).Adj (mkW p₁ t₁) ⟨v, by omega⟩ :=
          hadj_all (by simp only [mkW]; omega) (Or.inl (by
            simpa [mkW, Nat.add_assoc] using hgad_sub _ (mem_gadget_v u v base _ hlt1)))
        have hv2 : (edgeGraph N allEs).Adj ⟨v, by omega⟩ (mkW p₂ t₂) :=
          hadj_all (by simp only [mkW]; omega) (Or.inr (by
            simpa [mkW, Nat.add_assoc] using hgad_sub _ (mem_gadget_v u v base _ hlt2)))
        have h2u : (edgeGraph N allEs).Adj (mkW p₂ t₂) ⟨u, by omega⟩ :=
          hadj_all (by simp only [mkW]; omega) (Or.inl (by
            simpa [mkW, Nat.add_assoc] using hgad_sub _ (mem_gadget_u u v base _ hlt2)))
        exact not_acyclic_of_c4
          (G := (edgeGraph N allEs).induce {x | c x = j₀})
          (a := ⟨⟨u, by omega⟩, rfl⟩) (b := ⟨mkW p₁ t₁, h1⟩)
          (c := ⟨⟨v, by omega⟩, hcv⟩) (d := ⟨mkW p₂ t₂, h2⟩)
          hu1 h1v hv2 h2u
          (fun h => huv.2.2 (congrArg (fun z => (z.1 : ℕ)) h))
          (fun h => hwne (congrArg (fun z => (z.1 : ℕ)) h))
          (hac j₀)
      · intro j p₁ p₂ hlt a₁ a₂ b₁ b₂ ha hb hca₁ hca₂ hcb₁ hcb₂
        have hadj_p : ∀ (a b : Fin 4), (edgeGraph N allEs).Adj (mkW p₁ a) (mkW p₂ b) := by
          intro a b
          have hlt' : p₁.val < p₂.val := hlt
          exact hadj_all
            (by simp only [mkW]; have := a.isLt; have := b.isLt; omega)
            (Or.inr (hgad_sub _ (mem_gadget_part u v base p₁.val p₂.val a.val b.val
              p₁.isLt p₂.isLt hlt' a.isLt b.isLt)))
        exact not_acyclic_of_c4
          (G := (edgeGraph N allEs).induce {x | c x = j})
          (a := ⟨mkW p₁ a₁, hca₁⟩) (b := ⟨mkW p₂ b₁, hcb₁⟩)
          (c := ⟨mkW p₁ a₂, hca₂⟩) (d := ⟨mkW p₂ b₂, hcb₂⟩)
          (hadj_p a₁ b₁) (hadj_p a₂ b₁).symm (hadj_p a₂ b₂) (hadj_p a₁ b₂).symm
          (fun h => ha (Fin.ext (by
            have := congrArg (fun z => (z.1 : ℕ)) h; simp only [mkW] at this; omega)))
          (fun h => hb (Fin.ext (by
            have := congrArg (fun z => (z.1 : ℕ)) h; simp only [mkW] at this; omega)))
          (hac j)
    have ih := proper_of_forests c hac es (base + 12) (by omega) (by omega)
      (fun e he => hsub e (by rw [gad]; exact List.mem_append_right _ he))
      (fun e he => hb e (List.mem_cons_of_mem _ he))
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · simp only [show u < N by omega, show v < N by omega, dite_true]
      exact hne_uv
    · exact ih e he

/-- For loop-free source graphs with edges in range, the produced instance is feasible for
PARTITION INTO FORESTS exactly when the source graph is 3-colorable. -/
private theorem feasible_target_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    PartitionIntoForestsFeasible (target n es) ↔ (edgeGraph n es).Colorable 3 := by
  rw [colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨k, hk, c', hc'⟩
    change k ≤ 3 at hk
    let c : Fin (n + 12 * es.length + 3) → Fin 3 := fun x => (c' x).castLE hk
    have hac : ∀ j : Fin 3, ((edgeGraph (n + 12 * es.length + 3) (gad n es)).induce
        {v | c v = j}).IsAcyclic := by
      intro j
      by_cases hj : j.val < k
      · have hset : {v | c v = j} = {v | c' v = ⟨j.val, hj⟩} := by
          ext v
          change c v = j ↔ c' v = ⟨j.val, hj⟩
          constructor
          · intro h
            exact Fin.ext (congrArg (fun x : Fin 3 => x.val) h)
          · intro h
            exact Fin.ext (congrArg (fun x : Fin k => x.val) h)
        rw [hset]
        exact hc' ⟨j.val, hj⟩
      · have hset : {v | c v = j} = ∅ := by
          ext v
          change c v = j ↔ False
          simp only [iff_false]
          intro h
          have := (c' v).isLt
          have hval : (c' v).val = j.val := congrArg Fin.val h
          omega
        rw [hset]
        exact SimpleGraph.IsAcyclic.of_subsingleton
    exact ⟨_, proper_of_forests c hac es n le_rfl (by omega) (fun _ h => h) hb⟩
  · rintro ⟨f, hf⟩
    refine ⟨3, le_rfl, fun x => ext f n es x.val, fun j => ?_⟩
    let H := (Graph (target n es)).induce {v | ext f n es v.val = j}
    have hmono : ∀ u v : {v : Fin (n + 12 * es.length + 3) | ext f n es v.val = j},
        H.Adj u v →
        ((u.1.val < n ∧ n ≤ v.1.val ∧ parent n es v.1.val = u.1.val) ∨
          (v.1.val < n ∧ n ≤ u.1.val ∧ parent n es u.1.val = v.1.val)) := by
      intro u v huv
      have hadj : (edgeGraph (n + 12 * es.length + 3) (gad n es)).Adj u.1 v.1 := huv
      obtain ⟨-, hmem | hmem⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
      · exact Or.inr (mono_edge_star f n es n le_rfl hb hf (u.1.val, v.1.val) hmem
          (u.2.trans v.2.symm))
      · exact Or.inl (mono_edge_star f n es n le_rfl hb hf (v.1.val, u.1.val) hmem
          (v.2.trans u.2.symm))
    refine isAcyclic_of_starForest (fun v => v.1.val < n) (fun u v huv => ?_)
      (fun y hy u v hu hv => ?_)
    · rcases hmono u v huv with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rcases hmono y u hu with ⟨h1, _, _⟩ | ⟨_, _, hpu⟩
      · exact absurd h1 hy
      · rcases hmono y v hv with ⟨h1, _, _⟩ | ⟨_, _, hpv⟩
        · exact absurd h1 hy
        · exact Subtype.ext (Fin.ext (hpu.symm.trans hpv))

/-- PARTITION INTO FORESTS on the produced instance agrees with 3-COLOR on the source graph. -/
private theorem partitionIntoForestsDec_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    partitionIntoForestsDec (MetaMathlibExt.BitstringEncoding.bitEncode (target n es)) =
      col3Dec (encodeE n es) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [partitionIntoForestsDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [feasible_target_iff hb]
  exact ⟨fun h => ⟨hb', h.2⟩, fun h => ⟨wellFormed_target hb, h.2⟩⟩

end Gadget

namespace Transducer

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open GraphColoring.Transducer (K Own Γ Src emb dOne cfg cfg_src cfg_ext cfg_ss_ne
  cfg_update_inp cfg_update_cnt cfg_update_O isBitBlock_ones ones ones_split ends_dropWhile
  head_false length_split pairBits pairBits_length_le unaryNat_done init_eq)

/-- The source stack of call site `j`: sites `2 k` and `2 k + 1` write the second and the first
component of gadget pair `k`, and site `144` writes the vertex count. -/
private def src (j : ℕ) : Src :=
  if j = 144 then .c else if j % 2 = 0 then Gadget.sndSrc (j / 2) else .c

/-- The offset added at call site `j`. -/
private def offs (j : ℕ) : ℕ :=
  if j = 144 then 3 else if j % 2 = 0 then Gadget.sndOff (j / 2) else Gadget.fstOff (j / 2)

/-- Whether call site `j` writes a framed number. -/
private def framed (j : ℕ) : Bool := j % 2 == 1 || j == 144

/-- Labels. -/
private inductive Lab
  | rdN | popN | top | rdU | popU | rdV | popV
  | cp1 (j : Fin 145) | cp2 (j : Fin 145) | off (j : Fin 145) | un (j : Fin 145) (l : UnaryNat.Lab)
  | fr (k : Fin 72) | clU | clV | inc | f1 | f2 | f3 | f4 | done
  deriving DecidableEq

/-- Label after a call site. -/
private def next (j : Fin 145) : Lab :=
  if _ : j.val = 144 then .done
  else if _ : j.val % 2 = 1 then .fr ⟨j.val / 2, by have := j.isLt; omega⟩
  else .cp1 ⟨j.val + 1, by have := j.isLt; omega⟩

/-- Label after framing a pair. -/
private def nextFr (k : Fin 72) : Lab :=
  if _ : k.val = 71 then .clU else .cp1 ⟨2 * k.val + 2, by have := k.isLt; omega⟩

private def unLabel (j : Fin 145) (l : UnaryNat.Lab) : Lab :=
  if l = .done then next j else .un j l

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
      .branch id (.goto fun _ => .cp1 0) (.goto fun _ => .done)
  | .cp1 j => moveB (.own (src j).stack) (.own .tmp) some id (.cp1 j) (.cp2 j)
  | .cp2 j => splitB (.own .tmp) (.own (src j).stack) (.ss .A) some id (fun _ => EmitSS.U)
      (.cp2 j) (.off j)
  | .off j => emitR (.ss .A) (cnt EmitSS.U (offs j)) (.un j (.emit .hv))
  | .un j l => mapS emb (unLabel j) (UnaryNat.prog (framed j) l)
  | .fr k => emitFrame (.ss .O) (.own .acc) some id (.fr k) (nextFr k)
  | .clU => moveB (.own .uu) (.own .gb) some id .clU .clV
  | .clV => moveB (.own .vv) (.own .gb) some id .clV .inc
  | .inc => .push (.own .cnt) (fun _ => true) <| .push (.own .cnt) (fun _ => true) <|
      .push (.own .cnt) (fun _ => true) <| .push (.own .cnt) (fun _ => true) <|
      .push (.own .cnt) (fun _ => true) <| .push (.own .cnt) (fun _ => true) <|
      .push (.own .cnt) (fun _ => true) <| .push (.own .cnt) (fun _ => true) <|
      .push (.own .cnt) (fun _ => true) <| .push (.own .cnt) (fun _ => true) <|
      .push (.own .cnt) (fun _ => true) <| .push (.own .cnt) (fun _ => true) <|
      .goto fun _ => .top
  | .f1 => emitR (.ss .O) (Computability.encodeNat 3) .f2
  | .f2 => moveB (.own .acc) (.own .pay) some id .f2 .f3
  | .f3 => emitFrame (.own .pay) (.own .acc) some id .f3 .f4
  | .f4 => moveB (.own .acc) (.ss .O) some id .f4 (.cp1 144)
  | .done => .halt

private theorem unLabel_of_ne {j : Fin 145} {l : UnaryNat.Lab} (h : l ≠ .done) :
    unLabel j l = .un j l := by
  simp [unLabel, h]

private theorem prog_un (j : Fin 145) (l : UnaryNat.Lab) :
    prog (.un j l) = mapS emb (unLabel j) (UnaryNat.prog (framed j) l) := rfl

private theorem embeds (j : Fin 145) :
    Embeds emb (unLabel j) (UnaryNat.prog (framed j)) prog := by
  intro l
  by_cases h : l = .done
  · subst h
    exact Or.inr (unaryNat_done _)
  · rw [unLabel_of_ne h]
    exact Or.inl (prog_un j l)

/-- The number written at call site `j`. -/
private def siteVal (j c u v : ℕ) : ℕ := (src j).val c u v + offs j

/-- The bits written at call site `j` above the current output. -/
private def siteOut (j c u v : ℕ) : List Bool :=
  if framed j then delimit (Computability.encodeNat (siteVal j c u v))
  else Computability.encodeNat (siteVal j c u v)

/-- One call site: copy the source count into the converter, add the offset, and convert. -/
private theorem site_run (j : Fin 145) (x : List Bool) (c u v : ℕ) (o acc g : List Bool)
    (w : Bool) :
    ∃ w', RunLe prog (720 * siteVal j c u v + 400)
      ⟨some (.cp1 j), w, cfg x c u v o acc [] g⟩
      ⟨some (next j), w', cfg x c u v (siteOut j c u v ++ o) acc [] g⟩ := by
  set s := (src j).val c u v with hs
  have hsrc : (src j).stack ≠ Own.tmp := by cases src j <;> decide
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := prog) (self := Lab.cp1 j)
    (next := .cp2 j) (a := K.own (src j).stack) (b := .own .tmp) (d := some) (g := id) rfl
    (by simp [hsrc]) (List.replicate s true) (List.replicate s true) [] w
    (cfg x c u v o acc [] g) (by rw [cfg_src]; simp [hs]) (by simp [IsBitBlock]) rfl
  obtain ⟨S₂, r₂, h2a, h2b, h2c, h2f⟩ := splitB_run (M := prog) (self := Lab.cp2 j)
    (next := .off j) (a := K.own .tmp) (b := .own (src j).stack) (c := .ss .A) (d := some)
    (gb := id) (gc := fun _ => EmitSS.U) rfl (by simp [Ne.symm hsrc]) (by simp) (by simp)
    id (fun _ => rfl) (List.replicate s true) [] w₁ S₁ rfl (by simpa [cfg] using h1b)
  have r₃ := emitR_run (M := prog) (self := Lab.off j) (next := .un j (.emit .hv))
    (k := K.ss .A) (ys := cnt EmitSS.U (offs j)) rfl false S₂
  set S₃ := update S₂ (K.ss .A) (cnt EmitSS.U (offs j) ++ S₂ (K.ss .A)) with hS₃
  have hA3 : S₃ (.ss .A) = cnt EmitSS.U (siteVal j c u v) := by
    rw [hS₃, update_self, h2c, h1f _ (by simp) (by simp)]
    simp only [cfg, List.map_replicate, List.reverse_replicate, List.append_nil, cnt,
      List.replicate_append_replicate, siteVal]
    congr 1
    omega
  have hss3 : ∀ k, k ≠ EmitSS.K.A → S₃ (.ss k) = cfg x c u v o acc [] g (.ss k) := by
    intro k hk
    rw [hS₃, update_of_ne (by simpa using hk), h2f _ (by simp) (by simp) (by simpa using hk),
      h1f _ (by simp) (by simp)]
  have hown3 : ∀ q, S₃ (.own q) = cfg x c u v o acc [] g (.own q) := by
    intro q
    rw [hS₃, update_of_ne (by simp)]
    by_cases hq : q = Own.tmp
    · subst hq; rw [h2a]; rfl
    by_cases hq' : q = (src j).stack
    · subst hq'; rw [h2b, h1a, cfg_src]; simp [hs]
    · rw [h2f _ (by simpa using hq) (by simpa using hq') (by simp),
        h1f _ (by simpa using hq') (by simpa using hq)]
  let Si : ∀ k, List (EmitSS.Γ k) := fun k => S₃ (.ss k)
  have hag : Agree emb Si S₃ := fun k => by change S₃ (.ss k) = (S₃ (.ss k)).map id; simp
  have hstart : unLabel j (.emit .hv) = .un j (.emit .hv) := unLabel_of_ne (by simp)
  have hdone : unLabel j .done = next j := by simp [unLabel]
  have finish : ∀ (w₂ : Bool) (U : ∀ k, List (EmitSS.Γ k)) (B : ℕ),
      RunLe (UnaryNat.prog (framed j)) B ⟨some (.emit .hv), false, Si⟩
        ⟨some .done, w₂, U⟩ →
      U .O = siteOut j c u v ++ o → (∀ k, k ≠ EmitSS.K.O → U k = []) →
      B ≤ 710 * siteVal j c u v + 306 →
      ∃ w', RunLe prog (720 * siteVal j c u v + 400)
        ⟨some (.cp1 j), w, cfg x c u v o acc [] g⟩
        ⟨some (next j), w', cfg x c u v (siteOut j c u v ++ o) acc [] g⟩ := by
    intro w₂ U B hr hUO hU hB
    obtain ⟨T, hT, hTa, hTf⟩ := runLe_embed (unLabel j) (embeds j) hr hag
    rw [hstart, hdone] at hT
    have hTss : ∀ k, T (.ss k) = U k := fun k => by
      have := hTa k; change T (.ss k) = (U k).map id at this; simpa using this
    have hTeq : T = cfg x c u v (siteOut j c u v ++ o) acc [] g := by
      apply cfg_ext
      · intro k hk; rw [hTss, hU k hk]
      · rw [hTss, hUO]
      all_goals first
        | (rw [hTf _ (fun k => by simp [emb])]; exact hown3 _)
    subst hTeq
    refine ⟨w₂, ((((r₁.trans r₂).trans r₃).le le_rfl).trans hT).mono ?_⟩
    have : s ≤ siteVal j c u v := by simp [siteVal, hs]
    simp only [List.length_replicate]
    omega
  cases hf : framed j
  · obtain ⟨w₂, U, hr, hUO, hUA, hUH, hUT, hUX, hUf⟩ := UnaryNat.run_raw (siteVal j c u v) o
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
  · obtain ⟨U, hr, hUO, hUA, hUH, hUT, hUf⟩ := UnaryNat.run_framed (siteVal j c u v) o
      false Si hA3 ((hss3 .H (by decide)).trans rfl)
      ((hss3 .T (by decide)).trans rfl) ((hss3 .O (by decide)).trans rfl)
    rw [hf] at finish
    refine finish false U _ hr (by simp [hUO, siteOut, hf]) (fun k hk => ?_) (by omega)
    by_cases hkA : k = .A; · subst hkA; exact hUA
    by_cases hkH : k = .H; · subst hkH; exact hUH
    by_cases hkT : k = .T; · subst hkT; exact hUT
    rw [hUf k hkA hkH hkT hk]
    exact (hss3 k hkA).trans (by cases k <;> first | rfl | exact absurd rfl hk)

private theorem next_even (k : ℕ) (hk : k < 72) :
    next ⟨2 * k, by omega⟩ = .cp1 ⟨2 * k + 1, by omega⟩ := by
  simp only [next]
  split_ifs <;> first | omega | rfl

private theorem next_odd (k : ℕ) (hk : k < 72) : next ⟨2 * k + 1, by omega⟩ = .fr ⟨k, hk⟩ := by
  simp only [next]
  split_ifs <;> first | omega | (congr 1; ext; simp only; omega)

/-- The bits of gadget pair `k`. -/
private def pairOut (c u v k : ℕ) : List Bool :=
  delimit (siteOut (2 * k + 1) c u v ++ siteOut (2 * k) c u v)

/-- One gadget pair: write its second component raw, then its first component framed, and frame
the pair onto the reversed accumulator. -/
private theorem pair_run (k : ℕ) (hk : k < 72) (x : List Bool) (c u v : ℕ) (acc g : List Bool)
    (w : Bool) :
    ∃ w', RunLe prog (720 * siteVal (2 * k) c u v + 720 * siteVal (2 * k + 1) c u v + 801 +
        (siteOut (2 * k + 1) c u v ++ siteOut (2 * k) c u v).length)
      ⟨some (.cp1 ⟨2 * k, by omega⟩), w, cfg x c u v [] acc [] g⟩
      ⟨some (nextFr ⟨k, hk⟩), w', cfg x c u v [] ((pairOut c u v k).reverse ++ acc) [] g⟩ := by
  obtain ⟨w₁, r₁⟩ := site_run ⟨2 * k, by omega⟩ x c u v [] acc g w
  rw [next_even k hk] at r₁
  obtain ⟨w₂, r₂⟩ := site_run ⟨2 * k + 1, by omega⟩ x c u v
    (siteOut (2 * k) c u v ++ []) acc g w₁
  rw [next_odd k hk] at r₂
  dsimp only at r₁ r₂
  set P := siteOut (2 * k + 1) c u v ++ siteOut (2 * k) c u v
  obtain ⟨S, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := prog) (self := Lab.fr ⟨k, hk⟩)
    (next := nextFr ⟨k, hk⟩) (a := K.ss .O) (b := .own .acc) (d := some) (g := id) rfl
    (by simp) id (fun _ => rfl) P [] w₂ (cfg x c u v (siteOut (2 * k + 1) c u v ++
      (siteOut (2 * k) c u v ++ [])) acc [] g) rfl (by simp [cfg, P])
  have hS : S = cfg x c u v [] ((pairOut c u v k).reverse ++ acc) [] g := by
    apply cfg_ext
    · intro k hk
      rw [h3f _ (by simpa using hk) (by simp)]
      exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · exact h3a
    all_goals first
      | (rw [h3f _ (by simp) (by simp)]; rfl)
      | (rw [h3b]; simp [cfg, pairOut, P])
  subst hS
  refine ⟨false, ((r₁.trans r₂).trans (r₃.le le_rfl)).mono ?_⟩
  omega

private theorem offs_le (j : ℕ) : offs j ≤ 11 := by
  unfold offs
  split_ifs
  · omega
  · exact Gadget.sndOff_le _
  · exact Gadget.fstOff_le _

private theorem siteVal_le (j c u v : ℕ) : siteVal j c u v ≤ c + u + v + 11 := by
  have h1 := offs_le j
  have h2 : (src j).val c u v ≤ c + u + v := by
    cases src j <;> simp [GraphColoring.Transducer.Src.val] <;> omega
  unfold siteVal
  omega

private theorem siteOut_length_le (j c u v : ℕ) :
    (siteOut j c u v).length ≤ 2 * siteVal j c u v + 1 := by
  have h := EmitSS.encodeNat_length_le (siteVal j c u v)
  unfold siteOut
  split
  · simp only [length_delimit]; omega
  · omega

private theorem pair_run' (k : ℕ) (hk : k < 72) (x : List Bool) (c u v : ℕ)
    (acc g : List Bool) (w : Bool) :
    ∃ w', RunLe prog (1450 * (c + u + v + 11) + 810)
      ⟨some (.cp1 ⟨2 * k, by omega⟩), w, cfg x c u v [] acc [] g⟩
      ⟨some (nextFr ⟨k, hk⟩), w', cfg x c u v [] ((pairOut c u v k).reverse ++ acc) [] g⟩ := by
  obtain ⟨w', r⟩ := pair_run k hk x c u v acc g w
  refine ⟨w', r.mono ?_⟩
  have h1 := siteVal_le (2 * k) c u v
  have h2 := siteVal_le (2 * k + 1) c u v
  have h3 := siteOut_length_le (2 * k) c u v
  have h4 := siteOut_length_le (2 * k + 1) c u v
  simp only [List.length_append]
  omega

/-- The label that starts gadget pair `k`, or `clU` after the last pair. -/
private def pairLab (k : ℕ) : Lab := if h : k < 72 then .cp1 ⟨2 * k, by omega⟩ else .clU

private theorem nextFr_eq (k : ℕ) (hk : k < 72) : nextFr ⟨k, hk⟩ = pairLab (k + 1) := by
  by_cases h : k = 71
  · subst h
    rfl
  · have h' : k + 1 < 72 := by omega
    simp [nextFr, pairLab, h, h']
    omega

private theorem pairs_from (x : List Bool) (c u v : ℕ) (g : List Bool) :
    ∀ m k, k + m = 72 → ∀ (acc : List Bool) (w : Bool),
      ∃ w', RunLe prog (m * (1450 * (c + u + v + 11) + 810))
        ⟨some (pairLab k), w, cfg x c u v [] acc [] g⟩
        ⟨some .clU, w', cfg x c u v []
          (((List.range' k m).map (pairOut c u v)).flatten.reverse ++ acc) [] g⟩
  | 0, k, hk, acc, w => by
    have hk' : ¬ k < 72 := by omega
    have hl : pairLab k = .clU := by simp [pairLab, hk']
    refine ⟨w, ?_⟩
    rw [hl]
    simpa using RunLe.refl (M := prog) 0 ⟨some Lab.clU, w, cfg x c u v [] acc [] g⟩
  | m + 1, k, hk, acc, w => by
    have hk' : k < 72 := by omega
    obtain ⟨w₁, r₁⟩ := pair_run' k hk' x c u v acc g w
    rw [nextFr_eq] at r₁
    obtain ⟨w₂, r₂⟩ := pairs_from x c u v g m (k + 1) (by omega)
      ((pairOut c u v k).reverse ++ acc) w₁
    have hl : pairLab k = .cp1 ⟨2 * k, by omega⟩ := by simp [pairLab, hk']
    refine ⟨w₂, ?_⟩
    rw [hl, List.range'_succ, List.map_cons, List.flatten_cons, List.reverse_append,
      List.append_assoc]
    exact (r₁.trans r₂).mono (le_of_eq (by ring))

/-- The bits of the 72 gadget edges for an edge `(u, v)` with gadget vertices from `c`. -/
private def gadBits (u v c : ℕ) : List Bool :=
  (Gadget.gadget u v c).flatMap fun e => pairBits e.1 e.2

private theorem pairOut_eq (c u v k : ℕ) (hk : k < 72) :
    pairOut c u v k = pairBits (Gadget.gadgetF u v c k).1 (Gadget.gadgetF u v c k).2 := by
  have e1 : (2 * k + 1) % 2 = 1 := by omega
  have e2 : (2 * k) % 2 = 0 := by omega
  have e3 : (2 * k + 1) / 2 = k := by omega
  have e4 : (2 * k) / 2 = k := by omega
  have e5 : 2 * k + 1 ≠ 144 := by omega
  have e6 : 2 * k ≠ 144 := by omega
  simp [pairOut, pairBits, siteOut, siteVal, framed, src, offs, Gadget.gadgetF, e1, e2, e3, e4,
    e5, e6, GraphColoring.Transducer.Src.val]

private theorem pairs_eq (c u v : ℕ) :
    ((List.range' 0 72).map (pairOut c u v)).flatten = gadBits u v c := by
  have h : ∀ l : List ℕ, (∀ k ∈ l, k < 72) → (l.map (pairOut c u v)).flatten =
      (l.map (Gadget.gadgetF u v c)).flatMap (fun e => pairBits e.1 e.2) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons k l ih =>
      intro hl
      rw [List.map_cons, List.flatten_cons, List.map_cons, List.flatMap_cons,
        ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)), pairOut_eq c u v k (hl k (by simp))]
  exact h _ (fun k hk => by simp at hk; omega)

/-- The 72 gadget pairs of one edge. -/
private theorem pairs_run (x : List Bool) (c u v : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w', RunLe prog (72 * (1450 * (c + u + v + 11) + 810))
      ⟨some (.cp1 0), w, cfg x c u v [] acc [] g⟩
      ⟨some .clU, w', cfg x c u v [] ((gadBits u v c).reverse ++ acc) [] g⟩ := by
  obtain ⟨w', r⟩ := pairs_from x c u v g 72 0 rfl acc w
  rw [pairs_eq] at r
  have hl : pairLab 0 = .cp1 0 := rfl
  rw [hl] at r
  exact ⟨w', r⟩

private theorem pop_step (self yes : Lab) (hp : prog self = .pop (.own .inp) (fun _ o => o.isSome)
      (.branch id (.goto fun _ => yes) (.goto fun _ => .done)))
    (x : List Bool) (c u v : ℕ) (o acc pay g : List Bool) (w b : Bool) (rest : List Bool)
    (hx : x = b :: rest) :
    Run prog 1 ⟨some self, w, cfg x c u v o acc pay g⟩
      ⟨some yes, true, cfg rest c u v o acc pay g⟩ := by
  apply Run.single
  subst hx
  rw [← cfg_update_inp (b :: rest) rest]
  simp only [hp, TM2.stepAux]
  rw [show cfg (b :: rest) c u v o acc pay g (.own .inp) = b :: rest from rfl]
  simp

private theorem pop_fail (self yes : Lab) (hp : prog self = .pop (.own .inp) (fun _ o => o.isSome)
      (.branch id (.goto fun _ => yes) (.goto fun _ => .done)))
    (c u v : ℕ) (o acc pay g : List Bool) (w : Bool) :
    Run prog 1 ⟨some self, w, cfg [] c u v o acc pay g⟩
      ⟨some .done, false, cfg [] c u v o acc pay g⟩ := by
  apply Run.single
  conv_rhs => rw [← cfg_update_inp [] []]
  simp only [hp, TM2.stepAux]
  rw [show cfg [] c u v o acc pay g (.own .inp) = [] from rfl]
  simp

private theorem top_step (x : List Bool) (hx : x ≠ []) (c u v : ℕ) (o acc pay g : List Bool)
    (w : Bool) :
    Run prog 1 ⟨some .top, w, cfg x c u v o acc pay g⟩
      ⟨some .rdU, true, cfg x c u v o acc pay g⟩ := by
  obtain ⟨b, r, rfl⟩ := List.exists_cons_of_ne_nil hx
  exact Run.single (by simp [prog, TM2.stepAux, cfg])

private theorem top_empty (c u v : ℕ) (o acc pay g : List Bool) (w : Bool) :
    Run prog 1 ⟨some .top, w, cfg [] c u v o acc pay g⟩
      ⟨some .f1, false, cfg [] c u v o acc pay g⟩ :=
  Run.single (by simp [prog, TM2.stepAux, cfg])

private theorem rdU_run (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest) (c : ℕ)
    (acc g : List Bool) (w : Bool) :
    ∃ w', Run prog (n + 1) ⟨some .rdU, w, cfg (List.replicate n true ++ rest) c 0 0 [] acc [] g⟩
      ⟨some .popU, w', cfg rest c n 0 [] acc [] g⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := prog) (self := Lab.rdU) (next := .popU)
    (a := K.own .inp) (b := .own .uu) (d := dOne) (g := fun _ => true) rfl (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) c 0 0 [] acc [] g) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest c n 0 [] acc [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

private theorem rdV_run (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest) (c u : ℕ)
    (acc g : List Bool) (w : Bool) :
    ∃ w', Run prog (n + 1) ⟨some .rdV, w, cfg (List.replicate n true ++ rest) c u 0 [] acc [] g⟩
      ⟨some .popV, w', cfg rest c u n [] acc [] g⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := prog) (self := Lab.rdV) (next := .popV)
    (a := K.own .inp) (b := .own .vv) (d := dOne) (g := fun _ => true) rfl (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) c u 0 [] acc [] g) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest c u n [] acc [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

private theorem rdN_run (n : ℕ) (rest : List Bool) (hr : EndsBitBlock dOne rest) (w : Bool) :
    ∃ w', Run prog (n + 1) ⟨some .rdN, w, cfg (List.replicate n true ++ rest) 0 0 0 [] [] [] []⟩
      ⟨some .popN, w', cfg rest n 0 0 [] [] [] []⟩ := by
  obtain ⟨w', S, r, ha, hb, hf⟩ := moveB_run (M := prog) (self := Lab.rdN) (next := .popN)
    (a := K.own .inp) (b := .own .cnt) (d := dOne) (g := fun _ => true) rfl (by simp)
    (List.replicate n true) (List.replicate n true) rest w
    (cfg (List.replicate n true ++ rest) 0 0 0 [] [] [] []) rfl (isBitBlock_ones n) hr
  have e : S = cfg rest n 0 0 [] [] [] [] := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [hf _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using ha)
      | (simpa [cfg] using hb)
      | (rw [hf _ (by simp) (by simp)]; rfl)
  subst e
  exact ⟨w', r.of_eq (by simp)⟩

/-- Discard the endpoints and advance the vertex counter by twelve. -/
private theorem clean_run (x : List Bool) (c u v : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w', Run prog (u + v + 3) ⟨some .clU, w, cfg x c u v [] acc [] g⟩
      ⟨some .top, w', cfg x (c + 12) 0 0 [] acc []
        (List.replicate v true ++ (List.replicate u true ++ g))⟩ := by
  obtain ⟨w₁, S₁, r₁, h1a, h1b, h1f⟩ := moveB_run (M := prog) (self := Lab.clU) (next := .clV)
    (a := K.own .uu) (b := .own .gb) (d := some) (g := id) rfl (by simp)
    (List.replicate u true) (List.replicate u true) [] w (cfg x c u v [] acc [] g)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₁ : S₁ = cfg x c 0 v [] acc [] (List.replicate u true ++ g) := by
    apply cfg_ext
    · intro k hk; rw [h1f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · rw [h1f _ (by simp) (by simp)]; rfl
    all_goals first
      | (simpa [cfg] using h1a)
      | (simpa [cfg] using h1b)
      | (rw [h1f _ (by simp) (by simp)]; rfl)
  subst e₁
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := prog) (self := Lab.clV) (next := .inc)
    (a := K.own .vv) (b := .own .gb) (d := some) (g := id) rfl (by simp)
    (List.replicate v true) (List.replicate v true) [] w₁
    (cfg x c 0 v [] acc [] (List.replicate u true ++ g))
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = cfg x c 0 0 [] acc [] (List.replicate v true ++ (List.replicate u true ++ g)) := by
    apply cfg_ext
    · intro k hk; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk
    · rw [h2f _ (by simp) (by simp)]; rfl
    all_goals first
      | (simpa [cfg] using h2a)
      | (simpa [cfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; rfl)
  subst e₂
  have r₃ : Run prog 1
      ⟨some .inc, w₂, cfg x c 0 0 [] acc [] (List.replicate v true ++ (List.replicate u true ++ g))⟩
      ⟨some .top, w₂, cfg x (c + 12) 0 0 [] acc []
        (List.replicate v true ++ (List.replicate u true ++ g))⟩ := by
    apply Run.single
    simp only [prog, TM2.stepAux]
    rw [show cfg x c 0 0 [] acc [] (List.replicate v true ++ (List.replicate u true ++ g))
      (.own .cnt) = List.replicate c true from rfl]
    simp only [update_idem, update_self]
    rw [show (true :: true :: true :: true :: true :: true :: true :: true :: true :: true ::
      true :: true :: List.replicate c true) = List.replicate (c + 12) true by
      simp [List.replicate_succ], cfg_update_cnt]
  exact ⟨w₂, ((r₁.trans r₂).trans r₃).of_eq (by simp; omega)⟩

/-- One complete edge `(u, v)` of the input. -/
private theorem edge_run (u v : ℕ) (r : List Bool) (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' g', RunLe prog (104400 * (c + u + v + 11) + 58320 + 2 * u + 2 * v + 8)
      ⟨some .top, w, cfg (List.replicate u true ++ false :: (List.replicate v true ++ false :: r))
        c 0 0 [] acc [] g⟩
      ⟨some .top, w', cfg r (c + 12) 0 0 [] ((gadBits u v c).reverse ++ acc) [] g'⟩ := by
  have r₀ := top_step (List.replicate u true ++ false :: (List.replicate v true ++ false :: r))
    (by simp) c 0 0 [] acc [] g w
  obtain ⟨w₁, r₁⟩ := rdU_run u (false :: (List.replicate v true ++ false :: r)) rfl c acc g true
  have r₂ := pop_step .popU .rdV rfl (false :: (List.replicate v true ++ false :: r)) c u 0 [] acc
    [] g w₁ false _ rfl
  obtain ⟨w₃, r₃⟩ := rdV_run v (false :: r) rfl c u acc g true
  have r₄ := pop_step .popV (.cp1 0) rfl (false :: r) c u v [] acc [] g w₃ false _ rfl
  obtain ⟨w₅, r₅⟩ := pairs_run r c u v acc g true
  obtain ⟨w₆, r₆⟩ := clean_run r c u v ((gadBits u v c).reverse ++ acc) g w₅
  refine ⟨w₆, _, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.trans r₅ |>.trans
    (r₆.le le_rfl) |>.mono ?_⟩
  omega

/-- The end of the input: write `K = 3`, frame the accumulated edge list, and write the vertex
count. -/
private theorem final_run (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' T, RunLe prog (4 * acc.length + 720 * (c + 3) + 410)
      ⟨some .top, w, cfg [] c 0 0 [] acc [] g⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = delimit (Computability.encodeNat (c + 3)) ++ delimit acc.reverse ++
        Computability.encodeNat 3 := by
  have r₀ := top_empty c 0 0 [] acc [] g w
  have r₁ := emitR_run (M := prog) (self := Lab.f1) (next := .f2) (k := K.ss .O)
    (ys := Computability.encodeNat 3) rfl false (cfg [] c 0 0 [] acc [] g)
  rw [cfg_update_O] at r₁
  obtain ⟨w₂, S₂, r₂, h2a, h2b, h2f⟩ := moveB_run (M := prog) (self := Lab.f2) (next := .f3)
    (a := K.own .acc) (b := .own .pay) (d := some) (g := id) rfl (by simp) acc acc [] false
    (cfg [] c 0 0 (Computability.encodeNat 3 ++ []) acc [] g) (by simp [cfg])
    (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = cfg [] c 0 0 (Computability.encodeNat 3) [] acc.reverse g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h2f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h2a)
      | (simpa [cfg] using h2b)
      | (rw [h2f _ (by simp) (by simp)]; simp [cfg])
  subst e₂
  obtain ⟨S₃, r₃, h3a, h3b, h3f⟩ := emitFrame_run (M := prog) (self := Lab.f3) (next := .f4)
    (a := K.own .pay) (b := .own .acc) (d := some) (g := id) rfl (by simp) id (fun _ => rfl)
    acc.reverse [] w₂ (cfg [] c 0 0 (Computability.encodeNat 3) [] acc.reverse g) rfl
    (by simp [cfg])
  have e₃ : S₃ = cfg [] c 0 0 (Computability.encodeNat 3) (delimit acc.reverse).reverse [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h3f _ (by simp) (by simp)]; exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h3a)
      | (simpa [cfg] using h3b)
      | (rw [h3f _ (by simp) (by simp)]; simp [cfg])
  subst e₃
  obtain ⟨w₄, S₄, r₄, h4a, h4b, h4f⟩ := moveB_run (M := prog) (self := Lab.f4) (next := .cp1 144)
    (a := K.own .acc) (b := .ss .O) (d := some) (g := id) rfl (by simp)
    (delimit acc.reverse).reverse (delimit acc.reverse).reverse [] false
    (cfg [] c 0 0 (Computability.encodeNat 3) (delimit acc.reverse).reverse [] g)
    (by simp [cfg]) (by simp [IsBitBlock]) rfl
  have e₄ : S₄ = cfg [] c 0 0 (delimit acc.reverse ++ Computability.encodeNat 3) [] [] g := by
    apply cfg_ext
    all_goals first
      | (intro k hk; rw [h4f _ (by simp) (by simpa using hk)];
         exact cfg_ss_ne _ _ _ _ _ _ _ _ k hk)
      | (simpa [cfg] using h4a)
      | (simpa [cfg] using h4b)
      | (rw [h4f _ (by simp) (by simp)]; simp [cfg])
  subst e₄
  obtain ⟨w₅, r₅⟩ := site_run 144 [] c 0 0 (delimit acc.reverse ++ Computability.encodeNat 3)
    [] g w₄
  have hn : next 144 = .done := rfl
  rw [hn] at r₅
  refine ⟨w₅, _, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.trans r₅ |>.mono ?_,
    ?_⟩
  · have : siteVal ((144 : Fin 145) : ℕ) c 0 0 = c + 3 := rfl
    simp only [List.length_reverse, length_delimit, this]
    omega
  · have : siteOut 144 c 0 0 = delimit (Computability.encodeNat (c + 3)) := rfl
    simp [cfg, this]

/-! ### The function the transducer computes -/

/-- The edge loop as a function: the final vertex counter and the gadget bits, or `none` when the
input ends inside an edge. -/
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
      (edgesF (c + 12) t).map fun p => (p.1, gadBits (ones x) (ones r) c ++ p.2)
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
    edgesF c x = (edgesF (c + 12) t).map fun p => (p.1, gadBits (ones x) (ones r) c ++ p.2) := by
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

/-- The output of the edge loop started with counter `c` and accumulator `acc`. -/
private def loopOut (c : ℕ) (acc x : List Bool) : List Bool :=
  match edgesF c x with
  | none => []
  | some (N, be) => delimit (Computability.encodeNat (N + 3)) ++ delimit (acc.reverse ++ be) ++
      Computability.encodeNat 3

/-- The transducer's function on all bit strings. -/
private def convF (x : List Bool) : List Bool :=
  match x.dropWhile id with
  | [] => []
  | _ :: r => loopOut (ones x) [] r

private theorem gadBits_length_le (u v c : ℕ) :
    (gadBits u v c).length ≤ 440 * (c + u + v + 12) := by
  have hall : ∀ e ∈ Gadget.gadget u v c,
      (pairBits e.1 e.2).length ≤ 6 * (c + u + v + 12) := by
    intro e he
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 he
    have hf := Gadget.fstOff_le k
    have hs := Gadget.sndOff_le k
    have hv : (Gadget.sndSrc k).val c u v ≤ c + u + v := by
      cases Gadget.sndSrc k <;> simp [GraphColoring.Transducer.Src.val] <;> omega
    have hpb := pairBits_length_le (Gadget.gadgetF u v c k).1 (Gadget.gadgetF u v c k).2
    simp only [Gadget.gadgetF] at hpb ⊢
    omega
  have hlen : ∀ l : List (ℕ × ℕ), (∀ e ∈ l, (pairBits e.1 e.2).length ≤ 6 * (c + u + v + 12)) →
      (l.flatMap fun e => pairBits e.1 e.2).length ≤ 6 * (c + u + v + 12) * l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons e l ih =>
      intro hl
      have h1 := hl e (by simp)
      have h2 := ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega
  have h := hlen _ hall
  have hl : (Gadget.gadget u v c).length = 72 := by simp [Gadget.gadget]
  rw [hl] at h
  exact h.trans (by omega)

/-- The step bound of the edge loop. -/
private def bnd (c L A : ℕ) : ℕ := 150000 * (c + 12 * L + 12) * (L + 1) + 4 * A + 10000

private theorem bnd_step (c u v L A G : ℕ) (hG : G ≤ 440 * (c + u + v + 12)) :
    104400 * (c + u + v + 11) + 58320 + 2 * u + 2 * v + 8 + bnd (c + 12) L (G + A) ≤
      bnd c (L + u + v + 2) A := by
  unfold bnd
  have q1 : (c + 12 + 12 * L + 12) * (L + 1) ≤ (c + 12 * (L + u + v + 2) + 12) * (L + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have q2 : (c + 12 * (L + u + v + 2) + 12) * (L + u + v + 2 + 1) =
      (c + 12 * (L + u + v + 2) + 12) * (L + 1) +
        (c + 12 * (L + u + v + 2) + 12) * (u + v + 2) := by ring
  have q3 : (c + u + v + 24) * 2 ≤ (c + 12 * (L + u + v + 2) + 12) * (u + v + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : 150000 * (c + 12 * (L + u + v + 2) + 12) * (L + u + v + 2 + 1) =
      150000 * ((c + 12 * (L + u + v + 2) + 12) * (L + 1)) +
        150000 * ((c + 12 * (L + u + v + 2) + 12) * (u + v + 2)) := by
    rw [Nat.mul_assoc, q2, Nat.mul_add]
  have e0 : 150000 * (c + 12 + 12 * L + 12) * (L + 1) =
      150000 * ((c + 12 + 12 * L + 12) * (L + 1)) :=
    Nat.mul_assoc _ _ _
  rw [e0, e1]
  omega

private theorem loop_run (x : List Bool) (c : ℕ) (acc g : List Bool) (w : Bool) :
    ∃ w' T, RunLe prog (bnd c x.length acc.length)
      ⟨some .top, w, cfg x c 0 0 [] acc [] g⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = loopOut c acc x := by
  by_cases hx : x = []
  · subst hx
    obtain ⟨w', T, r, hT⟩ := final_run c acc g w
    refine ⟨w', T, r.mono ?_, ?_⟩
    · simp only [bnd, List.length_nil]; nlinarith
    · rw [hT, loopOut, edgesF_nil]; simp
  have hsplit := ones_split x
  have r₀ := top_step x hx c 0 0 [] acc [] g w
  cases h₁ : x.dropWhile id with
  | nil =>
    rw [h₁, List.append_nil] at hsplit
    obtain ⟨w₁, r₁⟩ := rdU_run (ones x) [] rfl c acc g true
    rw [List.append_nil, ← hsplit] at r₁
    have r₂ := pop_fail .popU .rdV rfl c (ones x) 0 [] acc [] g w₁
    refine ⟨false, _, ((r₀.trans r₁).trans r₂).le le_rfl |>.mono ?_, ?_⟩
    · have : ones x ≤ x.length := by rw [length_split x]; omega
      simp only [bnd]; nlinarith
    · simp [loopOut, edgesF_none₁ hx h₁, cfg]
  | cons b r =>
    have hb := head_false h₁
    subst hb
    rw [h₁] at hsplit
    have hsplit' := ones_split r
    cases h₂ : r.dropWhile id with
    | nil =>
      rw [h₂, List.append_nil] at hsplit'
      obtain ⟨w₁, r₁⟩ := rdU_run (ones x) (false :: r) rfl c acc g true
      rw [← hsplit] at r₁
      have r₂ := pop_step .popU .rdV rfl (false :: r) c (ones x) 0 [] acc [] g w₁ false r rfl
      obtain ⟨w₃, r₃⟩ := rdV_run (ones r) [] rfl c (ones x) acc g true
      rw [List.append_nil, ← hsplit'] at r₃
      have r₄ := pop_fail .popV (.cp1 0) rfl c (ones x) (ones r) [] acc [] g w₃
      refine ⟨false, _, ((((r₀.trans r₁).trans r₂).trans r₃).trans r₄).le le_rfl |>.mono ?_, ?_⟩
      · have hlen1 := length_split x
        have hlen2 := length_split r
        rw [h₁, List.length_cons] at hlen1
        rw [h₂, List.length_nil] at hlen2
        simp only [bnd]; nlinarith
      · simp [loopOut, edgesF_none₂ hx h₁ h₂, cfg]
    | cons b' t =>
      have hb' := head_false h₂
      subst hb'
      rw [h₂] at hsplit'
      have hx' : x = List.replicate (ones x) true ++ false ::
          (List.replicate (ones r) true ++ false :: t) := by
        have h := hsplit
        rw [hsplit'] at h
        exact h
      obtain ⟨w₁, g₁, re⟩ := edge_run (ones x) (ones r) t c acc g w
      rw [← hx'] at re
      have hlt : t.length + ones x + ones r + 2 = x.length := by
        rw [length_split x, h₁, List.length_cons, length_split r, h₂, List.length_cons]; omega
      obtain ⟨w₂, T, rl, hT⟩ := loop_run t (c + 12) ((gadBits (ones x) (ones r) c).reverse ++ acc)
        g₁ w₁
      refine ⟨w₂, T, (re.trans rl).mono ?_, ?_⟩
      · have hg := gadBits_length_le (ones x) (ones r) c
        have hb := bnd_step c (ones x) (ones r) t.length acc.length _ hg
        simp only [List.length_append, List.length_reverse]
        rw [← hlt]
        convert hb using 2
      · rw [hT]
        unfold loopOut
        rw [edgesF_cons hx h₁ h₂]
        cases edgesF (c + 12) t with
        | none => rfl
        | some p => simp [List.reverse_append, List.append_assoc]
termination_by x.length
decreasing_by omega

private theorem start_run (x : List Bool) :
    ∃ w' T, RunLe prog (2000000 * (x.length + 1) ^ 2)
      ⟨some .rdN, false, cfg x 0 0 0 [] [] [] []⟩ ⟨some .done, w', T⟩ ∧
      T (.ss .O) = convF x := by
  obtain ⟨w₁, r₁⟩ := rdN_run (ones x) (x.dropWhile id) (ends_dropWhile x) false
  rw [← ones_split x] at r₁
  have hlen := length_split x
  cases h : x.dropWhile id with
  | nil =>
    rw [h] at r₁
    have r₂ := pop_fail .popN .top rfl (ones x) 0 0 [] [] [] [] w₁
    refine ⟨false, _, (r₁.trans r₂).le le_rfl |>.mono ?_, ?_⟩
    · rw [h] at hlen
      simp only [List.length_nil, Nat.add_zero] at hlen
      nlinarith
    · simp [convF, h, cfg]
  | cons b r =>
    rw [h] at r₁
    have r₂ := pop_step .popN .top rfl (b :: r) (ones x) 0 0 [] [] [] [] w₁ b r rfl
    obtain ⟨w₃, T, r₃, hT⟩ := loop_run r (ones x) [] [] true
    refine ⟨w₃, T, ((r₁.trans r₂).le le_rfl).trans r₃ |>.mono ?_, ?_⟩
    · rw [h, List.length_cons] at hlen
      simp only [bnd, List.length_nil]
      nlinarith
    · rw [hT]; simp [convF, h]

private noncomputable instance instFintypeLab : Fintype Lab := Fintype.ofList
  ([.rdN, .popN, .top, .rdU, .popU, .rdV, .popV, .clU, .clV, .inc, .f1, .f2, .f3, .f4, .done] ++
    (List.finRange 145).map .cp1 ++ (List.finRange 145).map .cp2 ++ (List.finRange 145).map .off ++
    (List.finRange 72).map .fr ++
    ((List.finRange 145).flatMap fun j => (Finset.univ : Finset UnaryNat.Lab).toList.map (.un j)))
  (by intro l; cases l <;> simp)

/-- The transducer as a host component. -/
private noncomputable abbrev comp : Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

/-- The gadget transducer runs in polynomial time. -/
private theorem isPolyTime_convF : ComplexityTheory.IsPolyTime convF := by
  apply Host.isPolyTime_reduction (c := comp) (cX := K.own .inp) (cO := K.ss .O)
    (gX := id) (start := Lab.rdN) (done := Lab.done) (Equiv.refl Bool) convF
    (Polynomial.C 2000000 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  obtain ⟨w, T, r, hT⟩ := start_run x
  refine ⟨w, T, ?_, ?_⟩
  · rw [init_eq]
    simpa using r
  · change T (.ss .O) = (convF x).map id
    simpa using hT

/-! ### The transducer on graph encodings -/

private theorem bitEncode_edges (l : List (ℕ × ℕ)) :
    bitEncode l = l.flatMap fun e => pairBits e.1 e.2 := by
  change (l.map bitEncode |>.map delimit).flatten = _
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.map_cons, List.flatten_cons, ih, List.flatMap_cons]
    congr 1

private theorem edgesF_edgeBits :
    ∀ (es : List (ℕ × ℕ)) (c : ℕ),
      edgesF c (edgeBits es) = some (c + 12 * es.length, bitEncode (Gadget.gad c es))
  | [], c => by simp [edgeBits, edgesF_nil, Gadget.gad]; rfl
  | (u, v) :: es, c => by
    have hx : edgeBits ((u, v) :: es) =
        List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [hx, edgesF_cons (by simp) (GraphColoring.Hardness.dropWhile_unary _ _)
      (GraphColoring.Hardness.dropWhile_unary _ _), edgesF_edgeBits es (c + 12),
      GraphColoring.Hardness.ones_unary, GraphColoring.Hardness.ones_unary]
    simp only [Option.map_some, Gadget.gad, bitEncode_edges, List.flatMap_append, gadBits,
      List.length_cons]
    congr 2
    omega

/-- On graph encodings the transducer outputs the encoded PARTITION INTO FORESTS instance. -/
private theorem convF_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    convF (encodeE n es) = bitEncode (Gadget.target n es) := by
  rw [encodeE_eq, convF, GraphColoring.Hardness.dropWhile_unary]
  simp only [loopOut, GraphColoring.Hardness.ones_unary, edgesF_edgeBits, List.reverse_nil,
    List.nil_append, List.append_assoc]
  unfold Gadget.target
  rw [show bitEncode ((n + 12 * es.length + 3, Gadget.gad n es, 3) : PartitionIntoForestsInstance) =
    delimit (bitEncode (n + 12 * es.length + 3)) ++ (delimit (bitEncode (Gadget.gad n es)) ++
      bitEncode (3 : ℕ)) from rfl]
  simp only [BinaryNatEncoding.bitEncode_nat]

end Transducer

end Helpers

/-- **SAT reduces to PARTITION INTO FORESTS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT14]; Hakimi and Schmeichel
(1989). -/
public theorem satDec_polyManyOneRed_partitionIntoForests :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoForestsDec := by
  refine ⟨Transducer.convF ∘ Cslib.Complexity.Karp.reduceCol,
    MetaMathlibExt.ComplexityTheory.IsPolyTime.comp Cslib.Complexity.Karp.isPolyTime_reduceCol
      Transducer.isPolyTime_convF, fun x => ?_⟩
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, h, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [h, Transducer.convF_encodeE]
  exact (Gadget.partitionIntoForestsDec_target hb).symm

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoForests
