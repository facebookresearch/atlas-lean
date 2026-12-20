/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxDirectedCutDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.HamPathCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SAT reduces to MAX DIRECTED CUT

Start with the unary 3-COLOR instances of `Cslib.Complexity.Karp.reduceCol`. For each vertex
make a directed triangle, with one position per color. A maximum cut of the triangle counts one
arc and leaves at least one position outside the first side. These outside positions are the
available colors. For each edge and each color, join the corresponding positions `x, y` by
`x → a ↔ b ← y` with fresh `a, b`. This contributes at most two arcs, and two are attainable
exactly when at least one of `x, y` is on the first side. Thus attaining all the local maxima
makes the available colors disjoint across every edge. One extra triangle keeps the threshold
positive even for the empty graph.

The arc list is written one column at a time. Each column uses a fixed slot of the six-edge
blocks produced by `GraphColoring.Transducer.convF`, reusing its fresh labels and conversion
from unary to binary. In particular, repeated source edges use different auxiliary vertices.

Source: the reduction from 3-COLOR is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut

open BitstringEncoding Cslib.Complexity.Karp

private abbrev Arc := ℕ × ℕ

private def crosses (s : ℕ → Bool) (e : Arc) : Bool := s e.1 && !s e.2

-- Count directly on the list, without enumerating the ambient square of vertices.
private theorem cut_count {i : MaxDirectedCutInstance} (h : WellFormed i)
    (V : Finset (Fin i.1)) (s : ℕ → Bool) (hs : ∀ v : Fin i.1, s v = true ↔ v ∈ V) :
    cutSize i V = i.2.1.countP (crosses s) := by
  classical
  rw [cutSize, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.1.1.filter _)]
  refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph, ← hs] at hp
    simpa [crosses] using hp
  · rintro ⟨a, b⟩ _ ⟨u, v⟩ _ he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  · rintro ⟨a, b⟩ hab
    simp only [List.mem_toFinset, List.mem_filter] at hab
    obtain ⟨ha, hb, -⟩ := h.1.2 _ hab.1
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph, ← hs]
    simpa [crosses] using hab

-- Each row consumes a block of three consecutive labels.
private def column (f : ℕ → Arc → Arc) : ℕ → List Arc → List Arc
  | _, [] => []
  | c, p :: ps => f c p :: column f (c + 3) ps

private def triangle (c : ℕ) : List Arc := [(c, c + 1), (c + 1, c + 2), (c + 2, c)]

private def cycles (n : ℕ) : List Arc :=
  let ps := List.replicate n (0, 0)
  column (fun c _ => (c, c + 1)) 0 ps ++ column (fun c _ => (c, c + 1)) 1 ps ++
    column (fun c _ => (c + 2, c)) 0 ps

private theorem cycles_succ (n : ℕ) :
    (triangle (3 * n) ++ cycles n).Perm (cycles (n + 1)) := by
  have step (f : ℕ → Arc → Arc) (k c : ℕ) :
      (f (3 * k + c) (0, 0) :: column f c (List.replicate k (0, 0))).Perm
        (column f c (List.replicate (k + 1) (0, 0))) := by
    induction k generalizing c with
    | zero => simp [column]
    | succ k ih =>
      rw [List.replicate_succ (n := k + 1), column, List.replicate_succ (n := k), column]
      rw [show 3 * (k + 1) + c = 3 * k + (c + 3) by omega]
      exact (List.Perm.swap ..).trans ((ih (c + 3)).cons _)
  unfold cycles
  simp only [triangle, List.cons_append, List.nil_append]
  refine List.Perm.trans ?_ (((step _ n 0).append (step _ n 1)).append (step _ n 0))
  simp only [Nat.add_zero, List.cons_append]
  apply List.Perm.cons
  apply List.Perm.trans _ (List.perm_middle.append_right _).symm
  apply List.Perm.cons
  exact List.perm_middle.symm

private def wire (d : ℕ) (p : Arc) : List Arc :=
  [(p.1, d + 1), (p.2, d + 2), (d + 1, d + 2), (d + 2, d + 1)]

private def wires (d : ℕ) (ps : List Arc) : List Arc :=
  column (fun c p => (p.1, c)) (d + 1) ps ++ column (fun c p => (p.2, c + 1)) (d + 1) ps ++
    column (fun c _ => (c, c + 1)) (d + 1) ps ++ column (fun c _ => (c + 2, c + 1)) d ps

private theorem wires_cons (d : ℕ) (p : Arc) (ps : List Arc) :
    (wire d p ++ wires (d + 3) ps).Perm (wires d (p :: ps)) := by
  simp only [wires, column, wire, List.cons_append, List.nil_append]
  apply List.Perm.cons
  apply List.Perm.trans _ ((List.perm_middle.append_right _).append_right _).symm
  apply List.Perm.cons
  apply List.Perm.trans _ (List.perm_middle.append_right _).symm
  apply List.Perm.cons
  exact List.perm_middle.symm

private def layers (es : List Arc) : List Arc :=
  let layer (j : ℕ) := es.map fun e => (3 * e.1 + j, 3 * e.2 + j)
  layer 0 ++ layer 1 ++ layer 2

private theorem mem_layers {p : Arc} {es : List Arc} :
    p ∈ layers es ↔ ∃ e ∈ es, ∃ j : Fin 3, (3 * e.1 + j.val, 3 * e.2 + j.val) = p := by
  simp only [layers, List.mem_append, List.mem_map]
  constructor
  · rintro ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
    · exact ⟨e, he, 0, rfl⟩
    · exact ⟨e, he, 1, rfl⟩
    · exact ⟨e, he, 2, rfl⟩
  · rintro ⟨e, he, j, rfl⟩
    fin_cases j
    · exact .inl (.inl ⟨e, he, rfl⟩)
    · exact .inl (.inr ⟨e, he, rfl⟩)
    · exact .inr ⟨e, he, rfl⟩

-- The triangles occupy positions through `3 * n + 2`. Each of the three layers per edge
-- reserves three further positions, using two of them, and contributes at most two arcs.
private def target (n : ℕ) (es : List Arc) : MaxDirectedCutInstance :=
  (3 * (n + 1) + 9 * es.length, cycles (n + 1) ++ wires (3 * n + 2) (layers es),
    n + 1 + 6 * es.length)

/-! ### Freshness of the labels -/

private theorem cycles_good (n : ℕ) : (cycles n).Nodup ∧
    ∀ e ∈ cycles n, e.1 < 3 * n ∧ e.2 < 3 * n ∧ e.1 ≠ e.2 := by
  induction n with
  | zero => simp [cycles, column]
  | succ n ih =>
    rw [← (cycles_succ n).nodup_iff, List.nodup_append]
    refine ⟨⟨?_, ih.1, ?_⟩, fun e he => ?_⟩
    · simp [triangle]
    · rintro e he _ h rfl
      have := (ih.2 e h).1
      simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> dsimp at this <;> omega
    · rw [← (cycles_succ n).mem_iff, List.mem_append] at he
      rcases he with he | he
      · simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> dsimp <;> omega
      · have := ih.2 e he
        omega

private theorem wires_good (d : ℕ) (ps : List Arc)
    (hp : ∀ p ∈ ps, p.1 ≤ d ∧ p.2 ≤ d) : (wires d ps).Nodup ∧
    ∀ e ∈ wires d ps, d < e.2 ∧ e.1 ≤ d + 3 * ps.length ∧ e.2 ≤ d + 3 * ps.length ∧
      e.1 ≠ e.2 := by
  induction ps generalizing d with
  | nil => simp [wires, column]
  | cons p ps ih =>
    have hb := hp p (by simp)
    specialize ih (d + 3) (fun q hq => by have := hp q (by simp [hq]); omega)
    rw [← (wires_cons d p ps).nodup_iff, List.nodup_append]
    refine ⟨⟨?_, ih.1, ?_⟩, fun e he => ?_⟩
    · simp [wire]
      omega
    · rintro e he _ h rfl
      have := (ih.2 e h).1
      simp only [wire, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> dsimp at this <;> omega
    · rw [← (wires_cons d p ps).mem_iff, List.mem_append] at he
      rw [List.length_cons]
      rcases he with he | he
      · simp only [wire, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> dsimp <;> omega
      · have := ih.2 e he
        omega

private theorem layers_bound {n : ℕ} {es : List Arc}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : ∀ p ∈ layers es, p.1 ≤ 3 * n + 2 ∧ p.2 ≤ 3 * n + 2 := by
  intro p hp
  obtain ⟨e, he, j, rfl⟩ := mem_layers.mp hp
  have := hb e he
  dsimp
  omega

private theorem target_good {n : ℕ} {es : List Arc} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (target n es) := by
  obtain ⟨h₁, hc⟩ := cycles_good (n + 1)
  obtain ⟨h₂, hw⟩ := wires_good _ _ (layers_bound hb)
  simp only [layers, List.length_append, List.length_map] at hw
  simp only [WellFormed, target, List.nodup_append]
  refine ⟨⟨⟨h₁, h₂, ?_⟩, ?_⟩, by omega⟩
  · rintro e he _ h rfl
    have := hc e he
    have := hw e h
    omega
  · intro e he
    rcases List.mem_append.mp he with h | h
    · have := hc e h
      omega
    · have := hw e h
      omega

/-! ### The local cut bounds -/

private def pick (s : ℕ → Bool) (v : ℕ) : Fin 3 :=
  if s (3 * v) then (if s (3 * v + 1) then 2 else 1) else 0

private theorem cycles_bound (s : ℕ → Bool) (n : ℕ) :
    (cycles n).countP (crosses s) ≤ n ∧ ((cycles n).countP (crosses s) = n →
      ∀ v < n, s (3 * v + (pick s v).val) = false) := by
  induction n with
  | zero => simp [cycles, column]
  | succ n ih =>
    rw [← (cycles_succ n).countP_eq, List.countP_append]
    have ht : (triangle (3 * n)).countP (crosses s) ≤ 1 ∧
        ((triangle (3 * n)).countP (crosses s) = 1 → s (3 * n + (pick s n).val) = false) := by
      cases h₀ : s (3 * n) <;> cases h₁ : s (3 * n + 1) <;> cases h₂ : s (3 * n + 2) <;>
        simp [triangle, crosses, pick, h₀, h₁, h₂]
    refine ⟨by omega, fun he v hv => ?_⟩
    obtain rfl | h := eq_or_ne v n
    · exact ht.2 (by omega)
    · exact ih.2 (by omega) v (by omega)

private theorem cycles_full (s : ℕ → Bool) (f : ℕ → Fin 3) (n : ℕ)
    (h : ∀ v < n, ∀ j : Fin 3, s (3 * v + j.val) = decide (j ≠ f v)) :
    (cycles n).countP (crosses s) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← (cycles_succ n).countP_eq, List.countP_append, ih (fun v hv => h v (by omega))]
    have ht : (triangle (3 * n)).countP (crosses s) = 1 := by
      have h₀ := h n (by omega) 0
      have h₁ := h n (by omega) 1
      have h₂ := h n (by omega) 2
      change s (3 * n) = _ at h₀
      change s (3 * n + 1) = _ at h₁
      change s (3 * n + 2) = _ at h₂
      simp only [triangle, List.countP_cons, crosses, h₀, h₁, h₂]
      generalize f n = i
      fin_cases i <;> rfl
    omega

private theorem wire_bound (s : ℕ → Bool) (d : ℕ) (p : Arc) :
    (wire d p).countP (crosses s) ≤ 2 ∧
      ((wire d p).countP (crosses s) = 2 → s p.1 = true ∨ s p.2 = true) := by
  cases hx : s p.1 <;> cases hy : s p.2 <;> cases ha : s (d + 1) <;> cases hb : s (d + 2) <;>
    simp [wire, crosses, hx, hy, ha, hb]

private theorem wires_bound (s : ℕ → Bool) (d : ℕ) (ps : List Arc) :
    (wires d ps).countP (crosses s) ≤ 2 * ps.length ∧
      ((wires d ps).countP (crosses s) = 2 * ps.length →
        ∀ p ∈ ps, s p.1 = true ∨ s p.2 = true) := by
  induction ps generalizing d with
  | nil => simp [wires, column]
  | cons p ps ih =>
    rw [← (wires_cons d p ps).countP_eq, List.countP_append, List.length_cons]
    specialize ih (d + 3)
    have ht := wire_bound s d p
    refine ⟨by omega, fun he q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ht.2 (by omega)
    · exact ih.2 (by omega) q hq

-- Choose the two fresh positions on opposite sides, with the first outside if `p.1` is inside.
private theorem wires_full (s : ℕ → Bool) (d : ℕ) (ps : List Arc)
    (hb : ∀ p ∈ ps, p.1 ≤ d ∧ p.2 ≤ d) (h : ∀ p ∈ ps, s p.1 = true ∨ s p.2 = true) :
    ∃ t : ℕ → Bool, (∀ v ≤ d, t v = s v) ∧ (wires d ps).countP (crosses t) = 2 * ps.length := by
  induction ps generalizing d s with
  | nil => exact ⟨s, fun _ _ => rfl, rfl⟩
  | cons p ps ih =>
    let u (v : ℕ) := if v ≤ d then s v else if v = d + 1 then !s p.1 else s p.1
    have hu (v : ℕ) (hv : v ≤ d) : u v = s v := ite_eq_left hv
    obtain ⟨t, ht, htail⟩ := ih u (d + 3)
      (fun q hq => by have := hb q (by simp [hq]); omega) (fun q hq => by
        obtain ⟨h₁, h₂⟩ := hb q (by simp [hq])
        rw [hu _ h₁, hu _ h₂]
        exact h q (by simp [hq]))
    refine ⟨t, fun v hv => (ht v (by omega)).trans (hu v hv), ?_⟩
    rw [← (wires_cons d p ps).countP_eq, List.countP_append, htail, List.length_cons]
    obtain ⟨h₁, h₂⟩ := hb p (by simp)
    have ht' : (wire d p).countP (crosses t) = 2 := by
      simp only [wire, List.countP_cons, crosses, ht p.1 (by omega), ht p.2 (by omega),
        ht (d + 1) (by omega), ht (d + 2) (by omega), hu _ h₁, hu _ h₂]
      have hp := h p (by simp)
      cases hx : s p.1 <;> cases hy : s p.2 <;> simp [u, hx, hy] at hp ⊢
    omega

private theorem feasible_iff {n : ℕ} {es : List Arc} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    MaxDirectedCutFeasible (target n es) ↔ ∃ f, ColProper f es := by
  have hl : (layers es).length = 3 * es.length := by
    simp [layers]
    omega
  constructor
  · rintro ⟨V, hV⟩
    let s (v : ℕ) := decide (v ∈ V.image Fin.val)
    have hs (v : Fin (target n es).1) : s v = true ↔ v ∈ V := by
      simp only [s, decide_eq_true_eq, Finset.mem_image]
      exact ⟨fun ⟨w, hw, he⟩ => Fin.ext he ▸ hw, fun hv => ⟨_, hv, rfl⟩⟩
    rw [cut_count (target_good hb) V s hs] at hV
    simp only [target, List.countP_append] at hV
    have hc := cycles_bound s (n + 1)
    have hw := wires_bound s (3 * n + 2) (layers es)
    refine ⟨pick s, fun e he heq => ?_⟩
    obtain ⟨h₁, h₂⟩ := hb e he
    have h₃ := hc.2 (by omega) e.1 (by omega)
    have h₄ := hc.2 (by omega) e.2 (by omega)
    rw [heq] at h₃
    have := hw.2 (by omega) _ (mem_layers.mpr ⟨e, he, pick s e.2, rfl⟩)
    simp [h₃, h₄] at this
  · rintro ⟨f, hf⟩
    let s (v : ℕ) := decide (v % 3 ≠ (f (v / 3)).val)
    have hs (v : ℕ) (j : Fin 3) : s (3 * v + j.val) = decide (j ≠ f v) := by
      simp only [s, show (3 * v + j.val) % 3 = j.val by omega,
        show (3 * v + j.val) / 3 = v by omega]
      exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, decide_eq_true_eq]; omega)
    obtain ⟨t, ht, hw⟩ := wires_full s _ _ (layers_bound hb) (by
      intro p hp
      obtain ⟨e, he, j, rfl⟩ := mem_layers.mp hp
      simp only [hs, decide_eq_true_eq]
      exact or_iff_not_imp_left.mpr fun h => (not_not.mp h).symm ▸ hf e he)
    have hc := cycles_full t f (n + 1) fun v hv j => (ht _ (by omega)).trans (hs v j)
    refine ⟨Finset.univ.filter (fun v => t v = true), ?_⟩
    rw [cut_count (target_good hb) _ t (by simp)]
    simp only [target, List.countP_append, hc, hw, hl]
    omega

/-! ### Polynomial-time operations on the unary source encoding -/

open ComplexityTheory Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open GraphColoring.Transducer (convF isPolyTime_convF)
open GraphColoring.Hardness (convF_encodeE gad gadget)

private abbrev Bits := List Bool

-- A total polynomial-time map, specified only on graph encodings. `reduceCol_range` guarantees
-- such an encoding even for a malformed SAT input.
private def Produces (out : ℕ → List Arc → Bits) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ n es, f (encodeE n es) = out n es

private theorem Produces.append {u v : ℕ → List Arc → Bits} (hu : Produces u) (hv : Produces v) :
    Produces (fun n es => u n es ++ v n es) := by
  obtain ⟨f, hf, he⟩ := hu
  obtain ⟨g, hg, he'⟩ := hv
  exact ⟨_, polyAppend hf hg, fun n es => by rw [he, he']⟩

private theorem Produces.frame {u : ℕ → List Arc → Bits} (hu : Produces u) :
    Produces (fun n es => delimit (u n es)) := by
  obtain ⟨f, hf, he⟩ := hu
  exact ⟨_, hf.comp polyDelimit, fun n es => by simp only [Function.comp_apply, he]⟩

-- In each unary field, repeat a bit a fixed number of times per one. Write `header` after the
-- vertex count, and `stop` after each pair. The state says which of the three fields is active.
private def unaryStep (bit : Bool) (a b c : ℕ) (header stop : Bits) :
    Option Bool → Bool → Option Bool × Bits
  | none, true => (none, List.replicate a bit)
  | none, false => (some false, header)
  | some false, true => (some false, List.replicate b bit)
  | some false, false => (some true, [])
  | some true, true => (some true, List.replicate c bit)
  | some true, false => (some false, stop)

private theorem unary_scan (bit : Bool) (a b c : ℕ) (header stop : Bits) :
    Produces fun n es => List.replicate (a * n) bit ++ header ++ es.flatMap fun p =>
      List.replicate (b * p.1) bit ++ List.replicate (c * p.2) bit ++ stop := by
  let step := unaryStep bit a b c header stop
  let run := scan step (fun _ => [])
  have block (q : Option Bool) (k : ℕ) (h : step q true = (q, List.replicate k bit))
      (v : ℕ) (r : Bits) : run q (List.replicate v true ++ r) =
        List.replicate (k * v) bit ++ run q r := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [List.replicate_succ, List.cons_append, Nat.mul_succ, Nat.add_comm (k * v),
        List.replicate_add, List.append_assoc, ← ih]
      simp only [run, scan, h]
  refine ⟨_, polyScan step (fun _ => []) none, fun n es => ?_⟩
  dsimp only
  rw [encodeE_eq, List.append_assoc]
  change run none _ = _
  rw [block none a rfl]
  congr 1
  change header ++ run (some false) (edgeBits es) = _
  congr 1
  induction es with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    rw [HamVerify.edgeBits_cons, block (some false) b rfl, List.flatMap_cons]
    change List.replicate _ _ ++ run (some true) _ = _
    rw [block (some true) c rfl, ← ih]
    simp only [List.append_assoc]
    rfl

private theorem counts (a b k : ℕ) :
    Produces fun n es => List.replicate (a * n + b + k * es.length) true := by
  have h := unary_scan true a 0 0 (List.replicate b true) (List.replicate k true)
  have he (es : List Arc) : (es.flatMap fun _ => List.replicate k true) =
      List.replicate (k * es.length) true := by
    induction es with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons, ih, List.length_cons, Nat.mul_succ, Nat.add_comm, List.replicate_add]
  simpa only [Nat.zero_mul, List.replicate_zero, List.nil_append, he, List.replicate_add] using h

private theorem just_header (bit : Bool) (k : ℕ) (tail : Bits) :
    Produces fun n _ => List.replicate (k * n) bit ++ tail := by
  have h (es : List Arc) : (es.flatMap fun _ => ([] : Bits)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  simpa [h] using unary_scan bit k 0 0 tail []

private theorem stop_bit : Produces fun _ _ => [false] := by
  simpa using just_header false 0 [false]

-- The transducer's vertex-count field on an edgeless graph converts unary to binary.
private theorem binary_count (a b k : ℕ) :
    Produces fun n es => bitEncode (a * n + b + k * es.length) := by
  obtain ⟨f, hf, he⟩ := counts a b k
  obtain ⟨g, hg, hg'⟩ := stop_bit
  refine ⟨_, ((polyAppend hf hg).comp isPolyTime_convF).comp (polyField true false), ?_⟩
  intro n es
  simp only [Function.comp_apply, he, hg']
  generalize a * n + b + k * es.length = m
  change field _ _ (convF (encodeE m [])) = _
  rw [convF_encodeE]
  change field _ _ (delimit (bitEncode (m + 3 * 0)) ++ _) = _
  simp [field_delimit]

/-! ### Extracting one column from a stream of six-arc blocks -/

-- Count frame terminators modulo six. The flag distinguishes a payload bit from a framing bit.
private def slotStep (j : Fin 6) (q : Fin 6 × Bool) (b : Bool) : (Fin 6 × Bool) × Bits :=
  (if q.2 then (q.1, false) else if b then (q.1, true) else (q.1 + 1, false),
    if q.1 = j then [b] else [])

private theorem scan_frame (j i : Fin 6) (p r : Bits) :
    scan (slotStep j) (fun _ => []) (i, false) (delimit p ++ r) =
      (if i = j then delimit p else []) ++ scan (slotStep j) (fun _ => []) (i + 1, false) r := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    by_cases h : i = j
    · subst i
      simp [delimit, scan, slotStep, ih]
    · simp [delimit, scan, slotStep, h, ih]

private def slot (j : Fin 6) (c u : ℕ) : Arc :=
  (gadget u 0 c)[j.val]'(by simp [gadget])

private theorem scan_column (j : Fin 6) (get : Arc → ℕ) (c : ℕ) (ps : List Arc) :
    scan (slotStep j) (fun _ => []) (0, false)
      (bitEncode (gad c (ps.map fun p => (get p, 0)))) =
      bitEncode (column (fun k p => slot j k (get p)) c ps) := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, gad, gadget, List.cons_append, List.nil_append, column,
      bitEncode_cons, scan_frame]
    have h : (0 + 1 + 1 + 1 + 1 + 1 + 1 : Fin 6) = 0 := rfl
    rw [h, ih]
    fin_cases j <;> simp [slot, gadget]

-- Feed `convF` a synthetic graph starting its counter at `c n`. For a row `(u, 0)` and
-- counter `k`, slots 0 through 4 give `(u,k), (u,k+1), (k,k+1), (k+2,k), (k+2,k+1)`.
-- No coloring properties of this intermediate graph are needed.
private theorem make_column (j : Fin 6) (get : Arc → ℕ) (c : ℕ → ℕ)
    (ps : ℕ → List Arc → List Arc) (hc : Produces fun n _ => List.replicate (c n) true)
    (hp : Produces fun n es => edgeBits ((ps n es).map fun p => (get p, 0))) :
    Produces fun n es => bitEncode (column (fun k p => slot j k (get p)) (c n) (ps n es)) := by
  obtain ⟨f, hf, he⟩ := hc.append (stop_bit.append hp)
  refine ⟨_, (((hf.comp isPolyTime_convF).comp (polyField false true)).comp
    (polyField true false)).comp (polyScan (slotStep j) (fun _ => []) (0, false)), ?_⟩
  intro n es
  simp only [Function.comp_apply, he, List.singleton_append, ← encodeE_eq, convF_encodeE]
  rw [show ∀ m l, bitEncode (GraphColoring.Hardness.target m l) =
    delimit (bitEncode (m + 3 * l.length)) ++ (delimit (bitEncode (gad m l)) ++ bitEncode (3 : ℕ))
      from fun _ _ => rfl]
  simp only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  exact scan_column j get _ _

private theorem Produces.concat {u v : ℕ → List Arc → List Arc}
    (hu : Produces fun n es => bitEncode (u n es)) (hv : Produces fun n es => bitEncode (v n es)) :
    Produces fun n es => bitEncode (u n es ++ v n es) := by
  simpa only [bitEncode_eq_flatMap, List.flatMap_append] using hu.append hv

private theorem make_cycles : Produces fun n _ => bitEncode (cycles (n + 1)) := by
  let ps (n : ℕ) (_ : List Arc) : List Arc := List.replicate (n + 1) (0, 0)
  have hp : Produces fun n es => edgeBits ((ps n es).map fun p => (p.1, 0)) := by
    have he (n : ℕ) (es : List Arc) : edgeBits ((ps n es).map fun p => (p.1, 0)) =
        List.replicate (2 * n) false ++ [false, false] := by
      induction n with
      | zero => rfl
      | succ n ih =>
        unfold ps at *
        rw [List.replicate_succ, List.map_cons, HamVerify.edgeBits_cons, ih, Nat.mul_succ,
          Nat.add_comm (2 * n), List.replicate_add, List.append_assoc]
        rfl
    simp only [he]
    exact just_header false 2 [false, false]
  have h (k : ℕ) : Produces fun _ _ => List.replicate k true := by simpa using counts 0 k 0
  exact ((make_column 2 Prod.fst (fun _ => 0) ps (h 0) hp).concat
    (make_column 2 Prod.fst (fun _ => 1) ps (h 1) hp)).concat
    (make_column 3 Prod.fst (fun _ => 0) ps (h 0) hp)

-- Emit the chosen endpoint as the first number of a pair, with zero as the unused second one.
private theorem make_layers (left : Bool) :
    Produces fun _ es => edgeBits ((layers es).map fun p => ((if left then p.1 else p.2), 0)) := by
  let part (j : ℕ) (es : List Arc) := es.map fun e => (3 * e.1 + j, 3 * e.2 + j)
  have h (j : ℕ) : Produces fun _ es =>
      edgeBits ((part j es).map fun p => ((if left then p.1 else p.2), 0)) := by
    cases left
    · simpa only [part, edgeBits, List.map_map, List.flatMap_map, Function.comp_apply,
        Bool.false_eq_true, ↓reduceIte, List.replicate_add, List.replicate_zero, Nat.zero_mul,
        List.nil_append, List.append_assoc] using
          unary_scan true 0 0 3 [] (List.replicate j true ++ [false, false])
    · simpa only [part, edgeBits, List.map_map, List.flatMap_map, Function.comp_apply,
        ↓reduceIte, List.replicate_add, List.replicate_zero, Nat.zero_mul, List.nil_append,
        List.append_nil, List.append_assoc] using
          unary_scan true 0 3 0 [] (List.replicate j true ++ [false, false])
  simpa only [layers, part, List.map_append, HamVerify.edgeBits_append] using
    ((h 0).append (h 1)).append (h 2)

private theorem make_wires :
    Produces fun n es => bitEncode (wires (3 * n + 2) (layers es)) := by
  have h (k : ℕ) : Produces fun n _ => List.replicate (3 * n + k) true := by
    simpa using counts 3 k 0
  let ps (_ : ℕ) (es : List Arc) := layers es
  have h₀ := make_column 0 Prod.fst (fun n => 3 * n + 3) ps (h 3) (make_layers true)
  have h₁ := make_column 1 Prod.snd (fun n => 3 * n + 3) ps (h 3) (make_layers false)
  have h₂ := make_column 2 Prod.fst (fun n => 3 * n + 3) ps (h 3) (make_layers true)
  have h₃ := make_column 4 Prod.fst (fun n => 3 * n + 2) ps (h 2) (make_layers true)
  exact ((h₀.concat h₁).concat h₂).concat h₃

private theorem make_target : Produces fun n es => bitEncode (target n es) := by
  have hv : Produces fun n es => bitEncode (3 * (n + 1) + 9 * es.length) := by
    simpa only [Nat.mul_succ] using binary_count 3 3 9
  have hk : Produces fun n es => bitEncode (n + 1 + 6 * es.length) := by
    simpa only [one_mul] using binary_count 1 1 6
  exact hv.frame.append (((make_cycles.concat make_wires).frame).append hk)

private theorem target_correct {n : ℕ} {es : List Arc}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = maxDirectedCutDec (bitEncode (target n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [maxDirectedCutDec, bitDecode_bitEncode, decide_eq_true_eq, target_good hr,
    feasible_iff hr, true_and]

/-- **SAT reduces to MAX DIRECTED CUT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM DIRECTED CUT; Håstad (2001);
Garey, Johnson and Stockmeyer (1976). -/
public theorem satDec_polyManyOneRed_maxDirectedCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maxDirectedCutDec := by
  obtain ⟨f, hf, he⟩ := make_target
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, he]
  exact target_correct hb

end MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut
