/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiCutDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MULTI-CUT

This module proves `satDec_polyManyOneRed_multiCut`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiCut

section Helpers

open Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin
open BitstringEncoding ComplexityTheory

private abbrev Edge := ℕ × ℕ × ℕ

/-- The three unit-weight edges from the vertex indexed by `v` to the color terminals. -/
private def spokes (v : ℕ) : List Edge :=
  [(v + 3, 0, 1), (v + 3, 1, 1), (v + 3, 2, 1)]

private theorem mem_spokes {e : Edge} {v : ℕ} :
    e ∈ spokes v ↔ e.1 = v + 3 ∧ e.2.1 < 3 ∧ e.2.2 = 1 := by
  rcases e with ⟨a, b, w⟩
  simp only [spokes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

/-- The edges to the terminals, including the spokes of one additional vertex. -/
private def edges (n : ℕ) : List Edge := (List.range (n + 1)).flatMap spokes

private theorem mem_edges {e : Edge} {n : ℕ} :
    e ∈ edges n ↔ 3 ≤ e.1 ∧ e.1 < n + 4 ∧ e.2.1 < 3 ∧ e.2.2 = 1 := by
  simp only [edges, List.mem_flatMap, List.mem_range, mem_spokes]
  constructor
  · rintro ⟨v, hv, h, hc, hw⟩
    exact ⟨by omega, by omega, hc, hw⟩
  · rintro ⟨h, hb, hc, hw⟩
    exact ⟨e.1 - 3, by omega, by omega, hc, hw⟩

/-- The terminal pairs and the pairs whose endpoints were adjacent in the input graph. -/
private def demands (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 2)] ++ es.reverse.map fun e => (e.1 + 3, e.2 + 3)

/-- A graph becomes a unit-weight cut instance with a budget of two edges per vertex. -/
private abbrev target (n : ℕ) (es : List (ℕ × ℕ)) : MultiCutInstance :=
  (n + 4, edges n, demands es, 2 * (n + 1))

private theorem edges_nodup (n : ℕ) : (edges n).Nodup := by
  unfold edges
  suffices ∀ (vs : List ℕ), vs.Nodup → (vs.flatMap spokes).Nodup from
    this _ List.nodup_range
  intro vs hv
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.nodup_cons] at hv
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨by simp [spokes], ih hv.2, ?_⟩
    intro e he e' he' heq
    subst e'
    obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp he'
    have hv' := (mem_spokes.mp he).1
    have hu' := (mem_spokes.mp h).1
    exact hv.1 (show v ∈ vs by rwa [show v = u by omega])

private theorem wellFormed_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (target n es) := by
  refine ⟨edges_nodup n, ?_, ?_, ?_, by simp⟩
  · intro e he
    obtain ⟨h₁, h₂, h₃, _⟩ := mem_edges.mp he
    exact ⟨h₂, show e.2.1 < n + 4 by omega, by omega⟩
  · intro e he f hf h
    obtain ⟨h₁, _, h₃, h₄⟩ := mem_edges.mp he
    obtain ⟨_, _, h₃', h₄'⟩ := mem_edges.mp hf
    rcases h with ⟨ha, hb⟩ | ⟨ha, _⟩
    · exact Prod.ext ha (Prod.ext hb (h₄.trans h₄'.symm))
    · omega
  · intro p hp
    change p ∈ demands es at hp
    simp only [demands, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_reverse] at hp
    rcases hp with (rfl | rfl | rfl) | ⟨e, he, rfl⟩
    · exact ⟨show 0 < n + 4 by omega, show 1 < n + 4 by omega⟩
    · exact ⟨show 0 < n + 4 by omega, show 2 < n + 4 by omega⟩
    · exact ⟨show 1 < n + 4 by omega, show 2 < n + 4 by omega⟩
    · obtain ⟨ha, hb⟩ := hb e he
      exact ⟨show e.1 + 3 < n + 4 by omega, show e.2 + 3 < n + 4 by omega⟩

private theorem graph_adj {i : MultiCutInstance} {C : List Edge} {u v : Fin i.1} :
    (Graph i C).Adj u v ↔ u ≠ v ∧
      ((∃ e ∈ C, e.1 = u.val ∧ e.2.1 = v.val) ∨
        (∃ e ∈ C, e.1 = v.val ∧ e.2.1 = u.val)) := by
  simp [Graph, edgeGraph, SimpleGraph.fromRel_adj, List.mem_map]

private theorem residual_adj {n : ℕ} {es : List (ℕ × ℕ)} {C : List Edge}
    (hC : C ⊆ edges n) (u v : Fin (n + 4)) :
    ((Graph (target n es) (edges n)).deleteEdges (Graph (target n es) C).edgeSet).Adj u v ↔
      (3 ≤ u.val ∧ v.val < 3 ∧ (u.val, v.val, 1) ∉ C) ∨
        (3 ≤ v.val ∧ u.val < 3 ∧ (v.val, u.val, 1) ∉ C) := by
  rw [SimpleGraph.deleteEdges_adj, SimpleGraph.mem_edgeSet, graph_adj, graph_adj]
  have h (u v : Fin (n + 4)) :
      (∃ e ∈ C, e.1 = u.val ∧ e.2.1 = v.val) ↔ (u.val, v.val, 1) ∈ C := by
    constructor
    · rintro ⟨e, he, hu, hv⟩
      have hw := (mem_edges.mp (hC he)).2.2.2
      have heq : e = (u.val, v.val, 1) := Prod.ext hu (Prod.ext hv hw)
      exact heq ▸ he
    · intro he
      exact ⟨_, he, rfl, rfl⟩
  have he (u v : Fin (n + 4)) :
      (∃ e ∈ edges n, e.1 = u.val ∧ e.2.1 = v.val) ↔ 3 ≤ u.val ∧ v.val < 3 := by
    constructor
    · rintro ⟨e, he, hu, hv⟩
      obtain ⟨ha, _, hb, _⟩ := mem_edges.mp he
      exact ⟨hu ▸ ha, hv ▸ hb⟩
    · rintro ⟨hu, hv⟩
      exact ⟨(u.val, v.val, 1), mem_edges.mpr ⟨hu, u.isLt, hv, rfl⟩, rfl, rfl⟩
  rw [h u v, h v u, he u v, he v u]
  have hd (u v : Fin (n + 4)) (ha : 3 ≤ u.val) (hb : v.val < 3) : u ≠ v :=
    fun eq => by subst v; omega
  have hm (u v : Fin (n + 4)) (ha : u.val < 3) : (u.val, v.val, 1) ∉ C :=
    fun hc => by have := (mem_edges.mp (hC hc)).1; simp only at this; omega
  constructor
  · rintro ⟨⟨_, h | h⟩, hn⟩
    · exact Or.inl ⟨h.1, h.2, fun hc => hn ⟨hd u v h.1 h.2, Or.inl hc⟩⟩
    · exact Or.inr ⟨h.1, h.2, fun hc => hn ⟨(hd v u h.1 h.2).symm, Or.inr hc⟩⟩
  · rintro (⟨hu, hv, hc⟩ | ⟨hv, hu, hc⟩)
    · exact ⟨⟨hd u v hu hv, Or.inl ⟨hu, hv⟩⟩, fun h => h.2.elim hc (hm v u hv)⟩
    · exact ⟨⟨(hd v u hv hu).symm, Or.inr ⟨hv, hu⟩⟩, fun h => h.2.elim (hm u v hu) hc⟩

private theorem eq_of_reachable {V A : Type} {G : SimpleGraph V} (f : V → A)
    (h : ∀ {u v}, G.Adj u v → f u = f v) {u v} (r : G.Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons a _ ih => exact (h a).trans ih

/-- Label each terminal by its color and each other vertex by its assigned color. -/
private def label (c : ℕ → Fin 3) (v : ℕ) : Fin 3 :=
  if h : v < 3 then ⟨v, h⟩ else c (v - 3)

private theorem weight_eq_length {n : ℕ} {C : List Edge} (hC : C ⊆ edges n) :
    (C.map fun e => e.2.2).sum = C.length := by
  induction C with
  | nil => rfl
  | cons e C ih =>
    have hw := (mem_edges.mp (hC (List.mem_cons_self ..))).2.2.2
    simp [hw, ih (fun _ he => hC (List.mem_cons_of_mem _ he)), Nat.add_comm]

private theorem two_removed (c : ℕ → Fin 3) (v : ℕ) :
    ((spokes v).filter fun e => decide (e.2.1 ≠ (c (e.1 - 3)).val)).length = 2 := by
  have h := (c v).isLt
  have hs : (c v).val = 0 ∨ (c v).val = 1 ∨ (c v).val = 2 := by omega
  rcases hs with h | h | h <;> simp [spokes, h]

private theorem filtered_length (c : ℕ → Fin 3) (vs : List ℕ) :
    ((vs.flatMap spokes).filter fun e => decide (e.2.1 ≠ (c (e.1 - 3)).val)).length =
      2 * vs.length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, ih, List.length_cons]
    have h := two_removed c v
    omega

private theorem feasible_of_colProper {n : ℕ} {es : List (ℕ × ℕ)} {c : ℕ → Fin 3}
    (hc : ColProper c es) : MultiCutFeasible (target n es) := by
  let C := (edges n).filter fun e => decide (e.2.1 ≠ (c (e.1 - 3)).val)
  have hs : C.Sublist (edges n) := List.filter_sublist
  refine ⟨C, hs, ?_, ?_⟩
  · rw [weight_eq_length hs.subset]
    change C.length ≤ 2 * (n + 1)
    simp only [C, edges, filtered_length, List.length_range, le_refl]
  · intro p hp hu hv hr
    have hsame := eq_of_reachable (fun v : Fin (n + 4) => label c v.val) (fun {u v} ha => by
      have key (u v : Fin (n + 4)) (hu : 3 ≤ u.val) (hv : v.val < 3)
          (hm : (u.val, v.val, 1) ∉ C) : label c u.val = label c v.val := by
        have hb : (u.val, v.val, 1) ∈ edges n :=
          mem_edges.mpr ⟨hu, u.isLt, hv, rfl⟩
        have he : v.val = (c (u.val - 3)).val := by
          simpa [C, List.mem_filter, hb] using hm
        apply Fin.ext
        simpa [label, Nat.not_lt.mpr hu, hv] using he.symm
      rcases (residual_adj (es := es) hs.subset u v).mp ha with h | h
      · exact key u v h.1 h.2.1 h.2.2
      · exact (key v u h.1 h.2.1 h.2.2).symm) hr
    change label c p.1 = label c p.2 at hsame
    change p ∈ demands es at hp
    simp only [demands, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_reverse] at hp
    rcases hp with (rfl | rfl | rfl) | ⟨e, he, rfl⟩
    · simpa [label] using congrArg Fin.val hsame
    · simpa [label] using congrArg Fin.val hsame
    · simpa [label] using congrArg Fin.val hsame
    · have h₁ : ¬ e.1 + 3 < 3 := by omega
      have h₂ : ¬ e.2 + 3 < 3 := by omega
      exact hc e he (by simpa [label, h₁, h₂] using hsame)

private theorem filter_eq_of_sublist {C E : List Edge} (h : C.Sublist E) (hn : E.Nodup) :
    E.filter (fun e => decide (e ∈ C)) = C := by
  induction h with
  | slnil => rfl
  | @cons C E a h ih =>
    rw [List.nodup_cons] at hn
    have ha : a ∉ C := fun hc => hn.1 (h.subset hc)
    simpa [ha] using ih hn.2
  | @cons_cons C E a h ih =>
    rw [List.nodup_cons] at hn
    have he : ∀ e ∈ E, decide (e ∈ a :: C) = decide (e ∈ C) := by
      intro e he
      have hne : e ≠ a := fun eq => hn.1 (eq ▸ he)
      simp [hne]
    simp only [List.filter_cons, List.mem_cons_self, decide_true, ite_true]
    rw [List.filter_congr he, ih hn.2]

private theorem length_filter_spokes_least (C : List Edge) (v : ℕ)
    (h : ∀ a b : Fin 3, a ≠ b → (v + 3, a.val, 1) ∈ C ∨ (v + 3, b.val, 1) ∈ C) :
    2 ≤ ((spokes v).filter (fun e => decide (e ∈ C))).length := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h12 := h 1 2 (by decide)
  change (v + 3, 0, 1) ∈ C ∨ (v + 3, 1, 1) ∈ C at h01
  change (v + 3, 0, 1) ∈ C ∨ (v + 3, 2, 1) ∈ C at h02
  change (v + 3, 1, 1) ∈ C ∨ (v + 3, 2, 1) ∈ C at h12
  by_cases h₀ : (v + 3, 0, 1) ∈ C <;> by_cases h₁ : (v + 3, 1, 1) ∈ C <;>
    by_cases h₂ : (v + 3, 2, 1) ∈ C <;> simp_all [spokes]

private theorem exists_uncut (C : List Edge) (vs : List ℕ)
    (h : ∀ v ∈ vs, 2 ≤ ((spokes v).filter (fun e => decide (e ∈ C))).length)
    (hb : ((vs.flatMap spokes).filter (fun e => decide (e ∈ C))).length ≤ 2 * vs.length) :
    ∀ v ∈ vs, ∃ a : Fin 3, (v + 3, a.val, 1) ∉ C := by
  induction vs with
  | nil => simp
  | cons w vs ih =>
    have hw := h w (by simp)
    have h' : ∀ v ∈ vs, 2 ≤ ((spokes v).filter (fun e => decide (e ∈ C))).length :=
      fun v hv => h v (List.mem_cons_of_mem _ hv)
    have lower : 2 * vs.length ≤
        ((vs.flatMap spokes).filter (fun e => decide (e ∈ C))).length := by
      clear hb hw ih h
      induction vs with
      | nil => simp
      | cons u us ih =>
        have hu := h' u (by simp)
        have hl := ih (fun v hv => h' v (List.mem_cons_of_mem _ hv))
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons]
        omega
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons] at hb
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · by_contra! hall
      have h₀ := hall 0
      have h₁ := hall 1
      have h₂ := hall 2
      change (v + 3, 0, 1) ∈ C at h₀
      change (v + 3, 1, 1) ∈ C at h₁
      change (v + 3, 2, 1) ∈ C at h₂
      simp [spokes, h₀, h₁, h₂] at hb
      omega
    · exact ih h' (by omega) v hv

private theorem colProper_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hf : MultiCutFeasible (target n es)) :
    ∃ c, ColProper c es := by
  classical
  obtain ⟨C, hs, hw, hd⟩ := hf
  change C.Sublist (edges n) at hs
  rw [weight_eq_length hs.subset] at hw
  change C.length ≤ 2 * (n + 1) at hw
  let G := (Graph (target n es) (edges n)).deleteEdges (Graph (target n es) C).edgeSet
  have spoke (v : ℕ) (hv : v < n + 1) (a : Fin 3) (ha : (v + 3, a.val, 1) ∉ C) :
      G.Adj ⟨v + 3, show v + 3 < n + 4 by omega⟩
        ⟨a.val, a.isLt.trans (show 3 < n + 4 by omega)⟩ :=
    (residual_adj (es := es) hs.subset _ _).2
      (Or.inl ⟨show 3 ≤ v + 3 by omega, a.isLt, ha⟩)
  have separated (a b : Fin 3) (hab : a < b) :
      ¬ G.Reachable ⟨a.val, a.isLt.trans (show 3 < n + 4 by omega)⟩
        ⟨b.val, b.isLt.trans (show 3 < n + 4 by omega)⟩ := by
    have hp : (a.val, b.val) ∈ demands es := by
      fin_cases a <;> fin_cases b <;> simp_all [demands] <;> decide
    exact hd (a.val, b.val) hp _ _
  have forced (v : ℕ) (hv : v < n + 1) (a b : Fin 3) (hab : a ≠ b) :
      (v + 3, a.val, 1) ∈ C ∨ (v + 3, b.val, 1) ∈ C := by
    by_contra! h
    have r := (spoke v hv a h.1).symm.reachable.trans (spoke v hv b h.2).reachable
    rcases lt_or_gt_of_ne hab with hab | hba
    · exact separated a b hab r
    · exact separated b a hba r.symm
  have uncut := exists_uncut C (List.range (n + 1))
    (fun v hv => length_filter_spokes_least C v (forced v (List.mem_range.mp hv)))
    (by change ((edges n).filter (fun e => decide (e ∈ C))).length ≤ _
        rw [filter_eq_of_sublist hs (edges_nodup n), List.length_range]
        exact hw)
  let c (v : ℕ) : Fin 3 :=
    if h : v < n + 1 then (uncut v (List.mem_range.mpr h)).choose else 0
  have hkeep (v : ℕ) (hv : v < n + 1) : (v + 3, (c v).val, 1) ∉ C := by
    simpa only [c, dite_eq_left hv] using (uncut v (List.mem_range.mpr hv)).choose_spec
  refine ⟨c, fun e he heq => ?_⟩
  obtain ⟨ha, hb⟩ := hb e he
  have ha' : e.1 < n + 1 := by omega
  have hb' : e.2 < n + 1 := by omega
  have ra := spoke e.1 ha' (c e.1) (hkeep e.1 ha')
  have rb := spoke e.2 hb' (c e.2) (hkeep e.2 hb')
  have hp : (e.1 + 3, e.2 + 3) ∈ demands es := by
    simp only [demands, List.mem_append, List.mem_map, List.mem_reverse]
    exact Or.inr ⟨e, he, rfl⟩
  apply hd (e.1 + 3, e.2 + 3) hp (show e.1 + 3 < n + 4 by omega)
    (show e.2 + 3 < n + 4 by omega)
  rw [heq] at ra
  exact ra.reachable.trans rb.symm.reachable

private theorem target_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    multiCutDec (bitEncode (target n es)) = col3Dec (encodeE n es) := by
  have hbound (e) (he : e ∈ es) : e.1 < n ∧ e.2 < n := ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb,
    multiCutDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, wellFormed_target hbound, true_and]
  exact ⟨fun h => ⟨hbound, colProper_of_feasible hbound h⟩,
    fun ⟨_, _, hc⟩ => feasible_of_colProper hc⟩

/-! ### Polynomial-time emission of the cut instance -/

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Function

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) := by
  have h (x : Bits) : scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, ih]
  simpa only [show scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () =
    (id : Bits → Bits) from funext h] using
    polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()

private theorem polyConst (y : Bits) : IsPolyTime (fun _ : Bits => y) := by
  have h (x : Bits) : scan (fun (_ _ : Bool) => (false, [])) (fun _ => y) false x = y := by
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  simpa only [show scan (fun (_ _ : Bool) => (false, [])) (fun _ => y) false =
    fun _ => y from funext h] using polyScan (fun (_ _ : Bool) => (false, [])) (fun _ => y) false

private theorem polyLengthCode : IsPolyTime (fun x : Bits => Computability.encodeNat x.length) := by
  let c := UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, UnaryNat.component] using hr,
    by simpa [c, UnaryNat.component] using ho⟩

open Turing TM2Composition TM2Iteration in
/-- Polynomially bounded intermediate configurations suffice for bounded iteration. -/
private theorem polyIterate {f : Bits → Bits} (hf : IsPolyTime f) (q : Polynomial ℕ)
    (hq : ∀ x i, i ≤ (bitEncode x).length + 1 →
      (bitEncode (f^[i] x)).length ≤ q.eval (bitEncode x).length) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) := by
  obtain ⟨h⟩ := hf
  refine ⟨{
    tm := iterTM h.tm (glue h h)
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
      (h.time.comp q + Polynomial.C 4 * q + Polynomial.C 3)
    outputsFun := ?_ }⟩
  intro x
  apply Classical.choice
  let N := (bitEncode x).length
  let φ := glue h h
  have hN : (inp h x).length = N := by
    simp only [inp, List.length_map]
    rfl
  have P₁ := cnt_loop φ (inp h x) h.tm.initialState none (initList h.tm (inp h x)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at P₁
  have P₂ := rst_loop φ ((inp h x).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h x).reverse ++ [])
  have ht : ((inp h x).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
      inp h x := by simp
  rw [ht, update_nil_eq_initList] at P₂
  obtain ⟨s, hs, P₃⟩ := run_loop h (q.eval N) N x ((inp h x).reverse ++ [])
    (by simp [hN]) (hq x)
  refine ⟨⟨⟨s + (2 * ((inp h x).reverse ++ []).length + 1) +
    (2 * (inp h x).length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM h.tm φ).step)^[_]
      (some (initList (iterTM h.tm φ) (inp h x))) =
        some (haltList (iterTM h.tm φ) (out h (f^[N + 1] x)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [P₁, P₂]
    exact P₃
  · change _ ≤ (_ : Polynomial ℕ).eval N
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    omega

/-- One step reads the first field and prepends its emitted block to the accumulated output. -/
private def emitStep (next emit : Bits → Bits) (s : Bits) : Bits :=
  let p := firstFrame s
  if p.isEmpty then s else delimit (next p) ++ (emit p ++ afterFrame s)

private theorem emitStep_fields (next emit : Bits → Bits) (p o : Bits) :
    emitStep next emit (delimit p ++ o) =
      if p.isEmpty then delimit p ++ o else delimit (next p) ++ (emit p ++ o) := by
  simp only [emitStep, firstFrame_delimit, afterFrame_delimit]

/-- Run the emission loop from a pending field and an empty output. -/
private def emitAll (next emit : Bits → Bits) (p : Bits) : Bits :=
  let s := delimit p
  afterFrame ((emitStep next emit)^[(bitEncode s).length + 1] s)

private theorem polyEmitAll {next emit : Bits → Bits} (hn : IsPolyTime next)
    (he : IsPolyTime emit) (hnext : ∀ x, (next x).length ≤ x.length) :
    IsPolyTime (emitAll next emit) := by
  let f := emitStep next emit
  have hf : IsPolyTime f := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp hn) (polyAppend (polyFirstFrame.comp he) polyAfterFrame))
  obtain ⟨q, hq⟩ := he.length_bound
  have hfield (x : Bits) : (firstFrame x).length ≤ x.length := by
    have := length_frames x
    omega
  have hone (s : Bits) :
      (firstFrame (f s)).length ≤ (firstFrame s).length ∧
        (f s).length ≤ s.length + 1 + q.eval (firstFrame s).length := by
    by_cases h : (firstFrame s).isEmpty = true
    · have he : f s = s := by simp [f, emitStep, h]
      rw [he]
      exact ⟨le_rfl, by omega⟩
    · have hp := hnext (firstFrame s)
      have hl := hq (firstFrame s)
      have hs := length_frames s
      have hstep : f s = delimit (next (firstFrame s)) ++
          (emit (firstFrame s) ++ afterFrame s) := by simp [f, emitStep, h]
      rw [hstep]
      simp only [firstFrame_delimit, List.length_append, length_delimit]
      exact ⟨hp, by omega⟩
  have horbit (x : Bits) (i : ℕ) :
      (firstFrame (f^[i] x)).length ≤ x.length ∧
        (f^[i] x).length ≤ x.length + i * (1 + q.eval x.length) := by
    induction i with
    | zero => simpa using hfield x
    | succ i ih =>
      rw [iterate_succ_apply']
      obtain ⟨ha, hb⟩ := hone (f^[i] x)
      have hm := TM2Composition.eval_mono q ih.1
      rw [Nat.succ_mul]
      exact ⟨ha.trans ih.1, by omega⟩
  have hit := polyIterate hf
    (Polynomial.C 3 * (Polynomial.X + (Polynomial.X + 1) * (1 + q))) (by
      intro x i hi
      obtain ⟨_, hb⟩ := horbit x i
      have hx : x.length ≤ (bitEncode x).length := by rw [length_bitEncode_bits]; omega
      have hm := TM2Composition.eval_mono q hx
      have hc : i * (1 + q.eval x.length) ≤ ((bitEncode x).length + 1) *
          (1 + q.eval (bitEncode x).length) :=
        Nat.mul_le_mul hi (Nat.add_le_add_left hm 1)
      simp only [length_bitEncode_bits] at hx hc ⊢
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one]
      omega)
  exact (polyDelimit.comp hit).comp polyAfterFrame

/-- Read the first unary field or the suffix after its terminating zero. -/
private def unaryField (head : Bool) : Bits → Bits :=
  scan (fun done b => (done || !b, if (head && !done && b) || (!head && done) then [b] else []))
    (fun _ => []) false

private theorem polyUnaryField (head : Bool) : IsPolyTime (unaryField head) :=
  polyScan _ _ _

private theorem unaryField_replicate (head : Bool) (n : ℕ) (r : Bits) :
    unaryField head (List.replicate n true ++ false :: r) =
      if head then List.replicate n true else r := by
  unfold unaryField
  have hr : scan
      (fun done b => (done || !b, if (head && !done && b) || (!head && done) then [b] else []))
      (fun _ => []) true r = if head then [] else r := by
    induction r with
    | nil => cases head <;> rfl
    | cons b r ih => cases head <;> simp_all [scan]
  induction n with
  | zero => simpa [scan] using hr
  | succ n ih => cases head <;> simp_all [scan, List.replicate_succ]

private theorem length_unaryField (head : Bool) (x : Bits) :
    (unaryField head x).length ≤ x.length := by
  suffices ∀ done, (scan
      (fun done b => (done || !b, if (head && !done && b) || (!head && done) then [b] else []))
      (fun _ => []) done x).length ≤ x.length from this false
  induction x with
  | nil => intro done; simp [scan]
  | cons b x ih =>
    intro done
    rw [scan, List.length_append]
    have ht := ih (done || !b)
    have hh : (if (head && !done && b) || (!head && done) then [b] else []).length ≤ 1 := by
      split <;> simp
    simp only [List.length_cons]
    omega

private theorem bitEncode_append {α : Type} [BitstringEncoding α] (l r : List α) :
    bitEncode (l ++ r) = bitEncode l ++ bitEncode r := by
  change ((l ++ r).map bitEncode |>.map delimit).flatten =
    (l.map bitEncode |>.map delimit).flatten ++ (r.map bitEncode |>.map delimit).flatten
  simp

private theorem bitEncode_cons {α : Type} [BitstringEncoding α] (x : α) (xs : List α) :
    bitEncode (x :: xs) = delimit (bitEncode x) ++ bitEncode xs := rfl

private theorem bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

private theorem polyShiftedLength (k : ℕ) :
    IsPolyTime (fun x : Bits => Computability.encodeNat (x.length + k)) := by
  have h := (polyAppend polyId (polyConst (List.replicate k true))).comp polyLengthCode
  change IsPolyTime (fun x : Bits => Computability.encodeNat (x ++ List.replicate k true).length)
    at h
  simpa only [List.length_append, List.length_replicate] using h

/-- The current unary counter has length one more than the vertex being emitted. -/
private def emitSpokes (p : Bits) : Bits :=
  let v := Computability.encodeNat (p.tail.length + 3)
  delimit (delimit v ++ bitEncode ((0, 1) : ℕ × ℕ)) ++
    (delimit (delimit v ++ bitEncode ((1, 1) : ℕ × ℕ)) ++
      delimit (delimit v ++ bitEncode ((2, 1) : ℕ × ℕ)))

private theorem polyEmitSpokes : IsPolyTime emitSpokes := by
  have h := polyTail.comp (polyShiftedLength 3)
  have frame (a : ℕ) := (polyPack h (polyConst (bitEncode ((a, 1) : ℕ × ℕ)))).comp polyDelimit
  exact polyAppend (frame 0) (polyAppend (frame 1) (frame 2))

private theorem emitSpokes_replicate (n : ℕ) :
    emitSpokes (List.replicate (n + 1) true) = bitEncode (spokes n) := by
  unfold emitSpokes
  rw [List.replicate_succ, List.tail_cons, List.length_replicate]
  simp only [spokes, bitEncode_cons, bitEncode_nil, List.append_nil]
  rfl

private theorem iterate_spokes (n k : ℕ) (o : Bits) (hk : n ≤ k) :
    (emitStep List.tail emitSpokes)^[k] (delimit (List.replicate n true) ++ o) =
      delimit [] ++ (bitEncode ((List.range n).flatMap spokes) ++ o) := by
  induction k generalizing n o with
  | zero =>
    obtain rfl : n = 0 := by omega
    rfl
  | succ k ih =>
    rw [iterate_succ_apply, emitStep_fields]
    cases n with
    | zero => simpa using ih 0 o (Nat.zero_le _)
    | succ n =>
      simp only [List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ite_false,
        List.tail_cons]
      rw [← List.replicate_succ, emitSpokes_replicate, ih _ _ (by omega),
        List.range_succ, List.flatMap_append, bitEncode_append]
      simp [List.append_assoc]

/-- Convert the first two unary fields into one framed pair of shifted vertices. -/
private def emitDemand (p : Bits) : Bits :=
  delimit (delimit (Computability.encodeNat ((unaryField true p).length + 3)) ++
    Computability.encodeNat ((unaryField true (unaryField false p)).length + 3))

private theorem polyEmitDemand : IsPolyTime emitDemand :=
  let h := (polyUnaryField true).comp (polyShiftedLength 3)
  (polyPack h ((polyUnaryField false).comp h)).comp polyDelimit

/-- Skip the first two unary fields of the pending edge list. -/
private def nextDemand (p : Bits) : Bits := unaryField false (unaryField false p)

private theorem edgeBits_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) :
    edgeBits (e :: es) = List.replicate e.1 true ++ false ::
      (List.replicate e.2 true ++ false :: edgeBits es) := by
  simp [edgeBits, List.append_assoc]

private theorem length_edgeBits (es : List (ℕ × ℕ)) : es.length ≤ (edgeBits es).length := by
  induction es with
  | nil => simp [edgeBits]
  | cons e es ih =>
    simp only [edgeBits_cons, List.length_append, List.length_cons, List.length_replicate]
    omega

private theorem iterate_demands (es : List (ℕ × ℕ)) (k : ℕ) (o : Bits) (hk : es.length ≤ k) :
    (emitStep nextDemand emitDemand)^[k] (delimit (edgeBits es) ++ o) =
      delimit [] ++ (bitEncode (es.reverse.map fun e => (e.1 + 3, e.2 + 3)) ++ o) := by
  induction k generalizing es o with
  | zero =>
    obtain rfl : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    rfl
  | succ k ih =>
    rw [iterate_succ_apply, emitStep_fields]
    cases es with
    | nil => simpa [edgeBits] using ih [] o (Nat.zero_le _)
    | cons e es =>
      have he : (edgeBits (e :: es)).isEmpty = false := by simp [edgeBits_cons]
      have hn : nextDemand (edgeBits (e :: es)) = edgeBits es := by
        simp [nextDemand, edgeBits_cons, unaryField_replicate]
      have hm : emitDemand (edgeBits (e :: es)) =
          bitEncode [(e.1 + 3, e.2 + 3)] := by
        simp only [emitDemand, edgeBits_cons, unaryField_replicate, ite_true, ite_false,
          Bool.false_eq_true, List.length_replicate, bitEncode_cons, bitEncode_nil,
          List.append_nil]
        rfl
      rw [he, ite_eq_right Bool.false_ne_true, hn, hm, ih _ _ (by simpa using hk)]
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        bitEncode_append, List.append_assoc]

/-- Map each input bit to two copies, to compute the cut budget in unary. -/
private def twice : Bits → Bits := scan (fun (_ : Unit) b => ((), [b, b])) (fun _ => []) ()

private theorem length_twice (p : Bits) : (twice p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change (b :: b :: twice p).length = 2 * (b :: p).length
    simp only [List.length_cons]
    omega

/-- The bit-level transducer from unary 3-COLOR codes to canonical MULTI-CUT codes. -/
private def reduceCut (x : Bits) : Bits :=
  let p := unaryField true x
  let r := unaryField false x
  let p' := true :: p
  delimit (Computability.encodeNat (p.length + 4)) ++
    (delimit (emitAll List.tail emitSpokes p') ++
      (delimit (bitEncode (demands []) ++ emitAll nextDemand emitDemand r) ++
        Computability.encodeNat (twice p').length))

private theorem polyReduceCut : IsPolyTime reduceCut := by
  have hp := polyUnaryField true
  have hr := polyUnaryField false
  have hp' := polyAppend (polyConst [true]) hp
  have hs := polyEmitAll polyTail polyEmitSpokes (fun x => by cases x <;> simp)
  have hf := polyUnaryField false
  have hd := polyEmitAll (hf.comp hf) polyEmitDemand
    (fun x => (length_unaryField false _).trans (length_unaryField false x))
  exact polyPack (hp.comp (polyShiftedLength 4))
    (polyPack (hp'.comp hs)
      (polyPack (polyAppend (polyConst (bitEncode (demands []))) (hr.comp hd))
        ((hp'.comp (polyScan _ _ _ : IsPolyTime twice)).comp polyLengthCode)))

private theorem reduceCut_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    reduceCut (encodeE n es) = bitEncode (target n es) := by
  rw [encodeE_eq]
  simp only [reduceCut, unaryField_replicate, ite_true, Bool.false_eq_true, ite_false,
    List.length_replicate, length_twice, List.length_cons]
  rw [← List.replicate_succ]
  have hs : emitAll List.tail emitSpokes (List.replicate (n + 1) true) = bitEncode (edges n) := by
    dsimp only [emitAll]
    rw [show delimit (List.replicate (n + 1) true) =
      delimit (List.replicate (n + 1) true) ++ [] by simp, iterate_spokes]
    · simp [edges]
    · simp [length_bitEncode_bits, length_delimit]
      omega
  have hd : emitAll nextDemand emitDemand (edgeBits es) =
      bitEncode (es.reverse.map fun e => (e.1 + 3, e.2 + 3)) := by
    dsimp only [emitAll]
    rw [show delimit (edgeBits es) = delimit (edgeBits es) ++ [] by simp, iterate_demands]
    · simp
    · have := length_edgeBits es
      simp [length_bitEncode_bits, length_delimit]
      omega
  rw [hs, hd, ← bitEncode_append]
  rfl

private theorem reduceCol_range (x : Bits) :
    ∃ n es, reduceCol x = encodeE n es ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    refine ⟨_, _, rfl, fun e he => ?_⟩
    exact (colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  · exact ⟨_, _, rfl, by decide⟩

private theorem satToCut : PolyManyOneRed satDec multiCutDec :=
  ⟨reduceCut ∘ reduceCol, isPolyTime_reduceCol.comp polyReduceCut, fun x => by
    rw [satDec_eq_col3Dec_reduceCol, comp_apply]
    obtain ⟨n, es, h, hb⟩ := reduceCol_range x
    rw [h, reduceCut_encodeE, target_correct hb]⟩

end Helpers

/-- **SAT reduces to MULTI-CUT.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM MULTI-CUT, citing Garg,
Vazirani and Yannakakis (1996); NP-hard already for MULTIWAY CUT with three terminals, Dahlhaus,
Johnson, Papadimitriou, Seymour and Yannakakis (1994). -/
public theorem satDec_polyManyOneRed_multiCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiCutDec
    := by
  exact satToCut

end MetaMathlibExt.Complexity.NPComplete.MultiCut
