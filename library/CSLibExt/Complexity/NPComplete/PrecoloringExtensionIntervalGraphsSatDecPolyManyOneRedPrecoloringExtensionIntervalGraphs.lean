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
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
public import CSLibExt.Complexity.NPComplete.PrecoloringExtensionMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# SAT reduces to precoloring extension on interval graphs

The polynomial-time reduction encodes a dense CNF formula as a sequence of interval cliques.
A coloring permutes the palette in each clique. The variable switches select an assignment,
and each clause switch routes its designated color through a lane for a satisfied literal.

M. Biró, M. Hujter, and Zs. Tuza, "Precoloring extension. I. Interval graphs",
Discrete Mathematics 100(1-3) (1992), 267-279.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphs

open MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension (PrecoloringExtensionInstance)
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion (IsIntervalGraph)

/-- Well-formedness of an instance: a well-formed PRECOLORING EXTENSION instance whose graph is
an interval graph, with `0 < K`, every precolor at most `K`, and no edge joining two vertices
with the same precolor. -/
def WellFormed (i : PrecoloringExtensionInstance) : Prop :=
  PrecoloringExtension.WellFormed i ∧
    IsIntervalGraph (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧ 0 < i.2.2.2 ∧
    (∀ v < i.1, i.2.2.1.getD v 0 ≤ i.2.2.2) ∧
    ∀ e ∈ i.2.1, i.2.2.1.getD e.1 0 ≠ 0 → i.2.2.1.getD e.1 0 ≠ i.2.2.1.getD e.2 0

open Classical in
/-- PRECOLORING EXTENSION ON INTERVAL GRAPHS as a decision problem over bitstrings. -/
noncomputable def precoloringExtensionIntervalGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := PrecoloringExtensionInstance) x with
  | some i => decide (WellFormed i ∧ PrecoloringExtension.PrecoloringExtensionFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp

namespace Layout

/-- Each round contains one interval per lane. Equal gate values allow the lanes to exchange
colors at the boundary between consecutive rounds. -/
private structure Grid where
  width : ℕ
  last : ℕ
  gate : ℕ → ℕ → ℕ
  pre : ℕ → ℕ → ℕ

private def Grid.size (g : Grid) := (g.last + 1) * g.width
private def Grid.round (g : Grid) (v : ℕ) := v / g.width
private def Grid.lane (g : Grid) (v : ℕ) := v % g.width
private def Grid.vertex (g : Grid) (s l : ℕ) := s * g.width + l
private def Grid.time (g : Grid) (s : ℕ) := s * (g.width + 1)
private def Grid.left (g : Grid) (v : ℕ) :=
  2 * (g.time (g.round v) + g.gate (g.round v) (g.lane v)) + 1
private def Grid.right (g : Grid) (v : ℕ) :=
  2 * (g.time (g.round v + 1) + g.gate (g.round v + 1) (g.lane v))
private def Grid.meets (g : Grid) (u v : ℕ) : Prop :=
  g.left u ≤ g.right v ∧ g.left v ≤ g.right u
private def Grid.edge (g : Grid) (u v : ℕ) : Bool :=
  (decide (u < v) && decide (g.left u ≤ g.right v)) && decide (g.left v ≤ g.right u)
private def Grid.edges (g : Grid) : List (ℕ × ℕ) :=
  (List.range g.size).flatMap fun u =>
    ((List.range g.size).filter (g.edge u)).map fun v => (u, v)
private def Grid.pin (g : Grid) (v : ℕ) := g.pre (g.round v) (g.lane v)
private def Grid.instanceOf (g : Grid) : PrecoloringExtensionInstance :=
  (g.size, g.edges, (List.range g.size).map g.pin, g.width)

private theorem vertex_coords (g : Grid) {s l : ℕ} (hl : l < g.width) :
    g.round (g.vertex s l) = s ∧ g.lane (g.vertex s l) = l := by
  have hp := Nat.zero_lt_of_lt hl
  simp [Grid.vertex, Grid.round, Grid.lane, Nat.mul_comm s, Nat.add_comm,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]

private theorem vertex_lt (g : Grid) {s l : ℕ} (hs : s ≤ g.last) (hl : l < g.width) :
    g.vertex s l < g.size := by
  have h := Nat.mul_le_mul_right g.width (Nat.succ_le_succ hs)
  simp only [Nat.succ_mul] at h
  simp only [Grid.vertex, Grid.size, Nat.add_mul, Nat.one_mul]
  omega

private theorem vertex_round_lane (g : Grid) (v : ℕ) :
    g.vertex (g.round v) (g.lane v) = v := by
  simpa [Grid.vertex, Grid.round, Grid.lane, Nat.mul_comm, Nat.add_comm] using
    Nat.mod_add_div v g.width

private theorem round_le (g : Grid) (h : 0 < g.width) {v : ℕ} (hv : v < g.size) :
    g.round v ≤ g.last :=
  Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h).mpr hv)

private theorem mem_edges_iff (g : Grid) (u v : ℕ) :
    (u, v) ∈ g.edges ↔ u < g.size ∧ v < g.size ∧ u < v ∧ g.meets u v := by
  simp [Grid.edges, Grid.edge, Grid.meets, and_assoc]

private theorem nodup_edges (g : Grid) : g.edges.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun u _ => (List.nodup_range.filter _).map (fun _ _ h => congrArg Prod.snd h),
    List.nodup_range.imp ?_⟩
  intro u v h
  apply List.disjoint_left.mpr
  intro e he he'
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  obtain ⟨_, _, heq⟩ := List.mem_map.mp he'
  exact h (congrArg Prod.fst heq).symm

private theorem pin_get (g : Grid) {v : ℕ} (hv : v < g.size) :
    g.instanceOf.2.2.1.getD v 0 = g.pin v := by
  simp [Grid.instanceOf, List.getD_eq_getElem?_getD, hv]

private theorem left_le_right (g : Grid) (h : 0 < g.width)
    (hg : ∀ s l, l < g.width → g.gate s l < g.width) (v : ℕ) :
    g.left v ≤ g.right v := by
  have hb := hg (g.round v) (g.lane v) (Nat.mod_lt _ h)
  simp only [Grid.left, Grid.right, Grid.time, Nat.add_mul, Nat.one_mul]
  omega

private theorem meets_iff_inter (g : Grid) (h : 0 < g.width)
    (hg : ∀ s l, l < g.width → g.gate s l < g.width) (u v : ℕ) :
    g.meets u v ↔
      (Set.Icc (g.left u : ℝ) (g.right u : ℝ) ∩
        Set.Icc (g.left v : ℝ) (g.right v : ℝ)).Nonempty := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
  simp [Grid.meets, left_le_right g h hg]

private theorem wellFormed (g : Grid) (h : 0 < g.width)
    (hg : ∀ s l, l < g.width → g.gate s l < g.width)
    (hp : ∀ v < g.size, g.pin v ≤ g.width)
    (hn : ∀ u v, (u, v) ∈ g.edges → g.pin u ≠ 0 → g.pin u ≠ g.pin v) :
    WellFormed g.instanceOf := by
  refine ⟨⟨nodup_edges g, ?_, by simp [Grid.instanceOf]⟩, ?_, h, ?_, ?_⟩
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, huv, _⟩ := (mem_edges_iff g u v).mp he
    exact ⟨hu, hv, huv.ne, fun hr => (mem_edges_iff g v u).mp hr |>.2.2.1 |>.asymm huv⟩
  · refine ⟨fun v => (g.left v.val : ℝ), fun v => (g.right v.val : ℝ),
      fun v => Nat.cast_le.mpr (left_le_right g h hg v.val), ?_⟩
    intro u v hne
    change (u ≠ v ∧ ((u.val, v.val) ∈ g.edges ∨ (v.val, u.val) ∈ g.edges)) ↔ _
    rw [and_iff_right hne, ← meets_iff_inter g h hg, mem_edges_iff, mem_edges_iff]
    have hn' : u.val ≠ v.val := fun he => hne (Fin.ext he)
    have hu : u.val < g.size := u.isLt
    have hv : v.val < g.size := v.isLt
    simp only [Grid.meets] at *
    omega
  · intro v hv
    change g.instanceOf.2.2.1.getD v 0 ≤ g.width
    rw [pin_get g hv]
    exact hp v hv
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, _, _⟩ := (mem_edges_iff g u v).mp he
    simpa only [pin_get g hu, pin_get g hv] using hn u v he

private theorem meets_of_round_eq (g : Grid) (h : 0 < g.width)
    (hg : ∀ s l, l < g.width → g.gate s l < g.width)
    {u v : ℕ} (he : g.round u = g.round v) : g.meets u v := by
  have hu := hg (g.round u) (g.lane u) (Nat.mod_lt _ h)
  have hv := hg (g.round v) (g.lane v) (Nat.mod_lt _ h)
  simp only [Grid.meets, Grid.left, Grid.right, Grid.time, he, Nat.add_mul, Nat.one_mul] at *
  omega

private theorem meets_of_next_round (g : Grid) (h : 0 < g.width)
    (hg : ∀ s l, l < g.width → g.gate s l < g.width) {u v : ℕ}
    (he : g.round v = g.round u + 1) :
    g.meets u v ↔
      g.gate (g.round u + 1) (g.lane v) < g.gate (g.round u + 1) (g.lane u) := by
  have hu := hg (g.round u) (g.lane u) (Nat.mod_lt _ h)
  simp only [Grid.meets, Grid.left, Grid.right, Grid.time, he, Nat.add_mul, Nat.one_mul] at *
  omega

private theorem not_meets_of_later (g : Grid) (h : 0 < g.width)
    (hg : ∀ s l, l < g.width → g.gate s l < g.width) {u v : ℕ}
    (he : g.round u + 2 ≤ g.round v) : ¬ g.meets u v := by
  have hu := hg (g.round u + 1) (g.lane u) (Nat.mod_lt _ h)
  have hm := Nat.mul_le_mul_right (g.width + 1) he
  simp only [Grid.meets, Grid.left, Grid.right, Grid.time, Nat.add_mul, Nat.one_mul] at *
  omega

/-- A palette permutation gives the lane of each color in its round. -/
private def Grid.Steps (g : Grid) (p : ℕ → Fin g.width ≃ Fin g.width) : Prop :=
  ∀ s < g.last, ∀ c, g.gate (s + 1) (p s c).val = g.gate (s + 1) (p (s + 1) c).val

private def Grid.Routes (g : Grid) (p : ℕ → Fin g.width ≃ Fin g.width) : Prop :=
  g.Steps p ∧
    ∀ s ≤ g.last, ∀ c, g.pre s (p s c).val ≠ 0 → g.pre s (p s c).val = c.val + 1

private theorem routes_of_feasible (g : Grid) (h : 0 < g.width)
    (hg : ∀ s l, l < g.width → g.gate s l < g.width)
    (hc : PrecoloringExtension.PrecoloringExtensionFeasible g.instanceOf) :
    ∃ p, g.Routes p := by
  obtain ⟨a, _, ha, hp, he⟩ := hc
  have distinct (u v : ℕ) (hu : u < g.size) (hv : v < g.size)
      (hne : u ≠ v) (hm : g.meets u v) : a.getD u 0 ≠ a.getD v 0 := by
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact he _ ((mem_edges_iff g u v).mpr ⟨hu, hv, huv, hm⟩)
    · exact (he _ ((mem_edges_iff g v u).mpr ⟨hv, hu, hvu, hm.2, hm.1⟩)).symm
  let f (s : ℕ) (hs : s ≤ g.last) (l : Fin g.width) : Fin g.width :=
    ⟨a.getD (g.vertex s l.val) 0, ha _ (vertex_lt g hs l.isLt)⟩
  have hinj (s : ℕ) (hs : s ≤ g.last) : Function.Injective (f s hs) := by
    intro u v heq
    by_contra hne
    have eu := vertex_coords g (s := s) u.isLt
    have ev := vertex_coords g (s := s) v.isLt
    have hd : g.vertex s u.val ≠ g.vertex s v.val := fun e =>
      hne (Fin.ext (eu.2.symm.trans ((congrArg g.lane e).trans ev.2)))
    exact distinct _ _ (vertex_lt g hs u.isLt) (vertex_lt g hs v.isLt) hd
      (meets_of_round_eq g h hg (eu.1.trans ev.1.symm)) (congrArg Fin.val heq)
  classical
  let p (s : ℕ) : Fin g.width ≃ Fin g.width :=
    if hs : s ≤ g.last then (Equiv.ofBijective (f s hs)
      ⟨hinj s hs, Finite.surjective_of_injective (hinj s hs)⟩).symm else Equiv.refl _
  have read (s : ℕ) (hs : s ≤ g.last) (c : Fin g.width) :
      a.getD (g.vertex s (p s c).val) 0 = c.val := by
    change (f s hs (p s c)).val = c.val
    simp only [p, dite_eq_left hs]
    exact congrArg Fin.val ((Equiv.ofBijective (f s hs) _).apply_symm_apply c)
  refine ⟨p, ?_, ?_⟩
  · intro s hs
    have h₀ : s ≤ g.last := hs.le
    have h₁ : s + 1 ≤ g.last := hs
    let G (l : Fin g.width) := g.gate (s + 1) l.val
    have hl (c : Fin g.width) : G (p s c) ≤ G (p (s + 1) c) := by
      by_contra! hn
      let u := g.vertex s (p s c).val
      let v := g.vertex (s + 1) (p (s + 1) c).val
      have eu := vertex_coords g (s := s) (p s c).isLt
      have ev := vertex_coords g (s := s + 1) (p (s + 1) c).isLt
      have hr : g.round v = g.round u + 1 := ev.1.trans (congrArg (· + 1) eu.1.symm)
      have hd : u ≠ v := fun heq => by rw [heq] at hr; omega
      have hm := (meets_of_next_round g h hg hr).mpr (by simpa [u, v, eu, ev, G] using hn)
      exact distinct u v (vertex_lt g h₀ (p s c).isLt) (vertex_lt g h₁ (p (s + 1) c).isLt)
        hd hm ((read s h₀ c).trans (read (s + 1) h₁ c).symm)
    intro c
    apply le_antisymm (hl c)
    by_contra! ht
    have hs' := Finset.sum_lt_sum (fun d _ => hl d) ⟨c, Finset.mem_univ _, ht⟩
    rw [(p s).sum_comp G, (p (s + 1)).sum_comp G] at hs'
    exact (lt_irrefl _ hs')
  · intro s hs c hn
    let v := g.vertex s (p s c).val
    have hv := vertex_lt g hs (p s c).isLt
    have ev := vertex_coords g (s := s) (p s c).isLt
    have hpin : g.instanceOf.2.2.1.getD v 0 = g.pre s (p s c).val := by
      rw [pin_get g hv]
      simp [Grid.pin, ev]
    have eq := hp v hv (by rwa [hpin])
    rw [hpin, read s hs c] at eq
    omega

private theorem feasible_of_routes (g : Grid) (h : 0 < g.width)
    (hg : ∀ s l, l < g.width → g.gate s l < g.width)
    {p : ℕ → Fin g.width ≃ Fin g.width} (hr : g.Routes p) :
    PrecoloringExtension.PrecoloringExtensionFeasible g.instanceOf := by
  let color (v : ℕ) := ((p (g.round v)).symm ⟨g.lane v, Nat.mod_lt _ h⟩).val
  let a := (List.range g.size).map color
  have read (v : ℕ) (hv : v < g.size) : a.getD v 0 = color v := by
    simp [a, List.getD_eq_getElem?_getD, hv]
  refine ⟨a, by simp [a, Grid.instanceOf], fun v hv => ?_, fun v hv hn => ?_, ?_⟩
  · rw [read v hv]
    exact Fin.isLt _
  · rw [pin_get g hv] at hn ⊢
    let l : Fin g.width := ⟨g.lane v, Nat.mod_lt _ h⟩
    have he := hr.2 (g.round v) (round_le g h hv) ((p (g.round v)).symm l)
    rw [Equiv.apply_symm_apply] at he
    change a.getD v 0 = g.pre (g.round v) l.val - 1
    rw [read v hv, he hn, Nat.add_sub_cancel]
  · rintro ⟨u, v⟩ he eq
    obtain ⟨hu, hv, huv, hm⟩ := (mem_edges_iff g u v).mp he
    rw [read u hu, read v hv] at eq
    let l (x : ℕ) : Fin g.width := ⟨g.lane x, Nat.mod_lt _ h⟩
    have hc : (p (g.round u)).symm (l u) = (p (g.round v)).symm (l v) := Fin.ext eq
    have hrle : g.round u ≤ g.round v := Nat.div_le_div_right huv.le
    by_cases heq : g.round u = g.round v
    · rw [heq] at hc
      have hl := congrArg Fin.val ((p (g.round v)).symm.injective hc)
      apply huv.ne
      rw [← vertex_round_lane g u, ← vertex_round_lane g v, heq]
      exact congrArg (g.vertex (g.round v)) hl
    · have hs : g.round v = g.round u + 1 := by
        by_contra hn
        exact not_meets_of_later g h hg (by omega) hm
      have hl := hr.1 (g.round u) (by have := round_le g h hv; omega)
        ((p (g.round u)).symm (l u))
      rw [Equiv.apply_symm_apply, hc, ← hs, Equiv.apply_symm_apply] at hl
      have hlt := (meets_of_next_round g h hg hs).mp hm
      rw [← hs] at hlt
      exact (ne_of_lt hlt) hl.symm

end Layout

namespace Switches

private def width (n : ℕ) := 2 * n + 1
private def pack (n b t : ℕ) := b * width n + t
private def band (n l : ℕ) := l / width n
private def slot (n l : ℕ) := l % width n
private def lanes (n m : ℕ) := (2 * m + 1) * width n
private def last (m : ℕ) := 4 * m + 2

private theorem width_pos (n : ℕ) : 0 < width n := by simp [width]
private theorem lanes_pos (n m : ℕ) : 0 < lanes n m := by
  exact Nat.mul_pos (by omega) (width_pos n)

private theorem pack_coords {n b t : ℕ} (ht : t < width n) :
    band n (pack n b t) = b ∧ slot n (pack n b t) = t := by
  simp [band, slot, pack, Nat.mul_comm b, Nat.add_comm,
    Nat.add_mul_div_left _ _ (width_pos n), Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]

private theorem slot_lt (n l : ℕ) : slot n l < width n := Nat.mod_lt _ (width_pos n)

private theorem pack_band_slot (n l : ℕ) : pack n (band n l) (slot n l) = l := by
  simpa [pack, band, slot, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div l (width n)

private theorem pack_lt {n m b t : ℕ} (hb : b ≤ 2 * m) (ht : t < width n) :
    pack n b t < lanes n m := by
  calc
    pack n b t < b * width n + width n := Nat.add_lt_add_left ht _
    _ = (b + 1) * width n := (Nat.succ_mul _ _).symm
    _ ≤ lanes n m := Nat.mul_le_mul_right _ (Nat.succ_le_succ hb)

private theorem band_track {n t : ℕ} (ht : t < 2 * n) : band n t = 0 := by
  apply Nat.div_eq_of_lt
  unfold width
  omega

private theorem track_lt {n : ℕ} (m : ℕ) {t : ℕ} (ht : t < 2 * n) : t < lanes n m := by
  have h := pack_lt (n := n) (m := m) (b := 0) (t := t) (by omega)
    (by unfold width; omega)
  simpa [pack] using h

private def source (n j : ℕ) := pack n (2 * j + 1) (2 * n)
private def sink (n j : ℕ) := pack n (2 * j + 2) (2 * n)

private theorem source_coords (n j : ℕ) :
    band n (source n j) = 2 * j + 1 ∧ slot n (source n j) = 2 * n :=
  pack_coords (by simp [width])

private theorem sink_coords (n j : ℕ) :
    band n (sink n j) = 2 * j + 2 ∧ slot n (sink n j) = 2 * n :=
  pack_coords (by simp [width])

private theorem source_lt {n m j : ℕ} (hj : j < m) : source n j < lanes n m :=
  pack_lt (by omega) (by simp [width])

private theorem sink_lt {n m j : ℕ} (hj : j < m) : sink n j < lanes n m :=
  pack_lt (by omega) (by simp [width])

private theorem sink_eq (n j : ℕ) : sink n j = source n j + width n := by
  simp only [sink, source, pack, show 2 * j + 2 = (2 * j + 1) + 1 by omega, Nat.add_mul]
  omega

private abbrev LitTable := ℕ → ℕ → Bool

private def chooses (n l : ℕ) : ℕ := if l < 2 * n then l - l % 2 else l

private def member (n b : ℕ) (enabled : ℕ → Bool) (l : ℕ) : Bool :=
  (band n l == b) && ((slot n l == 2 * n) || enabled (slot n l))

private def mix (n b : ℕ) (enabled : ℕ → Bool) (l : ℕ) : ℕ :=
  if member n b enabled l then pack n b (2 * n) else l

private def transfer (n b : ℕ) (enabled : ℕ → Bool) (l : ℕ) : ℕ :=
  if ((band n l == b) && decide (slot n l < 2 * n)) && enabled (slot n l) then slot n l else l

private theorem chooses_le (n l : ℕ) : chooses n l ≤ l := by
  simp only [chooses]
  split <;> omega

private theorem chooses_eq {n l r : ℕ} (h : chooses n l = chooses n r) :
    l = r ∨ (l < 2 * n ∧ r < 2 * n ∧ l / 2 = r / 2) := by
  unfold chooses at h
  split at h <;> split at h <;> omega

private theorem mix_eq {n b x y : ℕ} {enabled : ℕ → Bool} :
    mix n b enabled x = mix n b enabled y ↔
      x = y ∨ member n b enabled x = true ∧ member n b enabled y = true := by
  have rep : member n b enabled (pack n b (2 * n)) = true := by
    obtain ⟨h₁, h₂⟩ := pack_coords (n := n) (b := b) (t := 2 * n) (by simp [width])
    simp [member, h₁, h₂]
  constructor
  · intro h
    by_cases hx : member n b enabled x = true <;>
      by_cases hy : member n b enabled y = true <;>
      simp only [mix, hx, hy, Bool.false_eq_true, ite_true, ite_false] at h
    · exact Or.inr ⟨hx, hy⟩
    · exact (hy (h ▸ rep)).elim
    · exact (hx (h.symm ▸ rep)).elim
    · exact Or.inl h
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · simp [mix, hx, hy]

private theorem member_band {n b l : ℕ} {f : ℕ → Bool}
    (h : member n b f l = true) : band n l = b := by
  simp only [member, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private theorem transfer_eq {n b x y : ℕ} (hb : 0 < b) {enabled : ℕ → Bool} :
    transfer n b enabled x = transfer n b enabled y ↔
      x = y ∨ ∃ t < 2 * n, enabled t = true ∧
        ((x = t ∧ y = pack n b t) ∨ (y = t ∧ x = pack n b t)) := by
  let active (l : ℕ) :=
    ((band n l == b) && decide (slot n l < 2 * n)) && enabled (slot n l)
  have spec (l : ℕ) : active l = true ↔
      band n l = b ∧ slot n l < 2 * n ∧ enabled (slot n l) = true := by
    simp [active, and_assoc]
  have label (l : ℕ) (hl : active l = true) : pack n b (slot n l) = l := by
    rw [← ((spec l).mp hl).1, pack_band_slot]
  have inactive {t : ℕ} (ht : t < 2 * n) : active t = false := by
    simp [active, band_track ht, Nat.ne_of_lt hb]
  constructor
  · intro h
    change (if active x then slot n x else x) = (if active y then slot n y else y) at h
    by_cases hx : active x = true <;> by_cases hy : active y = true <;>
      simp only [hx, hy, Bool.false_eq_true, ite_true, ite_false] at h
    · exact Or.inl ((label x hx).symm.trans ((congrArg (pack n b) h).trans (label y hy)))
    · have hs := (spec x).mp hx
      exact Or.inr ⟨slot n x, hs.2.1, hs.2.2, Or.inr ⟨h.symm, (label x hx).symm⟩⟩
    · have hs := (spec y).mp hy
      exact Or.inr ⟨slot n y, hs.2.1, hs.2.2, Or.inl ⟨h, (label y hy).symm⟩⟩
    · exact Or.inl h
  · rintro (rfl | ⟨t, ht, he, hxy⟩)
    · rfl
    · obtain ⟨hband, hslot⟩ := pack_coords (n := n) (b := b) (t := t)
        (by unfold width; omega)
      have hactive : active (pack n b t) = true :=
        (spec _).mpr ⟨hband, by rwa [hslot], by rwa [hslot]⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        change (if active _ then slot n _ else _) = (if active _ then slot n _ else _) <;>
        simp [inactive ht, hactive, hslot]

private def gate (n m : ℕ) (enabled : LitTable) (s l : ℕ) : ℕ :=
  if s = 1 ∨ s = last m then chooses n l
  else if s < 2 ∨ last m ≤ s then l
  else
    let j := (s - 2) / 4
    let i := s - 2
    if i % 4 = 0 then mix n (2 * j + 1) (enabled j) l
    else if i % 4 = 1 then transfer n (2 * j + 1) (enabled j) l
    else if i % 4 = 2 then transfer n (2 * j + 2) (enabled j) l
    else mix n (2 * j + 2) (enabled j) l

private theorem gate_lt {n m s l : ℕ} (enabled : LitTable) (hl : l < lanes n m) :
    gate n m enabled s l < lanes n m := by
  unfold gate
  split
  · exact (chooses_le n l).trans_lt hl
  · split
    · exact hl
    · rename_i hs
      have h₁ : 2 * ((s - 2) / 4) + 1 ≤ 2 * m := by unfold last at hs; omega
      have h₂ : 2 * ((s - 2) / 4) + 2 ≤ 2 * m := by unfold last at hs; omega
      have hrep : 2 * n < width n := by simp [width]
      have hm₁ : mix n (2 * ((s - 2) / 4) + 1) (enabled ((s - 2) / 4)) l < lanes n m := by
        unfold mix
        split
        · exact pack_lt h₁ hrep
        · exact hl
      have hm₂ : mix n (2 * ((s - 2) / 4) + 2) (enabled ((s - 2) / 4)) l < lanes n m := by
        unfold mix
        split
        · exact pack_lt h₂ hrep
        · exact hl
      have ht (b : ℕ) : transfer n b (enabled ((s - 2) / 4)) l < lanes n m := by
        unfold transfer
        split
        · rename_i ha
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
          exact track_lt m ha.1.2
        · exact hl
      dsimp only
      split
      · exact hm₁
      · split
        · exact ht _
        · split
          · exact ht _
          · exact hm₂

private theorem gate_clauses {n m j : ℕ} (e : LitTable) (hj : j < m) (l : ℕ) :
    gate n m e (4 * j + 2) l = mix n (2 * j + 1) (e j) l ∧
    gate n m e (4 * j + 3) l = transfer n (2 * j + 1) (e j) l ∧
    gate n m e (4 * j + 4) l = transfer n (2 * j + 2) (e j) l ∧
    gate n m e (4 * j + 5) l = mix n (2 * j + 2) (e j) l := by
  have outside (i : ℕ) (hi : 2 ≤ i ∧ i ≤ 5) :
      ¬ (4 * j + i = 1 ∨ 4 * j + i = last m) ∧
      ¬ (4 * j + i < 2 ∨ last m ≤ 4 * j + i) := by unfold last; omega
  have h₀ : (4 * j + 2 - 2) / 4 = j ∧ (4 * j + 2 - 2) % 4 = 0 := by omega
  have h₁ : (4 * j + 3 - 2) / 4 = j ∧ (4 * j + 3 - 2) % 4 = 1 := by omega
  have h₂ : (4 * j + 4 - 2) / 4 = j ∧ (4 * j + 4 - 2) % 4 = 2 := by omega
  have h₃ : (4 * j + 5 - 2) / 4 = j ∧ (4 * j + 5 - 2) % 4 = 3 := by omega
  simp only [gate, (outside 2 (by decide)).1, (outside 2 (by decide)).2,
    (outside 3 (by decide)).1, (outside 3 (by decide)).2, (outside 4 (by decide)).1,
    (outside 4 (by decide)).2, (outside 5 (by decide)).1, (outside 5 (by decide)).2,
    ite_false, h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

private def fixed (n l : ℕ) : Bool := decide (l < 2 * n) && (l % 2 == 0)

private def pin (n m s l : ℕ) : ℕ :=
  if s = 0 then
    if fixed n l || ((slot n l == 2 * n) && (band n l % 2 == 1)) then l + 1 else 0
  else if s = last m then
    if fixed n l then l + 1
    else if ((slot n l == 2 * n) && decide (0 < band n l)) && (band n l % 2 == 0)
      then l - width n + 1 else 0
  else 0

private def grid (n m : ℕ) (enabled : LitTable) : Layout.Grid :=
  ⟨lanes n m, last m, gate n m enabled, pin n m⟩


private theorem below_band {n l : ℕ} (h : 0 < band n l) : 2 * n ≤ l := by
  by_contra! h'
  rw [band_track h'] at h
  omega

private theorem pin_data {n m s l : ℕ} (hl : l < lanes n m) (hp : pin n m s l ≠ 0) :
    (∃ i < n, l = 2 * i ∧ (s = 0 ∨ s = last m) ∧ pin n m s l = 2 * i + 1) ∨
    ∃ j < m, ((s = 0 ∧ l = source n j) ∨ (s = last m ∧ l = sink n j)) ∧
      pin n m s l = source n j + 1 := by
  have hb : band n l < 2 * m + 1 := (Nat.div_lt_iff_lt_mul (width_pos n)).mpr hl
  have fixed_data (hf : fixed n l = true) : ∃ i < n, l = 2 * i := by
    simp only [fixed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    exact ⟨l / 2, by omega, by omega⟩
  by_cases hs : s = 0
  · subst s
    by_cases hf : fixed n l = true
    · obtain ⟨i, hi, rfl⟩ := fixed_data hf
      exact Or.inl ⟨i, hi, rfl, Or.inl rfl, by simp [pin, hf]⟩
    · have ha : slot n l = 2 * n ∧ band n l % 2 = 1 := by
        simpa [pin, hf] using hp
      let j := band n l / 2
      have hbj : band n l = 2 * j + 1 := by dsimp [j]; omega
      have he : source n j = l := by rw [source, ← hbj, ← ha.1, pack_band_slot]
      exact Or.inr ⟨j, by omega, Or.inl ⟨rfl, he.symm⟩,
        by simp [pin, hf, ha.1, ha.2, he]⟩
  · by_cases hs' : s = last m
    · by_cases hf : fixed n l = true
      · obtain ⟨i, hi, rfl⟩ := fixed_data hf
        exact Or.inl ⟨i, hi, rfl, Or.inr hs', by simp [pin, hs', hf, last]⟩
      · have ha : slot n l = 2 * n ∧ 0 < band n l ∧ band n l % 2 = 0 := by
          rw [pin, ite_eq_right hs, ite_eq_left hs', ite_eq_right hf] at hp
          simpa [and_assoc] using hp
        let j := band n l / 2 - 1
        have hbj : band n l = 2 * j + 2 := by dsimp [j]; omega
        have he : sink n j = l := by rw [sink, ← hbj, ← ha.1, pack_band_slot]
        refine Or.inr ⟨j, by omega, Or.inr ⟨hs', he.symm⟩, ?_⟩
        have hyes : ((slot n l == 2 * n) && decide (0 < band n l)) &&
            (band n l % 2 == 0) := by simp [ha.1, ha.2.1, ha.2.2]
        rw [pin, ite_eq_right hs, ite_eq_left hs', ite_eq_right hf, ite_eq_left hyes, ← he,
          sink_eq, Nat.add_sub_cancel]
    · simp [pin, hs, hs'] at hp

private theorem pin_variable {n m i : ℕ} (hi : i < n) :
    pin n m 0 (2 * i) = 2 * i + 1 ∧ pin n m (last m) (2 * i) = 2 * i + 1 := by
  have hf : fixed n (2 * i) = true := by
    simp [fixed, show 2 * i < 2 * n by omega]
  simp [pin, hf, last]

private theorem pin_clause (n m j : ℕ) :
    pin n m 0 (source n j) = source n j + 1 ∧
    pin n m (last m) (sink n j) = source n j + 1 := by
  have hi := source_coords n j
  have ho := sink_coords n j
  have hno : ¬ sink n j < 2 * n := by
    intro h
    have := band_track h
    omega
  constructor
  · simp [pin, hi.1, hi.2]
  · have hm : last m ≠ 0 := by simp [last]
    rw [pin, ite_eq_right hm, ite_eq_left rfl]
    have hf : ¬ fixed n (sink n j) := by simp [fixed, hno]
    have hyes : ((slot n (sink n j) == 2 * n) && decide (0 < band n (sink n j))) &&
        (band n (sink n j) % 2 == 0) := by simp [ho.1, ho.2]
    rw [ite_eq_right hf, ite_eq_left hyes, sink_eq, Nat.add_sub_cancel]

private theorem pin_same_round {n m s l r : ℕ} (hl : l < lanes n m) (hr : r < lanes n m)
    (hp : pin n m s l ≠ 0) (he : pin n m s l = pin n m s r) : l = r := by
  have hh := pin_data hr (he ▸ hp)
  rcases pin_data hl hp with ⟨i, hi, rfl, _, eq⟩ | ⟨j, _, hs, eq⟩ <;>
    rcases hh with ⟨i', hi', rfl, _, eq'⟩ | ⟨j', _, hs', eq'⟩
  · omega
  · have hh : 2 * i = source n j' := by omega
    have h₀ := band_track (n := n) (t := 2 * i) (by omega)
    rw [hh, (source_coords n j').1] at h₀
    omega
  · have hh : 2 * i' = source n j := by omega
    have h₀ := band_track (n := n) (t := 2 * i') (by omega)
    rw [hh, (source_coords n j).1] at h₀
    omega
  · have hh : source n j = source n j' := by omega
    have hj : j = j' := by
      have hb := congrArg (band n) hh
      rw [(source_coords n j).1, (source_coords n j').1] at hb
      omega
    subst j'
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hs' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> first | rfl | simp [last] at h

private theorem wellFormed (n m : ℕ) (e : LitTable) : WellFormed (grid n m e).instanceOf := by
  let g := grid n m e
  have hw : 0 < g.width := lanes_pos n m
  have hg (s l : ℕ) (hl : l < g.width) : g.gate s l < g.width := gate_lt e hl
  refine Layout.wellFormed g hw hg ?_ ?_
  · intro v hv
    have hl : g.lane v < lanes n m := Nat.mod_lt _ hw
    by_cases hp : g.pin v = 0
    · simp [hp]
    · change pin n m (g.round v) (g.lane v) ≠ 0 at hp
      change pin n m (g.round v) (g.lane v) ≤ lanes n m
      rcases pin_data hl hp with ⟨i, hi, _, _, eq⟩ | ⟨j, hj, _, eq⟩
      · exact eq ▸ Nat.succ_le_of_lt (track_lt m (by omega))
      · exact eq ▸ Nat.succ_le_of_lt (source_lt hj)
  · intro u v he hu eq
    obtain ⟨hu', hv', huv, hm⟩ := (Layout.mem_edges_iff g u v).mp he
    have hl₁ : g.lane u < lanes n m := Nat.mod_lt _ hw
    have hl₂ : g.lane v < lanes n m := Nat.mod_lt _ hw
    have hround (v : ℕ) (hv : g.lane v < lanes n m) (hp : g.pin v ≠ 0) :
        g.round v = 0 ∨ g.round v = g.last := by
      rcases pin_data hv hp with ⟨_, _, _, hs, _⟩ | ⟨_, _, hs, _⟩
      · exact hs
      · exact hs.imp And.left And.left
    have hs := hround u hl₁ hu
    have ht := hround v hl₂ (eq ▸ hu)
    have hle : g.round u ≤ g.round v := Nat.div_le_div_right huv.le
    have hlast : 2 ≤ g.last := by simp [g, grid, last]
    have heq : g.round u = g.round v := by
      by_contra hn
      exact Layout.not_meets_of_later g hw hg (by omega) hm
    have hh : pin n m (g.round u) (g.lane u) = pin n m (g.round u) (g.lane v) := by
      change pin n m (g.round u) (g.lane u) = pin n m (g.round v) (g.lane v) at eq
      rwa [← heq] at eq
    have hl := pin_same_round hl₁ hl₂ hu hh
    apply huv.ne
    rw [← Layout.vertex_round_lane g u, ← Layout.vertex_round_lane g v, heq, hl]

private theorem mix_other {n b x y : ℕ} {f : ℕ → Bool}
    (h : mix n b f x = mix n b f y) (hx : band n x ≠ b) : x = y :=
  ((mix_eq.mp h).resolve_right fun h' => hx (member_band h'.1))

private theorem mix_within {n b x y : ℕ} {f : ℕ → Bool}
    (h : mix n b f x = mix n b f y) (hx : band n x = b) : band n y = b := by
  rcases mix_eq.mp h with rfl | h'
  · exact hx
  · exact member_band h'.2

private theorem band_pack {n b t : ℕ} (ht : t < 2 * n) : band n (pack n b t) = b :=
  (pack_coords (by unfold width; omega : t < width n)).1

private theorem transfer_other {n b x y : ℕ} {f : ℕ → Bool}
    (hb : 0 < b) (h : transfer n b f x = transfer n b f y)
    (hx : 2 * n ≤ x) (hband : band n x ≠ b) : x = y := by
  rcases (transfer_eq hb).mp h with he | ⟨t, ht, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
  · exact he
  · omega
  · exact (hband (band_pack ht)).elim

private theorem transfer_track {n b x y : ℕ} {f : ℕ → Bool}
    (hb : 0 < b) (h : transfer n b f x = transfer n b f y)
    (hx : x < 2 * n) : x = y ∨ y = pack n b x := by
  rcases (transfer_eq hb).mp h with he | ⟨t, ht, _, ⟨rfl, rfl⟩ | ⟨_, rfl⟩⟩
  · exact Or.inl he
  · exact Or.inr rfl
  · have he := band_track hx
    rw [band_pack ht] at he
    omega

private structure Block (n j : ℕ) (e : LitTable) (a b c d z : ℕ) : Prop where
  enter : mix n (2 * j + 1) (e j) a = mix n (2 * j + 1) (e j) b
  merge : transfer n (2 * j + 1) (e j) b = transfer n (2 * j + 1) (e j) c
  split : transfer n (2 * j + 2) (e j) c = transfer n (2 * j + 2) (e j) d
  exit : mix n (2 * j + 2) (e j) d = mix n (2 * j + 2) (e j) z

private theorem block_stale {n j a b c d z : ℕ} {e : LitTable}
    (h : Block n j e a b c d z) (ha : 2 * n ≤ a)
    (hb : band n a ≠ 2 * j + 1) (hc : band n a ≠ 2 * j + 2) : z = a := by
  obtain rfl := mix_other h.enter hb
  obtain rfl := transfer_other (by omega) h.merge ha hb
  obtain rfl := transfer_other (by omega) h.split ha hc
  exact (mix_other h.exit hc).symm

private theorem block_stale_back {n j a b c d z : ℕ} {e : LitTable}
    (h : Block n j e a b c d z) (hz : 2 * n ≤ z)
    (hb : band n z ≠ 2 * j + 1) (hc : band n z ≠ 2 * j + 2) : a = z := by
  obtain rfl := mix_other h.exit.symm hc
  obtain rfl := transfer_other (by omega) h.split.symm hz hc
  obtain rfl := transfer_other (by omega) h.merge.symm hz hb
  exact (mix_other h.enter.symm hb).symm

private theorem block_track {n j a b c d z : ℕ} {e : LitTable}
    (h : Block n j e a b c d z) (ha : a < 2 * n) :
    (c = a ∧ z = a) ∨ (0 < band n z ∧ band n z ≤ 2 * j + 2) := by
  have h₀ := band_track ha
  obtain rfl := mix_other h.enter (by omega)
  rcases transfer_track (by omega) h.merge ha with rfl | rfl
  · rcases transfer_track (by omega) h.split ha with rfl | rfl
    · exact Or.inl ⟨rfl, (mix_other h.exit (by omega)).symm⟩
    · have hz := mix_within h.exit (band_pack ha)
      exact Or.inr ⟨by omega, hz.le⟩
  · have hc := band_pack (b := 2 * j + 1) ha
    obtain rfl := transfer_other (by omega) h.split (below_band (by omega)) (by omega)
    obtain rfl := mix_other h.exit (by omega)
    exact Or.inr ⟨by omega, by omega⟩

private theorem block_test {n j b c d : ℕ} {e : LitTable}
    (h : Block n j e (source n j) b c d (sink n j)) :
    c < 2 * n ∧ e j c = true := by
  have hb := mix_within h.enter (source_coords n j).1
  rcases (transfer_eq (by omega)).mp h.merge with rfl |
      ⟨t, ht, he, ⟨rfl, rfl⟩ | ⟨rfl, _⟩⟩
  · obtain rfl := transfer_other (by omega) h.split (below_band (by omega)) (by omega)
    have hz := mix_other h.exit (by omega)
    have := (sink_coords n j).1
    rw [hz] at hb
    omega
  · have := band_track ht
    omega
  · exact ⟨ht, he⟩

private def Satisfies (n m : ℕ) (e : LitTable) : Prop :=
  ∃ a : ℕ → Bool, ∀ j < m, ∃ t < 2 * n, e j t = true ∧ t % 2 = (a (t / 2)).toNat

variable {n m : ℕ} {e : ℕ → ℕ → Bool}

private abbrev Perm (n m : ℕ) := Fin (lanes n m) ≃ Fin (lanes n m)

private theorem pin_route {p : ℕ → Perm n m} (h : (grid n m e).Routes p)
    {s l : ℕ} (hs : s ≤ last m) (hl : l < lanes n m) (c : Fin (lanes n m))
    (hp : pin n m s l = c.val + 1) : (p s c).val = l := by
  let L : Fin (lanes n m) := ⟨l, hl⟩
  have he := h.2 s hs ((p s).symm L)
  change pin n m s (p s ((p s).symm L)).val ≠ 0 →
    pin n m s (p s ((p s).symm L)).val = ((p s).symm L).val + 1 at he
  rw [Equiv.apply_symm_apply] at he
  have hh' := he (by change pin n m s l ≠ 0; rw [hp]; exact Nat.succ_ne_zero _)
  have hh : c = (p s).symm L := Fin.ext (Nat.add_right_cancel (hp.symm.trans hh'))
  rw [hh, Equiv.apply_symm_apply]

private theorem step_gate {p : ℕ → Perm n m} (h : (grid n m e).Steps p) (s : ℕ)
    (hs : s < last m) (c : Fin (lanes n m)) :
    gate n m e (s + 1) (p s c).val = gate n m e (s + 1) (p (s + 1) c).val :=
  h s hs c

private theorem routed_block {p : ℕ → Perm n m} (h : (grid n m e).Steps p)
    {j : ℕ} (hj : j < m) (c : Fin (lanes n m)) :
    Block n j e (p (4 * j + 1) c).val (p (4 * j + 2) c).val (p (4 * j + 3) c).val
      (p (4 * j + 4) c).val (p (4 * j + 5) c).val := by
  constructor
  · simpa only [Nat.add_assoc, Nat.reduceAdd, (gate_clauses e hj _).1] using
      step_gate h (4 * j + 1) (by unfold last; omega) c
  · simpa only [Nat.add_assoc, Nat.reduceAdd, (gate_clauses e hj _).2.1] using
      step_gate h (4 * j + 2) (by unfold last; omega) c
  · simpa only [Nat.add_assoc, Nat.reduceAdd, (gate_clauses e hj _).2.2.1] using
      step_gate h (4 * j + 3) (by unfold last; omega) c
  · simpa only [Nat.add_assoc, Nat.reduceAdd, (gate_clauses e hj _).2.2.2] using
      step_gate h (4 * j + 4) (by unfold last; omega) c

private theorem stationary {p : ℕ → Perm n m} (h : (grid n m e).Steps p)
    (c : Fin (lanes n m)) {a b l : ℕ} (hab : a ≤ b) (hb : b ≤ m)
    (hl : 2 * n ≤ l)
    (hband : ∀ j, a ≤ j → j < b → band n l ≠ 2 * j + 1 ∧ band n l ≠ 2 * j + 2) :
    (p (4 * a + 1) c).val = l ↔ (p (4 * b + 1) c).val = l := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases he : a = b + 1
    · simp [he]
    · have h₂ := hband b (by omega) (by omega)
      have h₁ := ih (by omega) (by omega) (fun j hj hj' => hband j hj (by omega))
      have hh := routed_block h (j := b) (by omega) c
      have hs : 4 * (b + 1) + 1 = 4 * b + 5 := by omega
      rw [h₁, hs]
      constructor
      · intro ha
        exact (block_stale hh (by rwa [ha]) (by rw [ha]; exact h₂.1)
          (by rw [ha]; exact h₂.2)).trans ha
      · intro hz
        exact (block_stale_back hh (by rwa [hz]) (by rw [hz]; exact h₂.1)
          (by rw [hz]; exact h₂.2)).trans hz

private theorem chooses_first {p : ℕ → Perm n m} (h : (grid n m e).Routes p) (c : Fin (lanes n m)) :
    chooses n (p 0 c).val = chooses n (p 1 c).val := by
  simpa [gate] using step_gate h.1 0 (by simp [last]) c

private theorem chooses_last {p : ℕ → Perm n m} (h : (grid n m e).Routes p) (c : Fin (lanes n m)) :
    chooses n (p (4 * m + 1) c).val = chooses n (p (last m) c).val := by
  have atEnd (l : ℕ) : gate n m e (last m) l = chooses n l :=
    ite_eq_left (Or.inr rfl)
  simpa only [show 4 * m + 1 + 1 = last m by rfl, atEnd] using
    step_gate h.1 (4 * m + 1) (by simp [last]) c

private theorem variable_fixed {p : ℕ → Perm n m} (h : (grid n m e).Routes p) {i : ℕ}
    (hi : i < n) (c : Fin (lanes n m)) (hc : c.val = 2 * i) :
    let l := (p 1 c).val
    l < 2 * n ∧ l / 2 = i ∧
      ∀ j < m, (p (4 * j + 3) c).val = l := by
  let l := (p 1 c).val
  have htrack : 2 * i < 2 * n := by omega
  have hzero := pin_route h (s := 0) (l := 2 * i) (by omega) (track_lt m htrack) c
    (by rw [(pin_variable (m := m) hi).1, hc])
  have hend := pin_route h (s := last m) (l := 2 * i) le_rfl (track_lt m htrack) c
    (by rw [(pin_variable (m := m) hi).2, hc])
  have hfirst := chooses_first h c
  have hlast := chooses_last h c
  rw [hzero] at hfirst
  rw [hend] at hlast
  have hb := chooses_eq hfirst
  have ht := chooses_eq hlast
  have hl : l < 2 * n ∧ l / 2 = i := by
    change 2 * i = l ∨ (2 * i < 2 * n ∧ l < 2 * n ∧ 2 * i / 2 = l / 2) at hb
    omega
  have ht' : (p (4 * m + 1) c).val < 2 * n := by omega
  have inv (j : ℕ) (hj : j ≤ m) :
      (p (4 * j + 1) c).val = l ∨
        (0 < band n (p (4 * j + 1) c).val ∧ band n (p (4 * j + 1) c).val ≤ 2 * j) := by
    induction j with
    | zero => exact Or.inl rfl
    | succ j ih =>
      have hh := routed_block h.1 (j := j) (by omega) c
      have hs : 4 * (j + 1) + 1 = 4 * j + 5 := by omega
      rw [hs]
      rcases ih (by omega) with he | ⟨hpos, hle⟩
      · exact (block_track hh (he.symm ▸ hl.1)).imp
          (fun hz => hz.2.trans he) (fun hz => ⟨hz.1, by omega⟩)
      · have he := block_stale hh (below_band hpos) (by omega) (by omega)
        rw [he]
        exact Or.inr ⟨hpos, by omega⟩
  have boundary (j : ℕ) (hj : j ≤ m) : (p (4 * j + 1) c).val = l := by
    rcases inv j hj with he | ⟨hpos, hle⟩
    · exact he
    · let z := (p (4 * j + 1) c).val
      have he := (stationary h.1 c (a := j) (b := m) hj le_rfl (below_band hpos)
        (fun k hk _ => by omega)).mp rfl
      have hz := band_track ht'
      rw [he] at hz
      exact (Nat.ne_of_gt hpos hz).elim
  refine ⟨hl.1, hl.2, fun j hj => ?_⟩
  have h₁ := boundary j hj.le
  have h₂ := boundary (j + 1) (by omega)
  have hs : 4 * (j + 1) + 1 = 4 * j + 5 := by omega
  rw [hs] at h₂
  rcases block_track (routed_block h.1 hj c) (h₁.symm ▸ hl.1) with hi | ho
  · exact hi.1.trans h₁
  · rw [h₂, band_track hl.1] at ho
    omega

private theorem satisfies_of_routes {p : ℕ → Perm n m}
    (h : (grid n m e).Routes p) : Satisfies n m e := by
  let var (i : ℕ) (hi : i < n) : Fin (lanes n m) := ⟨2 * i, track_lt m (by omega)⟩
  refine ⟨fun i => if hi : i < n then decide ((p 1 (var i hi)).val % 2 = 0) else false, ?_⟩
  intro j hj
  let c : Fin (lanes n m) := ⟨source n j, source_lt hj⟩
  have hz := pin_route h (s := 0) (by omega) (source_lt hj) c (pin_clause n m j).1
  have hp := pin_route h (s := last m) le_rfl (sink_lt hj) c (pin_clause n m j).2
  have hsource := (source_coords n j).1
  have hsink := (sink_coords n j).1
  have hstart : (p 1 c).val = source n j := by
    have hh := chooses_first h c
    rw [hz] at hh
    rcases chooses_eq hh with he | hf
    · exact he.symm
    · have he' := band_track hf.1
      omega
  have hend : (p (4 * m + 1) c).val = sink n j := by
    have hh := chooses_last h c
    rw [hp] at hh
    rcases chooses_eq hh with he | hf
    · exact he
    · have he' := band_track hf.2.1
      omega
  have hj₁ := (stationary h.1 c (a := 0) (b := j) (by omega) hj.le
    (below_band (by omega : 0 < band n (source n j)))
    (fun k _ hk => by omega)).mp hstart
  have hj₂ := (stationary h.1 c (a := j + 1) (b := m) (by omega) le_rfl
    (below_band (by omega : 0 < band n (sink n j)))
    (fun k hk _ => by omega)).mpr hend
  have hs : 4 * (j + 1) + 1 = 4 * j + 5 := by omega
  rw [hs] at hj₂
  have hb := routed_block h.1 hj c
  rw [hj₁, hj₂] at hb
  have ht := block_test hb
  let t := (p (4 * j + 3) c).val
  have htrack : t < 2 * n := ht.1
  have hi : t / 2 < n := by omega
  let v := var (t / 2) hi
  have hv := variable_fixed h hi v rfl
  have hh : t ≠ (p 1 v).val := by
    intro he
    have he' : p (4 * j + 3) c = p (4 * j + 3) v := Fin.ext (he.trans (hv.2.2 j hj).symm)
    have hcv := congrArg Fin.val ((p (4 * j + 3)).injective he')
    change source n j = 2 * (t / 2) at hcv
    have hband := band_track (n := n) (t := 2 * (t / 2)) (by omega)
    rw [← hcv] at hband
    omega
  refine ⟨t, ht.1, ht.2, ?_⟩
  simp only [dite_eq_left hi]
  change t % 2 = (decide ((p 1 v).val % 2 = 0)).toNat
  have he := hv.2.1
  by_cases hpar : (p 1 v).val % 2 = 0 <;> simp [hpar] <;> omega


private def twist (n : ℕ) (a : ℕ → Bool) (l : ℕ) : ℕ :=
  if decide (l < 2 * n) && !(a (l / 2)) then
    if l % 2 = 0 then l + 1 else l - 1
  else l

private theorem twist_coords (a : ℕ → Bool) {l : ℕ} (hl : l < 2 * n) :
    twist n a l < 2 * n ∧ twist n a l / 2 = l / 2 ∧
      twist n a l % 2 = if a (l / 2) then l % 2 else 1 - l % 2 := by
  cases h : a (l / 2) <;> by_cases he : l % 2 = 0 <;>
    simp [twist, hl, h, he] <;> omega

private theorem twist_other (a : ℕ → Bool) {l : ℕ} (hl : 2 * n ≤ l) : twist n a l = l := by
  simp [twist, Nat.not_lt.mpr hl]

private theorem twist_involutive (a : ℕ → Bool) (l : ℕ) : twist n a (twist n a l) = l := by
  by_cases h : l < 2 * n
  · obtain ⟨h₁, h₂, h₃⟩ := twist_coords a h
    obtain ⟨_, h₄, h₅⟩ := twist_coords a h₁
    rw [h₂] at h₄ h₅
    cases he : a (l / 2) <;> simp [he] at h₃ h₅ <;> omega
  · simp only [twist_other a (Nat.le_of_not_gt h)]

private def twistPerm (n m : ℕ) (a : ℕ → Bool) : Perm n m where
  toFun x := ⟨twist n a x.val, by
    by_cases hx : x.val < 2 * n
    · exact track_lt m (twist_coords a hx).1
    · simpa only [twist_other a (by omega : 2 * n ≤ x.val)] using x.isLt⟩
  invFun x := ⟨twist n a x.val, by
    by_cases hx : x.val < 2 * n
    · exact track_lt m (twist_coords a hx).1
    · simpa only [twist_other a (by omega : 2 * n ≤ x.val)] using x.isLt⟩
  left_inv x := Fin.ext (twist_involutive a x.val)
  right_inv x := Fin.ext (twist_involutive a x.val)

private theorem twist_gate (a : ℕ → Bool) (l : ℕ) :
    chooses n l = chooses n (twist n a l) := by
  by_cases hl : l < 2 * n
  · obtain ⟨ht, hd, _⟩ := twist_coords a hl
    simp only [chooses, hl, ht, ite_true]
    omega
  · rw [twist_other a (by omega)]

private def swapAt (n m x y : ℕ) : Perm n m :=
  if hx : x < lanes n m then
    if hy : y < lanes n m then Equiv.swap ⟨x, hx⟩ ⟨y, hy⟩ else Equiv.refl _
  else Equiv.refl _

private theorem swap_gate (g : ℕ → ℕ) (x y : ℕ) (h : g x = g y) (v : Fin (lanes n m)) :
    g v.val = g (swapAt n m x y v).val := by
  by_cases hx : x < lanes n m
  · by_cases hy : y < lanes n m
    · simp only [swapAt, dite_eq_left hx, dite_eq_left hy, Equiv.swap_apply_def]
      split
      · rename_i he
        rw [he]
        exact h
      · split
        · rename_i he
          rw [he]
          exact h.symm
        · rfl
    · simp [swapAt, hx, hy]
  · simp [swapAt, hx]

private theorem swap_left {x y : ℕ} (hx : x < lanes n m) (hy : y < lanes n m)
    {v : Fin (lanes n m)} (hv : v.val = x) : (swapAt n m x y v).val = y := by
  have he : v = ⟨x, hx⟩ := Fin.ext hv
  simp [swapAt, hx, hy, he, Equiv.swap_apply_left]

private theorem swap_other {x y : ℕ} (v : Fin (lanes n m)) (hx : v.val ≠ x) (hy : v.val ≠ y) :
    (swapAt n m x y v).val = v.val := by
  unfold swapAt
  split <;> try rfl
  split <;> try rfl
  rw [Equiv.swap_apply_of_ne_of_ne (fun h => hx (congrArg Fin.val h))
    (fun h => hy (congrArg Fin.val h))]

private def exchange (n j t i : ℕ) : ℕ × ℕ :=
  if i = 0 then (source n j, pack n (2 * j + 1) t)
  else if i = 1 then (pack n (2 * j + 1) t, t)
  else if i = 2 then (t, pack n (2 * j + 2) t)
  else (pack n (2 * j + 2) t, sink n j)

private def plan (n m : ℕ) (a : ℕ → Bool) (t : ℕ → ℕ) (s : ℕ) : Perm n m :=
  if s = 1 ∨ s = last m then twistPerm n m a
  else
    let j := (s - 2) / 4
    let xy := exchange n j (t j) ((s - 2) % 4)
    swapAt n m xy.1 xy.2

private def run (n m : ℕ) (a : ℕ → Bool) (t : ℕ → ℕ) : ℕ → Perm n m
  | 0 => Equiv.refl _
  | s + 1 => (run n m a t s).trans (plan n m a t (s + 1))

private theorem plan_block {a : ℕ → Bool} {t : ℕ → ℕ} {j : ℕ} (hj : j < m) :
    plan n m a t (4 * j + 2) = swapAt n m (source n j) (pack n (2 * j + 1) (t j)) ∧
    plan n m a t (4 * j + 3) = swapAt n m (pack n (2 * j + 1) (t j)) (t j) ∧
    plan n m a t (4 * j + 4) = swapAt n m (t j) (pack n (2 * j + 2) (t j)) ∧
    plan n m a t (4 * j + 5) = swapAt n m (pack n (2 * j + 2) (t j)) (sink n j) := by
  have h₀ : (4 * j + 2 - 2) / 4 = j ∧ (4 * j + 2 - 2) % 4 = 0 := by omega
  have h₁ : (4 * j + 3 - 2) / 4 = j ∧ (4 * j + 3 - 2) % 4 = 1 := by omega
  have h₂ : (4 * j + 4 - 2) / 4 = j ∧ (4 * j + 4 - 2) % 4 = 2 := by omega
  have h₃ : (4 * j + 5 - 2) / 4 = j ∧ (4 * j + 5 - 2) % 4 = 3 := by omega
  have H (i : ℕ) (hi : 2 ≤ i ∧ i ≤ 5) : ¬ (4 * j + i = 1 ∨ 4 * j + i = last m) := by
    unfold last
    omega
  simp only [plan, H 2 (by decide), H 3 (by decide), H 4 (by decide), H 5 (by decide),
    ite_false, h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem run_steps {a : ℕ → Bool} {t : ℕ → ℕ}
    (ht : ∀ j < m, t j < 2 * n ∧ e j (t j) = true) :
    (grid n m e).Steps (run n m a t) := by
  intro s hs c
  change s < last m at hs
  let v := run n m a t s c
  change gate n m e (s + 1) v.val = gate n m e (s + 1) (plan n m a t (s + 1) v).val
  by_cases h : s + 1 = 1 ∨ s + 1 = last m
  · simp only [gate, plan, h, ite_true]
    exact twist_gate a v.val
  · let j := (s - 1) / 4
    have hj : j < m := by dsimp [j]; unfold last at h hs; omega
    obtain ⟨htl, hte⟩ := ht j hj
    have hx : t j < width n := by unfold width; omega
    have H₁ := pack_coords (b := 2 * j + 1) hx
    have H₂ := pack_coords (b := 2 * j + 2) hx
    have hin := source_coords n j
    have hout := sink_coords n j
    have hm₁ : member n (2 * j + 1) (e j) (pack n (2 * j + 1) (t j)) = true := by
      simp [member, H₁.1, H₁.2, hte]
    have hm₂ : member n (2 * j + 2) (e j) (pack n (2 * j + 2) (t j)) = true := by
      simp [member, H₂.1, H₂.2, hte]
    have hsi : member n (2 * j + 1) (e j) (source n j) = true := by simp [member, hin.1, hin.2]
    have hso : member n (2 * j + 2) (e j) (sink n j) = true := by simp [member, hout.1, hout.2]
    have hphase : s + 1 = 4 * j + 2 ∨ s + 1 = 4 * j + 3 ∨
        s + 1 = 4 * j + 4 ∨ s + 1 = 4 * j + 5 := by dsimp [j]; omega
    have H := plan_block (n := n) (a := a) (t := t) hj
    rcases hphase with h₀ | h₁ | h₂ | h₃
    · simp only [h₀, H.1, (gate_clauses e hj _).1]
      exact swap_gate _ _ _ (mix_eq.mpr (Or.inr ⟨hsi, hm₁⟩)) v
    · simp only [h₁, H.2.1, (gate_clauses e hj _).2.1]
      exact swap_gate _ _ _ ((transfer_eq (by omega)).mpr
        (Or.inr ⟨t j, htl, hte, Or.inr ⟨rfl, rfl⟩⟩)) v
    · simp only [h₂, H.2.2.1, (gate_clauses e hj _).2.2.1]
      exact swap_gate _ _ _ ((transfer_eq (by omega)).mpr
        (Or.inr ⟨t j, htl, hte, Or.inl ⟨rfl, rfl⟩⟩)) v
    · simp only [h₃, H.2.2.2, (gate_clauses e hj _).2.2.2]
      exact swap_gate _ _ _ (mix_eq.mpr (Or.inr ⟨hm₂, hso⟩)) v

private theorem run_first (a : ℕ → Bool) (t : ℕ → ℕ) (c : Fin (lanes n m)) :
    (run n m a t 1 c).val = twist n a c.val := by
  simp [run, plan, twistPerm]

private theorem run_last (a : ℕ → Bool) (t : ℕ → ℕ) (c : Fin (lanes n m)) :
    (run n m a t (last m) c).val = twist n a (run n m a t (4 * m + 1) c).val := by
  change (run n m a t (4 * m + 1 + 1) c).val = _
  rw [run]
  change (plan n m a t (last m) (run n m a t (4 * m + 1) c)).val = _
  simp [plan, twistPerm]

private theorem run_settle_variable {a : ℕ → Bool} {t : ℕ → ℕ}
    (ht : ∀ j < m, t j < 2 * n ∧ (t j) % 2 = (a (t j / 2)).toNat)
    {i : ℕ} (hi : i < n) (c : Fin (lanes n m)) (hc : c.val = 2 * i) :
    (run n m a t (last m) c).val = 2 * i := by
  let l := twist n a (2 * i)
  have ⟨hl, hdiv, hmod⟩ := twist_coords (n := n) a (l := 2 * i) (by omega)
  change l < 2 * n at hl
  change l / 2 = 2 * i / 2 at hdiv
  change l % 2 = _ at hmod
  have hb := band_track hl
  have hstep (j : ℕ) (hj : j < m) : l ≠ t j := by
    intro he
    obtain ⟨_, htj⟩ := ht j hj
    rw [← he, show l / 2 = i by omega] at htj
    cases ha : a i <;> simp [show 2 * i / 2 = i by omega, ha] at hmod htj <;> omega
  have atBoundary (j : ℕ) (hj : j ≤ m) : (run n m a t (4 * j + 1) c).val = l := by
    induction j with
    | zero => simpa [l, hc] using run_first a t c
    | succ j ih =>
      have hj' : j < m := by omega
      have he := ih (by omega)
      have htj := (ht j hj').1
      have H := plan_block (n := n) (a := a) (t := t) hj'
      have hsrc : l ≠ source n j := by
        intro hs
        rw [hs, (source_coords n j).1] at hb
        omega
      have hin : l ≠ pack n (2 * j + 1) (t j) := by
        intro hs
        rw [hs, band_pack htj] at hb
        omega
      have hout : l ≠ pack n (2 * j + 2) (t j) := by
        intro hs
        rw [hs, band_pack htj] at hb
        omega
      have hsnk : l ≠ sink n j := by
        intro hs
        rw [hs, (sink_coords n j).1] at hb
        omega
      have p₁ : (run n m a t (4 * j + 2) c).val = l := by
        rw [run, Equiv.trans_apply, H.1, swap_other _ (he.symm ▸ hsrc) (he.symm ▸ hin), he]
      have p₂ : (run n m a t (4 * j + 3) c).val = l := by
        rw [run, Equiv.trans_apply, H.2.1,
          swap_other _ (p₁.symm ▸ hin) (p₁.symm ▸ hstep j hj'), p₁]
      have p₃ : (run n m a t (4 * j + 4) c).val = l := by
        rw [run, Equiv.trans_apply, H.2.2.1,
          swap_other _ (p₂.symm ▸ hstep j hj') (p₂.symm ▸ hout), p₂]
      rw [show 4 * (j + 1) + 1 = 4 * j + 5 by omega, run, Equiv.trans_apply, H.2.2.2,
        swap_other _ (p₃.symm ▸ hout) (p₃.symm ▸ hsnk), p₃]
  rw [run_last, atBoundary m le_rfl]
  exact twist_involutive a (2 * i)

private theorem run_settle_clause {a : ℕ → Bool} {t : ℕ → ℕ}
    (ht : ∀ j < m, t j < 2 * n ∧ e j (t j) = true)
    {j : ℕ} (hj : j < m) (c : Fin (lanes n m)) (hc : c.val = source n j) :
    (run n m a t (last m) c).val = sink n j := by
  have hsteps := run_steps (a := a) ht
  have hsource := (source_coords n j).1
  have hsink := (sink_coords n j).1
  have hsrc := below_band (by omega : 0 < band n (source n j))
  have hsnk := below_band (by omega : 0 < band n (sink n j))
  have h₁ : (run n m a t 1 c).val = source n j := by rw [run_first, hc, twist_other a hsrc]
  have h₂ := (stationary hsteps c (a := 0) (b := j) (by omega) hj.le hsrc
    (fun k _ hk => by omega)).mp h₁
  have htl := (ht j hj).1
  have hwidth : t j < width n := by unfold width; omega
  have hin : pack n (2 * j + 1) (t j) < lanes n m := pack_lt (by omega) hwidth
  have hout : pack n (2 * j + 2) (t j) < lanes n m := pack_lt (by omega) hwidth
  have H := plan_block (n := n) (a := a) (t := t) hj
  have p₁ : (run n m a t (4 * j + 2) c).val = pack n (2 * j + 1) (t j) := by
    rw [run, Equiv.trans_apply, H.1]
    exact swap_left (source_lt hj) hin h₂
  have p₂ : (run n m a t (4 * j + 3) c).val = t j := by
    rw [run, Equiv.trans_apply, H.2.1]
    exact swap_left hin (track_lt m htl) p₁
  have p₃ : (run n m a t (4 * j + 4) c).val = pack n (2 * j + 2) (t j) := by
    rw [run, Equiv.trans_apply, H.2.2.1]
    exact swap_left (track_lt m htl) hout p₂
  have p₄ : (run n m a t (4 * (j + 1) + 1) c).val = sink n j := by
    rw [show 4 * (j + 1) + 1 = 4 * j + 5 by omega, run, Equiv.trans_apply, H.2.2.2]
    exact swap_left hout (sink_lt hj) p₃
  have hlast := (stationary hsteps c (a := j + 1) (b := m) (by omega) le_rfl hsnk
    (fun k hk _ => by omega)).mp p₄
  rw [run_last, hlast, twist_other a hsnk]

private theorem routes_of_satisfies (h : Satisfies n m e) :
    ∃ p, (grid n m e).Routes p := by
  classical
  obtain ⟨a, ha⟩ := h
  let t (j : ℕ) := if hj : j < m then (ha j hj).choose else 0
  have ht (j : ℕ) (hj : j < m) : t j < 2 * n ∧ e j (t j) = true ∧
      (t j) % 2 = (a (t j / 2)).toNat := by
    simpa only [t, dite_eq_left hj] using (ha j hj).choose_spec
  let p := run n m a t
  have hstep (j : ℕ) (hj : j < m) : t j < 2 * n ∧ e j (t j) = true :=
    ⟨(ht j hj).1, (ht j hj).2.1⟩
  refine ⟨p, run_steps hstep, ?_⟩
  intro s hs c hn
  change pin n m s (p s c).val ≠ 0 at hn
  change pin n m s (p s c).val = c.val + 1
  have collide (c' : Fin (lanes n m)) (he : (p s c').val = (p s c).val) : c' = c :=
    (p s).injective (Fin.ext he)
  rcases pin_data (p s c).isLt hn with ⟨i, hi, hl, hh, hpin⟩ | ⟨j, hj, hh, hpin⟩
  · let c' : Fin (lanes n m) := ⟨2 * i, track_lt m (by omega)⟩
    have hl' : (p s c').val = 2 * i := by
      rcases hh with rfl | rfl
      · rfl
      · exact run_settle_variable (fun k hk => ⟨(ht k hk).1, (ht k hk).2.2⟩) hi c' rfl
    have he := collide c' (hl'.trans hl.symm)
    simpa only [← he] using hpin
  · let c' : Fin (lanes n m) := ⟨source n j, source_lt hj⟩
    have he : c' = c := by
      rcases hh with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
      · exact collide c' hh.symm
      · exact collide c' ((run_settle_clause hstep hj c' rfl).trans hh.symm)
    simpa only [← he] using hpin

private theorem feasible_iff (n m : ℕ) (e : LitTable) :
    PrecoloringExtension.PrecoloringExtensionFeasible (grid n m e).instanceOf ↔
      Satisfies n m e := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Layout.routes_of_feasible (grid n m e) (lanes_pos n m)
      (fun _ _ h => gate_lt e h) h
    exact satisfies_of_routes hp
  · intro h
    obtain ⟨p, hp⟩ := routes_of_satisfies h
    exact Layout.feasible_of_routes (grid n m e) (lanes_pos n m) (fun _ _ h => gate_lt e h) hp

end Switches

namespace Encoding

open Cslib.Complexity.DenseSAT Cslib.Complexity.BoolClosure
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan BinaryNatArith
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open Computability (encodeNat decode_encodeNat)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Bits := List Bool

private def codeSlot : Option Bool → Bits
  | none => [false]
  | some b => [true, b]

private def rowCode (c : Clause) := c.flatMap fun b => delimit (codeSlot b)
private def escape (w : Bits) := w.flatMap fun b => [true, b]

private theorem escape_append (u v : Bits) : escape (u ++ v) = escape u ++ escape v :=
  List.flatMap_append

private theorem close_row (c : Clause) : escape (rowCode c) ++ [false] = delimit (rowCode c) := by
  simpa only [List.append_nil, show delimit [] = [false] from rfl, escape] using
    (FrameMap.delimit_append (rowCode c) []).symm

private def decodeStep (s : Option Bool) (b : Bool) : Option Bool × Bits :=
  match s with
  | none => (some b, [])
  | some true => (none, escape (delimit (codeSlot (some (!b)))))
  | some false => (none, if b then escape (delimit (codeSlot none)) else [false])

private def table := scan decodeStep (fun _ => [false]) none

private theorem row_push (c : Clause) (b : Option Bool) :
    escape (rowCode (b :: c).reverse) = escape (rowCode c.reverse) ++
      escape (delimit (codeSlot b)) := by
  simp [rowCode, escape_append]

private theorem table_scan : ∀ (w : Bits) (c : Clause), ∃ tail : Bits,
    escape (rowCode c.reverse) ++ table w = ((decodeAux w c).map rowCode ++ [tail]).flatMap delimit
  | [], c => ⟨rowCode c.reverse, by simpa [table, scan, decodeAux] using close_row c.reverse⟩
  | [b], c =>
      ⟨rowCode c.reverse, by
        simpa [table, scan, decodeStep, decodeAux] using close_row c.reverse⟩
  | a :: b :: w, c => by
      cases a <;> cases b
      · obtain ⟨tail, ht⟩ := table_scan w []
        refine ⟨tail, ?_⟩
        have h₁ : table (false :: false :: w) = [false] ++ table w := rfl
        rw [h₁, ← List.append_assoc, close_row]
        change [] ++ table w = _ at ht
        simpa [decodeAux] using congrArg (delimit (rowCode c.reverse) ++ ·) ht
      · obtain ⟨tail, ht⟩ := table_scan w (none :: c)
        refine ⟨tail, ?_⟩
        rw [row_push, List.append_assoc] at ht
        exact ht
      · obtain ⟨tail, ht⟩ := table_scan w (some true :: c)
        refine ⟨tail, ?_⟩
        rw [row_push, List.append_assoc] at ht
        exact ht
      · obtain ⟨tail, ht⟩ := table_scan w (some false :: c)
        refine ⟨tail, ?_⟩
        rw [row_push, List.append_assoc] at ht
        exact ht

private theorem table_eq (w : Bits) : ∃ tail : Bits,
    table w = ((decodeCNF w).map rowCode ++ [tail]).flatMap delimit := by
  simpa [decodeCNF, rowCode, escape] using table_scan w []

private theorem frame_read (ls : List Bits) (i : ℕ) :
    frameAt (encodeNat i) (ls.flatMap delimit) = (ls[i]?).getD [] := by
  have he : ls.flatMap delimit = (ls.map delimit).flatten := by
    induction ls with
    | nil => rfl
    | cons b ls ih => simp [ih]
  simp [frameAt, he, undelimitBlocks_flatten_delimit, decode_encodeNat, List.getD_eq_getElem?_getD]

private def entry (w : Bits) (j t : ℕ) :=
  frameAt (encodeNat (t / 2)) (frameAt (encodeNat j) (table w))

private def enabled (w : Bits) (j t : ℕ) : Bool :=
  (entry w j t).headD false && ((entry w j t).tail.headD false == decide (t % 2 = 1))

private theorem enabled_iff {w : Bits} {j t : ℕ} (hj : j < (decodeCNF w).length) :
    enabled w j t = true ↔
      ((decodeCNF w)[j])[t / 2]? = some (some (decide (t % 2 = 1))) := by
  obtain ⟨tail, htail⟩ := table_eq w
  have hs : entry w j t = ((decodeCNF w)[j][t / 2]?.map codeSlot).getD [] := by
    unfold entry
    rw [htail, frame_read, List.getElem?_append_left (by simpa using hj), List.getElem?_map,
      List.getElem?_eq_getElem hj]
    change frameAt (encodeNat (t / 2)) (rowCode _) = _
    have hr (c : Clause) : rowCode c = (c.map codeSlot).flatMap delimit := by
      simp only [rowCode, List.flatMap_map]
    rw [hr, frame_read, List.getElem?_map]
  rw [enabled, hs]
  cases he : ((decodeCNF w)[j])[t / 2]? with
  | none => simp
  | some b => cases b <;> simp [codeSlot]

private def countStep (s : Option Bool) (b : Bool) : Option Bool × Bits :=
  match s with
  | none => (some b, [])
  | some a => (none, if a || b then [] else [false])

private def marks := scan countStep (fun _ => []) none

private theorem marks_length : ∀ (w : Bits) (c : Clause), (marks w).length = (decodeAux w c).length
  | [], _ => rfl
  | [b], _ => by cases b <;> rfl
  | a :: b :: w, c => by
      cases a <;> cases b
      · change (marks w).length + 1 = (decodeAux w []).length + 1
        exact congrArg (· + 1) (marks_length w [])
      · exact marks_length w (none :: c)
      · exact marks_length w (some true :: c)
      · exact marks_length w (some false :: c)

private def literals (w : Bits) := w.length
private def clauses (w : Bits) := (decodeCNF w).length
private def layout (w : Bits) := Switches.grid (literals w) (clauses w) (enabled w)

private theorem satisfies_iff (w : Bits) :
    Switches.Satisfies (literals w) (clauses w) (enabled w) ↔ SAT w := by
  constructor
  · rintro ⟨a, ha⟩
    let as := List.ofFn (fun i : Fin (literals w) => a i.val)
    refine ⟨as, fun c hc => ?_⟩
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨t, ht, hlit, hb⟩ := ha j hj
    have hi : t / 2 < literals w := by omega
    have hpar : decide (t % 2 = 1) = a (t / 2) := by
      cases h : a (t / 2) <;> simp [h] at hb ⊢ <;> omega
    refine ⟨t / 2, a (t / 2), ?_, ?_⟩
    · simpa only [he, hpar] using (enabled_iff hj).mp hlit
    · rw [List.getElem?_eq_getElem (by simpa [as] using hi), List.getElem_ofFn]
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a.getD i false, fun j hj => ?_⟩
    let c := (decodeCNF w)[j]'hj
    have hc : c ∈ decodeCNF w := List.getElem_mem hj
    obtain ⟨i, b, hslot, hval⟩ := ha c hc
    have hins := (List.getElem?_eq_some_iff.mp hslot).1
    have hbound := length_le_of_mem_decodeAux w [] c hc
    have hi : i < literals w := by simp [literals] at *; omega
    have hget : a.getD i false = b := by simp [List.getD_eq_getElem?_getD, hval]
    have hd : (2 * i + b.toNat) / 2 = i ∧ (2 * i + b.toNat) % 2 = b.toNat := by
      cases b <;> simp; omega
    refine ⟨2 * i + b.toNat, by cases b <;> simp <;> omega, ?_, ?_⟩
    · apply (enabled_iff hj).mpr
      rw [hd.1, hd.2, show decide (b.toNat = 1) = b by cases b <;> decide]
      exact hslot
    · simp only [hd.1, hd.2, hget]

private theorem constant {α : Type} [BitstringEncoding α] (a : α) :
    IsPolyTime (fun _ : Bits => a) := polyDecode (polyConst (bitEncode a))

private theorem pairNat {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) :=
  polyDecode (polyPack (hf.comp polyEncode) (hg.comp polyEncode))

private theorem arithmetic {f g : Bits → ℕ} {α : Type} [BitstringEncoding α]
    {op : ℕ × ℕ → α} (hop : IsPolyTime op) (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => op (f x, g x)) := (pairNat hf hg).comp hop

private theorem add {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x + g x) := arithmetic isPolyTime_natAdd hf hg

private theorem mul {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x * g x) := arithmetic isPolyTime_natMul hf hg

private theorem sub {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x - g x) := arithmetic isPolyTime_natSub hf hg

private theorem div {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x / g x) := arithmetic isPolyTime_natDiv hf hg

private theorem mod {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x % g x) := arithmetic isPolyTime_natMod hf hg

private theorem lt {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x < g x)) := arithmetic isPolyTime_natLt hf hg

private theorem le {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x ≤ g x)) := arithmetic isPolyTime_natLe hf hg

private theorem eq {f g : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x == g x) := by
  simpa only [Function.comp_apply, BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
    beq_eq_decide] using polyNatEq (hf.comp polyEncode) (hg.comp polyEncode)

private theorem iteNat {f g : Bits → ℕ} {p : Bits → Bool} (hp : IsPolyTime p)
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun x => if p x then f x else g x) := by
  apply polyDecode
  simpa only [Function.comp_apply, apply_ite bitEncode] using
    polyIte hp (hf.comp polyEncode) (hg.comp polyEncode)

private theorem if_lt {f g u v : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => if f x < g x then u x else v x) := by
  simpa using iteNat (lt hf hg) hu hv

private theorem if_eq {f g u v : Bits → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => if f x = g x then u x else v x) := by
  simpa using iteNat (eq hf hg) hu hv

private theorem polyLiteralCount : PolyCount literals :=
  PolyCount.length ⟨Turing.idComputableInPolyTime _⟩

private theorem polyClauseCount : PolyCount clauses := by
  convert PolyCount.length (polyScan countStep (fun _ => []) none) using 2 with w
  exact (marks_length w []).symm

private theorem poly_width {n : Bits → ℕ} (hn : IsPolyTime n) :
    IsPolyTime fun w => Switches.width (n w) := add (mul (constant 2) hn) (constant 1)

private theorem poly_pack {n b t : Bits → ℕ} (hn : IsPolyTime n) (hb : IsPolyTime b)
    (ht : IsPolyTime t) : IsPolyTime (fun w => Switches.pack (n w) (b w) (t w)) :=
  add (mul hb (poly_width hn)) ht

private theorem poly_band {n l : Bits → ℕ} (hn : IsPolyTime n) (hl : IsPolyTime l) :
    IsPolyTime (fun w => Switches.band (n w) (l w)) := div hl (poly_width hn)

private theorem poly_slot {n l : Bits → ℕ} (hn : IsPolyTime n) (hl : IsPolyTime l) :
    IsPolyTime (fun w => Switches.slot (n w) (l w)) := mod hl (poly_width hn)

private theorem poly_enabled {w : Bits → Bits} {j t : Bits → ℕ}
    (hw : IsPolyTime w) (hj : IsPolyTime j) (ht : IsPolyTime t) :
    IsPolyTime (fun x => enabled (w x) (j x) (t x)) := by
  have hr := polyFrameAt (hj.comp polyEncode)
    (hw.comp (polyScan decodeStep (fun _ => [false]) none))
  have hi := polyFrameAt ((div ht (constant 2)).comp polyEncode) hr
  have hb : IsPolyTime (fun x => decide (t x % 2 = 1)) := by
    simpa only [beq_eq_decide] using eq (mod ht (constant 2)) (constant 1)
  exact IsPolyTime.combine Bool.and (polyHead hi)
    (IsPolyTime.combine BEq.beq (polyHead (hi.comp polyTail)) hb)

private theorem poly_chooses {n l : Bits → ℕ} (hn : IsPolyTime n) (hl : IsPolyTime l) :
    IsPolyTime (fun w => Switches.chooses (n w) (l w)) :=
  if_lt hl (mul (constant 2) hn) (sub hl (mod hl (constant 2))) hl

private theorem poly_mix {w : Bits → Bits} {n b j l : Bits → ℕ}
    (hw : IsPolyTime w) (hn : IsPolyTime n) (hb : IsPolyTime b) (hj : IsPolyTime j)
    (hl : IsPolyTime l) :
    IsPolyTime (fun x => Switches.mix (n x) (b x) (enabled (w x) (j x)) (l x)) := by
  have hs := poly_slot hn hl
  have h₂ := mul (constant 2) hn
  have he := IsPolyTime.combine Bool.and (eq (poly_band hn hl) hb)
    (IsPolyTime.combine Bool.or (eq hs h₂) (poly_enabled hw hj hs))
  exact iteNat he (poly_pack hn hb h₂) hl

private theorem poly_transfer {w : Bits → Bits} {n b j l : Bits → ℕ}
    (hw : IsPolyTime w) (hn : IsPolyTime n) (hb : IsPolyTime b) (hj : IsPolyTime j)
    (hl : IsPolyTime l) :
    IsPolyTime (fun x => Switches.transfer (n x) (b x) (enabled (w x) (j x)) (l x)) := by
  have hs := poly_slot hn hl
  have he := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (eq (poly_band hn hl) hb) (lt hs (mul (constant 2) hn)))
    (poly_enabled hw hj hs)
  exact iteNat he hs hl

private theorem poly_last {m : Bits → ℕ} (hm : IsPolyTime m) :
    IsPolyTime (fun w => Switches.last (m w)) := add (mul (constant 4) hm) (constant 2)

private theorem poly_gate {w : Bits → Bits} {n m s l : Bits → ℕ}
    (hw : IsPolyTime w) (hn : IsPolyTime n) (hm : IsPolyTime m) (hs : IsPolyTime s)
    (hl : IsPolyTime l) :
    IsPolyTime (fun x => Switches.gate (n x) (m x) (enabled (w x)) (s x) (l x)) := by
  have hlast := poly_last hm
  have hi := sub hs (constant 2)
  have hj := div hi (constant 4)
  have hin := add (mul (constant 2) hj) (constant 1)
  have hout := add (mul (constant 2) hj) (constant 2)
  have hphase := mod hi (constant 4)
  have hfirst := IsPolyTime.combine Bool.or (eq hs (constant 1)) (eq hs hlast)
  have hsecond := IsPolyTime.combine Bool.or (lt hs (constant 2)) (le hlast hs)
  have h₀ := if_eq hphase (constant 0) (poly_mix hw hn hin hj hl)
    (if_eq hphase (constant 1) (poly_transfer hw hn hin hj hl)
      (if_eq hphase (constant 2) (poly_transfer hw hn hout hj hl) (poly_mix hw hn hout hj hl)))
  simpa [Switches.gate] using iteNat hfirst (poly_chooses hn hl) (iteNat hsecond hl h₀)

private theorem poly_pin {n m s l : Bits → ℕ} (hn : IsPolyTime n) (hm : IsPolyTime m)
    (hs : IsPolyTime s) (hl : IsPolyTime l) :
    IsPolyTime (fun x => Switches.pin (n x) (m x) (s x) (l x)) := by
  have bound := mul (constant 2) hn
  have band := poly_band hn hl
  have parity := mod band (constant 2)
  have cap := eq (poly_slot hn hl) bound
  have fixed := IsPolyTime.combine Bool.and (lt hl bound) (eq (mod hl (constant 2)) (constant 0))
  have start := IsPolyTime.combine Bool.or fixed
    (IsPolyTime.combine Bool.and cap (eq parity (constant 1)))
  have finish := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and cap (lt (constant 0) band)) (eq parity (constant 0))
  have val := add hl (constant 1)
  exact if_eq hs (constant 0) (iteNat start val (constant 0))
    (if_eq hs (poly_last hm) (iteNat fixed val
      (iteNat finish (add (sub hl (poly_width hn)) (constant 1)) (constant 0))) (constant 0))

private theorem unaryLaneCount : PolyCount (fun w => (layout w).width) :=
  ((PolyCount.const 2).mul polyClauseCount |>.add (PolyCount.const 1)).mul
    ((PolyCount.const 2).mul polyLiteralCount |>.add (PolyCount.const 1))

private theorem unarySize : PolyCount (fun w => (layout w).size) :=
  ((((PolyCount.const 4).mul polyClauseCount).add (PolyCount.const 2)).add
    (PolyCount.const 1)).mul unaryLaneCount

private theorem natLength {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun w => (f w).length) := polyDecode (PolyCount.length hf).binary

private theorem poly_nat_lits {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun w => literals (f w)) := hf.comp (polyDecode polyLiteralCount.binary)

private theorem poly_nat_clauses {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun w => clauses (f w)) := hf.comp (polyDecode polyClauseCount.binary)

private theorem poly_round {w : Bits → Bits} {v : Bits → ℕ}
    (hw : IsPolyTime w) (hv : IsPolyTime v) :
    IsPolyTime (fun x => (layout (w x)).round (v x)) :=
  div hv (hw.comp (polyDecode unaryLaneCount.binary))

private theorem poly_lane {w : Bits → Bits} {v : Bits → ℕ}
    (hw : IsPolyTime w) (hv : IsPolyTime v) :
    IsPolyTime (fun x => (layout (w x)).lane (v x)) :=
  mod hv (hw.comp (polyDecode unaryLaneCount.binary))

private theorem poly_time {w : Bits → Bits} {s : Bits → ℕ} (hw : IsPolyTime w)
    (hs : IsPolyTime s) : IsPolyTime (fun x => (layout (w x)).time (s x)) :=
  mul hs (add (hw.comp (polyDecode unaryLaneCount.binary)) (constant 1))

private theorem poly_endpoint {w : Bits → Bits} {v : Bits → ℕ} (hw : IsPolyTime w)
    (hv : IsPolyTime v) (r : ℕ) :
    IsPolyTime (fun x => 2 * ((layout (w x)).time ((layout (w x)).round (v x) + r) +
      (layout (w x)).gate ((layout (w x)).round (v x) + r) ((layout (w x)).lane (v x)))) :=
  let hs := add (poly_round hw hv) (constant r)
  mul (constant 2) (add (poly_time hw hs)
    (poly_gate hw (poly_nat_lits hw) (poly_nat_clauses hw) hs (poly_lane hw hv)))

private theorem poly_edge {w : Bits → Bits} {u v : Bits → ℕ} (hw : IsPolyTime w)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => (layout (w x)).edge (u x) (v x)) := by
  have lu := add (poly_endpoint hw hu 0) (constant 1)
  have lv := add (poly_endpoint hw hv 0) (constant 1)
  exact IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (lt hu hv)
    (le lu (poly_endpoint hw hv 1))) (le lv (poly_endpoint hw hu 1))

private theorem poly_precolors :
    IsPolyTime (fun w => bitEncode (List.range (layout w).size |>.map (layout w).pin)) := by
  simp only [bitEncode_eq_flatMap, List.flatMap_map]
  apply polyFlatMapRange unarySize
  have hw := polyAfterFrame
  have hv := natLength polyFirstFrame
  exact (poly_pin (poly_nat_lits hw) (poly_nat_clauses hw)
    (poly_round hw hv) (poly_lane hw hv)).comp (polyEncode.comp polyDelimit)

private theorem filtered_flatMap {α β : Type} (l : List α) (b : α → Bool) (f : α → List β) :
    (l.filter b).flatMap f = l.flatMap (fun x => if b x then f x else []) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : b x <;> simp [h, ih]

private theorem poly_edges :
    IsPolyTime (fun w => bitEncode (layout w).edges) := by
  simp only [Layout.Grid.edges, bitEncode_eq_flatMap, List.flatMap_assoc, List.flatMap_map,
    filtered_flatMap]
  apply polyFlatMapRange unarySize
  apply polyFlatMapRange (polyAfterFrame.comp unarySize)
  have hw := polyAfterFrame.comp polyAfterFrame
  have hu := natLength (polyAfterFrame.comp polyFirstFrame)
  have hv := natLength polyFirstFrame
  exact polyIte (poly_edge hw hu hv)
    ((pairNat hu hv).comp (polyEncode.comp polyDelimit)) (polyConst [])

private def reduce (w : Bits) : Bits := bitEncode (layout w).instanceOf

private theorem poly_reduce : IsPolyTime reduce := by
  exact polyPack unarySize.binary (polyPack poly_edges
    (polyPack poly_precolors unaryLaneCount.binary))

private theorem correct (w : Bits) :
    denseSatDec w = precoloringExtensionIntervalGraphsDec (reduce w) := by
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, precoloringExtensionIntervalGraphsDec, reduce, bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [layout, and_iff_right (Switches.wellFormed _ _ _), Switches.feasible_iff, satisfies_iff]

end Encoding

/-- **SAT reduces to PRECOLORING EXTENSION ON INTERVAL GRAPHS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Biró, Hujter, and Tuza (1992). -/
public theorem satDec_polyManyOneRed_precoloringExtensionIntervalGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precoloringExtensionIntervalGraphsDec := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨Encoding.reduce, Encoding.poly_reduce, Encoding.correct⟩

end MetaMathlibExt.Complexity.NPComplete.PrecoloringExtensionIntervalGraphs
