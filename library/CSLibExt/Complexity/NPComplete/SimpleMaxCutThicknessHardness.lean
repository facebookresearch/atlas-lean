/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutThicknessDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to SIMPLE MAX CUT on graphs of bounded thickness

Replace each edge of a subcubic instance by a path of length three. Its outer edges belong
to a star forest and the middle edges form a matching. Each path contributes two cut edges
plus the original edge's contribution when both new vertices oppose their old neighbors.
No other choice contributes more.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutThickness

open MaxCut (MaxCutInstance MaxCutFeasible)
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding

private abbrev Edge := ℕ × ℕ

/-! ### Check the source instance without enumerating the binary vertex count -/

private def arcs (E : List Edge) := E ++ E.map Prod.swap

private theorem mem_arcs {E : List Edge} {u v : ℕ} :
    (u, v) ∈ arcs E ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by simp [arcs]

private def validArc (i : MaxCutInstance) (e : Edge) : Bool :=
  decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
    decide ((arcs i.2.1).count e = 1) &&
    decide ((arcs i.2.1).countP (fun p => decide (p.1 = e.1)) < 4)

private def valid (i : MaxCutInstance) : Bool :=
  decide (0 < i.2.2) && decide ((arcs i.2.1).countP (validArc i) = (arcs i.2.1).length)

private theorem simple_iff (i : MaxCutInstance) :
    MaxCut.WellFormed i ↔ (arcs i.2.1).Nodup ∧
      ∀ e ∈ arcs i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 := by
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨List.nodup_append.mpr ⟨hd, hd.map Prod.swap_injective, ?_⟩, ?_⟩
    · intro e he f hf hef
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
      subst e
      exact (h p hp).2.2.2 he
    · rintro ⟨u, v⟩ he
      rcases mem_arcs.mp he with hu | hv
      · exact ⟨(h _ hu).1, (h _ hu).2.1, (h _ hu).2.2.1⟩
      · exact ⟨(h _ hv).2.1, (h _ hv).1, (h _ hv).2.2.1.symm⟩
  · rintro ⟨hd, h⟩
    obtain ⟨hn, -, disj⟩ := List.nodup_append.mp hd
    refine ⟨hn, fun e he => ?_⟩
    obtain ⟨ha, hb, hne⟩ := h e (List.mem_append_left _ he)
    exact ⟨ha, hb, hne, fun hr => disj _ hr _ (List.mem_map.mpr ⟨e, he, rfl⟩) rfl⟩

-- As in `DominatingSetBipartiteMaxDegreeThreeMemNP`, count the outgoing arcs at a vertex
-- by pairing each of its neighbors with the vertex.
open Classical in
private theorem degree_count {i : MaxCutInstance} (hw : MaxCut.WellFormed i) (v : Fin i.1) :
    (edgeGraph i.1 i.2.1).degree v =
      (arcs i.2.1).countP (fun e => decide (e.1 = v.val)) := by
  obtain ⟨hd, h⟩ := (simple_iff i).mp hw
  rw [← SimpleGraph.card_neighborFinset_eq_degree, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hd.filter _)]
  refine Finset.card_bij (fun u _ => (v.val, u.val)) ?_ ?_ ?_
  · intro u hu
    have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_arcs.mpr ha.2, by simp⟩)
  · exact fun _ _ _ _ he => Fin.ext (Prod.mk.inj he).2
  · rintro ⟨a, b⟩ hab
    obtain ⟨he, ha⟩ := List.mem_filter.mp (List.mem_toFinset.mp hab)
    have : a = v.val := of_decide_eq_true ha
    subst a
    obtain ⟨-, hb, hne⟩ := h _ he
    exact ⟨⟨b, hb⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ⟨fun heq => hne (congrArg Fin.val heq), mem_arcs.mp he⟩, rfl⟩

private theorem valid_iff (i : MaxCutInstance) :
    valid i = true ↔ SimpleMaxCutDegreeThree.WellFormed i := by
  simp only [valid, validArc, Bool.and_eq_true, decide_eq_true_eq, List.countP_eq_length,
    Bool.not_eq_true', decide_eq_false_iff_not, SimpleMaxCutDegreeThree.WellFormed]
  constructor
  · rintro ⟨hk, h⟩
    have hw : MaxCut.WellFormed i := (simple_iff i).mpr
      ⟨List.nodup_iff_count_eq_one.mpr fun e he => (h e he).1.2, fun e he => by
        obtain ⟨⟨⟨⟨ha, hb⟩, hn⟩, -⟩, -⟩ := h e he
        exact ⟨ha, hb, hn⟩⟩
    refine ⟨hw, fun v => ?_, hk⟩
    rw [degree_count hw]
    by_contra! hgt
    obtain ⟨e, he, hv⟩ := List.countP_pos_iff.mp (lt_trans (by decide : 0 < 3) hgt)
    have hlt := (h e he).2
    rw [of_decide_eq_true hv] at hlt
    omega
  · rintro ⟨hw, hd, hk⟩
    refine ⟨hk, fun e he => ?_⟩
    obtain ⟨hn, h⟩ := (simple_iff i).mp hw
    obtain ⟨ha, hb, hne⟩ := h e he
    have hle := hd ⟨e.1, ha⟩
    rw [degree_count hw] at hle
    exact ⟨⟨⟨⟨ha, hb⟩, hne⟩, List.nodup_iff_count_eq_one.mp hn e he⟩, Nat.lt_succ_of_le hle⟩

/-! ### The two-subdivision -/

-- Unlike `twoSubdivisionEdges`, use separate intervals for left and right vertices and
-- orient each edge from its center to its leaf in the corresponding layer.
private def path (n m : ℕ) (p : Edge × ℕ) : List Edge :=
  [(p.1.1, n + p.2), (p.1.2, n + m + p.2), (n + p.2, n + m + p.2)]

private def subdivide (i : MaxCutInstance) : SimpleMaxCutThicknessInstance :=
  (i.1 + 2 * i.2.1.length, i.2.1.zipIdx.flatMap (path i.1 i.2.1.length),
    2 * i.2.1.length + i.2.2)

private theorem path_bounds {i : MaxCutInstance} (hw : MaxCut.WellFormed i)
    {p : Edge × ℕ} (hp : p ∈ i.2.1.zipIdx) :
    p.1.1 < i.1 ∧ p.1.2 < i.1 ∧ p.2 < i.2.1.length := by
  have he : p.1 ∈ i.2.1 := by
    simpa using (List.mem_map_of_mem (f := Prod.fst) hp)
  exact ⟨(hw.2 _ he).1, (hw.2 _ he).2.1, by simpa using (List.mem_zipIdx hp).2.1⟩

private theorem subdivide_simple {i : MaxCutInstance} (hw : MaxCut.WellFormed i) :
    MaxCut.WellFormed (subdivide i) := by
  have bounds : ∀ e ∈ (subdivide i).2.1, e.1 < e.2 ∧ e.2 < (subdivide i).1 := by
    intro e he
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
    obtain ⟨hu, hv, hj⟩ := path_bounds hw hp
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp [subdivide] <;> omega
  refine ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, fun e he => ?_⟩
  · intro p hp
    obtain ⟨hu, hv, hj⟩ := path_bounds hw hp
    have hm := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hj)
    simp [path, hm]
    omega
  · apply (List.pairwise_map.mp (List.nodup_zipIdx_map_snd i.2.1)).imp_of_mem
    intro p q hp hq hne e he hf
    obtain ⟨hu, hv, hj⟩ := path_bounds hw hp
    obtain ⟨hx, hy, hl⟩ := path_bounds hw hq
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at he hf
    rcases he with rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at hf <;> omega
  · obtain ⟨hlt, hb⟩ := bounds e he
    exact ⟨hlt.trans hb, hb, hlt.ne, fun hr => (bounds _ hr).1.not_ge hlt.le⟩

-- The old neighbor of each new vertex, used both to draw and to color the outer edges.
private def parent (i : MaxCutInstance) (v : ℕ) : ℕ :=
  if v < i.1 + i.2.1.length then (i.2.1[v - i.1]?.getD (0, 0)).1
  else (i.2.1[v - (i.1 + i.2.1.length)]?.getD (0, 0)).2

private theorem parent_path {i : MaxCutInstance} {p : Edge × ℕ} (hp : p ∈ i.2.1.zipIdx) :
    parent i (i.1 + p.2) = p.1.1 ∧ parent i (i.1 + i.2.1.length + p.2) = p.1.2 := by
  have hj : p.2 < i.2.1.length := by simpa using (List.mem_zipIdx hp).2.1
  have he := List.mem_zipIdx_iff_getElem?.mp hp
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at he
  simp [parent, hj, he]

/-! ### Straight-line drawings of the layers -/

private theorem reverse_segment {a b p : ℝ × ℝ} (h : p ∈ SimpleGraph.Segment a b) :
    p ∈ SimpleGraph.Segment b a := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := h
  exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

-- Centers lie on the lower row and leaves on the upper row. The x-coordinates of each
-- star lie in its own interval of width N, including when some vertices are isolated.
private theorem planar_stars (N B : ℕ) (r : ℕ → ℕ) (E : List Edge)
    (h : ∀ e ∈ E, e.1 < B ∧ B ≤ e.2 ∧ r e.2 = e.1) : (edgeGraph N E).IsPlanar := by
  let label (v : Fin N) := if v.val < B then v.val else r v.val
  let X (v : Fin N) : ℝ := ↑(N * label v + v.val)
  let f (v : Fin N) : ℝ × ℝ := (X v, if v.val < B then 0 else 1)
  have sep {v w : Fin N} (hlt : label v < label w) : X v < X w := by
    have hs := Nat.mul_le_mul_left N hlt
    rw [Nat.mul_succ] at hs
    exact Nat.cast_lt.mpr (show N * label v + v.val < N * label w + w.val by omega)
  have hinj : Function.Injective X := by
    intro v w he
    rcases lt_trichotomy (label v) (label w) with hl | hl | hl
    · exact absurd he (sep hl).ne
    · exact Fin.ext (Nat.add_left_cancel (by simpa only [X, hl, Nat.cast_inj] using he :
        N * label w + v.val = N * label w + w.val))
    · exact absurd he.symm (sep hl).ne
  have hf : Function.Injective f := fun _ _ he => hinj (congrArg Prod.fst he)
  refine Or.inr ⟨f, hf, fun _ _ ha => hf.ne ha.ne, ?_⟩
  intro v w x y hvw hxy hne p hp
  have orient (u z : Fin N) (ha : (edgeGraph N E).Adj u z)
      (hs : p ∈ SimpleGraph.Segment (f u) (f z)) :
      ∃ a b : Fin N, (a.val, b.val) ∈ E ∧ ({u, z} : Set _) = {a, b} ∧
        p ∈ SimpleGraph.Segment (f a) (f b) ∧ (p = f a → p ∈ ({f u, f z} : Set _)) := by
    rcases ha.2 with he | he
    · exact ⟨u, z, he, rfl, hs, fun heq => by simp [heq]⟩
    · exact ⟨z, u, he, Set.pair_comm _ _, reverse_segment hs, fun heq => by simp [heq]⟩
  have along (a b : Fin N) (he : (a.val, b.val) ∈ E)
      (hs : p ∈ SimpleGraph.Segment (f a) (f b)) :
      label a = a.val ∧ label b = a.val ∧ X a ≤ p.1 ∧ p.1 ≤ X b ∧
        p.1 = X a + p.2 * (X b - X a) ∧ (f a).2 = 0 := by
    obtain ⟨ha, hb, hr⟩ := h _ he
    have la : label a = a.val := ite_eq_left ha
    have lb : label b = a.val := (ite_eq_right (not_lt.mpr hb)).trans hr
    have hx : X a < X b := by
      simp only [X, la, lb, Nat.cast_lt, Nat.add_lt_add_iff_left]
      exact ha.trans_le hb
    obtain ⟨t, h₀, h₁, hp₁, hp₂⟩ := hs
    simp only [f, ite_eq_left ha, ite_eq_right (not_lt.mpr hb), sub_zero, mul_one,
      zero_add] at hp₁ hp₂
    exact ⟨la, lb, by nlinarith, by nlinarith, hp₂.symm ▸ hp₁, ite_eq_left ha⟩
  obtain ⟨a, b, hab, hv, hs, hv'⟩ := orient _ _ hvw hp.1
  obtain ⟨c, d, hcd, hx, ht, hx'⟩ := orient _ _ hxy hp.2
  obtain ⟨la, lb, ha, hb, hp₁, h₀⟩ := along _ _ hab hs
  obtain ⟨lc, ld, hc, hd, hp₂, -⟩ := along _ _ hcd ht
  have hac : a = c := by
    have hbc := not_lt.mpr (hc.trans hb)
    have hda := not_lt.mpr (ha.trans hd)
    exact Fin.ext (le_antisymm (by rw [← la, ← ld]; exact le_of_not_gt (mt sep hda))
      (by rw [← lc, ← lb]; exact le_of_not_gt (mt sep hbc)))
  subst c
  have hz : p.2 = 0 := by
    by_contra hz
    have hbd : b = d := hinj (sub_left_inj.mp (mul_left_cancel₀ hz
      (add_left_cancel (hp₁.symm.trans hp₂))))
    exact hne (by rw [hv, hx, hbd])
  have heq : p = f a :=
    Prod.ext (by simpa only [hz, zero_mul, add_zero] using hp₁) (hz.trans h₀.symm)
  exact ⟨hv' heq, hx' heq⟩

private theorem subdivide_thickness {k : ℕ} (hk : 2 ≤ k) {i : MaxCutInstance}
    (hw : MaxCut.WellFormed i) : GraphThickness.GraphThicknessFeasible
      (withThickness k (subdivide i)) := by
  let E := (subdivide i).2.1
  let layer (e : Edge) : Fin k := if e.1 < i.1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let f (j : Fin E.length) := layer (E.get j)
  refine ⟨f, fun c => ?_⟩
  have hmem (e : Edge) (he : e ∈ GraphThickness.edgeClass (withThickness k (subdivide i)) f c) :
      e ∈ E ∧ layer e = c := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hj' := (List.mem_filter.mp hj).2
    simp only [decide_eq_true_eq] at hj'
    exact ⟨E.get_mem j, hj'⟩
  by_cases hc : c.val = 0
  · apply planar_stars _ i.1 (parent i)
    intro e he
    obtain ⟨hm, hl⟩ := hmem e he
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp hm
    obtain ⟨hu, hv, -⟩ := path_bounds hw hp
    obtain ⟨h₁, h₂⟩ := parent_path hp
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨hu, Nat.le_add_right _ _, h₁⟩
    · exact ⟨hv, by dsimp; omega, h₂⟩
    · simp [← hl, layer] at hc
  · apply planar_stars _ (i.1 + i.2.1.length) (fun v => v - i.2.1.length)
    intro e he
    obtain ⟨hm, hl⟩ := hmem e he
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp hm
    obtain ⟨hu, hv, hj⟩ := path_bounds hw hp
    simp only [path, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp [← hl, layer, hu] at hc
    · simp [← hl, layer, hv] at hc
    · dsimp; omega

/-! ### Cut scores -/

private def crosses (a : ℕ → Bool) (e : Edge) := a e.1 != a e.2

-- Use the filter argument of `SimpleMaxCutPerfect.feasible_iff_score`, without fixing
-- the color of vertex zero.
private theorem feasible_iff {i : MaxCutInstance} (hw : MaxCut.WellFormed i) :
    MaxCutFeasible i ↔ ∃ a : ℕ → Bool, i.2.2 ≤ i.2.1.countP (crosses a) := by
  constructor
  · rintro ⟨S, -, cut, hs, hk, hc⟩
    let a := fun v => decide (v ∈ S)
    have hf := hs.filter (crosses a)
    have hall : ∀ e ∈ cut, crosses a e = true := by
      intro e he
      rcases hc e he with h | h <;> simp [crosses, a, h.1, h.2]
    rw [List.filter_eq_self.mpr hall] at hf
    exact ⟨a, hk.trans (by rw [List.countP_eq_length_filter]; exact hf.length_le)⟩
  · rintro ⟨a, ha⟩
    let S := (Finset.range i.1).filter fun v => a v
    refine ⟨S, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
      i.2.1.filter (crosses a), List.filter_sublist, by rwa [← List.countP_eq_length_filter], ?_⟩
    intro e he
    obtain ⟨he, hc⟩ := List.mem_filter.mp he
    obtain ⟨hu, hv, -⟩ := hw.2 e he
    cases h₁ : a e.1 <;> cases h₂ : a e.2 <;> simp [S, hu, hv, crosses, h₁, h₂] at hc ⊢

private theorem path_score (a : ℕ → Bool) (n m : ℕ) (p : Edge × ℕ) :
    (path n m p).countP (crosses a) ≤ 2 + (crosses a p.1).toNat ∧
      (a (n + p.2) = !a p.1.1 → a (n + m + p.2) = !a p.1.2 →
        (path n m p).countP (crosses a) = 2 + (crosses a p.1).toNat) := by
  cases h₁ : a p.1.1 <;> cases h₂ : a p.1.2 <;> cases h₃ : a (n + p.2) <;>
    cases h₄ : a (n + m + p.2) <;> simp [path, crosses, h₁, h₂, h₃, h₄]

private theorem scores {i : MaxCutInstance} (hw : MaxCut.WellFormed i) (a : ℕ → Bool) :
    let b := fun v => if v < i.1 then a v else !a (parent i v)
    let bound := 2 * i.2.1.length + i.2.1.countP (crosses a)
    (subdivide i).2.1.countP (crosses a) ≤ bound ∧
      (subdivide i).2.1.countP (crosses b) = bound := by
  intro b bound
  let P := path i.1 i.2.1.length
  have aux (l : List (Edge × ℕ)) (hl : l ⊆ i.2.1.zipIdx) :
      (l.flatMap P).countP (crosses a) ≤ 2 * l.length + (l.map Prod.fst).countP (crosses a) ∧
      (l.flatMap P).countP (crosses b) = 2 * l.length + (l.map Prod.fst).countP (crosses a) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp := hl List.mem_cons_self
      obtain ⟨hu, hv, -⟩ := path_bounds hw hp
      obtain ⟨h₁, h₂⟩ := parent_path hp
      obtain ⟨hle, heq⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
      have ha : (P p).countP (crosses a) ≤ 2 + (crosses a p.1).toNat := (path_score a _ _ p).1
      have hb : (P p).countP (crosses b) = 2 + (crosses a p.1).toNat := by
        have hc : crosses b p.1 = crosses a p.1 := by simp [crosses, b, hu, hv]
        rw [← hc]
        have hge : ¬i.1 + i.2.1.length + p.2 < i.1 := by omega
        exact (path_score b _ _ p).2 (by simp [b, hu, h₁]) (by simp [b, hv, h₂, hge])
      simp only [List.flatMap_cons, List.countP_append, List.length_cons, List.map_cons,
        List.countP_cons]
      cases hc : crosses a p.1 <;>
        simp only [hc, Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte]
          at ha hb ⊢ <;> omega
  simpa only [List.zipIdx_map_fst, List.length_zipIdx, subdivide, P, bound] using
    aux i.2.1.zipIdx (List.Subset.refl _)

private theorem subdivide_feasible {i : MaxCutInstance} (hw : MaxCut.WellFormed i) :
    MaxCutFeasible i ↔ MaxCutFeasible (subdivide i) := by
  rw [feasible_iff hw, feasible_iff (subdivide_simple hw)]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, (scores hw a).2.symm ▸ Nat.add_le_add_left ha _⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Nat.le_of_add_le_add_left (ha.trans (scores hw a).1)⟩

/-! ### Polynomial time on the bitstring encoding -/

open PolyRaw

private theorem poly_count {α : Type} [BitstringEncoding α] {E : α → List Edge}
    {p : α → Edge → Bool} (hE : PolyRaw E) (hp : PolyRaw fun q : α × Edge => p q.1 q.2) :
    PolyRaw fun a => (E a).countP (p a) := by
  have h := listFlatMap (f := fun a e => if p a e then [e] else []) hE
    (PolyRaw.ite hp (singleton snd) nil)
  refine (h.comp PolyRaw.length).congr fun a => ?_
  induction E a with
  | nil => rfl
  | cons e l ih => cases he : p a e <;> simp [he, ih]

private theorem poly_arcs : PolyRaw arcs :=
  PolyRaw.append PolyRaw.id
    (listMap (h := fun E : List Edge => E) (f := fun _ => Prod.swap) PolyRaw.id
      (pair snd_snd snd_fst))

private theorem poly_validArc : PolyRaw fun q : MaxCutInstance × Edge => validArc q.1 q.2 := by
  have hE : PolyRaw (fun q : MaxCutInstance × Edge => arcs q.1.2.1) :=
    (fst.comp snd_fst).comp poly_arcs
  have ha : PolyRaw (fun q : MaxCutInstance × Edge => q.2.1) := snd_fst
  have hb : PolyRaw (fun q : MaxCutInstance × Edge => q.2.2) := snd_snd
  have hn : PolyRaw (fun q : MaxCutInstance × Edge => q.1.1) := fst.comp fst
  have hcount : PolyRaw (fun q : MaxCutInstance × Edge => (arcs q.1.2.1).count q.2) := by
    simp only [List.count_eq_countP]
    apply poly_count (p := fun q e => e == q.2) hE
    refine (boolOp (· && ·) ((pair snd_fst (fst.comp ha)).comp natEq)
      ((pair snd_snd (fst.comp hb)).comp natEq)).congr fun q => ?_
    apply Bool.eq_iff_iff.mpr
    simp [Prod.ext_iff]
  have hdeg := poly_count (p := fun q e => decide (e.1 = q.2.1)) hE
    ((pair snd_fst (fst.comp ha)).comp natEq)
  exact boolOp (· && ·) (boolOp (· && ·) (boolOp (· && !·)
    (boolOp (· && ·) ((pair ha hn).comp natLt) ((pair hb hn).comp natLt))
    ((pair ha hb).comp natEq)) ((pair hcount (const 1)).comp natEq))
    ((pair hdeg (const 4)).comp natLt)

private theorem poly_valid : PolyRaw valid := by
  have hE : PolyRaw (fun i : MaxCutInstance => arcs i.2.1) := snd_fst.comp poly_arcs
  exact boolOp (· && ·) ((pair (const 0) snd_snd).comp natLt)
    ((pair (poly_count (p := validArc) hE poly_validArc) (hE.comp PolyRaw.length)).comp natEq)

private theorem poly_subdivide : PolyRaw subdivide := by
  have hm : PolyRaw (fun i : MaxCutInstance => i.2.1.length) := snd_fst.comp PolyRaw.length
  have h₂ := natMul (const 2) hm
  have hL : PolyRaw (fun q : MaxCutInstance × Edge × ℕ => q.1.1 + q.2.2) :=
    natAdd (fst.comp fst) snd_snd
  have hR : PolyRaw (fun q : MaxCutInstance × Edge × ℕ => q.1.1 + q.1.2.1.length + q.2.2) :=
    natAdd (natAdd (fst.comp fst) (fst.comp hm)) snd_snd
  refine pair (natAdd fst h₂) (pair ?_ (natAdd h₂ snd_snd))
  exact listFlatMapIdx (h := fun i : MaxCutInstance => i.2.1)
    (f := fun i => path i.1 i.2.1.length) snd_fst
    (cons (pair (snd_fst.comp fst) hL) (cons (pair (snd_fst.comp snd) hR)
      (singleton (pair hL hR))))

private def reject : MaxCutInstance := (0, [], 0)

private def transform (i : MaxCutInstance) := if valid i then subdivide i else reject

private def reduce (x : List Bool) :=
  bitEncode ((bitDecode (α := MaxCutInstance) x).elim reject transform)

open FrameLoop in
private theorem poly_reduce : IsPolyTime reduce := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have ct : PolyCanonical MaxCutInstance :=
    polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc)) hc)
  have dt : PolyDecodable MaxCutInstance :=
    polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) hd)
  have ht : PolyRaw transform := PolyRaw.ite poly_valid poly_subdivide (const reject)
  exact (decodeElim ct dt ht reject).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct {k : ℕ} (hk : 2 ≤ k) (x : List Bool) :
    SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec x =
      simpleMaxCutThicknessDec k (reduce x) := by
  have hno : simpleMaxCutThicknessDec k (bitEncode reject) = false := by
    simp [simpleMaxCutThicknessDec, WellFormed, reject]
  unfold SimpleMaxCutDegreeThree.simpleMaxCutDegreeThreeDec reduce
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => exact hno.symm
  | some i =>
    by_cases hw : SimpleMaxCutDegreeThree.WellFormed i
    · have ht : WellFormed k (subdivide i) :=
        ⟨subdivide_simple hw.1, subdivide_thickness hk hw.1,
          Nat.add_pos_right _ hw.2.2⟩
      simpa [transform, valid_iff, hw, simpleMaxCutThicknessDec, ht] using!
        subdivide_feasible hw.1
    · simp [transform, valid_iff, hw, hno]

/-- **SAT reduces to SIMPLE MAX CUT on graphs of thickness at most `k` for every fixed `k ≥ 2`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), Section 3 and Table 1 (Barahona 1980);
Garey and Johnson (1979), [ND16], comment; Yannakakis (1978). -/
public theorem satDec_polyManyOneRed_simpleMaxCutThickness (k : ℕ) (_hk : 2 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (simpleMaxCutThicknessDec k) :=
  SimpleMaxCutDegreeThree.satDec_polyManyOneRed_simpleMaxCutDegreeThree.trans
    ⟨reduce, poly_reduce, reduce_correct _hk⟩

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutThickness
