/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DistanceDChromaticNumber
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sigma

/-!
# SAT reduces to DISTANCE-d CHROMATIC NUMBER

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3(2)
(1982), 182-195, doi:10.1016/0196-6774(82)90018-9, problem DISTANCE-d CHROMATIC NUMBER;
S. T. McCormick, "Optimal approximation of sparse Hessians and its equivalence to a graph
coloring problem", Mathematical Programming 26(2) (1983), 153-171, doi:10.1007/BF02592052;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (the case `d = 1`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DistanceDChromaticNumber

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt BitstringEncoding ComplexityTheory
open GraphColoring (GraphColoringInstance)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Input := List Bool × Edges

private def Close (f : ℕ → ℕ) (x y d : ℕ) : Prop :=
  f x ≤ f y + d ∧ f y ≤ f x + d

private def Gentle (E : Edges) (f : ℕ → ℕ) : Prop :=
  ∀ e ∈ E, Close f e.1 e.2 1

private def Simple (n : ℕ) (es : Edges) : Prop := GraphColoring.WellFormed (n, es, 3)

-- Labels below m are auxiliary, and m + i is the terminal for vertex i.
private structure Gadget (d n : ℕ) (es : Edges) (m : ℕ) (E : Edges) : Prop where
  wf : Simple (m + n) E
  diam : ∀ f, Gentle E f → ∀ x < m + n, ∀ y < m + n, Close f x y (d + 1)
  aux : ∀ f, Gentle E f → ∀ x < m, ∀ y < m + n, Close f x y d
  edge : ∀ f, Gentle E f → ∀ e ∈ es, Close f (m + e.1) (m + e.2) d
  sep : ∀ i < n, ∀ j < n, i ≠ j → (i, j) ∉ es → (j, i) ∉ es →
    ∃ f, Gentle E f ∧ f (m + i) + d < f (m + j)

private def Builds (d : ℕ) : Prop :=
  ∃ g : Input → ℕ × Edges, PolyRaw g ∧ ∀ x : Input, Simple x.1.length x.2 →
    Gadget d x.1.length x.2 (g x).1 (g x).2

variable {n d m : ℕ} {es E : Edges}

private theorem simple_cross {B : Edges} (hw : Simple n E)
    (side : ∀ e ∈ E, e.1 < m ↔ e.2 < m) (hb : B.Nodup)
    (cross : ∀ e ∈ B, e.1 < m ∧ m ≤ e.2 ∧ e.2 < n) : Simple n (E ++ B) := by
  have hdis : E.Disjoint B := fun e h h' =>
    (cross e h').2.1.not_gt ((side e h).mp (cross e h').1)
  refine ⟨List.nodup_append'.mpr ⟨hw.1, hb, hdis⟩, fun e he => ?_⟩
  rcases List.mem_append.mp he with h | h
  · obtain ⟨hu, hv, hn, hr⟩ := hw.2 e h
    refine ⟨hu, hv, hn, fun hm => ?_⟩
    rcases List.mem_append.mp hm with h' | h'
    · exact hr h'
    · exact (cross _ h').2.1.not_gt ((side e h).mpr (cross _ h').1)
  · obtain ⟨hu, hv, hv'⟩ := cross e h
    refine ⟨by omega, hv', by omega, fun hm => ?_⟩
    rcases List.mem_append.mp hm with h' | h'
    · exact hv.not_gt ((side _ h').mpr hu)
    · exact hv.not_gt (cross _ h').1

private theorem Simple.mono (hw : Simple m E) (hmn : m ≤ n) : Simple n E :=
  ⟨hw.1, fun e he => by
    obtain ⟨hu, hv, rest⟩ := hw.2 e he
    exact ⟨hu.trans_le hmn, hv.trans_le hmn, rest⟩⟩

private theorem simple_left {B : Edges} (hw : Simple m E) (hb : B.Nodup)
    (cross : ∀ e ∈ B, e.1 < m ∧ m ≤ e.2 ∧ e.2 < m + n) : Simple (m + n) (E ++ B) :=
  simple_cross (hw.mono (Nat.le_add_right _ _))
    (fun e he => iff_of_true (hw.2 e he).1 (hw.2 e he).2.1) hb cross

private theorem polyN : PolyRaw (fun x : Input => x.1.length) := PolyRaw.fst.comp PolyRaw.length

private theorem polyIndices : PolyRaw (fun x : Input => List.range x.1.length) :=
  PolyRaw.fst.comp PolyRaw.rangeLength

/-! ### One universal vertex at distance one -/

private def cone (n : ℕ) (es : Edges) : Edges :=
  es.map (fun e => (1 + e.1, 1 + e.2)) ++ (List.range n).map fun i => (0, 1 + i)

private theorem cone_simple (hs : Simple n es) : Simple (1 + n) (cone n es) := by
  let shift (e : ℕ × ℕ) := (1 + e.1, 1 + e.2)
  have hw : Simple (1 + n) (es.map shift) := by
    refine ⟨hs.1.map (by intro a b h; simpa [shift, Prod.ext_iff] using h), ?_⟩
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨hu, hv, hn, hr⟩ := hs.2 a ha
    refine ⟨Nat.add_lt_add_left hu _, Nat.add_lt_add_left hv _,
      fun eq => hn (Nat.add_left_cancel eq), fun h => ?_⟩
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp h
    have eq : b = (a.2, a.1) := by simpa [shift, Prod.ext_iff] using heq
    exact hr (eq ▸ hb)
  apply simple_cross (m := 1) hw
  · intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    simp [shift]
  · exact List.nodup_range.map (by intro a b h; simpa using h)
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    simpa using List.mem_range.mp ha

private theorem cone_gadget (hs : Simple n es) : Gadget 1 n es 1 (cone n es) := by
  have apex (f) (hf : Gentle (cone n es) f) (y : ℕ) (hy : y < 1 + n) : Close f 0 y 1 := by
    by_cases h : y = 0
    · simp [h, Close]
    obtain ⟨i, hi, rfl⟩ : ∃ i < n, y = 1 + i := ⟨y - 1, by omega, by omega⟩
    exact hf (0, 1 + i) (List.mem_append.mpr (.inr (List.mem_map.mpr
      ⟨i, List.mem_range.mpr hi, rfl⟩)))
  refine ⟨cone_simple hs, ?_, ?_, ?_, ?_⟩
  · intro f hf x hx y hy
    have h₁ := apex f hf x hx
    have h₂ := apex f hf y hy
    unfold Close at *
    omega
  · intro f hf x hx y hy
    rw [show x = 0 by omega]
    exact apex f hf y hy
  · intro f hf e he
    exact hf (1 + e.1, 1 + e.2) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e, he, rfl⟩)))
  · intro i _ j _ hij hij' hji'
    let f (x : ℕ) := if x = 1 + i then 0 else if x = 1 + j then 2 else 1
    refine ⟨f, fun e he => ?_, by simp [f, Ne.symm hij]⟩
    rcases List.mem_append.mp he with h | h
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp h
      have h₁ : a = i → b ≠ j := by rintro rfl rfl; exact hij' hab
      have h₂ : b = i → a ≠ j := by rintro rfl rfl; exact hji' hab
      simp only [Close, f, Nat.add_left_cancel_iff]
      split_ifs <;> omega
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      simp only [Close, f]
      split_ifs <;> omega

private theorem buildOne : Builds 1 := by
  refine ⟨fun x => (1, cone x.1.length x.2), (PolyRaw.const 1).pair ?_,
    fun _ hs => cone_gadget hs⟩
  apply PolyRaw.append
  · apply PolyRaw.listMap (f := fun _ (e : ℕ × ℕ) => (1 + e.1, 1 + e.2)) PolyRaw.snd
    exact ((PolyRaw.const 1).natAdd (PolyRaw.snd.comp PolyRaw.fst)).pair
      ((PolyRaw.const 1).natAdd (PolyRaw.snd.comp PolyRaw.snd))
  · apply PolyRaw.listMap (f := fun _ i => (0, 1 + i)) polyIndices
    exact (PolyRaw.const 0).pair ((PolyRaw.const 1).natAdd PolyRaw.snd)

/-! ### A clique of incidence markers at distance two -/

private def clique (m : ℕ) : Edges :=
  ((List.range m).product (List.range m)).filter fun p => decide (p.1 < p.2)

private theorem mem_clique {a b : ℕ} : (a, b) ∈ clique m ↔ a < b ∧ b < m := by
  rw [clique, List.mem_filter]
  change (a, b) ∈ List.range m ×ˢ List.range m ∧ decide (a < b) = true ↔ _
  simp only [List.mem_product, List.mem_range, decide_eq_true_eq]
  omega

private theorem clique_simple : Simple m (clique m) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨a, b⟩ h
  obtain ⟨hab, hb⟩ := mem_clique.mp h
  exact ⟨hab.trans hb, hb, hab.ne, fun h' => hab.not_gt (mem_clique.mp h').1⟩

private def rays (m : ℕ) (p : (ℕ × ℕ) × ℕ) : Edges :=
  (p.2, m + p.1.1) :: (if decide (p.1.1 = p.1.2) then [] else [(p.2, m + p.1.2)])

private def spokes (M : Edges) : Edges := M.zipIdx.flatMap (rays M.length)

private theorem mem_rays {p : (ℕ × ℕ) × ℕ} {a b : ℕ} :
    (a, b) ∈ rays m p ↔ a = p.2 ∧ (b = m + p.1.1 ∨ b = m + p.1.2) := by
  by_cases h : p.1.1 = p.1.2 <;> simp [rays, h, and_or_left]

private theorem mem_spokes {M : Edges} {a b : ℕ} : (a, b) ∈ spokes M ↔
    ∃ e, M[a]? = some e ∧ (b = M.length + e.1 ∨ b = M.length + e.2) := by
  simp only [spokes, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, mem_rays]
  constructor
  · rintro ⟨⟨e, k⟩, hk, rfl, h⟩
    exact ⟨e, hk, h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨(e, a), he, rfl, h⟩

private theorem nodup_spokes (M : Edges) : (spokes M).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    by_cases h : p.1.1 = p.1.2 <;> simp [rays, h]
  · have hw : M.zipIdx.Pairwise (fun p q => p.2 ≠ q.2) :=
      List.pairwise_map.mp (List.nodup_zipIdx_map_snd M)
    apply hw.imp
    intro p q h
    rintro ⟨a, b⟩ hp hq
    exact h ((mem_rays.mp hp).1.symm.trans (mem_rays.mp hq).1)

private def markers (n : ℕ) (es : Edges) := es ++ (List.range n).map fun i => (i, i)

private theorem mem_markers {e : ℕ × ℕ} : e ∈ markers n es ↔ e ∈ es ∨ ∃ i < n, (i, i) = e := by
  simp [markers]

private def incidence (M : Edges) := clique M.length ++ spokes M

private theorem incidence_simple (hs : Simple n es) :
    Simple ((markers n es).length + n) (incidence (markers n es)) := by
  apply simple_left clique_simple (nodup_spokes _)
  rintro ⟨a, b⟩ h
  obtain ⟨e, he, hb⟩ := mem_spokes.mp h
  have ha := (List.getElem?_eq_some_iff.mp he).choose
  have hends : e.1 < n ∧ e.2 < n := by
    rcases mem_markers.mp (List.mem_iff_getElem?.mpr ⟨a, he⟩) with h | ⟨i, hi, rfl⟩
    · exact ⟨(hs.2 e h).1, (hs.2 e h).2.1⟩
    · exact ⟨hi, hi⟩
  dsimp
  omega

private theorem polyClique : PolyRaw (fun M : Edges => clique M.length) := by
  have hp : PolyRaw (fun M : Edges => (List.range M.length).product (List.range M.length)) := by
    apply PolyRaw.listFlatMap (f := fun (M : Edges) i =>
      (List.range M.length).map (Prod.mk i)) PolyRaw.rangeLength
    apply PolyRaw.listMap (f := fun (p : Edges × ℕ) j => (p.2, j))
      (PolyRaw.fst.comp PolyRaw.rangeLength)
    exact (PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd
  let part (p : ℕ × ℕ) := if decide (p.1 < p.2) then [p] else []
  have hpart : PolyRaw part := PolyRaw.natLt.ite PolyRaw.id.singleton PolyRaw.nil
  refine (hp.listFlatMap (f := fun _ => part) (PolyRaw.snd.comp hpart)).congr fun M => ?_
  unfold clique
  generalize (List.range M.length).product (List.range M.length) = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, ih]
    by_cases h : p.1 < p.2 <;> simp [part, h]

private theorem polyIncidence : PolyRaw incidence := by
  refine polyClique.append ?_
  apply PolyRaw.listFlatMapIdx (f := fun (M : Edges) => rays M.length) PolyRaw.id
  let A := Edges × ((ℕ × ℕ) × ℕ)
  have hm : PolyRaw (fun p : A => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  have he : PolyRaw (fun p : A => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hk : PolyRaw (fun p : A => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  exact (hk.pair (hm.natAdd (he.comp PolyRaw.fst))).cons
    ((he.comp PolyRaw.natEq).ite PolyRaw.nil (hk.pair (hm.natAdd (he.comp PolyRaw.snd))).singleton)

private theorem no_shared {i j k : ℕ} (hij : i ≠ j) (h₁ : (i, j) ∉ es) (h₂ : (j, i) ∉ es)
    (hi : (k, (markers n es).length + i) ∈ spokes (markers n es))
    (hj : (k, (markers n es).length + j) ∈ spokes (markers n es)) : False := by
  obtain ⟨e, he, hei⟩ := mem_spokes.mp hi
  obtain ⟨e', he', hej⟩ := mem_spokes.mp hj
  obtain rfl := Option.some.inj (he'.symm.trans he)
  rcases mem_markers.mp (List.mem_iff_getElem?.mpr ⟨k, he'⟩) with hm | ⟨a, _, ha⟩
  · have eq : e' = (i, j) ∨ e' = (j, i) := by simp only [Prod.ext_iff]; omega
    rcases eq with rfl | rfl
    · exact h₁ hm
    · exact h₂ hm
  · subst e'
    simp at hei hej
    omega

private theorem incidence_sep {i j : ℕ} (hij : i ≠ j) (h₁ : (i, j) ∉ es) (h₂ : (j, i) ∉ es) :
    let M := markers n es
    ∃ f, Gentle (incidence M) f ∧ f (M.length + i) + 2 < f (M.length + j) := by
  intro M
  let f (x : ℕ) := if x < M.length then (if (x, M.length + i) ∈ spokes M then 1 else 2)
    else if x = M.length + i then 0 else if x = M.length + j then 3 else 2
  refine ⟨f, ?_, by simp [f, hij.symm]⟩
  rintro ⟨a, b⟩ h
  rcases List.mem_append.mp h with he | he
  · obtain ⟨hab, hb⟩ := mem_clique.mp he
    simp only [Close, f, hb, hab.trans hb, ite_true]
    split_ifs <;> omega
  · obtain ⟨e, ha, hb⟩ := mem_spokes.mp he
    have hal : a < M.length := (List.getElem?_eq_some_iff.mp ha).choose
    have hbl : ¬ b < M.length := by omega
    have hi : b = M.length + i → (a, M.length + i) ∈ spokes M := fun h => h ▸ he
    have hj : b = M.length + j → (a, M.length + i) ∉ spokes M :=
      fun h h' => no_shared hij h₁ h₂ h' (h ▸ he)
    simp only [Close, f, hal, hbl, ite_true, ite_false]
    split_ifs <;> first | omega | tauto

private theorem incidence_gadget (hs : Simple n es) :
    Gadget 2 n es (markers n es).length (incidence (markers n es)) := by
  let M := markers n es
  have join (f) (hf : Gentle (incidence M) f) (e) (he : e ∈ M) :
      ∃ a < M.length, Close f a (M.length + e.1) 1 ∧ Close f a (M.length + e.2) 1 := by
    obtain ⟨a, ha⟩ := List.mem_iff_getElem?.mp he
    refine ⟨a, (List.getElem?_eq_some_iff.mp ha).choose, ?_, ?_⟩
    · exact hf (a, M.length + e.1) (List.mem_append_right _
        (mem_spokes.mpr ⟨e, ha, .inl rfl⟩))
    · exact hf (a, M.length + e.2) (List.mem_append_right _
        (mem_spokes.mpr ⟨e, ha, .inr rfl⟩))
  have near (f) (hf : Gentle (incidence M) f) (x) (hx : x < M.length + n) :
      ∃ a < M.length, Close f a x 1 := by
    by_cases h : x < M.length
    · exact ⟨x, h, by simp [Close]⟩
    obtain ⟨i, hi, rfl⟩ : ∃ i < n, x = M.length + i := ⟨x - M.length, by omega, by omega⟩
    obtain ⟨a, ha, h₁, -⟩ := join f hf (i, i) (mem_markers.mpr (.inr ⟨i, hi, rfl⟩))
    exact ⟨a, ha, h₁⟩
  have aux (f) (hf : Gentle (incidence M) f) (x) (hx : x < M.length)
      (y) (hy : y < M.length + n) : Close f x y 2 := by
    obtain ⟨a, ha, hay⟩ := near f hf y hy
    have hxa : Close f x a 1 := by
      rcases lt_trichotomy x a with h | rfl | h
      · exact hf (x, a) (List.mem_append_left _ (mem_clique.mpr ⟨h, ha⟩))
      · simp [Close]
      · exact (hf (a, x) (List.mem_append_left _ (mem_clique.mpr ⟨h, hx⟩))).symm
    unfold Close at *
    omega
  refine ⟨incidence_simple hs, ?_, aux, ?_, fun _ _ _ _ => incidence_sep⟩
  · intro f hf x hx y hy
    obtain ⟨a, ha, hax⟩ := near f hf x hx
    have := aux f hf a ha y hy
    unfold Close at *
    omega
  · intro f hf e he
    obtain ⟨a, _, ha, hb⟩ := join f hf e (mem_markers.mpr (.inl he))
    change Close f (M.length + e.1) (M.length + e.2) 2
    unfold Close at *
    omega

private theorem buildTwo : Builds 2 := by
  have hp : PolyRaw (fun x : Input => markers x.1.length x.2) := by
    refine PolyRaw.snd.append ?_
    exact polyIndices.listMap (f := fun _ i => (i, i)) (PolyRaw.snd.pair PolyRaw.snd)
  exact ⟨_, (hp.comp PolyRaw.length).pair (hp.comp polyIncidence), fun _ hs => incidence_gadget hs⟩

/-! ### A pendant edge at each terminal -/

private def tails (m n : ℕ) : Edges :=
  (List.range n).map fun i => (m + i, m + n + i)

private theorem mem_tails {e : ℕ × ℕ} : e ∈ tails m n ↔
    ∃ i < n, (m + i, m + n + i) = e := by simp [tails]

private theorem tail_sep (hg : Gadget d n es m E) (i j : ℕ) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (h₁ : (i, j) ∉ es) (h₂ : (j, i) ∉ es) :
    ∃ g, Gentle (E ++ tails m n) g ∧ g (m + n + i) + (d + 2) < g (m + n + j) := by
  obtain ⟨f, hf, hsep⟩ := hg.sep i hi j hj hij h₁ h₂
  let g (x : ℕ) := if x < m + n then f x + 1
    else f (x - n) + (if x = m + n + i then 0 else 2)
  have old (x) (hx : x < m + n) : g x = f x + 1 := by simp [g, hx]
  have new (k) : g (m + n + k) = f (m + k) + (if k = i then 0 else 2) := by
    simp [g, show m + n + k - n = m + k by omega]
  refine ⟨g, fun e he => ?_, by rw [new, new]; simp [hij.symm]; omega⟩
  rcases List.mem_append.mp he with h | h
  · obtain ⟨hu, hv, -⟩ := hg.wf.2 e h
    have := hf e h
    unfold Close at *
    rw [old _ hu, old _ hv]
    omega
  · obtain ⟨k, hk, rfl⟩ := mem_tails.mp h
    simp only [Close, old _ (Nat.add_lt_add_left hk m), new]
    split <;> omega

private theorem tail_gadget (hg : Gadget d n es m E) (hs : Simple n es) :
    Gadget (d + 2) n es (m + n) (E ++ tails m n) := by
  have wf : Simple (m + n + n) (E ++ tails m n) := by
    apply simple_left hg.wf
    · exact List.nodup_range.map (by intro a b h; simpa using h)
    · intro e he
      obtain ⟨i, hi, rfl⟩ := mem_tails.mp he
      dsimp
      omega
  have old (f) (hf : Gentle (E ++ tails m n) f) : Gentle E f :=
    fun e he => hf e (List.mem_append_left _ he)
  have step (f) (hf : Gentle (E ++ tails m n) f) (i : ℕ) (hi : i < n) :
      Close f (m + i) (m + n + i) 1 :=
    hf _ (List.mem_append_right _ (mem_tails.mpr ⟨i, hi, rfl⟩))
  have near (f) (hf : Gentle (E ++ tails m n) f) (x) (hx : x < m + n + n) :
      ∃ y < m + n, Close f y x 1 := by
    by_cases h : x < m + n
    · exact ⟨x, h, by simp [Close]⟩
    obtain ⟨i, hi, rfl⟩ : ∃ i < n, x = m + n + i := ⟨x - (m + n), by omega, by omega⟩
    exact ⟨_, by omega, step f hf i hi⟩
  have aux (f) (hf : Gentle (E ++ tails m n) f) (x) (hx : x < m + n)
      (y) (hy : y < m + n + n) : Close f x y (d + 2) := by
    obtain ⟨z, hz, hzy⟩ := near f hf y hy
    have := hg.diam f (old f hf) x hx z hz
    unfold Close at *
    omega
  refine ⟨wf, ?_, aux, ?_, fun i hi j hj => tail_sep hg i j hi hj⟩
  · intro f hf x hx y hy
    obtain ⟨z, hz, hzx⟩ := near f hf x hx
    have := aux f hf z hz y hy
    unfold Close at *
    omega
  · intro f hf e he
    have h₁ := step f hf e.1 (hs.2 e he).1
    have h₂ := step f hf e.2 (hs.2 e he).2.1
    have := hg.edge f (old f hf) e he
    unfold Close at *
    omega

private theorem extend (h : Builds d) : Builds (d + 2) := by
  obtain ⟨g, hp, hg⟩ := h
  refine ⟨fun x => ((g x).1 + x.1.length, (g x).2 ++ tails (g x).1 x.1.length), ?_,
    fun x hs => tail_gadget (hg x hs) hs⟩
  have hm := hp.comp PolyRaw.fst
  refine (hm.natAdd polyN).pair ((hp.comp PolyRaw.snd).append ?_)
  apply PolyRaw.listMap (f := fun x i => ((g x).1 + i, (g x).1 + x.1.length + i)) polyIndices
  exact ((PolyRaw.fst.comp hm).natAdd PolyRaw.snd).pair
    ((PolyRaw.fst.comp (hm.natAdd polyN)).natAdd PolyRaw.snd)

private theorem builds (k : ℕ) : Builds (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => exact buildOne
  | one => exact buildTwo
  | more k ih _ => exact extend ih

/-! ### Distances and color classes -/

private def target (n m : ℕ) (E : Edges) : GraphColoringInstance := (m + n, E, m + 3)

private theorem walk_bound {u v : Fin n} (p : (edgeGraph n E).Walk u v)
    {f : ℕ → ℕ} (hf : Gentle E f) : f v ≤ f u + p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have hstep : f b ≤ f a + 1 := by
      rcases h.2 with he | he
      · exact (hf _ he).2
      · exact (hf _ he).1
    rw [SimpleGraph.Walk.length_cons]
    omega

private theorem short_walk (hw : Simple n E) {u v : Fin n}
    (h : ∀ f, Gentle E f → Close f u v d) :
    ∃ p : (edgeGraph n E).Walk u v, p.length ≤ d := by
  classical
  let G := edgeGraph n E
  let g (a : Fin n) := if G.Reachable u a then G.dist u a else d + 1
  let f (x : ℕ) := if hx : x < n then g ⟨x, hx⟩ else 0
  have hf (a : Fin n) : f a = g a := by simp [f]
  have ge (a b : Fin n) (hab : G.Adj a b) : g b ≤ g a + 1 := by
    by_cases ha : G.Reachable u a
    · simp only [g, ha, ha.trans hab.reachable, ite_true]
      have := hab.diff_dist_adj (u := u)
      omega
    · have hb : ¬ G.Reachable u b := fun hb => ha (hb.trans hab.symm.reachable)
      simp [g, ha, hb]
  have hl : Gentle E f := by
    intro e he
    obtain ⟨ha, hb, hn, -⟩ := hw.2 e he
    have hab : G.Adj ⟨e.1, ha⟩ ⟨e.2, hb⟩ :=
      ⟨fun eq => hn (congrArg Fin.val eq), Or.inl he⟩
    simpa only [Close, f, ha, hb, dite_true] using And.intro (ge _ _ hab.symm) (ge _ _ hab)
  have hv := (h f hl).2
  rw [hf, hf] at hv
  simp only [g, SimpleGraph.Reachable.refl, ite_true, SimpleGraph.dist_self, zero_add] at hv
  split at hv
  · rename_i hr
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    exact ⟨p, hp.le.trans hv⟩
  · omega

private theorem feasible (hg : Gadget d n es m E) (hs : Simple n es) :
    DistanceDChromaticNumberFeasible d (target n m E) ↔ ∃ c, ColProper c es := by
  classical
  change (∃ c : Fin (m + n) → Fin (m + 3), ∀ u v, u ≠ v → c u = c v →
    ∀ p : (edgeGraph (m + n) E).Walk u v, p.IsPath → d < p.length) ↔ _
  constructor
  · rintro ⟨c, hc⟩
    have force (u v : Fin (m + n)) (h : ∀ f, Gentle E f → Close f u v d)
        (eq : c u = c v) : u = v := by
      by_contra hne
      obtain ⟨p, hp⟩ := short_walk hg.wf h
      exact (hc u v hne eq p.bypass p.bypass_isPath).not_ge (p.length_bypass_le_length.trans hp)
    let a (i : Fin m) : Fin (m + n) := ⟨i, by omega⟩
    let t (i : Fin n) : Fin (m + n) := ⟨m + i, by omega⟩
    have reserve (i : Fin m) (v : Fin (m + n)) : c (a i) = c v → a i = v :=
      force _ _ fun f hf => hg.aux f hf i i.isLt v v.isLt
    let r : Fin m ↪ Fin (m + 3) := ⟨c ∘ a, fun i j eq =>
      Fin.ext (congrArg (@Fin.val (m + n)) (reserve i (a j) eq))⟩
    have free (i : Fin n) : c (t i) ∈ (Set.range r)ᶜ := by
      rintro ⟨j, he⟩
      have := congrArg Fin.val (reserve j (t i) he)
      dsimp [a, t] at this
      omega
    have hcard : Fintype.card ↥(Set.range r)ᶜ ≤ Fintype.card (Fin 3) := by
      rw [Fintype.card_compl_set, Fintype.card_range]
      simp
    obtain ⟨paint⟩ := Function.Embedding.nonempty_of_card_le hcard
    let col (i : Fin n) := paint ⟨c (t i), free i⟩
    refine ⟨fun i => if hi : i < n then col ⟨i, hi⟩ else 0, fun e he => ?_⟩
    obtain ⟨hu, hv, hne, -⟩ := hs.2 e he
    simp only [hu, hv, dite_true]
    intro eq
    have heq : c (t ⟨e.1, hu⟩) = c (t ⟨e.2, hv⟩) :=
      congrArg Subtype.val (paint.injective eq)
    have ht := force _ _ (fun f hf => hg.edge f hf e he) heq
    exact hne (Nat.add_left_cancel (congrArg Fin.val ht))
  · rintro ⟨c, hc⟩
    let col (u : Fin (m + n)) : Fin (m + 3) :=
      ⟨if u.val < m then u.val else m + (c (u.val - m)).val, by split <;> omega⟩
    refine ⟨col, fun u v huv he p _ => ?_⟩
    have hval := congrArg Fin.val he
    simp only [col] at hval
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    split at hval <;> split at hval <;> try omega
    have eq : c (u.val - m) = c (v.val - m) := Fin.ext (Nat.add_left_cancel hval)
    obtain ⟨f, hf, hsep⟩ := hg.sep (u.val - m) (by omega) (v.val - m) (by omega) (by omega)
      (fun h => hc _ h eq) (fun h => hc _ h eq.symm)
    rw [Nat.add_sub_of_le (by omega : m ≤ u.val), Nat.add_sub_of_le (by omega : m ≤ v.val)] at hsep
    have := walk_bound p hf
    omega

/-! ### The reduction on bit strings -/

private def pad (x : List Bool) : List Bool := x ++ x ++ [false, false, false]

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyConst)

private theorem preprocessor :
    ∃ P : List Bool → List Bool, IsPolyTime P ∧ ∀ n es,
      P (encodeE n es) = bitEncode (pad (encodeE n es), GraphColoring.Hardness.gad n es) := by
  have hpad : IsPolyTime pad := StreamScan.polyAppend
    (StreamScan.polyAppend PolyRaw.id.isPolyTime PolyRaw.id.isPolyTime) (polyConst _)
  refine ⟨_, polyPack (hpad.comp polyEncode)
    ((GraphColoring.Transducer.isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame),
    fun n es => ?_⟩
  simp only [Function.comp_apply, GraphColoring.Hardness.convF_encodeE,
    GraphColoring.Hardness.target, PolyRaw.encode_pair, afterFrame_delimit, firstFrame_delimit]

private theorem polyTarget {g : Input → ℕ × Edges} (hg : PolyRaw g) :
    PolyRaw (fun x => target x.1.length (g x).1 (g x).2) := by
  have hm := hg.comp PolyRaw.fst
  exact (hm.natAdd (PolyRaw.fst.comp PolyRaw.length)).pair
    ((hg.comp PolyRaw.snd).pair (hm.natAdd (PolyRaw.const 3)))

private theorem correct {g : Input → ℕ × Edges}
    (hg : ∀ x : Input, Simple x.1.length x.2 → Gadget d x.1.length x.2 (g x).1 (g x).2)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let x := (pad (encodeE n es), GraphColoring.Hardness.gad n es)
    col3Dec (encodeE n es) = distanceDChromaticNumberDec d
      (bitEncode (target x.1.length (g x).1 (g x).2)) := by
  intro x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have he : 2 * es.length ≤ (edgeBits es).length := by
    clear hb hr x
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  have hlen : n + 3 * es.length ≤ x.1.length ∧ 3 ≤ x.1.length := by
    simp only [x, pad, List.length_append, encodeE_eq, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  have hw : Simple (n + 3 * es.length) x.2 := GraphColoring.Hardness.wellFormed_target hr
  have hs := hw.mono hlen.1
  have ht : WellFormed (target x.1.length (g x).1 (g x).2) :=
    ⟨(hg x hs).wf, by dsimp [target]; omega, Nat.add_le_add_left hlen.2 _⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    ← GraphColoring.Hardness.colorable_target_iff hb]
  simp only [distanceDChromaticNumberDec, bitDecode_bitEncode, decide_eq_true_eq, ht, true_and,
    feasible (hg x hs) hs]
  exact colorable_iff_exists_colProper fun e h =>
    ⟨(hw.2 e h).1, (hw.2 e h).2.1, (hw.2 e h).2.2.1⟩

/-- **SAT reduces to DISTANCE-d CHROMATIC NUMBER (fixed d ≥ 2).** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1982), NP-completeness column; McCormick (1983).
-/
public theorem satDec_polyManyOneRed_distanceDChromaticNumber (d : ℕ) (_hd : 2 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (distanceDChromaticNumberDec d) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨g, hp, hg⟩ := builds k
  obtain ⟨P, hP, hPe⟩ := preprocessor
  obtain ⟨F, hF, hFe⟩ := polyTarget hp
  refine ⟨F ∘ P ∘ reduceCol, (isPolyTime_reduceCol.comp hP).comp hF, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he, hPe, hFe]
  exact correct hg hb

end MetaMathlibExt.Complexity.NPComplete.DistanceDChromaticNumber
