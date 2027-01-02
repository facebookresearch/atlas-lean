/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BOneEPGRecognitionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BOneEPGRecognitionBOneEPGRecognitionMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to B₁-EPG graph recognition

The reduction `satDec_polyManyOneRed_bOneEPGRecognition` composes the reduction from SAT to
3-colorability in `CSLibExt.Complexity.NPComplete.GraphColoring.Hardness` with a reduction from
3-colorability. The intermediate problem asks, for a list of clauses of three distinct variables,
for a two-valued assignment that is constant on no clause.

The graph of a list of clauses has a root, which is joined to five hubs for each variable, and 35
copies of the following for each clause: a clause vertex and, for each of the three variables of
the clause, an occurrence vertex and a leaf. An occurrence is joined to its clause vertex, to its
leaf and to one hub of its variable.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BOneEPGRecognition

open BkVPGRecognition (BkVPGInstance Graph WellFormed)

/-! ### Representations by shapes -/

private theorem isBOneEPG_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsBOneEPG G ↔ ∃ S : Fin n → Shape, ∀ u v, u ≠ v → (G.Adj u v ↔ Touch (S u) (S v)) := by
  constructor
  · rintro ⟨P, hP, h⟩
    choose S hS using fun v => shape_of_path (hP v).1 (hP v).2
    exact ⟨S, fun u v huv => (h u v huv).trans (shares_iff (hS u) (hS v))⟩
  · rintro ⟨S, h⟩
    choose P hP using fun v => path_of_shape (S v)
    exact ⟨P, fun v => ⟨(hP v).1, (hP v).2.1⟩,
      fun u v huv => (h u v huv).trans (shares_iff (hP u).2.2 (hP v).2.2).symm⟩

private theorem touch_symm {a b : Shape} (h : Touch a b) : Touch b a := by
  simp only [Touch, Overlap] at h ⊢
  omega

-- The arms of `a` and `b` in direction `d` (horizontal for `true`) share a grid edge.
private def Meet (d : Bool) (a b : Shape) : Prop :=
  if d then a.y = b.y ∧ Overlap a.x a.xEnd b.x b.xEnd
  else a.x = b.x ∧ Overlap a.y a.yEnd b.y b.yEnd

-- The arm of `a` in direction `d` lies on that of `b`.
private def Inside (d : Bool) (a b : Shape) : Prop :=
  if d then a.y = b.y ∧ min b.x b.xEnd ≤ min a.x a.xEnd ∧ max a.x a.xEnd ≤ max b.x b.xEnd
  else a.x = b.x ∧ min b.y b.yEnd ≤ min a.y a.yEnd ∧ max a.y a.yEnd ≤ max b.y b.yEnd

private theorem touch_iff_meet {a b : Shape} : Touch a b ↔ ∃ d, Meet d a b := by
  simp [Touch, Meet, or_comm]

private theorem Meet.symm {d : Bool} {a b : Shape} (h : Meet d a b) : Meet d b a := by
  cases d <;> simp only [Meet, Overlap, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

private theorem Inside.meet {d : Bool} {a b c : Shape} (h : Inside d a b) (k : Meet d a c) :
    Meet d b c := by
  cases d <;> simp only [Inside, Meet, Overlap, Bool.false_eq_true, ↓reduceIte] at h k ⊢ <;> omega

-- Of three arms that meet `b` but not each other, one lies on `b`.
private theorem middle {d : Bool} {a₁ a₂ a₃ b : Shape} (h₁ : Meet d a₁ b) (h₂ : Meet d a₂ b)
    (h₃ : Meet d a₃ b) (h₁₂ : ¬Meet d a₁ a₂) (h₁₃ : ¬Meet d a₁ a₃) (h₂₃ : ¬Meet d a₂ a₃) :
    Inside d a₁ b ∨ Inside d a₂ b ∨ Inside d a₃ b := by
  cases d <;> simp only [Inside, Meet, Overlap, Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-! ### The graph of a list of clauses -/

private inductive Vert
  | root
  | hub (X : ℕ)
  | clause (J : ℕ)
  | occ (J i : ℕ)
  | leaf (J i : ℕ)

-- The vertices of the graph with `H` hubs and `M` clause vertices, each clause vertex with three
-- occurrences and their leaves.
private def Vert.Ok (H M : ℕ) : Vert → Prop
  | .root => True
  | .hub X => X < H
  | .clause J => J < M
  | .occ J i => J < M ∧ i < 3
  | .leaf J i => J < M ∧ i < 3

-- The edges, listed from the smaller to the larger number; `x J i` is the hub at position `i`
-- of clause `J`.
private def Edge (x : ℕ → ℕ → ℕ) : Vert → Vert → Prop
  | .root, .hub _ => True
  | .hub X, .occ J i => X = x J i
  | .clause J, .occ J' _ => J = J'
  | .occ J i, .leaf J' i' => J = J' ∧ i = i'
  | _, _ => False

private def Vert.code (H : ℕ) : Vert → ℕ
  | .root => 0
  | .hub X => X + 1
  | .clause J => H + 1 + 7 * J
  | .occ J i => H + 1 + 7 * J + (i + 1)
  | .leaf J i => H + 1 + 7 * J + (i + 4)

private theorem code_lt {H M : ℕ} {a : Vert} (ha : a.Ok H M) : a.code H < H + 1 + 7 * M := by
  cases a <;> simp only [Vert.Ok, Vert.code] at ha ⊢ <;> omega

private theorem code_inj {H M : ℕ} {a c : Vert} (ha : a.Ok H M) (hc : c.Ok H M)
    (h : a.code H = c.code H) : a = c := by
  cases a <;> cases c <;>
    simp only [Vert.Ok, Vert.code, Vert.hub.injEq, Vert.clause.injEq, Vert.occ.injEq,
      Vert.leaf.injEq, reduceCtorEq] at * <;> omega

private theorem exists_code {H M w : ℕ} (hw : w < H + 1 + 7 * M) :
    ∃ a : Vert, a.Ok H M ∧ a.code H = w := by
  by_cases h₀ : w = 0
  · exact ⟨.root, trivial, h₀.symm⟩
  by_cases h₁ : w ≤ H
  · exact ⟨.hub (w - 1), by simp only [Vert.Ok]; omega, by simp only [Vert.code]; omega⟩
  by_cases h₂ : (w - H - 1) % 7 = 0
  · exact ⟨.clause ((w - H - 1) / 7), by simp only [Vert.Ok]; omega,
      by simp only [Vert.code]; omega⟩
  by_cases h₃ : (w - H - 1) % 7 < 4
  · exact ⟨.occ ((w - H - 1) / 7) ((w - H - 1) % 7 - 1), by simp only [Vert.Ok]; omega,
      by simp only [Vert.code]; omega⟩
  · exact ⟨.leaf ((w - H - 1) / 7) ((w - H - 1) % 7 - 4), by simp only [Vert.Ok]; omega,
      by simp only [Vert.code]; omega⟩

-- `S` represents the graph with `H` hubs and `M` clause vertices.
private def Drawing (H M : ℕ) (x : ℕ → ℕ → ℕ) (S : Vert → Shape) : Prop :=
  ∀ a c, a.Ok H M → c.Ok H M → a ≠ c → (Touch (S a) (S c) ↔ Edge x a c ∨ Edge x c a)

private def gadget (H X J i : ℕ) : List (ℕ × ℕ) :=
  [((Vert.hub X).code H, (Vert.occ J i).code H), ((Vert.occ J i).code H, (Vert.leaf J i).code H),
    ((Vert.clause J).code H, (Vert.occ J i).code H)]

-- The clauses `cl` have variables below `h`. Variable `v` has the hubs `5 * v + r` for `r < 5`, and
-- copy `d` of a clause uses the hubs with `r = d / 7`.
private def edges (h : ℕ) (cl : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range (5 * h)).map (fun X => (0, X + 1)) ++ cl.zipIdx.flatMap fun cj =>
    (List.range 35).flatMap fun d => cj.1.zipIdx.flatMap fun vi =>
      gadget (5 * h) (5 * vi.1 + d / 7) (35 * cj.2 + d) vi.2

private def graph (h : ℕ) (cl : List (List ℕ)) : BkVPGInstance :=
  (5 * h + 1 + 7 * (35 * cl.length), edges h cl)

private def entry (cl : List (List ℕ)) (j i : ℕ) : ℕ := (cl.getD j []).getD i 0

-- The hub at position `i` of clause vertex `J`, if clause `j` has the variables `y j i`.
private def spread (y : ℕ → ℕ → ℕ) (J i : ℕ) : ℕ := 5 * y (J / 35) i + J % 35 / 7

-- Every clause has three entries, distinct and below `h`.
private def Valid (h : ℕ) (cl : List (List ℕ)) : Prop :=
  ∀ c ∈ cl, c.length = 3 ∧ (∀ i < 3, c.getD i 0 < h) ∧
    ∀ i < 3, ∀ k < 3, i ≠ k → c.getD i 0 ≠ c.getD k 0

variable {h : ℕ} {cl : List (List ℕ)}

private theorem entry_lt (hg : Valid h cl) {j i : ℕ} (hj : j < cl.length) (hi : i < 3) :
    entry cl j i < h := by
  rw [entry, List.getD_eq_getElem _ _ hj]
  exact (hg _ (List.getElem_mem hj)).2.1 i hi

private theorem entry_ne (hg : Valid h cl) {j i k : ℕ} (hj : j < cl.length) (hi : i < 3)
    (hk : k < 3) (hik : i ≠ k) : entry cl j i ≠ entry cl j k := by
  simp only [entry, List.getD_eq_getElem _ _ hj]
  exact (hg _ (List.getElem_mem hj)).2.2 i hi k hk hik

private theorem spread_lt (hg : Valid h cl) {J i : ℕ} (hJ : J < 35 * cl.length) (hi : i < 3) :
    spread (entry cl) J i < 5 * h := by
  have := entry_lt hg (j := J / 35) (by omega) hi
  unfold spread
  omega

private theorem mem_edges (hg : Valid h cl) {e : ℕ × ℕ} :
    e ∈ edges h cl ↔ (∃ X < 5 * h, e = (Vert.root.code (5 * h), (Vert.hub X).code (5 * h))) ∨
      ∃ J < 35 * cl.length, ∃ i < 3, e ∈ gadget (5 * h) (spread (entry cl) J i) J i := by
  simp only [edges, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, Prod.exists,
    List.mk_mem_zipIdx_iff_getElem?]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, hX, rfl⟩
  · rintro ⟨c, j, hc, d, hd, v, i, hv, he⟩
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hc
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    have h₃ := (hg _ (List.getElem_mem hj)).1
    refine ⟨35 * j + d, by omega, i, by omega, ?_⟩
    rwa [spread, show (35 * j + d) / 35 = j by omega, show (35 * j + d) % 35 = d by omega, entry,
      List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
  · rintro ⟨J, hJ, i, hi, he⟩
    have hj : J / 35 < cl.length := by omega
    have hi' : i < cl[J / 35].length := by rwa [(hg _ (List.getElem_mem hj)).1]
    refine ⟨cl[J / 35], J / 35, List.getElem?_eq_getElem hj, J % 35, by omega, cl[J / 35][i], i,
      List.getElem?_eq_getElem hi', ?_⟩
    rwa [Nat.div_add_mod, ← List.getD_eq_getElem _ 0 hi', ← List.getD_eq_getElem _ [] hj]

private theorem edge_iff (hg : Valid h cl) {a c : Vert} (ha : a.Ok (5 * h) (35 * cl.length))
    (hc : c.Ok (5 * h) (35 * cl.length)) :
    (a.code (5 * h), c.code (5 * h)) ∈ edges h cl ↔ Edge (spread (entry cl)) a c := by
  rw [mem_edges hg]
  constructor
  · rintro (⟨X, hX, e⟩ | ⟨J, hJ, i, hi, e⟩)
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
      rw [code_inj ha (c := .root) trivial h₁, code_inj hc (c := .hub X) hX h₂]
      trivial
    · simp only [gadget, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at e
      rcases e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [code_inj ha (c := .hub _) (spread_lt hg hJ hi) h₁,
          code_inj hc (c := .occ J i) ⟨hJ, hi⟩ h₂]
        rfl
      · rw [code_inj ha (c := .occ J i) ⟨hJ, hi⟩ h₁, code_inj hc (c := .leaf J i) ⟨hJ, hi⟩ h₂]
        exact ⟨rfl, rfl⟩
      · rw [code_inj ha (c := .clause J) hJ h₁, code_inj hc (c := .occ J i) ⟨hJ, hi⟩ h₂]
        rfl
  · intro he
    cases a <;> cases c <;> simp only [Edge] at he
    case root.hub X => exact .inl ⟨X, hc, rfl⟩
    case hub.occ X J i => exact .inr ⟨J, hc.1, i, hc.2, by simp [gadget, he]⟩
    case clause.occ J J' i => exact .inr ⟨J', hc.1, i, hc.2, by simp [gadget, he]⟩
    case occ.leaf J i J' i' => exact .inr ⟨J', hc.1, i', hc.2, by simp [gadget, he]⟩

private theorem edges_lt (hg : Valid h cl) {e : ℕ × ℕ} (he : e ∈ edges h cl) :
    e.1 < e.2 ∧ e.2 < 5 * h + 1 + 7 * (35 * cl.length) := by
  rcases (mem_edges hg).mp he with ⟨X, hX, rfl⟩ | ⟨J, hJ, i, hi, he⟩
  · simp only [Vert.code]
    omega
  · have := spread_lt hg hJ hi
    simp only [gadget, Vert.code, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> dsimp only <;> omega

private theorem gadget_index {H X J i : ℕ} (hi : i < 3) {e : ℕ × ℕ} (he : e ∈ gadget H X J i) :
    (e.2 - H - 1) / 7 = J ∧ ((e.2 - H - 1) % 7 - 1) % 3 = i := by
  simp only [gadget, Vert.code, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> dsimp only <;> omega

-- A flat map has no duplicates if a function `k` of the output recovers the index `g`.
private theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β} (g : α → ℕ) (k : β → ℕ)
    (hl : (l.map g).Nodup) (hf : ∀ a ∈ l, (f a).Nodup) (hk : ∀ a ∈ l, ∀ b ∈ f a, k b = g a) :
    (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨hf, (List.pairwise_map.mp hl).imp_of_mem fun ha hb hab =>
    List.disjoint_left.mpr fun x hx hy => hab ((hk _ ha x hx).symm.trans (hk _ hb x hy))⟩

private theorem nodup_edges (hg : Valid h cl) : (edges h cl).Nodup := by
  have indices {α : Type} (l : List α) : (l.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have lt {c : List ℕ} {v i : ℕ} (hc : c ∈ cl) (hv : (v, i) ∈ c.zipIdx) : v < h ∧ i < 3 := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hv)
    have hi₃ : i < 3 := (hg c hc).1 ▸ hi
    exact ⟨List.getD_eq_getElem c 0 hi ▸ (hg c hc).2.1 i hi₃, hi₃⟩
  have index {c : List ℕ} {j d : ℕ} (hc : c ∈ cl) (hd : d < 35) {e : ℕ × ℕ}
      (he : e ∈ c.zipIdx.flatMap fun vi =>
        gadget (5 * h) (5 * vi.1 + d / 7) (35 * j + d) vi.2) :
      (e.2 - 5 * h - 1) / 7 / 35 = j ∧ (e.2 - 5 * h - 1) / 7 % 35 = d := by
    obtain ⟨⟨v, i⟩, hv, he⟩ := List.mem_flatMap.mp he
    have := (gadget_index (lt hc hv).2 he).1
    omega
  refine List.Nodup.append (List.nodup_range.map fun X Y hXY => by simpa using hXY) ?_ ?_
  · refine nodup_flatMap Prod.snd (fun e => (e.2 - 5 * h - 1) / 7 / 35) (indices _) ?_ ?_
    · rintro ⟨c, j⟩ hc
      have hc := List.fst_mem_of_mem_zipIdx hc
      refine nodup_flatMap id (fun e => (e.2 - 5 * h - 1) / 7 % 35)
        (by simpa using List.nodup_range) (fun d hd => ?_)
        fun d hd e he => (index hc (List.mem_range.mp hd) he).2
      refine nodup_flatMap Prod.snd (fun e => ((e.2 - 5 * h - 1) % 7 - 1) % 3) (indices _) ?_
        fun vi hv e he => (gadget_index (lt hc hv).2 he).2
      rintro ⟨v, i⟩ hv
      have := (lt hc hv).1
      have := List.mem_range.mp hd
      simp only [gadget, Vert.code, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, not_or, List.nodup_nil, not_false_eq_true, and_true]
      omega
    · rintro ⟨c, j⟩ hc e he
      obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp he
      exact (index (List.fst_mem_of_mem_zipIdx hc) (List.mem_range.mp hd) he).1
  · refine List.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp he
    have hX := List.mem_range.mp hX
    simp only [List.mem_flatMap, gadget, Vert.code, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at he'
    obtain ⟨_, _, _, _, _, _, he'⟩ := he'
    omega

private theorem wellFormed_graph (hg : Valid h cl) : WellFormed (graph h cl) := by
  refine ⟨nodup_edges hg, fun e he => ?_⟩
  obtain ⟨h₁, h₂⟩ := edges_lt hg he
  refine ⟨h₁.trans h₂, h₂, h₁.ne, fun hr => ?_⟩
  exact h₁.not_gt (edges_lt hg hr).1

private theorem feasible_iff_drawing (hg : Valid h cl) : BOneEPGRecognitionFeasible (graph h cl) ↔
    ∃ S, Drawing (5 * h) (35 * cl.length) (spread (entry cl)) S := by
  have adj {a c : Vert} (ha : a.Ok (5 * h) (35 * cl.length)) (hc : c.Ok (5 * h) (35 * cl.length))
      (hne : a ≠ c) (u v : Fin (graph h cl).1) (hu : u.val = a.code (5 * h))
      (hv : v.val = c.code (5 * h)) : (Graph (graph h cl)).Adj u v ↔
        Edge (spread (entry cl)) a c ∨ Edge (spread (entry cl)) c a := by
    have huv : u ≠ v := fun e => hne (code_inj ha hc (by rw [← hu, ← hv, e]))
    rw [← edge_iff hg ha hc, ← edge_iff hg hc ha, ← hu, ← hv]
    exact (SimpleGraph.fromRel_adj _ _ _).trans (and_iff_right huv)
  rw [BOneEPGRecognitionFeasible, isBOneEPG_iff]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨fun a => if ha : a.code (5 * h) < (graph h cl).1 then S ⟨_, ha⟩ else ⟨0, 0, 0, 0⟩,
      fun a c ha hc hne => ?_⟩
    have la : a.code (5 * h) < (graph h cl).1 := code_lt ha
    have lc : c.code (5 * h) < (graph h cl).1 := code_lt hc
    simp only [la, lc, ↓reduceDIte]
    rw [← hS _ _ fun e => hne (code_inj ha hc (congrArg Fin.val e))]
    exact adj ha hc hne _ _ rfl rfl
  · rintro ⟨S, hS⟩
    choose f hf hcode using fun u : Fin (graph h cl).1 => exists_code (H := 5 * h) u.isLt
    refine ⟨fun u => S (f u), fun u v huv => ?_⟩
    have hne : f u ≠ f v := fun e => huv (Fin.ext (by rw [← hcode, ← hcode, e]))
    rw [hS _ _ (hf u) (hf v) hne]
    exact adj (hf u) (hf v) hne _ _ (hcode u).symm (hcode v).symm

-- The assignment `b` is not constant on `f 0`, `f 1`, `f 2`.
private def Mixed (b : ℕ → Bool) (f : ℕ → ℕ) : Prop := ¬(b (f 0) = b (f 1) ∧ b (f 0) = b (f 2))

/-! ### From a representation to an assignment -/

private theorem assignment_of_drawing {m : ℕ} {y : ℕ → ℕ → ℕ} {S : Vert → Shape}
    (hy : ∀ j < m, ∀ i < 3, y j i < h) (hS : Drawing (5 * h) (35 * m) (spread y) S) :
    ∃ b : ℕ → Bool, ∀ j < m, Mixed b (y j) := by
  have meet (a c : Vert) (ha : a.Ok (5 * h) (35 * m)) (hc : c.Ok (5 * h) (35 * m)) (hne : a ≠ c)
      (he : Edge (spread y) a c ∨ Edge (spread y) c a) : ∃ d, Meet d (S a) (S c) :=
    touch_iff_meet.mp ((hS a c ha hc hne).mpr he)
  have apart (a c : Vert) (ha : a.Ok (5 * h) (35 * m)) (hc : c.Ok (5 * h) (35 * m)) (hne : a ≠ c)
      (he : ¬(Edge (spread y) a c ∨ Edge (spread y) c a)) (d : Bool) : ¬Meet d (S a) (S c) :=
    fun hm => he ((hS a c ha hc hne).mp (touch_iff_meet.mpr ⟨d, hm⟩))
  have hub {Y : ℕ} (hY : Y < h) (r : Fin 5) : (Vert.hub (5 * Y + r)).Ok (5 * h) (35 * m) := by
    simp only [Vert.Ok]
    omega
  -- in each direction at most two hubs do not lie on the root, so one copy has none of these
  obtain ⟨r, hr⟩ : ∃ r : Fin 5, ∀ Y < h, ∃ d, Inside d (S (.hub (5 * Y + r))) (S .root) := by
    by_contra! hbad
    choose Y hY hn using hbad
    choose d hd using fun r : Fin 5 =>
      meet (.hub (5 * Y r + r)) .root (hub (hY r) r) trivial (by simp) (.inr trivial)
    have pigeon : ∀ f : Fin 5 → Bool, ∃ r s t : Fin 5, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
        f r = f s ∧ f r = f t := by decide
    obtain ⟨r, s, t, hrs, hrt, hst, es, et⟩ := pigeon d
    have gap (a c : Fin 5) (hac : a ≠ c) :
        ¬Meet (d r) (S (.hub (5 * Y a + a))) (S (.hub (5 * Y c + c))) :=
      apart _ _ (hub (hY a) a) (hub (hY c) c) (by simp only [ne_eq, Vert.hub.injEq]; omega)
        (by simp [Edge]) _
    rcases middle (hd r) (es ▸ hd s) (et ▸ hd t) (gap _ _ hrs) (gap _ _ hrt) (gap _ _ hst) with
      hi | hi | hi
    exacts [hn _ _ hi, hn _ _ hi, hn _ _ hi]
  choose! b hb using hr
  refine ⟨b, fun j hj ⟨e₁, e₂⟩ => ?_⟩
  obtain ⟨β, hβ⟩ : ∃ β, ∀ i : Fin 3, Inside β (S (.hub (5 * y j i + r))) (S .root) := by
    refine ⟨b (y j 0), fun i => ?_⟩
    have hi : b (y j i) = b (y j 0) := by
      fin_cases i
      exacts [rfl, e₁.symm, e₂.symm]
    exact hi ▸ hb _ (hy j hj i i.isLt)
  -- the copies of clause `j` at copy `r` of the hubs
  let J (s : Fin 7) := 35 * j + 7 * r + s
  have hJ (s : Fin 7) : J s < 35 * m := by simp only [J]; omega
  have hx (s : Fin 7) (i : ℕ) : 5 * y j i + r = spread y (J s) i := by
    rw [spread, show J s / 35 = j by simp only [J]; omega,
      show J s % 35 / 7 = r by simp only [J]; omega]
  have hhub (i : Fin 3) := hub (hy j hj i i.isLt) r
  have hocc (s : Fin 7) (i : Fin 3) :
      Meet (!β) (S (.occ (J s) i)) (S (.hub (5 * y j i + r))) := by
    obtain ⟨d, hd⟩ := meet (.occ (J s) i) (.hub (5 * y j i + r)) ⟨hJ s, i.isLt⟩ (hhub i) (by simp)
      (.inr (hx s i))
    rcases Bool.eq_or_eq_not d β with rfl | rfl
    · exact (apart .root (.occ (J s) i) trivial ⟨hJ s, i.isLt⟩ (by simp) (by simp [Edge]) _
        ((hβ i).meet hd.symm)).elim
    · exact hd
  -- at each hub at most two occurrences do not lie on the hub, so one copy has none of these
  obtain ⟨s, hs⟩ : ∃ s : Fin 7, ∀ i : Fin 3,
      Inside (!β) (S (.occ (J s) i)) (S (.hub (5 * y j i + r))) := by
    by_contra! hbad
    choose i hi using hbad
    obtain ⟨k, -, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := Finset.univ) (t := Finset.univ) (f := i) (n := 2) (by simp) (by simp)
    obtain ⟨s, hs, t, ht, u, hu, hst, hsu, htu⟩ := Finset.two_lt_card.mp hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ht hu
    have gap (s t : Fin 7) (hst : s ≠ t) :
        ¬Meet (!β) (S (.occ (J s) k)) (S (.occ (J t) k)) :=
      apart (.occ (J s) k) (.occ (J t) k) ⟨hJ s, k.isLt⟩ ⟨hJ t, k.isLt⟩
        (by simp only [ne_eq, Vert.occ.injEq, J]; omega) (by simp [Edge]) _
    rcases middle (hocc s k) (hocc t k) (hocc u k) (gap _ _ hst) (gap _ _ hsu) (gap _ _ htu) with
      h | h | h
    exacts [hi s (hs ▸ h), hi t (ht ▸ h), hi u (hu ▸ h)]
  -- so the clause vertex and the leaf meet every occurrence in the other direction
  have free (i : Fin 3) (a : Vert) (ha : a.Ok (5 * h) (35 * m)) (hne : .occ (J s) i ≠ a)
      (he : Edge (spread y) (.occ (J s) i) a ∨ Edge (spread y) a (.occ (J s) i))
      (hne' : .hub (5 * y j i + r) ≠ a) (he' : ¬(Edge (spread y) (.hub (5 * y j i + r)) a ∨
        Edge (spread y) a (.hub (5 * y j i + r)))) : Meet β (S (.occ (J s) i)) (S a) := by
    obtain ⟨d, hd⟩ := meet (.occ (J s) i) a ⟨hJ s, i.isLt⟩ ha hne he
    rcases Bool.eq_or_eq_not d β with rfl | rfl
    · exact hd
    · exact (apart _ a (hhub i) ha hne' he' _ ((hs i).meet hd)).elim
  have hclause (i : Fin 3) : Meet β (S (.occ (J s) i)) (S (.clause (J s))) :=
    free i _ (hJ s) (by simp) (.inr rfl) (by simp) (by simp [Edge])
  have hleaf (i : Fin 3) : Meet β (S (.occ (J s) i)) (S (.leaf (J s) i)) :=
    free i _ ⟨hJ s, i.isLt⟩ (by simp) (.inl ⟨rfl, rfl⟩) (by simp) (by simp [Edge])
  have gap (i k : Fin 3) (hik : i ≠ k) : ¬Meet β (S (.occ (J s) i)) (S (.occ (J s) k)) :=
    apart (.occ (J s) i) (.occ (J s) k) ⟨hJ s, i.isLt⟩ ⟨hJ s, k.isLt⟩
      (by simp only [ne_eq, Vert.occ.injEq]; omega) (by simp [Edge]) _
  have bad (i : Fin 3) (hi : Inside β (S (.occ (J s) i)) (S (.clause (J s)))) : False :=
    apart (.clause (J s)) (.leaf (J s) i) (hJ s) ⟨hJ s, i.isLt⟩ (by simp) (by simp [Edge]) _
      (hi.meet (hleaf i))
  rcases middle (hclause 0) (hclause 1) (hclause 2) (gap _ _ (by decide)) (gap _ _ (by decide))
    (gap _ _ (by decide)) with hi | hi | hi
  exacts [bad 0 hi, bad 1 hi, bad 2 hi]

/-! ### From an assignment to a representation -/

section Drawing

-- The shape with corner `(u, v)` and arms to `(u', v)` and `(u, v')`, reflected in the diagonal
-- if `τ` is false.
private def turned (τ : Bool) (u v u' v' : ℕ) : Shape :=
  if τ then ⟨u, v, u', v'⟩ else ⟨v, u, v', u'⟩

-- The coordinate of the arm of hub `X` that carries its occurrences.
private def pos (X : ℕ) : ℕ := 4 * X + 4

-- Both coordinates of the corner of clause vertex `J`; they exceed the positions of all hubs.
private def lane (H J : ℕ) : ℕ := 4 * H + 3 * J + 4

variable (b : ℕ → Bool) (H M : ℕ) (x : ℕ → ℕ → ℕ)

-- The least position of a hub with value `τ` in clause `J`, or a bound if there is none.
private def least (τ : Bool) (J : ℕ) : ℕ :=
  min (if b (x J 0) = τ then pos (x J 0) else 4 * H + 4)
    (min (if b (x J 1) = τ then pos (x J 1) else 4 * H + 4)
      (if b (x J 2) = τ then pos (x J 2) else 4 * H + 4))

-- A representation of the graph. The arm of a hub along the root is horizontal if `b` is true.
private def place : Vert → Shape
  | .root => ⟨0, 0, 4 * H + 3 * M + 8, 4 * H + 3 * M + 8⟩
  | .hub X => turned (b X) (pos X) 0 (pos X + 1) (4 * H + 3 * M + 8)
  | .clause J => ⟨lane H J, lane H J, least b H x true J - 2, least b H x false J - 2⟩
  | .occ J i =>
      if pos (x J i) = least b H x (b (x J i)) J then
        turned (b (x J i)) (pos (x J i)) (lane H J) (pos (x J i) - 3) (lane H J - 1)
      else turned (b (x J i)) (pos (x J i)) (lane H J) (lane H J + 1) (lane H J + 1)
  | .leaf J i =>
      if pos (x J i) = least b H x (b (x J i)) J then
        turned (b (x J i)) (pos (x J i) - 3) (lane H J) (pos (x J i) - 2) (lane H J)
      else turned (b (x J i)) (lane H J) (lane H J) (lane H J + 1) (lane H J)

private theorem place_occ (J i : ℕ) : ∃ u v,
    place b H M x (.occ J i) = turned (b (x J i)) (pos (x J i)) (lane H J) u v ∧
      (pos (x J i) = least b H x (b (x J i)) J ∧ u = pos (x J i) - 3 ∧ v = lane H J - 1 ∨
        pos (x J i) ≠ least b H x (b (x J i)) J ∧ u = lane H J + 1 ∧ v = lane H J + 1) := by
  simp only [place]
  split <;> exact ⟨_, _, rfl, by tauto⟩

private theorem place_leaf (J i : ℕ) : ∃ u v,
    place b H M x (.leaf J i) = turned (b (x J i)) u (lane H J) v (lane H J) ∧
      (pos (x J i) = least b H x (b (x J i)) J ∧ u = pos (x J i) - 3 ∧ v = pos (x J i) - 2 ∨
        pos (x J i) ≠ least b H x (b (x J i)) J ∧ u = lane H J ∧ v = lane H J + 1) := by
  simp only [place]
  split <;> exact ⟨_, _, rfl, by tauto⟩

private theorem least_le (J : ℕ) {i : ℕ} (hi : i < 3) :
    least b H x (b (x J i)) J ≤ pos (x J i) := by
  unfold least
  interval_cases i <;> simp

variable {b H M x}

private theorem least_or {J i k : ℕ} (hi : i < 3) (hk : k < 3) (hik : i ≠ k)
    (hlt : ∀ i < 3, x J i < H) (hd : ∀ i < 3, ∀ k < 3, i ≠ k → x J i ≠ x J k)
    (hn : Mixed b (x J)) (hb : b (x J i) = b (x J k)) :
    pos (x J i) ≠ pos (x J k) ∧ (pos (x J i) = least b H x (b (x J i)) J ∨
      pos (x J k) = least b H x (b (x J i)) J) := by
  have h₀ := hlt 0 (by decide)
  have h₁ := hlt 1 (by decide)
  have h₂ := hlt 2 (by decide)
  have d₀₁ := hd 0 (by decide) 1 (by decide) (by decide)
  have d₀₂ := hd 0 (by decide) 2 (by decide) (by decide)
  have d₁₂ := hd 1 (by decide) 2 (by decide) (by decide)
  unfold Mixed at hn
  unfold least pos
  interval_cases i <;> interval_cases k <;> grind

-- What the shapes of the occurrence and the leaf at position `i` of clause `J` have in common.
private def Piece (b : ℕ → Bool) (H : ℕ) (x : ℕ → ℕ → ℕ) (J i : ℕ) (s : Shape) : Prop :=
  ∃ u u' w, s = turned (b (x J i)) u (lane H J) u' w ∧ (u = pos (x J i) ∨ w = lane H J) ∧
    (pos (x J i) = least b H x (b (x J i)) J ∧ pos (x J i) ≤ u + 3 ∧ pos (x J i) ≤ u' + 3 ∧
        u ≤ pos (x J i) ∧ u' ≤ pos (x J i) ∧ w ≤ lane H J ∧ lane H J ≤ w + 1 ∨
      pos (x J i) ≠ least b H x (b (x J i)) J ∧ pos (x J i) ≤ u ∧ pos (x J i) ≤ u' ∧
        u ≤ lane H J + 1 ∧ u' ≤ lane H J + 1 ∧ lane H J ≤ w ∧ w ≤ lane H J + 1)

private theorem piece_occ {J i : ℕ} (hx : x J i < H) :
    Piece b H x J i (place b H M x (.occ J i)) := by
  obtain ⟨u, v, e, h⟩ := place_occ b H M x J i
  refine ⟨_, _, _, e, .inl rfl, ?_⟩
  simp only [pos, lane] at h ⊢
  omega

private theorem piece_leaf {J i : ℕ} (hx : x J i < H) :
    Piece b H x J i (place b H M x (.leaf J i)) := by
  obtain ⟨u, v, e, h⟩ := place_leaf b H M x J i
  refine ⟨_, _, _, e, .inr rfl, ?_⟩
  simp only [pos, lane] at h ⊢
  omega

-- Pieces at different positions share no grid edge.
private theorem piece_apart {J i K k : ℕ} {s t : Shape} (hi : i < 3) (hk : k < 3)
    (hlt : ∀ i < 3, x J i < H) (hlt' : x K k < H)
    (hd : ∀ i < 3, ∀ k < 3, i ≠ k → x J i ≠ x J k)
    (hn : Mixed b (x J)) (hne : ¬(J = K ∧ i = k))
    (hs : Piece b H x J i s) (ht : Piece b H x K k t) : ¬Touch s t := by
  obtain ⟨u, u', w, rfl, h₁, h₂⟩ := hs
  obtain ⟨v, v', z, rfl, h₃, h₄⟩ := ht
  have := hlt i hi
  by_cases hb : b (x J i) = b (x K k)
  · by_cases hJK : J = K
    · subst hJK
      have hf := least_or hi hk (by tauto) hlt hd hn hb
      have hl := least_le b H x J hi
      have hl' := least_le b H x J hk
      rw [← hb] at h₄ hl' ⊢
      simp only [lane, pos] at *
      cases b (x J i) <;> simp only [turned, Touch, Overlap, Bool.false_eq_true, ↓reduceIte] <;>
        omega
    · rw [← hb] at h₄ ⊢
      simp only [lane, pos] at *
      cases b (x J i) <;> simp only [turned, Touch, Overlap, Bool.false_eq_true, ↓reduceIte] <;>
        omega
  · simp only [lane, pos] at *
    cases e₁ : b (x J i) <;> cases e₂ : b (x K k) <;>
      first
        | exact (hb (e₁.trans e₂.symm)).elim
        | simp only [turned, Touch, Overlap, Bool.false_eq_true, ↓reduceIte]; omega

private theorem touch_of_edge (hlt : ∀ J < M, ∀ i < 3, x J i < H) {a c : Vert} (ha : a.Ok H M)
    (hc : c.Ok H M) (he : Edge x a c) : Touch (place b H M x a) (place b H M x c) := by
  cases a <;> cases c <;> simp only [Edge] at he
  case root.hub X =>
    simp only [Vert.Ok] at hc
    simp only [place, pos]
    cases b X <;>
      simp only [turned, Touch, Overlap, Bool.false_eq_true, ↓reduceIte, true_and] <;> omega
  case hub.occ X J i =>
    subst he
    have hJ := hc.1
    have := hlt J hJ i hc.2
    obtain ⟨u, v, e, h⟩ := place_occ b H M x J i
    rw [e]
    simp only [place, lane, pos] at h ⊢
    cases b (x J i) <;>
      simp only [turned, Touch, Overlap, Bool.false_eq_true, ↓reduceIte, true_and] <;> omega
  case clause.occ J J' i =>
    subst he
    have := hlt J ha i hc.2
    have hl := least_le b H x J hc.2
    obtain ⟨u, v, e, h⟩ := place_occ b H M x J i
    rw [e]
    simp only [place, lane, pos] at h hl ⊢
    cases hb : b (x J i) <;> simp only [hb] at h hl <;>
      simp only [turned, Touch, Overlap, Bool.false_eq_true, ↓reduceIte, true_and] <;> omega
  case occ.leaf J i J' i' =>
    obtain ⟨rfl, rfl⟩ := he
    have := hlt J ha.1 i ha.2
    obtain ⟨u, v, e, h⟩ := place_occ b H M x J i
    obtain ⟨u', v', e', h'⟩ := place_leaf b H M x J i
    rw [e, e']
    simp only [lane, pos] at h h' ⊢
    cases b (x J i) <;>
      simp only [turned, Touch, Overlap, Bool.false_eq_true, ↓reduceIte, true_and] <;> omega

private def Vert.rank : Vert → ℕ
  | .root => 0
  | .hub _ => 1
  | .clause _ => 2
  | .occ _ _ => 3
  | .leaf _ _ => 4

private theorem edge_of_touch (hlt : ∀ J < M, ∀ i < 3, x J i < H)
    (hd : ∀ J < M, ∀ i < 3, ∀ k < 3, i ≠ k → x J i ≠ x J k)
    (hn : ∀ J < M, Mixed b (x J)) {a c : Vert}
    (ha : a.Ok H M) (hc : c.Ok H M) (hne : a ≠ c) (hr : a.rank ≤ c.rank)
    (ht : Touch (place b H M x a) (place b H M x c)) : Edge x a c := by
  have root (J i : ℕ) {s : Shape} (hs : Piece b H x J i s) :
      ¬Touch (place b H M x .root) s := by
    obtain ⟨u, u', w, rfl, h₁, h₂⟩ := hs
    simp only [place, lane, pos] at h₁ h₂ ⊢
    cases b (x J i) <;> simp only [turned, Touch, Bool.false_eq_true, ↓reduceIte] <;> omega
  by_contra he
  revert ht
  cases a <;> cases c <;>
    simp only [Vert.Ok, Edge, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true,
      Vert.hub.injEq, Vert.clause.injEq, Vert.occ.injEq, Vert.leaf.injEq, Vert.rank,
      Nat.reduceLeDiff] at ha hc hne hr he
  case root.clause => simp only [place, lane, Touch]; omega
  case root.occ J i => exact root J i (piece_occ (hlt J hc.1 i hc.2))
  case root.leaf J i => exact root J i (piece_leaf (hlt J hc.1 i hc.2))
  case hub.hub X Y =>
    simp only [place, pos]
    cases b X <;> cases b Y <;>
      simp only [turned, Touch, Overlap, Bool.false_eq_true, ↓reduceIte] <;> omega
  case hub.clause X J =>
    simp only [place, lane, pos]
    cases b X <;> simp only [turned, Touch, Bool.false_eq_true, ↓reduceIte] <;> omega
  case hub.occ X J i =>
    have := hlt J hc.1 i hc.2
    obtain ⟨u, v, e, h⟩ := place_occ b H M x J i
    rw [e]
    simp only [place, lane, pos] at h ⊢
    cases b (x J i) <;> cases b X <;>
      simp only [turned, Touch, Bool.false_eq_true, ↓reduceIte] <;> omega
  case hub.leaf X J i =>
    have := hlt J hc.1 i hc.2
    obtain ⟨u, v, e, h⟩ := place_leaf b H M x J i
    rw [e]
    simp only [place, lane, pos] at h ⊢
    cases b (x J i) <;> cases b X <;>
      simp only [turned, Touch, Overlap, Bool.false_eq_true, ↓reduceIte] <;> omega
  case clause.clause J K => simp only [place, lane, Touch]; omega
  case clause.occ J K i =>
    have := hlt K hc.1 i hc.2
    obtain ⟨u, v, e, h⟩ := place_occ b H M x K i
    rw [e]
    simp only [place, lane, pos] at h ⊢
    cases b (x K i) <;> simp only [turned, Touch, Bool.false_eq_true, ↓reduceIte] <;> omega
  case clause.leaf J K i =>
    have := hlt K hc.1 i hc.2
    obtain ⟨u, v, e, h⟩ := place_leaf b H M x K i
    rw [e]
    by_cases hJK : J = K
    · subst hJK
      have hl := least_le b H x J hc.2
      simp only [place, lane, pos] at h hl ⊢
      cases hb : b (x J i) <;> simp only [hb] at h hl <;>
        simp only [turned, Touch, Overlap, Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp only [place, lane, pos] at h ⊢
      cases b (x K i) <;> simp only [turned, Touch, Overlap, Bool.false_eq_true, ↓reduceIte] <;>
        omega
  case occ.occ J i K k =>
    exact piece_apart ha.2 hc.2 (hlt J ha.1) (hlt K hc.1 k hc.2) (hd J ha.1) (hn J ha.1) hne
      (piece_occ (hlt J ha.1 i ha.2)) (piece_occ (hlt K hc.1 k hc.2))
  case occ.leaf J i K k =>
    exact piece_apart ha.2 hc.2 (hlt J ha.1) (hlt K hc.1 k hc.2) (hd J ha.1) (hn J ha.1) he
      (piece_occ (hlt J ha.1 i ha.2)) (piece_leaf (hlt K hc.1 k hc.2))
  case leaf.leaf J i K k =>
    exact piece_apart ha.2 hc.2 (hlt J ha.1) (hlt K hc.1 k hc.2) (hd J ha.1) (hn J ha.1) hne
      (piece_leaf (hlt J ha.1 i ha.2)) (piece_leaf (hlt K hc.1 k hc.2))

private theorem drawing_of_assignment (hlt : ∀ J < M, ∀ i < 3, x J i < H)
    (hd : ∀ J < M, ∀ i < 3, ∀ k < 3, i ≠ k → x J i ≠ x J k)
    (hn : ∀ J < M, Mixed b (x J)) :
    Drawing H M x (place b H M x) := by
  intro a c ha hc hne
  refine ⟨fun ht => ?_, ?_⟩
  · rcases le_total a.rank c.rank with hr | hr
    · exact .inl (edge_of_touch hlt hd hn ha hc hne hr ht)
    · exact .inr (edge_of_touch hlt hd hn hc ha hne.symm hr (touch_symm ht))
  · rintro (he | he)
    · exact touch_of_edge hlt ha hc he
    · exact touch_symm (touch_of_edge hlt hc ha he)

end Drawing

private theorem feasible_iff_mixed (hg : Valid h cl) : BOneEPGRecognitionFeasible (graph h cl) ↔
    ∃ b : ℕ → Bool, ∀ j < cl.length, Mixed b (entry cl j) := by
  rw [feasible_iff_drawing hg]
  constructor
  · rintro ⟨S, hS⟩
    exact assignment_of_drawing (fun j hj i hi => entry_lt hg hj hi) hS
  · rintro ⟨b, hb⟩
    have value (J i : ℕ) : spread (entry cl) J i / 5 = entry cl (J / 35) i := by
      unfold spread
      omega
    refine ⟨_, drawing_of_assignment (b := fun X => b (X / 5))
      (fun J hJ i hi => spread_lt hg hJ hi) (fun J hJ i hi k hk hik he => ?_) fun J hJ => ?_⟩
    · have := entry_ne hg (j := J / 35) (by omega) hi hk hik
      exact this (by rw [← value, ← value, he])
    · simpa only [Mixed, value] using hb (J / 35) (by omega)

/-! ### From 3-colorings to assignments -/

open Cslib.Complexity.Karp

-- The variables are the pairs of a vertex `v < K` and a color `k`, numbered `3 * v + k`, and the
-- constant `3 * K`.
private def clauses (K : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  es.flatMap fun e => [[3 * e.1, 3 * e.1 + 1, 3 * e.1 + 2], [3 * e.2, 3 * e.2 + 1, 3 * e.2 + 2],
    [3 * e.1, 3 * e.2, 3 * K], [3 * e.1 + 1, 3 * e.2 + 1, 3 * K],
    [3 * e.1 + 2, 3 * e.2 + 2, 3 * K]]

variable {K : ℕ} {es : List (ℕ × ℕ)}

private theorem valid_clauses (hb : ∀ e ∈ es, e.1 < K ∧ e.2 < K ∧ e.1 ≠ e.2) :
    Valid (3 * K + 1) (clauses K es) := by
  intro c hc
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  have := hb e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have three {a b c : ℕ} (ha : a < 3 * K + 1) (hb : b < 3 * K + 1) (hc : c < 3 * K + 1)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : [a, b, c].length = 3 ∧
        (∀ i < 3, [a, b, c].getD i 0 < 3 * K + 1) ∧
          ∀ i < 3, ∀ k < 3, i ≠ k → [a, b, c].getD i 0 ≠ [a, b, c].getD k 0 := by
    refine ⟨rfl, fun i hi => ?_, fun i hi k hk hik => ?_⟩
    · interval_cases i <;> assumption
    · interval_cases i <;> interval_cases k <;>
        first | exact (hik rfl).elim | assumption | (apply Ne.symm; assumption)
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> apply three <;> omega

private theorem assignment_iff (hb : ∀ e ∈ es, e.1 < K ∧ e.2 < K ∧ e.1 ≠ e.2) :
    (∃ b : ℕ → Bool, ∀ j < (clauses K es).length, Mixed b (entry (clauses K es) j)) ↔
      ∃ c, ColProper c es := by
  have each (b : ℕ → Bool) : (∀ j < (clauses K es).length, Mixed b (entry (clauses K es) j)) ↔
      ∀ c ∈ clauses K es, Mixed b (c.getD · 0) := by
    constructor
    · intro h c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      simpa only [Mixed, entry, List.getD_eq_getElem _ _ hj] using h j hj
    · intro h j hj
      simpa only [Mixed, entry, List.getD_eq_getElem _ _ hj] using h _ (List.getElem_mem hj)
  simp only [each]
  simp only [Mixed, clauses, List.forall_mem_flatMap, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, List.getD_cons_zero, List.getD_cons_succ]
  constructor
  · rintro ⟨b, h⟩
    refine ⟨fun v => if b (3 * v) = b (3 * K) then 0 else
      if b (3 * v + 1) = b (3 * K) then 1 else 2, fun e he hc => ?_⟩
    have he := h e he
    dsimp only at hc
    generalize b (3 * e.1) = p₀, b (3 * e.1 + 1) = p₁, b (3 * e.1 + 2) = p₂, b (3 * e.2) = q₀,
      b (3 * e.2 + 1) = q₁, b (3 * e.2 + 2) = q₂, b (3 * K) = t at he hc
    revert p₀ p₁ p₂ q₀ q₁ q₂ t
    decide
  · rintro ⟨c, hc⟩
    refine ⟨fun X => decide (X = 3 * K ∨ (c (X / 3)).val = X % 3), fun e he => ?_⟩
    obtain ⟨hu, hv, -⟩ := hb e he
    have h₁ : (c e.1).val ≠ (c e.2).val := fun h => hc e he (Fin.ext h)
    have h₂ := (c e.1).isLt
    have h₃ := (c e.2).isLt
    have d₀ (v : ℕ) : 3 * v / 3 = v := by omega
    have d₁ (v : ℕ) : (3 * v + 1) / 3 = v := by omega
    have d₂ (v : ℕ) : (3 * v + 2) / 3 = v := by omega
    simp only [decide_eq_decide, d₀, d₁, d₂, true_or, iff_true]
    omega

private theorem feasible_iff_coloring (hb : ∀ e ∈ es, e.1 < K ∧ e.2 < K ∧ e.1 ≠ e.2) :
    BOneEPGRecognitionFeasible (graph (3 * K + 1) (clauses K es)) ↔ ∃ c, ColProper c es :=
  (feasible_iff_mixed (valid_clauses hb)).trans (assignment_iff hb)

/-! ### Polynomial time -/

open Cslib.CookLevin MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natDiv const singleton cons listMap
  listFlatMap listFlatMapIdx)
open GraphColoring (GraphColoringInstance)
open GraphColoring.Hardness GraphColoring.Transducer

private theorem polyClauses : PolyRaw fun p : ℕ × List (ℕ × ℕ) => clauses p.1 p.2 := by
  refine listFlatMap (f := fun (p : ℕ × List (ℕ × ℕ)) (e : ℕ × ℕ) =>
    [[3 * e.1, 3 * e.1 + 1, 3 * e.1 + 2], [3 * e.2, 3 * e.2 + 1, 3 * e.2 + 2],
      [3 * e.1, 3 * e.2, 3 * p.1], [3 * e.1 + 1, 3 * e.2 + 1, 3 * p.1],
      [3 * e.1 + 2, 3 * e.2 + 2, 3 * p.1]]) snd ?_
  have hu : PolyRaw fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => 3 * q.2.1 := natMul (const 3) snd_fst
  have hv : PolyRaw fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => 3 * q.2.2 := natMul (const 3) snd_snd
  have hK : PolyRaw fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => 3 * q.1.1 :=
    natMul (const 3) (fst.comp fst)
  have three {f g k : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) → ℕ} (hf : PolyRaw f) (hg : PolyRaw g)
      (hk : PolyRaw k) : PolyRaw fun q => [f q, g q, k q] := cons hf (cons hg (singleton hk))
  exact cons (three hu (natAdd hu (const 1)) (natAdd hu (const 2)))
    (cons (three hv (natAdd hv (const 1)) (natAdd hv (const 2))) (cons (three hu hv hK)
      (cons (three (natAdd hu (const 1)) (natAdd hv (const 1)) hK)
        (singleton (three (natAdd hu (const 2)) (natAdd hv (const 2)) hK)))))

private theorem polyGadget :
    PolyRaw fun p : ℕ × ℕ × ℕ × ℕ => gadget p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hX : PolyRaw fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 + 1 := natAdd snd_fst (const 1)
  have hJ : PolyRaw fun p : ℕ × ℕ × ℕ × ℕ => p.1 + 1 + 7 * p.2.2.1 :=
    natAdd (natAdd fst (const 1)) (natMul (const 7) (snd.comp snd_fst))
  have hi (k : ℕ) : PolyRaw fun p : ℕ × ℕ × ℕ × ℕ => p.1 + 1 + 7 * p.2.2.1 + (p.2.2.2 + k) :=
    natAdd hJ (natAdd (snd.comp snd_snd) (const k))
  exact cons (pair hX (hi 1)) (cons (pair (hi 1) (hi 4)) (singleton (pair hJ (hi 1))))

private theorem polyCopies : PolyRaw fun p : ℕ × List (List ℕ) => p.2.zipIdx.flatMap fun cj =>
    (List.range 35).flatMap fun d => cj.1.zipIdx.flatMap fun vi =>
      gadget (5 * p.1) (5 * vi.1 + d / 7) (35 * cj.2 + d) vi.2 := by
  refine listFlatMapIdx (h := fun p : ℕ × List (List ℕ) => p.2) (f := fun p cj =>
    (List.range 35).flatMap fun d => cj.1.zipIdx.flatMap fun vi =>
      gadget (5 * p.1) (5 * vi.1 + d / 7) (35 * cj.2 + d) vi.2) snd ?_
  refine listFlatMap (h := fun _ => List.range 35)
    (f := fun (q : (ℕ × List (List ℕ)) × (List ℕ × ℕ)) d => q.2.1.zipIdx.flatMap fun vi =>
      gadget (5 * q.1.1) (5 * vi.1 + d / 7) (35 * q.2.2 + d) vi.2) (const _) ?_
  refine listFlatMapIdx (h := fun r : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × ℕ => r.1.2.1)
    (f := fun r vi => gadget (5 * r.1.1.1) (5 * vi.1 + r.2 / 7) (35 * r.1.2.2 + r.2) vi.2)
    (fst.comp snd_fst) ?_
  exact (pair (natMul (const 5) ((fst.comp (fst.comp fst)).comp fst))
    (pair (natAdd (natMul (const 5) snd_fst) (natDiv (fst.comp snd) (const 7)))
      (pair (natAdd (natMul (const 35) ((fst.comp fst).comp snd_snd)) (fst.comp snd))
        snd_snd))).comp polyGadget

-- The bit string only enters through its length, which bounds the vertices of the graph.
private def reduction (p : List Bool × GraphColoringInstance) : BkVPGInstance :=
  graph (3 * (4 * p.1.length) + 1) (clauses (4 * p.1.length) p.2.2.1)

private theorem polyReduction : PolyRaw reduction := by
  have hK : PolyRaw fun p : List Bool × GraphColoringInstance => 4 * p.1.length :=
    natMul (const 4) (fst.comp PolyRaw.length)
  have hh : PolyRaw fun p : List Bool × GraphColoringInstance => 3 * (4 * p.1.length) + 1 :=
    natAdd (natMul (const 3) hK) (const 1)
  have hc : PolyRaw fun p : List Bool × GraphColoringInstance =>
      clauses (4 * p.1.length) p.2.2.1 := (pair hK (snd.comp snd_fst)).comp polyClauses
  have hr : PolyRaw fun w : List Bool => List.range (5 * (3 * (4 * w.length) + 1)) :=
    PolyRaw.range (natMul (const 5) (natAdd (natMul (const 3) (natMul (const 4) PolyRaw.length))
      (const 1))) (Polynomial.C 60 * Polynomial.X + Polynomial.C 5) fun w => by
        have := PolyRaw.length_le_encode_list w
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
  have hroot : PolyRaw fun p : List Bool × GraphColoringInstance =>
      (List.range (5 * (3 * (4 * p.1.length) + 1))).map fun X => (0, X + 1) :=
    listMap (f := fun _ X => (0, X + 1)) (fst.comp hr) (pair (const 0) (natAdd snd (const 1)))
  exact pair (natAdd (natAdd (natMul (const 5) hh) (const 1)) (natMul (const 7) (natMul (const 35)
    (hc.comp PolyRaw.length)))) (hroot.append ((pair hh hc).comp polyCopies))

/-- **SAT reduces to `B₁`-EPG GRAPH RECOGNITION.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Heldt, Knauer and Ueckerdt (2014), Section 7. -/
public theorem satDec_polyManyOneRed_bOneEPGRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bOneEPGRecognitionDec := by
  obtain ⟨F, hF, henc⟩ := polyReduction
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    (polyPack (isPolyTime_reduceCol.comp polyEncode)
      (isPolyTime_reduceCol.comp isPolyTime_convF)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hlen : n + 3 * es.length ≤ 4 * (encodeE n es).length := by
    have : es.length ≤ (es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length := by
      clear hx hb hb'
      induction es with
      | nil => simp
      | cons e es ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    simp only [encodeE, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hgad : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => by
      obtain ⟨-, h₁, h₂, h₃, -⟩ := (gad_good n es n le_rfl hb').2 e he
      exact ⟨h₁, h₂, h₃⟩
  have hgad' : ∀ e ∈ gad n es, e.1 < 4 * (encodeE n es).length ∧
      e.2 < 4 * (encodeE n es).length ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hgad e he).1.trans_le hlen, (hgad e he).2.1.trans_le hlen, (hgad e he).2.2⟩
  dsimp only
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← PolyRaw.encode_pair, henc,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb', ← colorable_target_iff hb]
  simp only [bOneEPGRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  change _ ↔ WellFormed (graph _ (clauses _ (gad n es))) ∧
    BOneEPGRecognitionFeasible (graph _ (clauses _ (gad n es)))
  rw [and_iff_right (wellFormed_graph (valid_clauses hgad')), feasible_iff_coloring hgad']
  exact colorable_iff_exists_colProper hgad

end MetaMathlibExt.Complexity.NPComplete.BOneEPGRecognition
