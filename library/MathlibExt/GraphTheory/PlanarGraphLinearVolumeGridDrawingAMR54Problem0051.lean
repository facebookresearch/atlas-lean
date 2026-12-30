/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Linear-volume 3D grid drawings of planar graphs (Open Problems Project, Problem 51)

The Open Problems Project, Problem 51: does every `n`-vertex planar graph have a 3D grid drawing
with `O(n)` volume? (vertices at distinct integer points, straight non-crossing edges, volume of the
bounding box)
-/

module

public import Mathlib.Analysis.Convex.Segment
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Graph.FiveColorDrawing

@[expose] public section

namespace MathlibExt.GraphTheory.PlanarGraphLinearVolumeGridDrawingAMR54Problem0051Wanted

/-!
Source: E. D. Demaine, J. S. B. Mitchell and J. O'Rourke (eds.), The Open Problems Project, Problem
51, https://topp.openproblem.net/p51. UnsolvedMath record UM-05500051 (`AMR-054-0051`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Planarity is MathlibExt's `SimpleGraph.IsPlanar`: an injective placement of the vertices in `ℝ²`
such that the straight segments of two distinct edges meet only in common ends; by Fáry's theorem
this is planarity for finite simple graphs. A 3-dimensional grid drawing is as in Dujmović, Morin
and Wood, Layout of graphs with bounded tree-width (one of the two sources, [48], of Lemma 56 of
Dujmović et al.): distinct points of `ℤ³` for the vertices and straight segments for the edges, such
that edges only intersect at common ends and an edge meets no vertex other than its ends (the
problem's pairwise non-crossing segments; Dujmović et al., §9.3, phrase it with open segments of
which no two intersect). The volume is the number of grid points of the smallest axis-aligned grid
box containing the drawing, stated as the existence of an enclosing box with at most `c n` grid
points. Graphs have at least one vertex.
-/

/-- The point of `ℝ³` with the integer coordinates `a`. -/
def toReal (a : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun i => a i

/-- A 3-dimensional grid drawing of `G` (Dujmović-Morin-Wood): distinct points of `ℤ³` for the
vertices and straight segments for the edges, such that no edge segment passes through a vertex
other than its ends and the segments of two distinct edges meet only in common ends. -/
def IsGridDrawing3 {V : Type} (G : SimpleGraph V) (p : V → Fin 3 → ℤ) : Prop :=
  Function.Injective p ∧
    (∀ u v w, G.Adj u v → w ≠ u → w ≠ v →
      toReal (p w) ∉ segment ℝ (toReal (p u)) (toReal (p v))) ∧
    ∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
      segment ℝ (toReal (p u)) (toReal (p v)) ∩ segment ℝ (toReal (p x)) (toReal (p y)) ⊆
        {toReal (p u), toReal (p v)} ∩ {toReal (p x), toReal (p y)}

/-- The volume of the drawing is at most `N`: some axis-aligned grid box containing all vertex
points has at most `N` grid points. For the empty vertex type nothing forces `a ≤ b`, so the box
bounds may be reversed and the condition holds for every `N`. -/
def HasVolumeAtMost {V : Type} (p : V → Fin 3 → ℤ) (N : ℕ) : Prop :=
  ∃ a b : Fin 3 → ℤ, (∀ v i, a i ≤ p v i ∧ p v i ≤ b i) ∧ ∏ i, (b i - a i + 1) ≤ N

/-- Felsner-Liotta-Wismath's question, with a positive answer: there is `c` such that every planar
graph with `n ≥ 1` vertices has a 3-dimensional grid drawing of volume at most `c n`. -/
def planarGraphsHaveLinearVolumeGridDrawings : Prop :=
  ∃ c : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), G.IsPlanar →
    ∃ p, IsGridDrawing3 G p ∧ HasVolumeAtMost p (c * Fintype.card V)

end MathlibExt.GraphTheory.PlanarGraphLinearVolumeGridDrawingAMR54Problem0051Wanted

end

noncomputable section

namespace MathlibExt.GraphTheory.PlanarGraphLinearVolumeGridDrawingAMR54Problem0051Wanted

open Finset MetaMathlibExt.FiveColor

variable {V : Type} [Fintype V]

/-! ### Sweeping the drawing

The frontier lists the left ends of all edges cut by a vertical line, in order of height,
with a copy of the leftmost vertex at either end. At a vertex we insert its label next to
its incoming block, remove that block, and repeat the label for the outgoing edges. The
triangles swept in this process may be degenerate and may occur with multiplicity.
-/

private abbrev Face (V : Type) := V × V × V

open Classical in
private def corners (f : Face V) : Finset V := {f.1, f.2.1, f.2.2}

private def net (F : List (Face V)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ f ∈ F, a ∈ corners f ∧ b ∈ corners f
  symm := by
    constructor
    rintro a b ⟨hne, f, hf, ha, hb⟩
    exact ⟨hne.symm, f, hf, hb, ha⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

open Classical in
private inductive Shell (r : V) : Finset V → List V → List (Face V) → Prop
  | start : Shell r {r} [r, r] []
  | push {s l u a b x F} : Shell r s (l ++ a :: b :: u) F → x ∉ s →
      Shell r (insert x s) (l ++ a :: x :: b :: u) ((a, x, b) :: F)
  | pop {s l u a b x F} : Shell r s (l ++ a :: x :: b :: u) F →
      Shell r s (l ++ a :: b :: u) ((a, x, b) :: F)
  | copy {s l u x F} : Shell r s (l ++ x :: u) F → Shell r s (l ++ x :: x :: u) F

omit [Fintype V] in
private theorem grows (F : List (Face V)) (f : Face V) : net F ≤ net (f :: F) := by
  rintro a b ⟨hn, g, hg, e⟩
  exact ⟨hn, g, List.mem_cons_of_mem _ hg, e⟩

omit [Fintype V] in
private theorem rimMem {r : V} {s : Finset V} {l : List V} {F : List (Face V)}
    (h : Shell r s l F) : ∀ x ∈ l, x ∈ s := by
  induction h with
  | start => simp
  | push h ih => simp only [List.mem_append, List.mem_cons, mem_insert] at *; grind
  | pop h ih => simp only [List.mem_append, List.mem_cons] at *; grind
  | copy h ih => simp only [List.mem_append, List.mem_cons] at *; grind

omit [Fintype V] in
private theorem repeatRim {r x : V} {s : Finset V} {F : List (Face V)} (l u : List V)
    (h : Shell r s (l ++ x :: u) F) (n : ℕ) :
    Shell r s (l ++ x :: (List.replicate n x ++ u)) F := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa [List.replicate_succ] using Shell.copy (l := l) ih

omit [Fintype V] in
private theorem drain {r x b : V} {s : Finset V} {F : List (Face V)} (l m u : List V)
    (h : Shell r s (l ++ x :: (m ++ b :: u)) F) (hx : x ∉ m) :
    ∃ F', Shell r s (l ++ x :: b :: u) F' ∧ net F ≤ net F' ∧ ∀ a ∈ m, (net F').Adj a x := by
  induction m generalizing F with
  | nil => exact ⟨F, h, le_rfl, by simp⟩
  | cons a m ih =>
    have h' : Shell r s (l ++ x :: (m ++ b :: u)) ((x, a, (m ++ b :: u).headD b) :: F) := by
      cases m <;> exact Shell.pop (l := l) h
    obtain ⟨F', hF', hle, hax⟩ := ih h' (fun e ↦ hx (List.mem_cons_of_mem _ e))
    refine ⟨F', hF', (grows _ _).trans hle, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · apply hle
      exact ⟨fun e ↦ hx (List.mem_cons.mpr (.inl e.symm)), _, List.mem_cons_self,
        by simp [corners], by simp [corners]⟩
    exact hax _ hy

open Classical in
omit [Fintype V] in
private theorem fan {r x : V} {s : Finset V} {F : List (Face V)} (l m u : List V)
    (h : Shell r s (r :: (l ++ m ++ u ++ [r])) F) (hx : x ∉ s) (n : ℕ) :
    ∃ F', Shell r (insert x s) (r :: (l ++ List.replicate n x ++ u ++ [r])) F' ∧
      net F ≤ net F' ∧ ∀ a ∈ m, (net F').Adj a x := by
  have hm : x ∉ m := fun he ↦ hx (rimMem h _ (by simp [he]))
  obtain ⟨p, a, ep⟩ : ∃ p a, r :: l = p ++ [a] :=
    ⟨_, _, (List.dropLast_append_getLast (l := r :: l) (by simp)).symm⟩
  obtain ⟨b, q, eq⟩ := List.exists_cons_of_ne_nil (l := u ++ [r]) (by simp)
  have h' : Shell r s (p ++ a :: (m ++ b :: q)) F := by
    rw [← eq]
    have hh : Shell r s ((r :: l) ++ (m ++ (u ++ [r]))) F := by simpa using h
    rw [ep] at hh
    simpa using hh
  have hp : Shell r (insert x s) (p ++ a :: x :: (m ++ b :: q))
      ((a, x, (m ++ b :: q).headD b) :: F) := by
    cases m <;> exact Shell.push (l := p) h' hx
  obtain ⟨F', hf, hle, he⟩ := drain (p ++ [a]) m q
    (by simpa using hp : Shell r (insert x s) ((p ++ [a]) ++ x :: (m ++ b :: q))
      ((a, x, (m ++ b :: q).headD b) :: F)) hm
  suffices ∃ T, Shell r (insert x s) ((p ++ [a]) ++ (List.replicate n x ++ b :: q)) T ∧
      net F' ≤ net T by
    obtain ⟨T, ht, hgt⟩ := this
    rw [← ep, ← eq] at ht
    exact ⟨T, by simpa using ht, ((grows _ _).trans hle).trans hgt, fun y hy ↦ hgt (he y hy)⟩
  cases n with
  | zero =>
    have h0 : Shell r (insert x s) (p ++ a :: x :: b :: q) F' := by simpa using hf
    exact ⟨_, by simpa using Shell.pop (l := p) h0, grows _ _⟩
  | succ n => exact ⟨F', by simpa [List.replicate_succ] using repeatRim _ _ hf n, le_rfl⟩

private structure Sweep {G : SimpleGraph V} (D : Drawing G) (s : Finset V)
    (l : List (V × V)) : Prop where
  active : ∀ a b, (a, b) ∈ l ↔ a ∈ s ∧ b ∉ s ∧ G.Adj a b
  ordered : ∀ t : ℝ, (∀ a ∈ s, D.x a < t) → (∀ b ∉ s, t < D.x b) →
    l.Pairwise fun e f ↦ D.height e.1 e.2 t < D.height f.1 f.2 t

private theorem splitBlock {α : Type} (f : α → ℕ) (l : List α)
    (ho : l.Pairwise fun a b ↦ f a ≤ f b) :
    ∃ p m q, l = p ++ m ++ q ∧ (∀ e ∈ p, f e < 1) ∧ (∀ e ∈ m, f e = 1) ∧
      ∀ e ∈ q, 1 < f e := by
  induction l with
  | nil => exact ⟨[], [], [], by simp⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp ho
    rcases lt_trichotomy (f a) 1 with h|h|h
    · obtain ⟨p, m, q, he, hp, hm, hq⟩ := ih hl
      exact ⟨a :: p, m, q, by simp [he], by simp only [List.forall_mem_cons]; exact ⟨h, hp⟩, hm, hq⟩
    · obtain ⟨p, m, q, he, hp, hm, hq⟩ := ih hl
      have hp' : p = [] := by
        cases p with
        | nil => rfl
        | cons x p =>
          have := ha x (by simp [he])
          have := hp x (by simp)
          omega
      subst p
      exact ⟨[], a :: m, q, by simp [he], by simp,
        by simp only [List.forall_mem_cons]; exact ⟨h, hm⟩, hq⟩
    · exact ⟨[], [], a :: l, by simp, by simp, by simp,
        fun e he ↦ (List.mem_cons.mp he).elim (fun g ↦ g.symm ▸ h) (fun g ↦ h.trans_le (ha e g))⟩

omit [Fintype V] in
private theorem compareHeight {G : SimpleGraph V} (D : Drawing G) {i j : ℝ}
    {a b u v : V} (hab : G.Adj a b) (huv : G.Adj u v)
    (ha : D.x a ≤ i) (hb : j ≤ D.x b) (hu : D.x u ≤ i) (hv : j ≤ D.x v)
    (hij : i < j) (ht : D.height a b i < D.height u v i) :
    D.height a b j < D.height u v j ∨ D.x b = j ∧ D.x v = j := by
  by_cases e : D.x b = j ∧ D.x v = j
  · exact Or.inr e
  left
  refine (D.height_lt_iff hij.le ?_).mp ht
  intro z hi hj he
  have hn : a ≠ u ∨ b ≠ v := by
    by_contra! h
    exact ht.ne (by rw [h.1, h.2])
  obtain ⟨w, hw, hw', hwx⟩ := D.height_eq_imp_shared hab huv (by linarith) (by linarith) hn
    (ha.trans hi) (hj.trans hb) (hu.trans hi) (hj.trans hv) he
  have hn' : i < z := hi.lt_of_ne (by rintro rfl; exact ht.ne he)
  apply e
  constructor
  · rcases hw with rfl | rfl <;> linarith
  · rcases hw' with rfl | rfl <;> linarith

omit [Fintype V] in
private theorem outgoing [Finite V] {G : SimpleGraph V} (D : Drawing G) (x : V) :
    ∃ l : List (V × V), (∀ a b, (a, b) ∈ l ↔ a = x ∧ D.x x < D.x b ∧ G.Adj x b) ∧
      ∀ t, D.x x < t → l.Pairwise fun e f ↦ D.height e.1 e.2 t < D.height f.1 f.2 t := by
  classical
  let _ := Fintype.ofFinite V
  let s := univ.filter fun b ↦ D.x x < D.x b ∧ G.Adj x b
  let le (a b : V) := decide (D.slope x a ≤ D.slope x b)
  let l := s.toList.mergeSort le
  have mem (a : V) : a ∈ l ↔ D.x x < D.x a ∧ G.Adj x a := by simp [l, s]
  refine ⟨l.map (fun a ↦ (x, a)), ?_, ?_⟩
  · intro a b
    simp [mem, eq_comm, and_comm]
  intro t ht
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le, decide_eq_true_eq]; exact fun _ _ _ ↦ le_trans
  have tot : ∀ a b, (le a b || le b a) = true := by simp [le, le_total]
  have nd : l.Pairwise (· ≠ ·) := (nodup_toList s).mergeSort
  rw [List.pairwise_map]
  apply ((List.pairwise_mergeSort tr tot s.toList).and nd).imp_of_mem
  intro a b ha hb e
  obtain ⟨ha', ea⟩ := (mem a).mp ha
  obtain ⟨hb', eb⟩ := (mem b).mp hb
  exact (D.height_lt_iff_slope ht).mpr
    ((of_decide_eq_true e.1).lt_of_ne (D.slope_ne ea eb ha' hb' e.2))

open Classical in
omit [Fintype V] in
private theorem sweepStep [Finite V] {G : SimpleGraph V} {D : Drawing G} {s : Finset V}
    {l : List (V × V)} (h : Sweep D s l) (x : V) (hx : x ∉ s)
    (ha : ∀ a ∈ s, D.x a < D.x x) (hb : ∀ b ∉ s, D.x x ≤ D.x b) :
    ∃ p m q : List V, ∃ l' : List (V × V), ∃ n : ℕ,
      l.map Prod.fst = p ++ m ++ q ∧ (∀ a ∈ s, G.Adj a x → a ∈ m) ∧
      l'.map Prod.fst = p ++ List.replicate n x ++ q ∧ Sweep D (insert x s) l' := by
  obtain ⟨t, ht, ht'⟩ : ∃ t, (∀ a ∈ s, D.x a < t) ∧ t < D.x x := by
    rcases s.eq_empty_or_nonempty with hs|hs
    · exact ⟨D.x x - 1, by simp [hs], by linarith⟩
    obtain ⟨a, has, hmax⟩ := exists_max_image s D.x hs
    obtain ⟨t, hlt, hgt⟩ := exists_between (ha a has)
    exact ⟨t, fun b e ↦ (hmax b e).trans_lt hlt, hgt⟩
  let z (e : V × V) := D.height e.1 e.2 (D.x x)
  have info (e : V × V) (he : e ∈ l) : e.1 ∈ s ∧ e.2 ∉ s ∧ G.Adj e.1 e.2 :=
    (h.active _ _).mp he
  have old : l.Pairwise (fun e f ↦ z e < z f ∨ e.2 = x ∧ f.2 = x) := by
    apply (h.ordered t ht (fun b hn ↦ ht'.trans_le (hb b hn))).imp_of_mem
    intro e f he hf hlt
    obtain ⟨ea, eb, eg⟩ := info e he
    obtain ⟨fa, fb, fg⟩ := info f hf
    exact (compareHeight D eg fg (ht _ ea).le (hb _ eb) (ht _ fa).le (hb _ fb) ht' hlt).imp
      id (fun g ↦ ⟨D.xinj g.1, D.xinj g.2⟩)
  have mid (e : V × V) (he : e ∈ l) (hx' : e.2 = x) : z e = D.y x := by
    unfold z
    rw [← hx', D.height_right (info e he).2.2.ne]
  let tag (e : V × V) : ℕ := if e.2 = x then 1 else if z e < D.y x then 0 else 2
  have ord : l.Pairwise fun e f ↦ tag e ≤ tag f := by
    apply old.imp_of_mem
    intro e f he hf hlt
    have := mid e he
    have := mid f hf
    unfold tag
    split_ifs <;> grind
  obtain ⟨p, m, q, el, hp, hm, hq⟩ := splitBlock tag l ord
  have low (e) (he : e ∈ p) : e.2 ≠ x ∧ z e < D.y x := by
    have := hp e he
    unfold tag at this
    split_ifs at this <;> grind
  have high (e) (he : e ∈ q) : e.2 ≠ x ∧ D.y x ≤ z e := by
    have := hq e he
    unfold tag at this
    split_ifs at this <;> grind
  have hit (e) (he : e ∈ m) : e.2 = x := by
    have := hm e he
    unfold tag at this
    split_ifs at this <;> grind
  obtain ⟨w, hw, hw'⟩ := outgoing D x
  have nw (e : V × V) (he : e ∈ w) : e.1 = x ∧ D.x x < D.x e.2 ∧ G.Adj x e.2 :=
    (hw _ _).mp he
  have nwz (e : V × V) (he : e ∈ w) : z e = D.y x := by
    unfold z
    rw [(nw e he).1, D.height_left]
  refine ⟨p.map Prod.fst, m.map Prod.fst, q.map Prod.fst, p ++ w ++ q, w.length,
    by simp [el], ?_, ?_, ?_⟩
  · intro a has hag
    have he := (h.active a x).mpr ⟨has, hx, hag⟩
    rw [el, List.mem_append, List.mem_append] at he
    rcases he with (he|he)|he
    · exact ((low _ he).1 rfl).elim
    · exact List.mem_map.mpr ⟨_, he, rfl⟩
    · exact ((high _ he).1 rfl).elim
  · simp only [List.map_append, List.map_eq_replicate_iff.mpr
      (show ∀ e ∈ w, e.1 = x from fun e he ↦ (nw e he).1)]
  have right (b : V) : b ∉ insert x s ↔ D.x x < D.x b := by
    simp only [mem_insert, not_or]
    exact ⟨fun e ↦ (hb b e.2).lt_of_ne (D.xinj.ne (Ne.symm e.1)),
      fun e ↦ ⟨fun g ↦ e.ne (congrArg D.x g.symm), fun g ↦ e.asymm (ha b g)⟩⟩
  have active (a b : V) : (a, b) ∈ p ++ w ++ q ↔ a ∈ insert x s ∧ b ∉ insert x s ∧ G.Adj a b := by
    have base := h.active a b
    rw [el, List.mem_append, List.mem_append] at base
    have hp' : (a, b) ∈ p → b ≠ x := fun g ↦ (low _ g).1
    have hq' : (a, b) ∈ q → b ≠ x := fun g ↦ (high _ g).1
    have hm' : (a, b) ∈ m → b = x := hit _
    have hr := right b
    rw [List.mem_append, List.mem_append, hw]
    simp only [mem_insert] at hr ⊢
    grind
  refine ⟨active, ?_⟩
  intro u hu hu'
  have xu := hu x (mem_insert_self _ _)
  have keep (e f : V × V) (he : e ∈ p ++ w ++ q) (hf : f ∈ p ++ w ++ q)
      (hlt : z e < z f) : D.height e.1 e.2 u < D.height f.1 f.2 u := by
    obtain ⟨ea, eb, eg⟩ := (active e.1 e.2).mp he
    obtain ⟨fa, fb, fg⟩ := (active f.1 f.2).mp hf
    have left (a) (g : a ∈ insert x s) : D.x a ≤ D.x x :=
      (mem_insert.mp g).elim (fun e ↦ (congrArg D.x e).le) (fun e ↦ (ha _ e).le)
    exact (compareHeight D eg fg (left _ ea) (hu' _ eb).le (left _ fa) (hu' _ fb).le
      xu hlt).resolve_right
      fun g ↦ (hu' _ eb).ne g.1.symm
  have above (e f : V × V) (he : e ∈ w) (hf : f ∈ q) : z e < z f := by
    rw [nwz e he]
    apply (high f hf).2.lt_of_ne
    intro eq
    obtain ⟨fa, fb, fg⟩ := info f (by simp [el, hf])
    obtain ⟨_, eb, eg⟩ := nw e he
    have fx := ha _ fa
    have xf := (hb _ fb).lt_of_ne (D.xinj.ne (high _ hf).1.symm)
    obtain ⟨a, _, hf', ea⟩ := D.height_eq_imp_shared eg fg eb (fx.trans xf)
      (.inl (fun g ↦ fx.ne (congrArg D.x g.symm))) le_rfl eb.le fx.le xf.le
      ((D.height_left x e.2).trans eq)
    rcases hf' with rfl | rfl <;> linarith
  rw [el, List.pairwise_append, List.pairwise_append] at old
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨old.1.1.imp_of_mem ?_, hw' u xu, ?_⟩, old.2.1.imp_of_mem ?_, ?_⟩
  · intro e f he hf g
    exact keep e f (by simp [he]) (by simp [hf]) (g.resolve_right fun j ↦ (low e he).1 j.1)
  · intro e he f hf
    exact keep e f (by simp [he]) (by simp [hf]) ((low e he).2.trans_eq (nwz f hf).symm)
  · intro e f he hf g
    exact keep e f (by simp [he]) (by simp [hf]) (g.resolve_right fun j ↦ (high e he).1 j.1)
  · intro e he f hf
    apply keep e f (List.mem_append_left _ he) (by simp [hf])
    rcases List.mem_append.mp he with he | he
    · exact (low e he).2.trans_le (high f hf).2
    exact above e f he hf

private theorem sweep {G : SimpleGraph V} [Nonempty V] (D : Drawing G) :
    ∃ r F, Shell r univ [r, r] F ∧ G ≤ net F := by
  classical
  obtain ⟨r, _, hr⟩ := exists_min_image univ D.x univ_nonempty
  let ok (s : Finset V) := (∀ a ∈ s, ∀ b ∉ s, D.x a < D.x b) ∧
    ∃ l F, Sweep D s l ∧ Shell r s (r :: (l.map Prod.fst ++ [r])) F ∧
      ∀ a ∈ s, ∀ b ∈ s, G.Adj a b → (net F).Adj a b
  have start : ok {r} := by
    have h : Sweep D ∅ [] := ⟨by simp, fun _ _ _ ↦ .nil⟩
    obtain ⟨p, m, q, l, n, el, _, hl, h'⟩ := sweepStep h r (by simp) (by simp)
      (fun b _ ↦ hr b (mem_univ _))
    have : p = [] ∧ m = [] ∧ q = [] := by simpa [and_assoc] using el.symm
    obtain ⟨rfl, rfl, rfl⟩ := this
    refine ⟨?_, l, [], by simpa using h', ?_, ?_⟩
    · simp only [mem_singleton, forall_eq]
      intro b hb
      exact (hr b (mem_univ _)).lt_of_ne (D.xinj.ne (Ne.symm hb))
    · rw [hl]
      simpa using repeatRim [] [r] (Shell.start (r := r)) n
    · simp
  obtain ⟨s, hs, hmax⟩ := exists_max_image (univ.filter ok) Finset.card
    ⟨{r}, mem_filter.mpr ⟨mem_univ _, start⟩⟩
  obtain ⟨hs', l, F, h, hf, edges⟩ := (mem_filter.mp hs).2
  by_cases he : s = univ
  · subst s
    have el : l = [] := by
      cases l with
      | nil => rfl
      | cons e l => exact ((h.active e.1 e.2).mp List.mem_cons_self).2.1.elim (mem_univ _)
    subst l
    exact ⟨r, F, hf, fun _ _ hab ↦ edges _ (mem_univ _) _ (mem_univ _) hab⟩
  have hn : (univ.filter fun a ↦ a ∉ s).Nonempty := by
    by_contra! e
    apply he
    ext a
    simp only [mem_univ, iff_true]
    by_contra ha
    exact (not_nonempty_iff_eq_empty.mpr e) ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨x, hx, hm⟩ := exists_min_image _ D.x hn
  have hx' := (mem_filter.mp hx).2
  have hmin (b : V) (hb : b ∉ s) := hm b (mem_filter.mpr ⟨mem_univ _, hb⟩)
  obtain ⟨p, m, q, l', n, el, hmid, el', h'⟩ := sweepStep h x hx'
    (fun a ha ↦ hs' _ ha x hx') hmin
  rw [el] at hf
  obtain ⟨F', hf', hle, hedge⟩ := fan p m q hf hx' n
  exfalso
  apply (card_lt_card (ssubset_insert hx')).not_ge
  apply hmax
  refine mem_filter.mpr ⟨mem_univ _, ?_, l', F', h', by rw [el']; exact hf', ?_⟩
  · intro a ha b hb
    simp only [mem_insert, not_or] at ha hb
    rcases ha with rfl | ha
    · exact (hmin b hb.2).lt_of_ne (D.xinj.ne (Ne.symm hb.1))
    exact hs' a ha b hb.2
  · intro a ha b hb hab
    rcases mem_insert.mp ha with ea | ha' <;> rcases mem_insert.mp hb with eb | hb'
    · exact (hab.ne (ea.trans eb.symm)).elim
    · subst a; exact (hedge b (hmid b hb' hab.symm)).symm
    · subst b; exact hedge a (hmid a ha' hab)
    exact hle (edges a ha' b hb' hab)

/-! ### Counting tricolored triangles

A color class is connected if any predicate that propagates along its edges is constant on it.
For four connected classes in pairwise contact, `colorBound` allows at most four tricolored
faces. Every pair of colors occurs on an even number of these faces by cancellation on the
frontier. If that number were zero, the edges between the pair would form a cut, contradicting
contact through a third color. Thus each of the four triples occurs exactly once.
-/

private def linked (H : SimpleGraph V) (A : Finset V) : Prop :=
  A.Nonempty ∧ ∀ p : V → Prop, (∀ a ∈ A, ∀ b ∈ A, H.Adj a b → p a → p b) →
    ∀ a ∈ A, ∀ b ∈ A, p a → p b

private def touch (H : SimpleGraph V) (A B : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, H.Adj a b

private def model {ι : Type} (H : SimpleGraph V) (A : ι → Finset V) : Prop :=
  (∀ i, linked H (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ touch H (A i) (A j)

private def tri (F : List (Face V)) (c : V → Fin 4) (s : Finset (Fin 4)) : ℕ :=
  F.countP fun f ↦ decide ((corners f).image c = s)

private def colorful (F : List (Face V)) (c : V → Fin 4) : ℕ :=
  F.countP fun f ↦ decide (((corners f).image c).card = 3)

private def fiber (c : V → Fin 4) (i : Fin 4) : Finset V := univ.filter fun x ↦ c x = i

private theorem shellConnected {r : V} {F : List (Face V)} (h : Shell r univ [r, r] F) :
    (net F).Connected := by
  classical
  have reach {s : Finset V} {l : List V} {T : List (Face V)} (hs : Shell r s l T) :
      ∀ a ∈ s, (net T).Reachable r a := by
    induction hs with
    | start => simp
    | @push s l u a b x T hs hx ih =>
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · have ha := rimMem hs a (by simp)
        have e : (net ((a, y, b) :: T)).Adj a y :=
          ⟨fun h' ↦ hx (h' ▸ ha), _, List.mem_cons_self, by simp [corners], by simp [corners]⟩
        exact (SimpleGraph.Reachable.mono (grows _ _) (ih a ha)).trans e.reachable
      exact SimpleGraph.Reachable.mono (grows _ _) (ih _ hy)
    | pop _ ih => exact fun _ hy ↦ SimpleGraph.Reachable.mono (grows _ _) (ih _ hy)
    | copy _ ih => exact ih
  let _ : Nonempty V := ⟨r⟩
  exact ⟨fun x y ↦ (reach h x (mem_univ _)).symm.trans (reach h y (mem_univ _))⟩

section
omit [Fintype V]

private def walkCost (k : V → V → ℕ) : V → List V → V → ℕ
  | a, [], b => k a b
  | a, x :: l, b => k a x + walkCost k x l b

private theorem costSplit (k : V → V → ℕ) (r a b : V) (l u : List V) :
    walkCost k r (l ++ a :: u) b = walkCost k r l a + walkCost k a u b := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, walkCost, ih, add_assoc]

private theorem costZero {r : V} {s : Finset V} {l : List V} {F : List (Face V)}
    (h : Shell r s l F) (k : V → V → ℕ) (hk : ∀ a, k a a = 0)
    (he : ∀ a b, (net F).Adj a b → k a b = 0) : walkCost k r l r = 0 := by
  have localZero (a x b : V) (T : List (Face V))
      (hg : ∀ i j, (net ((a, x, b) :: T)).Adj i j → k i j = 0) :
      k a x = 0 ∧ k x b = 0 ∧ k a b = 0 := by
    have hh (i j : V) (hi : i ∈ corners (a, x, b)) (hj : j ∈ corners (a, x, b)) : k i j = 0 := by
      by_cases h' : i = j
      · subst j; exact hk i
      exact hg i j ⟨h', _, List.mem_cons_self, hi, hj⟩
    exact ⟨hh a x (by simp [corners]) (by simp [corners]),
      hh x b (by simp [corners]) (by simp [corners]),
      hh a b (by simp [corners]) (by simp [corners])⟩
  induction h with
  | start => simp [walkCost, hk]
  | @push s l u a b x T hs hx ih =>
    obtain ⟨e, f, g⟩ := localZero a x b T he
    have h' := ih fun i j h' ↦ he i j (grows _ _ h')
    simpa only [costSplit, walkCost, e, f, g, zero_add] using h'
  | @pop s l u a b x T hs ih =>
    obtain ⟨e, f, g⟩ := localZero a x b T he
    have h' := ih fun i j h' ↦ he i j (grows _ _ h')
    simpa only [costSplit, walkCost, e, f, g, zero_add] using h'
  | copy _ ih => simpa only [costSplit, walkCost, hk, zero_add] using ih he

private theorem edgeIn {r : V} {s : Finset V} {l : List V} {F : List (Face V)}
    (h : Shell r s l F) {a b : V} (he : (net F).Adj a b) : a ∈ s := by
  classical
  induction h with
  | start => simp [net] at he
  | @push s l u v w x T hs hx ih =>
    obtain ⟨hn, f, hf, ha, hb⟩ := he
    rcases List.mem_cons.mp hf with rfl|hf
    · have := rimMem hs v (by simp)
      have := rimMem hs w (by simp)
      simp [corners] at ha
      grind
    exact mem_insert_of_mem (ih ⟨hn, f, hf, ha, hb⟩)
  | @pop s l u v w x T hs ih =>
    obtain ⟨hn, f, hf, ha, hb⟩ := he
    rcases List.mem_cons.mp hf with rfl|hf
    · apply rimMem hs
      simp [corners] at ha
      simp only [List.mem_append, List.mem_cons]; grind
    exact ih ⟨hn, f, hf, ha, hb⟩
  | copy _ ih => exact ih he

private theorem faceExtend {R : V → V → Prop}
    (hs : ∀ a b, R a b → R b a) {a x b : V} {F : List (Face V)}
    (hold : ∀ i j, (net F).Adj i j → R i j) (hax : R a x) (hxb : R x b) (hab : R a b) :
    ∀ i j, (net ((a, x, b) :: F)).Adj i j → R i j := by
  rintro i j ⟨hne, f, hf, hi, hj⟩
  rcases List.mem_cons.mp hf with rfl | hf
  · simp [corners] at hi hj
    grind
  exact hold i j ⟨hne, f, hf, hi, hj⟩

private def changeCost (c : V → Fin 4) (a b : V) := if c a = c b then 0 else 1

open Classical in
private def mismatch (c : V → Fin 4) (g : V → V) (a b : V) :=
  if c a = c b ∧ g a ≠ g b then 1 else 0

private theorem sameRun (c : V → Fin 4) (g : V → V) (a b : V) (l : List V)
    (h : walkCost (changeCost c) a l b = 0) (hg : walkCost (mismatch c g) a l b = 0) :
    g a = g b := by
  induction l generalizing a with
  | nil => simp [walkCost, changeCost, mismatch] at h hg; grind
  | cons x l ih =>
    simp only [walkCost, Nat.add_eq_zero_iff] at h hg
    have e := ih x h.2 hg.2
    simp [changeCost, mismatch] at h hg
    grind

private theorem triStep (c : V → Fin 4) (F : List (Face V)) (a x b : V) :
    colorful ((a, x, b) :: F) c = colorful F c +
      if c a ≠ c x ∧ c x ≠ c b ∧ c a ≠ c b then 1 else 0 := by
  simp only [colorful, List.countP_cons, decide_eq_true_eq, corners, image_insert, image_singleton]
  by_cases h₁ : c a = c x <;> by_cases h₂ : c x = c b <;> by_cases h₃ : c a = c b <;>
    simp [h₁, h₂, h₃]

private def budget (p t z : ℕ) : Prop := t + z + 2 ≤ 2 * p ∧ (z = 0 → t = 0 ∨ t + 4 ≤ 2 * p)

-- Count components by keeping one representative for each monochromatic region. The
-- frontier pays one unit per change of color. When a pop merges two regions, its two
-- lost changes pay for the merger. The last two changes cannot merge different regions.
open Classical in
private theorem colorCharge {r : V} {s : Finset V} {l : List V} {F : List (Face V)}
    (h : Shell r s l F) (c : V → Fin 4) :
    ∃ g : V → V, (∀ a ∈ s, g a ∈ s) ∧ (∀ a b, (net F).Adj a b → c a = c b → g a = g b) ∧
      budget (s.image g).card (colorful F c) (walkCost (changeCost c) r l r) := by
  induction h with
  | start => exact ⟨id, by simp, by simp [net], by simp [budget, colorful, walkCost, changeCost]⟩
  | copy _ ih =>
    obtain ⟨g, hg, he, hb⟩ := ih
    have ck (a : V) : changeCost c a a = 0 := by simp [changeCost]
    exact ⟨g, hg, he, by simpa only [costSplit, walkCost, ck, zero_add] using hb⟩
  | @push s l u a b x F hs hx ih =>
    obtain ⟨g, hg, he, hb⟩ := ih
    have ha := rimMem hs a (by simp)
    have hb' := rimMem hs b (by simp)
    have hz := costZero hs (mismatch c g) (by simp [mismatch]) (by
      intro i j hij; simpa [mismatch] using he i j hij)
    rw [costSplit, walkCost] at hz
    have hab : c a = c b → g a = g b := by
      have hm : mismatch c g a b = 0 := by omega
      simpa [mismatch] using hm
    let v := if c x = c a then g a else if c x = c b then g b else x
    let f (y : V) := if y = x then v else g y
    have old (y) (hy : y ∈ s) : f y = g y := ite_eq_right (by rintro rfl; exact hx hy)
    have fx : f x = v := by simp [f]
    refine ⟨f, ?_, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · rw [fx]; unfold v; split_ifs <;> simp [hg _ ha, hg _ hb']
      rw [old y hy]; exact mem_insert_of_mem (hg y hy)
    · apply faceExtend (R := fun i j ↦ c i = c j → f i = f j)
        (fun _ _ h e ↦ (h e.symm).symm)
      · intro i j hij
        rw [old _ (edgeIn hs hij), old _ (edgeIn hs hij.symm)]
        exact he i j hij
      · rw [old a ha, fx]; unfold v; split_ifs <;> grind
      · rw [old b hb', fx]; unfold v; split_ifs <;> grind
      · rw [old a ha, old b hb']; exact hab
    · rw [image_insert, image_congr old, fx, triStep, costSplit, walkCost, walkCost]
      rw [costSplit, walkCost] at hb
      have hle : (s.image g).card ≤ (insert v (s.image g)).card := card_le_card (subset_insert _ _)
      have hnew (h₁ : c a ≠ c x) (h₂ : c x ≠ c b) :
          (insert v (s.image g)).card = (s.image g).card + 1 := by
        have ev : v = x := by simp [v, Ne.symm h₁, h₂]
        rw [ev, card_insert_of_notMem]
        rintro e
        obtain ⟨y, hy, ey⟩ := mem_image.mp e
        exact hx (ey ▸ hg _ hy)
      unfold budget changeCost at hb ⊢
      split_ifs at * <;> omega
  | @pop s l u a b x F hs ih =>
    obtain ⟨g, hg, he, hb⟩ := ih
    have ha := rimMem hs a (by simp)
    have hb' := rimMem hs b (by simp)
    have hz := costZero hs (mismatch c g) (by simp [mismatch]) (by
      intro i j hij; simpa [mismatch] using he i j hij)
    rw [costSplit, walkCost, walkCost] at hz
    have hax : c a = c x → g a = g x := by
      have hm : mismatch c g a x = 0 := by omega
      simpa [mismatch] using hm
    have hxb : c x = c b → g x = g b := by
      have hm : mismatch c g x b = 0 := by omega
      simpa [mismatch] using hm
    let f (y : V) := if c a = c b ∧ y = g a then g b else y
    refine ⟨f ∘ g, ?_, ?_, ?_⟩
    · intro i hi; simp only [Function.comp_apply, f]; split <;> exact hg _ (by assumption)
    · apply faceExtend (R := fun i j ↦ c i = c j → f (g i) = f (g j))
        (fun _ _ h e ↦ (h e.symm).symm) (fun i j hij e ↦ congrArg f (he i j hij e))
        (fun e ↦ congrArg f (hax e)) (fun e ↦ congrArg f (hxb e))
      intro e; simp [f, e]
    · rw [triStep, costSplit, walkCost]
      rw [costSplit, walkCost, walkCost] at hb
      by_cases hmerge : c a = c b ∧ g a ≠ g b
      · have hne : c a ≠ c x := fun e ↦ hmerge.2 ((hax e).trans (hxb (e.symm.trans hmerge.1)))
        have hne' : c x ≠ c b := fun e ↦ hne (hmerge.1.trans e.symm)
        have hpos : 0 < walkCost (changeCost c) r l a + walkCost (changeCost c) b u r := by
          by_contra! hzero
          have e := sameRun c g r a l (by omega) (by omega)
          have e' := sameRun c g b r u (by omega) (by omega)
          exact hmerge.2 (e.symm.trans e'.symm)
        have hle : (s.image g).card ≤ (s.image (f ∘ g)).card + 1 := by
          apply le_trans _ (card_insert_le (g a) (s.image (f ∘ g)))
          apply card_le_card
          intro y hy
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
          by_cases hia : g i = g a
          · exact mem_insert.mpr (.inl hia)
          exact mem_insert_of_mem (mem_image.mpr ⟨i, hi, by simp [f, hia]⟩)
        have hne'' := Ne.symm hne'
        have hfalse : ¬(c a ≠ c x ∧ c x ≠ c b ∧ c a ≠ c b) := fun e ↦ e.2.2 hmerge.1
        rw [ite_eq_right hfalse]
        simp only [budget, changeCost, hne', hne'', hmerge.1, ↓reduceIte] at hb ⊢
        omega
      · have ef : f ∘ g = g := by
          funext i
          simp only [Function.comp_apply, f]; split <;> grind
        rw [ef]
        unfold budget changeCost at hb ⊢
        split_ifs at * <;> omega

end

private theorem colorBound {r : V} {F : List (Face V)} (h : Shell r univ [r, r] F)
    (c : V → Fin 4) (hc : model (net F) (fiber c)) : colorful F c ≤ 4 := by
  classical
  obtain ⟨g, _, he, hb⟩ := colorCharge h c
  have hle : (univ.image g).card ≤ 4 := by
    have eq (a b : V) (e : c a = c b) : g a = g b := by
      apply (hc.1 (c a)).2 (fun v ↦ g a = g v) _ a (by simp [fiber]) b (by simp [fiber, e]) rfl
      intro i hi j hj hij hgi
      simp [fiber] at hi hj
      exact hgi.trans (he i j hij (hi.trans hj.symm))
    let rep (i : Fin 4) := (hc.1 i).1.choose
    have hrep (i : Fin 4) : c (rep i) = i := (mem_filter.mp (hc.1 i).1.choose_spec).2
    have hs : univ.image g ⊆ univ.image (g ∘ rep) := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨c x, mem_univ _, eq _ _ (hrep _)⟩
    exact (card_le_card hs).trans (card_image_le.trans (by simp))
  have he' := hb.2 (by simp [walkCost, changeCost])
  omega

private def tests (i j : Fin 4) (s : Finset (Fin 4)) :=
  decide (s.card = 3 ∧ i ∈ s ∧ j ∈ s)

private def bit (i j a b : Fin 4) : ℕ := if a = i ∧ b = j ∨ a = j ∧ b = i then 1 else 0

private theorem pairLocal : ∀ i j a x b : Fin 4, i ≠ j →
    (bit i j a x + bit i j x b + bit i j a b) % 2 =
      if tests i j {a, x, b} then 1 else 0 := by
  decide +kernel

section
omit [Fintype V]

private theorem pairParity {r : V} {s : Finset V} {l : List V} {F : List (Face V)}
    (h : Shell r s l F) (c : V → Fin 4) (i j : Fin 4) (hij : i ≠ j) :
    (F.countP fun f ↦ tests i j ((corners f).image c)) % 2 =
      walkCost (fun a b ↦ bit i j (c a) (c b)) r l r % 2 := by
  have zero (a : Fin 4) : bit i j a a = 0 := by unfold bit; split <;> grind
  induction h with
  | start => simp [walkCost, zero]
  | copy _ ih => simpa only [costSplit, walkCost, zero, zero_add] using ih
  | @push s l u a b x F hs hx ih =>
    rw [costSplit, walkCost] at ih
    rw [List.countP_cons, costSplit, walkCost, walkCost]
    simp only [corners, image_insert, image_singleton] at ih ⊢
    have := pairLocal i j (c a) (c x) (c b) hij
    omega
  | @pop s l u a b x F hs ih =>
    rw [costSplit, walkCost, walkCost] at ih
    rw [List.countP_cons, costSplit, walkCost]
    simp only [corners, image_insert, image_singleton] at ih ⊢
    have := pairLocal i j (c a) (c x) (c b) hij
    omega

private theorem potential {r : V} {s : Finset V} {l : List V} {F : List (Face V)}
    (h : Shell r s l F) (c : V → Fin 4) (i j : Fin 4) (hij : i ≠ j)
    (hz : ∀ f ∈ F, ¬tests i j ((corners f).image c) = true) :
    ∃ g : V → ℕ, ∀ a b, (net F).Adj a b → (g a + g b) % 2 = bit i j (c a) (c b) := by
  classical
  let k (a b : V) := bit i j (c a) (c b)
  let law (g : V → ℕ) (a b : V) := (g a + g b) % 2 = k a b
  have sym (g : V → ℕ) (a b : V) (h : law g a b) : law g b a := by
    simpa only [law, k, bit, add_comm, and_comm, or_comm] using h
  have defect (g : V → ℕ) {S : Finset V} {L : List V} {T : List (Face V)}
      (hs : Shell r S L T) (he : ∀ a b, (net T).Adj a b → law g a b) :
      walkCost (fun a b ↦ if law g a b then 0 else 1) r L r = 0 := by
    apply costZero hs
    · intro a; have he' : k a a = 0 := by unfold k bit; split <;> grind
      simp [law, he']; omega
    exact fun a b hab ↦ ite_eq_left (he _ _ hab)
  have parity (a x b : V) (h : ¬tests i j ((corners (a, x, b)).image c) = true) :
      (k a x + k x b + k a b) % 2 = 0 := by
    simp only [corners, image_insert, image_singleton] at h
    exact (pairLocal i j (c a) (c x) (c b) hij).trans (ite_eq_right h)
  have bound (a b : V) : k a b ≤ 1 := by unfold k bit; split <;> decide
  induction h with
  | start => exact ⟨fun _ ↦ 0, by simp [net]⟩
  | copy _ ih => exact ih hz
  | @push s l u a b x F hs hx ih =>
    obtain ⟨g, hg⟩ := ih (fun f hf ↦ hz _ (List.mem_cons_of_mem _ hf))
    have he := defect g hs hg
    rw [costSplit, walkCost] at he
    have hab : law g a b := by split_ifs at he <;> first | assumption | omega
    have han : a ≠ x := fun e ↦ hx (e ▸ rimMem hs a (by simp))
    have hbn : b ≠ x := fun e ↦ hx (e ▸ rimMem hs b (by simp))
    let f (y : V) := if y = x then g a + k a x else g y
    have hpar := parity a x b (hz _ List.mem_cons_self)
    have e₁ := bound a x
    have e₂ := bound x b
    refine ⟨f, faceExtend (sym f) ?_ ?_ ?_ ?_⟩
    · intro p q e
      have hp : p ≠ x := fun h' ↦ hx (h' ▸ edgeIn hs e)
      have hq : q ≠ x := fun h' ↦ hx (h' ▸ edgeIn hs e.symm)
      simpa only [law, f, ite_eq_right hp, ite_eq_right hq] using hg p q e
    · simp only [law, f, ite_eq_right han, ↓reduceIte]; omega
    · unfold law at hab
      simp only [law, f, ite_eq_right hbn, ↓reduceIte]; omega
    · simpa only [law, f, ite_eq_right han, ite_eq_right hbn] using hab
  | @pop s l u a b x F hs ih =>
    obtain ⟨g, hg⟩ := ih (fun f hf ↦ hz _ (List.mem_cons_of_mem _ hf))
    have he := defect g hs hg
    rw [costSplit, walkCost, walkCost] at he
    have e : law g a x ∧ law g x b := by
      split_ifs at he <;> first | exact ⟨by assumption, by assumption⟩ | omega
    refine ⟨g, faceExtend (sym g) hg e.1 e.2 ?_⟩
    have hpar := parity a x b (hz _ List.mem_cons_self)
    have := bound a b
    unfold law at e ⊢
    omega

end

private theorem pairCount {r : V} {F : List (Face V)} (h : Shell r univ [r, r] F)
    (c : V → Fin 4) (i j : Fin 4) (hij : i ≠ j) :
    let t := F.countP fun f ↦ tests i j ((corners f).image c)
    t % 2 = 0 ∧ (model (net F) (fiber c) → 0 < t) := by
  have zero (a : Fin 4) : bit i j a a = 0 := by unfold bit; split <;> grind
  refine ⟨by simpa [walkCost, zero] using pairParity h c i j hij, ?_⟩
  intro hc
  by_contra! he
  obtain ⟨g, hg⟩ := potential h c i j hij (List.countP_eq_zero.mp (Nat.eq_zero_of_le_zero he))
  let v (a : Fin 4) := (hc.1 a).1.choose
  have val (a : Fin 4) (x : V) (hx : x ∈ fiber c a) : g (v a) % 2 = g x % 2 := by
    apply (hc.1 a).2 (fun y ↦ g (v a) % 2 = g y % 2) _ _ (hc.1 a).1.choose_spec x hx rfl
    intro u hu w hw euw e
    have := hg u w euw
    rw [(mem_filter.mp hu).2, (mem_filter.mp hw).2, zero] at this
    omega
  have across (a b : Fin 4) (hne : a ≠ b) : (g (v a) + g (v b)) % 2 = bit i j a b := by
    obtain ⟨x, hx, y, hy, hxy⟩ := (hc.2 a b hne).2
    have := hg x y hxy
    rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2] at this
    have := val a x hx
    have := val b y hy
    omega
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
    have hh : ∀ u v : Fin 4, ∃ k : Fin 4, k ≠ u ∧ k ≠ v := by decide
    exact hh i j
  have e₀ := across i j hij
  have e₁ := across k i hki
  have e₂ := across k j hkj
  simp [bit, hki, hkj] at e₀ e₁ e₂
  omega

private def number (s : Finset (Fin 4)) (i j : Fin 4) := if tests i j s then 1 else 0

private def once (s t : Finset (Fin 4)) : ℕ := if s = t then 1 else 0

private theorem enumerateFaces : ∀ s : Finset (Fin 4),
    let a := once s {0, 1, 2}
    let b := once s {0, 1, 3}
    let c := once s {0, 2, 3}
    let d := once s {1, 2, 3}
    (if s.card = 3 then 1 else 0) = a + b + c + d ∧
      number s 0 1 = a + b ∧ number s 0 2 = a + c ∧ number s 1 2 = a + d ∧
      number s 0 3 = b + c ∧ number s 1 3 = b + d ∧ number s 2 3 = c + d := by
  decide +kernel

private theorem fourColors {r : V} {F : List (Face V)} (h : Shell r univ [r, r] F)
    (c : V → Fin 4) :
    (model (net F) (fiber c) → tri F c {0, 1, 2} = 1) ∧
    ((∀ v, c v ≠ 3) → Even (tri F c {0, 1, 2})) := by
  let N (L : List (Face V)) (i j : Fin 4) := L.countP fun f ↦ tests i j ((corners f).image c)
  have sums (L : List (Face V)) :
      let a := tri L c {0, 1, 2}
      let b := tri L c {0, 1, 3}
      let d := tri L c {0, 2, 3}
      let e := tri L c {1, 2, 3}
      colorful L c = a + b + d + e ∧
        N L 0 1 = a + b ∧ N L 0 2 = a + d ∧ N L 1 2 = a + e ∧
        N L 0 3 = b + d ∧ N L 1 3 = b + e ∧ N L 2 3 = d + e := by
    induction L with
    | nil => simp [N, tri, colorful]
    | cons f L ih =>
      have e := enumerateFaces ((corners f).image c)
      simp only [N, tri, colorful, List.countP_cons, decide_eq_true_eq, number, once] at e ih ⊢
      omega
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := sums F
  constructor
  · intro hc
    have bound (i j : Fin 4) (hij : i ≠ j) : 2 ≤ N F i j := by
      have hi : N F i j % 2 = 0 := (pairCount h c i j hij).1
      have hj : 0 < N F i j := (pairCount h c i j hij).2 hc
      omega
    have := colorBound h c hc
    have := bound 0 1 (by decide)
    have := bound 0 2 (by decide)
    have := bound 1 2 (by decide)
    have := bound 0 3 (by decide)
    have := bound 1 3 (by decide)
    have := bound 2 3 (by decide)
    omega
  · intro hc
    have hz : tri F c {0, 1, 3} = 0 := by
      apply List.countP_eq_zero.mpr
      intro f _ he
      have hh : 3 ∈ (corners f).image c := by rw [of_decide_eq_true he]; simp
      obtain ⟨v, _, hv⟩ := mem_image.mp hh
      exact hc v hv
    have hp : N F 0 1 % 2 = 0 := (pairCount h c 0 1 (by decide)).1
    rw [h₁, hz, add_zero] at hp
    exact Nat.even_iff.mpr hp

section
omit [Fintype V]
variable {H : SimpleGraph V} {A B C : Finset V}

private theorem touch.symm (h : touch H A B) : touch H B A := by
  obtain ⟨a, ha, b, hb, he⟩ := h
  exact ⟨b, hb, a, ha, he.symm⟩

private theorem touch.grow (h : touch H A B) {D : Finset V} (ha : A ⊆ C) (hb : B ⊆ D) :
    touch H C D := by
  obtain ⟨a, ea, b, eb, he⟩ := h
  exact ⟨a, ha ea, b, hb eb, he⟩

private theorem oneLinked (x : V) : linked H {x} := by simp [linked]

open Classical in
private theorem linked.union (ha : linked H A) (hb : linked H B)
    (h : ∃ a ∈ A, ∃ b ∈ B, a = b ∨ H.Adj a b) : linked H (A ∪ B) := by
  obtain ⟨a, ea, b, eb, e⟩ := h
  refine ⟨⟨a, mem_union_left _ ea⟩, ?_⟩
  intro p hp x hx y hy px
  have left := ha.2 p (fun _ u _ v ↦ hp _ (mem_union_left _ u) _ (mem_union_left _ v))
  have right := hb.2 p (fun _ u _ v ↦ hp _ (mem_union_right _ u) _ (mem_union_right _ v))
  have he : p a ↔ p b := by
    rcases e with rfl|h
    · rfl
    exact ⟨hp _ (mem_union_left _ ea) _ (mem_union_right _ eb) h,
      hp _ (mem_union_right _ eb) _ (mem_union_left _ ea) h.symm⟩
  have pa := (mem_union.mp hx).elim (fun hx ↦ left x hx a ea px)
    (fun hx ↦ he.mpr (right x hx b eb px))
  exact (mem_union.mp hy).elim (fun hy ↦ left a ea y hy pa)
    (fun hy ↦ right b eb y hy (he.mp pa))

open Classical in
private theorem linked.add (ha : linked H A) {x y : V} (hy : y ∈ A) (he : H.Adj y x) :
    linked H (insert x A) := by
  simpa using (oneLinked x).union ha ⟨x, mem_singleton_self _, y, hy, .inr he.symm⟩

private theorem connectedInduction (h : H.Connected) (p : V → Prop) {x : V} (hx : p x)
    (step : ∀ a b, H.Adj a b → p a → p b) (y : V) : p y := by
  obtain ⟨w⟩ := h x y
  induction w with
  | nil => exact hx
  | cons ha _ ih => exact ih (step _ _ ha hx)

private theorem model.unique {ι : Type} {A : ι → Finset V} (h : model H A)
    {x : V} {i j : ι} (hx : x ∈ A i) (hy : x ∈ A j) : i = j := by
  by_contra hn
  exact disjoint_left.mp (h.2 _ _ hn).1 hx hy

end

omit [Fintype V] in
private theorem extendModel [Finite V] {ι : Type} [Finite ι] [Nonempty ι] {H : SimpleGraph V}
    (h : H.Connected) {A : ι → Finset V} (ha : model H A) :
    ∃ B, model H B ∧ (∀ i, A i ⊆ B i) ∧ ∀ v, ∃ i, v ∈ B i := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite ι
  let ok (B : ι → Finset V) := model H B ∧ ∀ i, A i ⊆ B i
  let cover (B : ι → Finset V) := univ.biUnion B
  obtain ⟨B, hb, hmax⟩ := exists_max_image (univ.filter ok) (fun B ↦ (cover B).card)
    ⟨A, mem_filter.mpr ⟨mem_univ _, ha, fun _ ↦ Subset.rfl⟩⟩
  obtain ⟨hm, hsub⟩ := (mem_filter.mp hb).2
  refine ⟨B, hm, hsub, ?_⟩
  let i₀ := Classical.arbitrary ι
  obtain ⟨x, hx⟩ := (hm.1 i₀).1
  apply connectedInduction h (fun v ↦ ∃ i, v ∈ B i) (x := x) ⟨i₀, hx⟩
  rintro a b he ⟨i, hi⟩
  by_contra! hn
  let D (j : ι) := if j = i then insert b (B j) else B j
  have inc (j : ι) : B j ⊆ D j := by unfold D; split <;> simp
  have hd : ok D := by
    refine ⟨⟨?_, ?_⟩, fun j ↦ (hsub j).trans (inc j)⟩
    · intro j; unfold D
      split
      next e => subst j; exact (hm.1 i).add hi he
      exact hm.1 j
    intro j k hjk
    refine ⟨?_, (hm.2 j k hjk).2.grow (inc j) (inc k)⟩
    have := (hm.2 j k hjk).1
    simp only [disjoint_left, D] at this ⊢
    intro v hv hv'
    split_ifs at hv hv' <;> grind
  have hlt : cover B ⊂ cover D := by
    constructor
    · intro y hy
      obtain ⟨j, hj, e⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨j, hj, inc _ e⟩
    intro e
    have hbd : b ∈ cover D := mem_biUnion.mpr ⟨i, mem_univ _, by simp [D]⟩
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp (e hbd)
    exact hn j hj
  exact (card_lt_card hlt).not_ge (hmax D (mem_filter.mpr ⟨mem_univ _, hd⟩))

private theorem coarsen {ι : Type} {H : SimpleGraph V} {A : ι → Finset V}
    (h : model H A) {c : V → ι} (hc : ∀ v, v ∈ A (c v))
    (f : ι → Fin 4) (hf : Function.Surjective f) : model H (fiber (f ∘ c)) := by
  have sub (a : ι) (i : Fin 4) (e : f a = i) : A a ⊆ fiber (f ∘ c) i := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (congrArg f (h.unique (hc x) hx)).trans e⟩
  constructor
  · intro i
    obtain ⟨a, ha⟩ := hf i
    refine ⟨(h.1 a).1.mono (sub a i ha), ?_⟩
    intro p hp x hx y hy px
    have path (j : ι) (hj : f j = i) := (h.1 j).2 p (fun u hu v hv ↦
      hp u (sub j i hj hu) v (sub j i hj hv))
    have ex : f (c x) = i := (mem_filter.mp hx).2
    have ey : f (c y) = i := (mem_filter.mp hy).2
    by_cases e : c x = c y
    · exact path _ ex _ (hc x) _ (e.symm ▸ hc y) px
    obtain ⟨u, hu, v, hv, euv⟩ := (h.2 _ _ e).2
    exact path _ ey _ hv _ (hc y) (hp _ (sub _ _ ex hu) _ (sub _ _ ey hv) euv
      (path _ ex _ (hc x) _ hu px))
  · intro i j hij
    obtain ⟨a, ha⟩ := hf i
    obtain ⟨b, hb⟩ := hf j
    have hn : a ≠ b := fun e ↦ hij (ha.symm.trans ((congrArg f e).trans hb))
    exact ⟨disjoint_left.mpr fun _ hi hj ↦
      hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2),
      (h.2 _ _ hn).2.grow (sub a i ha) (sub b j hb)⟩

private theorem noFive {r : V} {F : List (Face V)} (h : Shell r univ [r, r] F)
    (A : Fin 5 → Finset V) : ¬model (net F) A := by
  intro hA
  obtain ⟨B, hm, _, hall⟩ := extendModel (shellConnected h) hA
  choose c hc using hall
  let f : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]
  let g : Fin 5 → Fin 4 := ![3, 1, 2, 3, 0]
  let k : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]
  have eq : ∀ a b d : Fin 5,
      once {k a, k b, k d} {0, 1, 2} =
        once {f a, f b, f d} {0, 1, 2} + once {g a, g b, g d} {0, 1, 2} := by
    unfold f g k
    decide +kernel
  have split (L : List (Face V)) : tri L (k ∘ c) {0, 1, 2} =
      tri L (f ∘ c) {0, 1, 2} + tri L (g ∘ c) {0, 1, 2} := by
    induction L with
    | nil => rfl
    | cons t L ih =>
      have e := eq (c t.1) (c t.2.1) (c t.2.2)
      simp only [tri, List.countP_cons, decide_eq_true_eq, corners, image_insert, image_singleton,
        Function.comp_apply, once] at e ih ⊢
      omega
  have one (a : Fin 5 → Fin 4) (ha : Function.Surjective a) :=
    (fourColors h _).1 (coarsen hm hc a ha)
  have e := split F
  rw [one f (by unfold Function.Surjective f; decide),
    one g (by unfold Function.Surjective g; decide),
    one k (by unfold Function.Surjective k; decide)] at e
  omega

/-! ### Layered partitions

Grow a family of pieces from the root. The earlier neighbors of an uncovered component form
a clique of at most three pieces. Label each vertex of the component by the first piece reached
on a shortest path to the root. With three neighbors, recoloring the component by these labels
changes the parity of the number of faces with all three labels. A face witnessing the change
selects at most three paths whose union touches every neighboring piece.
-/

open Classical in
private def near (H : SimpleGraph V) (P : Finset (Finset V)) (A : Finset V) :=
  P.filter fun B ↦ touch H B A

private def outside (P : Finset (Finset V)) (A : Finset V) := ∀ B ∈ P, Disjoint A B

private def thin (d : V → ℕ) (A : Finset V) : Prop :=
  ∀ n, (A.filter fun v ↦ d v = n).card ≤ 3

private structure Pieces (H : SimpleGraph V) (d : V → ℕ)
    (P : Finset (Finset V)) (ord : Finset V → ℕ) : Prop where
  good : ∀ A ∈ P, linked H A ∧ thin d A
  separate : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B ∧ ord A ≠ ord B
  past : ∀ A ∈ P, let s := (near H P A).filter fun B ↦ ord B < ord A
                  s.card ≤ 3 ∧ ∀ B ∈ s, ∀ C ∈ s, B ≠ C → touch H B C
  boundary : ∀ C, linked H C → outside P C → ∀ A ∈ near H P C, ∀ B ∈ near H P C,
    A ≠ B → touch H A B

section
omit [Fintype V]
variable {H : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)} {o : Finset V → ℕ}
  {C : Finset V}

private theorem boundaryModel (hp : Pieces H d P o) (hc : linked H C) (ho : outside P C)
    {k : ℕ} (a : Fin k → Finset V) (ha : ∀ i, a i ∈ near H P C) (hi : Function.Injective a) :
    model H (Fin.snoc (α := fun _ ↦ Finset V) a C) := by
  classical
  have mem (i : Fin k) := (mem_filter.mp (ha i)).1
  have cross (i : Fin k) := (mem_filter.mp (ha i)).2
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => simpa using hc
    | cast i => simpa using (hp.good _ (mem i)).1
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact fun h ↦ (h rfl).elim
  · rename_i j
    intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨ho _ (mem j), (cross j).symm⟩
  · rename_i i
    intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨(ho _ (mem i)).symm, cross i⟩
  · rename_i i j
    intro hne
    have hn := hi.ne (fun e ↦ hne (congrArg Fin.castSucc e) : i ≠ j)
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact ⟨(hp.separate _ (mem i) _ (mem j) hn).1, hp.boundary _ hc ho _ (ha i) _ (ha j) hn⟩

private def Seed (H : SimpleGraph V) (S : Finset (Finset V)) (C : Finset V)
    (lab : V → Finset V) (U : Finset V) : Prop :=
  U.Nonempty ∧ U ⊆ C ∧ U.card ≤ 3 ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → H.Adj x y) ∧
    ∀ A ∈ S, (∃ x ∈ U, lab x = A) ∨ touch H A U

private theorem smallSeed (hc : linked H C) (hs : (near H P C).card ≤ 2)
    (lab : V → Finset V) (hl : ∀ x ∈ C, lab x ∈ near H P C) :
    ∃ U, Seed H (near H P C) C lab U := by
  classical
  let S := near H P C
  have cover (A B : Finset V) (ha : A ∈ S) (hb : B ∈ S) (hne : A ≠ B) : S = {A, B} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩)
    rwa [card_pair hne]
  by_cases he : ∃ x ∈ C, ∃ y ∈ C, H.Adj x y ∧ lab x ≠ lab y
  · obtain ⟨x, hx, y, hy, hxy, hne⟩ := he
    refine ⟨{x, y}, ⟨x, by simp⟩, insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩,
      card_le_two.trans (by decide), ?_, ?_⟩
    · intro a ha b hb hn
      have := hxy.symm
      simp at ha hb; grind
    · intro A ha
      left
      rw [show near H P C = _ from cover _ _ (hl x hx) (hl y hy) hne] at ha
      simp at ha ⊢; grind
  obtain ⟨x, hx⟩ := hc.1
  have const (y : V) (hy : y ∈ C) : lab y = lab x := by
    apply hc.2 (fun z ↦ lab z = lab x) _ _ hx _ hy rfl
    intro u hu v hv e heq
    exact (not_ne_iff.mp (fun hn ↦ he ⟨u, hu, v, hv, e, hn⟩)).symm.trans heq
  have pick : ∃ y ∈ C, ∀ A ∈ S, A ≠ lab x → touch H A {y} := by
    by_cases ht : ∃ B ∈ S, B ≠ lab x
    · obtain ⟨B, hb, hn⟩ := ht
      obtain ⟨b, eb, y, ey, hby⟩ := (mem_filter.mp hb).2
      refine ⟨y, ey, fun A ha hne ↦ ?_⟩
      rw [cover _ _ hb (hl x hx) hn] at ha
      have ha' : A = B := (mem_insert.mp ha).resolve_right (by simpa using hne)
      subst A
      exact ⟨b, eb, y, mem_singleton_self _, hby⟩
    exact ⟨x, hx, fun A ha hne ↦ (ht ⟨A, ha, hne⟩).elim⟩
  obtain ⟨y, hy, hhit⟩ := pick
  refine ⟨{y}, singleton_nonempty _, singleton_subset_iff.mpr hy, by simp, by simp, ?_⟩
  intro A ha
  by_cases ha' : A = lab x
  · exact .inl ⟨y, mem_singleton_self _, (const y hy).trans ha'.symm⟩
  exact .inr (hhit A ha ha')

private theorem exitPart (hm : ∀ x ∉ C, (∃ y ∈ C, H.Adj x y) → ∃ A ∈ P, x ∈ A)
    {x y : V} (hx : x ∈ C) (hy : y ∉ C) (e : H.Adj x y) :
    ∃ A ∈ near H P C, y ∈ A := by
  classical
  obtain ⟨A, ha, hya⟩ := hm y hy ⟨x, hx, e.symm⟩
  exact ⟨A, mem_filter.mpr ⟨ha, y, hya, x, hx, e.symm⟩, hya⟩

private theorem arm {r : V} (h : H.Connected) (hr : r ∉ C)
    (hm : ∀ x ∉ C, (∃ y ∈ C, H.Adj x y) → ∃ A ∈ P, x ∈ A) (x : V) (hx : x ∈ C) :
    ∃ A ∈ near H P C, ∃ Z ⊆ C, x ∈ Z ∧ linked H Z ∧ touch H A Z ∧
      (∀ y ∈ Z, H.dist r y ≤ H.dist r x) ∧ Set.InjOn (H.dist r) ↑Z := by
  classical
  induction x using (measure (H.dist r)).wf.induction with
  | h x ih =>
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist x r
    cases p with
    | nil => exact (hr hx).elim
    | @cons x y r' he p =>
      have hlt : H.dist r y < H.dist r x := by
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hp
        have hl := SimpleGraph.dist_le p
        rw [SimpleGraph.dist_comm] at hl
        omega
      by_cases hy : y ∈ C
      · obtain ⟨A, ha, Z, hs, hz, hZ, ht, hb, hi⟩ := ih y hlt hy
        have ne (a : V) (ea : a ∈ Z) : H.dist r a < H.dist r x := (hb _ ea).trans_lt hlt
        refine ⟨A, ha, insert x Z, insert_subset hx hs, mem_insert_self _ _, hZ.add hz he.symm,
          ht.grow Subset.rfl (subset_insert _ _), ?_, ?_⟩
        · intro a ea
          rcases mem_insert.mp ea with rfl | ea
          · exact le_rfl
          exact (ne a ea).le
        · intro a ea b eb e
          rcases mem_insert.mp ea with rfl | ea' <;> rcases mem_insert.mp eb with rfl | eb'
          · rfl
          · exact ((ne _ eb').ne e.symm).elim
          · exact ((ne _ ea').ne e).elim
          exact hi ea' eb' e
      obtain ⟨A, ha, hya⟩ := exitPart hm hx hy he
      exact ⟨A, ha, {x}, singleton_subset_iff.mpr hx, mem_singleton_self _, oneLinked _,
        ⟨y, hya, x, mem_singleton_self _, he.symm⟩, by simp, by simp⟩

end

private theorem boundarySize {r : V} {F : List (Face V)} (h : Shell r univ [r, r] F)
    {P : Finset (Finset V)} {o : Finset V → ℕ} (hp : Pieces (net F) ((net F).dist r) P o)
    {C : Finset V} (hc : linked (net F) C) (ho : outside P C) : (near (net F) P C).card ≤ 3 := by
  by_contra! hlt
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ ↥(near (net F) P C)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; exact hlt)
  exact noFive h _ (boundaryModel hp hc ho (fun i ↦ (e i).val) (fun i ↦ (e i).property)
    (Subtype.val_injective.comp e.injective))

private theorem largeSeed {r : V} {F : List (Face V)} (h : Shell r univ [r, r] F)
    {P : Finset (Finset V)} {o : Finset V → ℕ} (hp : Pieces (net F) ((net F).dist r) P o)
    {C : Finset V} (hc : linked (net F) C) (ho : outside P C)
    (hm : ∀ x ∉ C, (∃ y ∈ C, (net F).Adj x y) → ∃ A ∈ P, x ∈ A)
    (hs : (near (net F) P C).card = 3) (lab : V → Finset V)
    (hl : ∀ x ∈ C, lab x ∈ near (net F) P C) :
    ∃ U, Seed (net F) (near (net F) P C) C lab U := by
  classical
  let S := near (net F) P C
  let e : ↥S ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)
  let A (i : Fin 3) := (e.symm i).val
  let Q : Fin 4 → Finset V := Fin.snoc (α := fun _ ↦ Finset V) A C
  have hQ : model (net F) Q := boundaryModel hp hc ho A (fun i ↦ (e.symm i).property)
    (Subtype.val_injective.comp e.symm.injective)
  obtain ⟨B, hB, hinc, hall⟩ := extendModel (shellConnected h) hQ
  choose c hmem using hall
  have old (D : Finset V) (hd : D ∈ S) {y : V} (hy : y ∈ D) :
      c y = (e ⟨D, hd⟩).castSucc := by
    apply hB.unique (hmem y)
    apply hinc
    simpa [Q, A] using hy
  have inner (y : V) (hy : y ∈ C) : c y = 3 := by
    apply hB.unique (hmem y)
    apply hinc
    change y ∈ Q (Fin.last 3)
    simpa only [Q, Fin.snoc_last] using hy
  have fixed (x : V) (hx : c x = 3) : x ∈ C := by
    obtain ⟨y, hy⟩ := hc.1
    have hy' := hmem y
    have hx' := hmem x
    rw [inner y hy] at hy'
    rw [hx] at hx'
    apply (hB.1 3).2 (fun z ↦ z ∈ C) _ _ hy' _ hx' hy
    intro a _ b hb hab ha
    by_contra hbc
    obtain ⟨D, hd, hbd⟩ := exitPart hm ha hbc hab
    exact Fin.castSucc_ne_last (e ⟨D, hd⟩) ((old D hd hbd).symm.trans (hB.unique (hmem b) hb))
  let d (x : V) := if hx : x ∈ C then (e ⟨lab x, hl x hx⟩).castSucc else c x
  have hd (x : V) : d x ≠ 3 := by
    unfold d; split
    next hx => exact Fin.castSucc_ne_last _
    next hx => exact fun h' ↦ hx (fixed x h')
  have count := (fourColors h c).1 (coarsen hB hmem id Function.surjective_id)
  have even := (fourColors h d).2 hd
  have existsFace : ∃ f ∈ F, (corners f).image d = {0, 1, 2} ∧ ∃ x ∈ corners f, x ∈ C := by
    by_contra! hn
    have et : tri F d {0, 1, 2} = tri F c {0, 1, 2} := by
      apply List.countP_congr
      intro f hf
      simp only [decide_eq_true_eq]
      by_cases he : ∃ x ∈ corners f, x ∈ C
      · obtain ⟨x, hx, hxc⟩ := he
        have hne : (corners f).image c ≠ {0, 1, 2} := by
          intro e'
          have : 3 ∈ (corners f).image c := mem_image.mpr ⟨x, hx, inner x hxc⟩
          rw [e'] at this
          exact (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4))) this
        exact iff_of_false (fun h' ↦ hn f hf h' x hx hxc) hne
      have same : (corners f).image d = (corners f).image c := by
        apply image_congr
        intro y hy
        exact dite_eq_right (fun h' ↦ he ⟨y, hy, h'⟩)
      rw [same]
    rw [et, count] at even
    exact (by decide : ¬Even (1 : ℕ)) even
  obtain ⟨f, hf, ht, x, hx, hxc⟩ := existsFace
  let U := corners f ∩ C
  have hxu : x ∈ U := mem_inter.mpr ⟨hx, hxc⟩
  have hcard : (corners f).card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
  refine ⟨U, ⟨x, hxu⟩, inter_subset_right, (card_le_card inter_subset_left).trans hcard, ?_, ?_⟩
  · intro a ha b hb hn
    exact ⟨hn, f, hf, (mem_inter.mp ha).1, (mem_inter.mp hb).1⟩
  intro D hD
  have key : (e ⟨D, hD⟩).castSucc ∈ (corners f).image d := by
    rw [ht]
    have hall' : ∀ i : Fin 3, i.castSucc ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
    exact hall' _
  obtain ⟨y, hy, he⟩ := mem_image.mp key
  have decode {E : Finset V} {hE : E ∈ S} (he' : d y = (e ⟨E, hE⟩).castSucc) : E = D :=
    congrArg Subtype.val (e.injective (Fin.castSucc_injective _ (he'.symm.trans he)))
  by_cases hcy : y ∈ C
  · left
    exact ⟨y, mem_inter.mpr ⟨hy, hcy⟩, decode (hE := hl y hcy) (dite_eq_left hcy)⟩
  have hxy : (net F).Adj x y := ⟨fun g ↦ hcy (g ▸ hxc), f, hf, hx, hy⟩
  obtain ⟨E, hE, hyE⟩ := exitPart hm hxc hcy hxy
  have ee : E = D :=
    decode (hE := hE) ((show d y = c y from dite_eq_right hcy).trans (old E hE hyE))
  exact .inr ⟨y, ee ▸ hyE, x, hxu, hxy.symm⟩

private theorem tripod {r : V} {F : List (Face V)} (h : Shell r univ [r, r] F)
    {P : Finset (Finset V)} {o : Finset V → ℕ} (hp : Pieces (net F) ((net F).dist r) P o)
    (hr : ∃ B ∈ P, r ∈ B) (C : Finset V) (hc : linked (net F) C) (ho : outside P C)
    (hm : ∀ x ∉ C, (∃ y ∈ C, (net F).Adj x y) → ∃ A ∈ P, x ∈ A) :
    ∃ Z ⊆ C, linked (net F) Z ∧ thin ((net F).dist r) Z ∧
      ∀ A ∈ near (net F) P C, touch (net F) A Z := by
  classical
  obtain ⟨R, er, hr⟩ := hr
  have hn : r ∉ C := fun e ↦ disjoint_left.mp (ho R er) e hr
  have arms (x : V) (hx : x ∈ C) : ∃ A Z, A ∈ near (net F) P C ∧ Z ⊆ C ∧ x ∈ Z ∧
      linked (net F) Z ∧ touch (net F) A Z ∧ Set.InjOn ((net F).dist r) ↑Z := by
    obtain ⟨A, e, Z, hs, hz, hl, ht, _, hi⟩ := arm (shellConnected h) hn hm x hx
    exact ⟨A, Z, e, hs, hz, hl, ht, hi⟩
  choose! lab path hl hs hm' hlinked ht hi using arms
  obtain ⟨U, hU, hsub, hu, hcl, hhit⟩ : ∃ U, Seed (net F) (near (net F) P C) C lab U := by
    rcases (boundarySize h hp hc ho).eq_or_lt with e | e
    · exact largeSeed h hp hc ho hm e lab hl
    exact smallSeed hc (by omega) lab hl
  let Z := U.biUnion path
  have incl (x : V) (hx : x ∈ U) : path x ⊆ Z := fun _ hy ↦ mem_biUnion.mpr ⟨x, hx, hy⟩
  have sub : U ⊆ Z := fun x hx ↦ incl x hx (hm' x (hsub hx))
  refine ⟨Z, ?_, ⟨hU.mono sub, ?_⟩, ?_, ?_⟩
  · intro v hv
    obtain ⟨a, ha, e⟩ := mem_biUnion.mp hv
    exact hs a (hsub ha) e
  · intro p he x hx y hy px
    obtain ⟨a, ha, ea⟩ := mem_biUnion.mp hx
    obtain ⟨b, hb, eb⟩ := mem_biUnion.mp hy
    have walk (u : V) (eu : u ∈ U) := (hlinked u (hsub eu)).2 p
      (fun _ w _ z ↦ he _ (incl u eu w) _ (incl u eu z))
    have pa := walk a ha x ea a (hm' a (hsub ha)) px
    have pb : p b := by
      by_cases e : a = b
      · exact e ▸ pa
      exact he a (sub ha) b (sub hb) (hcl _ ha _ hb e) pa
    exact walk b hb b (hm' b (hsub hb)) y eb pb
  · intro n
    rw [show Z = U.biUnion path from rfl, filter_biUnion]
    refine (card_biUnion_le_card_mul _ _ 1 ?_).trans (by simpa using hu)
    intro a ha
    refine card_le_one.mpr ?_
    intro x hx y hy
    exact hi a (hsub ha) (mem_filter.mp hx).1 (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · intro A ha
    rcases hhit A ha with ⟨x, hx, rfl⟩ | he
    · exact (ht x (hsub hx)).grow Subset.rfl (incl x hx)
    exact he.grow Subset.rfl sub

section
omit [Fintype V]

open Classical in
private theorem insertPiece {H : SimpleGraph V} {d : V → ℕ} {P : Finset (Finset V)}
    {o : Finset V → ℕ} (hp : Pieces H d P o) {C Z : Finset V} (hc : linked H C)
    (ho : outside P C) (hm : ∀ x ∉ C, (∃ y ∈ C, H.Adj x y) → ∃ A ∈ P, x ∈ A)
    (hs : (near H P C).card ≤ 3) (hz : Z ⊆ C) (hZ : linked H Z) (ht : thin d Z)
    (hh : ∀ A ∈ near H P C, touch H A Z) : Z ∉ P ∧ ∃ a, Pieces H d (insert Z P) a := by
  have nz : Z ∉ P := by
    obtain ⟨x, hx⟩ := hZ.1
    exact fun e ↦ disjoint_left.mp (ho Z e) (hz hx) hx
  let a (B : Finset V) := if B = Z then P.sup o + 1 else o B
  have ne (B : Finset V) (hb : B ∈ P) : B ≠ Z := fun e ↦ nz (e ▸ hb)
  have old (B : Finset V) (hb : B ∈ P) : a B = o B := ite_eq_right (ne B hb)
  have lt (B : Finset V) (hb : B ∈ P) : a B < a Z := by
    rw [old B hb, show a Z = P.sup o + 1 by simp [a]]
    exact Nat.lt_succ_of_le (le_sup hb)
  have meeting (D : Finset V) (hd : linked H D) (ey : outside P D) (he : touch H Z D)
      (A : Finset V) (ha : A ∈ near H P D) : touch H A Z := by
    have step (x y : V) (hx : x ∈ C) (hy : y ∈ D) (e : H.Adj x y) : y ∈ C := by
      by_contra hy'
      obtain ⟨B, hb, hyb⟩ := hm y hy' ⟨x, hx, e.symm⟩
      exact disjoint_left.mp (ey B hb) hy hyb
    obtain ⟨x, hx, y, hy, e⟩ := he
    have hdy := step x y (hz hx) hy e
    have sub : D ⊆ C := fun z hz' ↦ hd.2 (fun w ↦ w ∈ C)
      (fun i _ j hj e hi ↦ step i j hi hj e) y hy z hz' hdy
    obtain ⟨hp', hAD⟩ := mem_filter.mp ha
    exact hh A (mem_filter.mpr ⟨hp', hAD.grow Subset.rfl sub⟩)
  refine ⟨nz, a, ?_, ?_, ?_, ?_⟩
  · intro B hb
    rcases mem_insert.mp hb with rfl | hb'
    · exact ⟨hZ, ht⟩
    exact hp.good _ hb'
  · intro A ha B hb hn
    rcases mem_insert.mp ha with ea | ha' <;> rcases mem_insert.mp hb with eb | hb'
    · exact (hn (ea.trans eb.symm)).elim
    · subst A; exact ⟨(ho _ hb').mono_left hz, (lt _ hb').ne'⟩
    · subst B; exact ⟨((ho _ ha').mono_left hz).symm, (lt _ ha').ne⟩
    rw [old _ ha', old _ hb']
    exact hp.separate _ ha' _ hb' hn
  · intro A ha
    rcases mem_insert.mp ha with ea|ha'
    · subst A
      have sub : ((near H (insert Z P) Z).filter fun B ↦ a B < a Z) ⊆ near H P C := by
        intro B hb
        obtain ⟨hb, hlt⟩ := mem_filter.mp hb
        obtain ⟨hb, htouch⟩ := mem_filter.mp hb
        have hb' := (mem_insert.mp hb).resolve_left (fun e ↦ hlt.ne (congrArg a e))
        exact mem_filter.mpr ⟨hb', htouch.grow Subset.rfl hz⟩
      exact ⟨(card_le_card sub).trans hs, fun B hb D hd ↦ hp.boundary C hc ho B (sub hb) D (sub hd)⟩
    have sub : ((near H (insert Z P) A).filter fun B ↦ a B < a A) ⊆
        (near H P A).filter fun B ↦ o B < o A := by
      intro B hb
      obtain ⟨hb, hlt⟩ := mem_filter.mp hb
      obtain ⟨hb, htouch⟩ := mem_filter.mp hb
      have hb' := (mem_insert.mp hb).resolve_left (fun e ↦
        (hlt.trans (lt _ ha')).ne (congrArg a e))
      rw [old _ ha', old _ hb'] at hlt
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb', htouch⟩, hlt⟩
    have prev := hp.past A ha'
    exact ⟨(card_le_card sub).trans prev.1, fun B hb D hd ↦ prev.2 B (sub hb) D (sub hd)⟩
  · intro D hd ed A ha B hb hn
    have ey : outside P D := fun W hw ↦ ed W (mem_insert_of_mem hw)
    obtain ⟨ha, hA⟩ := mem_filter.mp ha
    obtain ⟨hb, hB⟩ := mem_filter.mp hb
    rcases mem_insert.mp ha with ea | ha' <;> rcases mem_insert.mp hb with eb | hb'
    · exact (hn (ea.trans eb.symm)).elim
    · subst A; exact (meeting D hd ey hA B (mem_filter.mpr ⟨hb', hB⟩)).symm
    · subst B; exact meeting D hd ey hB A (mem_filter.mpr ⟨ha', hA⟩)
    exact hp.boundary D hd ey A (mem_filter.mpr ⟨ha', hA⟩) B (mem_filter.mpr ⟨hb', hB⟩) hn

end

private theorem decompose {r : V} {F : List (Face V)} (h : Shell r univ [r, r] F) :
    ∃ P o, Pieces (net F) ((net F).dist r) P o ∧ ∀ x, ∃ A ∈ P, x ∈ A := by
  classical
  let ok (P : Finset (Finset V)) := (∃ B ∈ P, r ∈ B) ∧ ∃ o, Pieces (net F) ((net F).dist r) P o
  have start : ok {{r}} := by
    refine ⟨⟨{r}, mem_singleton_self _, mem_singleton_self _⟩, fun _ ↦ 0, ?_, ?_, ?_, ?_⟩
    · intro A ha
      obtain rfl := mem_singleton.mp ha
      exact ⟨oneLinked _, fun n ↦ (card_filter_le _ _).trans (by simp)⟩
    · simp
    · simp
    · intro C _ _ A ha B hb hn
      exact (hn ((mem_singleton.mp (mem_filter.mp ha).1).trans
        (mem_singleton.mp (mem_filter.mp hb).1).symm)).elim
  obtain ⟨P, hp, hmax⟩ := exists_max_image (univ.filter ok) Finset.card
    ⟨{{r}}, mem_filter.mpr ⟨mem_univ _, start⟩⟩
  obtain ⟨hr, o, hp⟩ := (mem_filter.mp hp).2
  refine ⟨P, o, hp, ?_⟩
  intro x
  by_contra! hn
  let free (D : Finset V) := linked (net F) D ∧ outside P D
  have init : free {x} := ⟨oneLinked _, fun B hb ↦ by simpa using hn B hb⟩
  obtain ⟨C, hc, hbig⟩ := exists_max_image (univ.filter free) Finset.card
    ⟨{x}, mem_filter.mpr ⟨mem_univ _, init⟩⟩
  obtain ⟨hc, ho⟩ := (mem_filter.mp hc).2
  have hm (v : V) (hv : v ∉ C) (he : ∃ y ∈ C, (net F).Adj v y) : ∃ A ∈ P, v ∈ A := by
    obtain ⟨y, hy, hyv⟩ := he
    by_contra! hnv
    have e : free (insert v C) := by
      refine ⟨hc.add hy hyv.symm, fun A ha ↦ ?_⟩
      exact disjoint_insert_left.mpr ⟨hnv A ha, ho A ha⟩
    exact (card_lt_card (ssubset_insert hv)).not_ge (hbig _ (mem_filter.mpr ⟨mem_univ _, e⟩))
  obtain ⟨Z, hz, hZ, ht, hh⟩ := tripod h hp hr C hc ho hm
  obtain ⟨nz, a, ha⟩ := insertPiece hp hc ho hm (boundarySize h hp hc ho) hz hZ ht hh
  obtain ⟨B, hb, hbr⟩ := hr
  have e : ok (insert Z P) := ⟨⟨B, mem_insert_of_mem hb, hbr⟩, a, ha⟩
  exact (card_lt_card (ssubset_insert nz)).not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _, e⟩))

/-! ### Orders without reversals

In the graph of pieces, assign each vertex depth one above its earliest neighbor, or zero
if there is none. Edges within a depth form a graph with a smaller earlier-neighbor bound.
Each component at that depth has a common shadow, a clique in the previous depth containing
all its neighbors there. To combine the recursive orders, sort by the sum of the shadow ranks
before the within-depth rank. Two shadows on the same tracks cannot reverse their order on
any two tracks, since this would reverse the edges of the cliques.
-/

private theorem rankBy {α : Type} [LinearOrder α] {f : V → α} (hf : Function.Injective f) :
    ∃ o : V → ℕ, Function.Injective o ∧ (∀ x y, o x < o y ↔ f x < f y) ∧
      ∀ x, o x < Fintype.card V := by
  let _ := LinearOrder.lift' f hf
  let e := (Fintype.orderIsoFinOfCardEq V rfl).symm
  exact ⟨fun x ↦ (e x).val, Fin.val_injective.comp e.injective,
    fun _ _ ↦ e.lt_iff_lt, fun x ↦ (e x).isLt⟩

private structure Layout {ι : Type} (H : SimpleGraph V) (c : V → ι) (o : V → ℕ) : Prop where
  proper : ∀ ⦃x y⦄, H.Adj x y → c x ≠ c y
  inj : Function.Injective o
  monotone : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → c x = c u → c y = c v → o x < o u → o y ≤ o v

open Classical in
private def narrow (H : SimpleGraph V) (k : ℕ) (o : V → ℕ) : Prop :=
  Function.Injective o ∧ ∀ x, let s := univ.filter fun y ↦ H.Adj y x ∧ o y < o x
    s.card ≤ k ∧ ∀ y ∈ s, ∀ z ∈ s, y ≠ z → H.Adj y z

private def layers (H : SimpleGraph V) (d : V → ℕ) : SimpleGraph V where
  Adj a b := H.Adj a b ∧ d a = d b
  symm := by constructor; rintro a b ⟨h, e⟩; exact ⟨h.symm, e.symm⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

private structure Depths (H : SimpleGraph V) (d : V → ℕ) (S : V → Finset V) : Prop where
  step : ∀ ⦃x y⦄, H.Adj x y → d x ≤ d y + 1
  equal : ∀ ⦃x y⦄, H.Adj x y → d x = d y → S x = S y
  prev : ∀ ⦃x y⦄, H.Adj x y → d x < d y → x ∈ S y
  lower : ∀ y, ∀ x ∈ S y, d x + 1 = d y
  clique : ∀ y, ∀ a ∈ S y, ∀ b ∈ S y, a ≠ b → H.Adj a b

omit [Fintype V] in
private theorem inheritValue {α : Type} (o : V → ℕ) (p : V → Finset V)
    (hp : ∀ x, ∀ y ∈ p x, o y < o x) (base : V → α) (step : α → α) :
    ∃ f : V → α, ∀ x, (p x = ∅ ∧ f x = base x) ∨
      ∃ y ∈ p x, (∀ z ∈ p x, o y ≤ o z) ∧ f x = step (f y) := by
  let m (x : V) (h : (p x).Nonempty) := (exists_min_image (p x) o h).choose
  have hm (x : V) (h : (p x).Nonempty) : m x h ∈ p x ∧ ∀ z ∈ p x, o (m x h) ≤ o z :=
    (exists_min_image (p x) o h).choose_spec
  let body (x : V) (rec : ∀ y, o y < o x → α) := if h : (p x).Nonempty then
      step (rec (m x h) (hp x _ (hm x h).1)) else base x
  let f := (measure o).wf.fix (C := fun _ ↦ α) body
  refine ⟨f, fun x ↦ ?_⟩
  have hx : f x = body x (fun y _ ↦ f y) := WellFounded.fix_eq _ _ _
  unfold body at hx
  split at hx
  next h => exact Or.inr ⟨m x h, (hm x h).1, (hm x h).2, hx⟩
  next h => exact Or.inl ⟨not_nonempty_iff_eq_empty.mp h, hx⟩

private theorem stratify {H : SimpleGraph V} {k : ℕ} {o : V → ℕ} (h : narrow H (k + 1) o) :
    ∃ d S, Depths H d S ∧ narrow (layers H d) k o := by
  classical
  let P (x : V) := univ.filter fun y ↦ H.Adj y x ∧ o y < o x
  have pm (x y : V) : y ∈ P x ↔ H.Adj y x ∧ o y < o x := by simp [P]
  have before (x : V) : ∀ y ∈ P x, o y < o x := fun y hy ↦ ((pm x y).mp hy).2
  obtain ⟨d, hd⟩ := inheritValue o P before (fun _ ↦ 0) Nat.succ
  have bound (x : V) : ∀ y ∈ P x, d y ≤ d x ∧ d x ≤ d y + 1 := by
    induction x using (measure o).wf.induction with
    | h x ih =>
      intro y hy
      rcases hd x with ⟨he, _⟩ | ⟨z, hz, hmin, he⟩
      · simp [he] at hy
      by_cases ey : z = y
      · subst z; omega
      have ho := (hmin y hy).lt_of_ne (h.1.ne ey)
      have := ih y (before x y hy) z ((pm y z).mpr ⟨(h.2 x).2 z hz y hy ey, ho⟩)
      omega
  let Q (x : V) := (P x).filter fun y ↦ d y = d x
  have qm (x y : V) : y ∈ Q x ↔ y ∈ P x ∧ d y = d x := mem_filter
  obtain ⟨S, hS⟩ := inheritValue o Q (fun x y hy ↦ before x y ((qm x y).mp hy).1) P id
  have shadow (x : V) : (∀ a ∈ S x, d a + 1 = d x) ∧
      (∀ a ∈ S x, ∀ b ∈ S x, a ≠ b → H.Adj a b) ∧
      ∀ y ∈ P x, (d y = d x → S y = S x) ∧ (d y < d x → y ∈ S x) := by
    induction x using (measure o).wf.induction with
    | h x ih =>
      rcases hS x with ⟨he, hs⟩ | ⟨z, hz, _, hs⟩
      · have ne (y : V) (hy : y ∈ P x) : d y ≠ d x := fun e ↦ by
          have := (qm x y).mpr ⟨hy, e⟩
          simp [he] at this
        rw [hs]
        refine ⟨fun y hy ↦ ?_, (h.2 x).2, fun y hy ↦ ⟨fun e ↦ (ne y hy e).elim, fun _ ↦ hy⟩⟩
        have := bound x y hy
        have := ne y hy
        omega
      obtain ⟨hzp, ez⟩ := (qm x z).mp hz
      obtain ⟨h₁, h₂, h₃⟩ := ih z (before x z hzp)
      change S x = S z at hs
      rw [hs]
      refine ⟨fun a ha ↦ (h₁ a ha).trans ez, h₂, ?_⟩
      intro y hy
      rcases lt_trichotomy (o y) (o z) with hlt | he | hgt
      · have hyz := (pm z y).mpr ⟨(h.2 x).2 y hy z hzp (fun e ↦ hlt.ne (congrArg o e)), hlt⟩
        rw [← ez]
        exact h₃ y hyz
      · obtain rfl := h.1 he
        exact ⟨fun _ ↦ rfl, fun hlt ↦ (hlt.ne ez).elim⟩
      · have hzy := (pm y z).mpr ⟨(h.2 x).2 z hzp y hy (fun e ↦ hgt.ne (congrArg o e)), hgt⟩
        have hz' := (bound y z hzy).1
        exact ⟨fun e ↦ ((ih y (before x y hy)).2.2 z hzy).1 (ez.trans e.symm) |>.symm,
          fun hlt ↦ (by omega)⟩
  refine ⟨d, S, ⟨?_, ?_, ?_, fun x ↦ (shadow x).1, fun x ↦ (shadow x).2.1⟩, h.1, ?_⟩
  · intro x y hxy
    rcases lt_or_gt_of_ne (h.1.ne hxy.ne) with hlt|hlt
    · exact (bound y x ((pm y x).mpr ⟨hxy, hlt⟩)).1.trans (Nat.le_succ _)
    · exact (bound x y ((pm x y).mpr ⟨hxy.symm, hlt⟩)).2
  · intro x y hxy e
    rcases lt_or_gt_of_ne (h.1.ne hxy.ne) with hlt|hlt
    · exact ((shadow y).2.2 x ((pm y x).mpr ⟨hxy, hlt⟩)).1 e
    · exact (((shadow x).2.2 y ((pm x y).mpr ⟨hxy.symm, hlt⟩)).1 e.symm).symm
  · intro x y hxy hdxy
    rcases lt_or_gt_of_ne (h.1.ne hxy.ne) with hlt|hlt
    · exact ((shadow y).2.2 x ((pm y x).mpr ⟨hxy, hlt⟩)).2 hdxy
    · exact (hdxy.not_ge (bound x y ((pm x y).mpr ⟨hxy.symm, hlt⟩)).1).elim
  · intro x
    have eq : (univ.filter fun y ↦ (layers H d).Adj y x ∧ o y < o x) = Q x := by
      ext y
      simp [layers, Q, P, and_left_comm, and_comm]
    rw [eq]
    constructor
    · rcases hd x with ⟨he, _⟩ | ⟨z, hz, _, he⟩
      · simp [Q, he]
      have hlt : (Q x).card < (P x).card := by
        refine card_lt_card ⟨filter_subset _ _, fun hall ↦ ?_⟩
        have := ((qm x z).mp (hall hz)).2
        omega
      have hk : (P x).card ≤ k + 1 := (h.2 x).1
      omega
    · intro y hy z hz hne
      obtain ⟨hy', ey⟩ := (qm x y).mp hy
      obtain ⟨hz', ez⟩ := (qm x z).mp hz
      exact ⟨(h.2 x).2 y hy' z hz' hne, ey.trans ez.symm⟩

omit [Fintype V] in
private theorem encodeLayout {H : SimpleGraph V} {ι : Type} [Fintype ι] {c : V → ι} {r : V → ℕ}
    (L : Layout H c r) {t : ℕ} (ht : Fintype.card ι = t) :
    ∃ (C : V → Fin t) (o : V → ℕ), Layout H C o := by
  let e := Fintype.equivFinOfCardEq ht
  exact ⟨e ∘ c, r, fun _ _ h ↦ e.injective.ne (L.proper h), L.inj,
    fun _ _ _ _ h g a b ↦ L.monotone h g (e.injective a) (e.injective b)⟩

omit [Fintype V] in
private theorem wrap [Finite V] {H : SimpleGraph V} {ι : Type} (d r : V → ℕ) (c : V → ι)
    (step : ∀ ⦃x y⦄, H.Adj x y → d x ≤ d y + 1)
    (prop : ∀ ⦃x y⦄, H.Adj x y → d x = d y → c x ≠ c y)
    (sep : ∀ ⦃x y⦄, d x = d y → c x = c y → r x = r y → x = y)
    (mono : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → d x = d u → d y = d v →
      c x = c u → c y = c v → r x < r u → r y ≤ r v) :
    ∃ a, Layout H (fun x ↦ ((⟨d x % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3), c x)) a := by
  let _ := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let key (x : V) := toLex (d x, toLex (r x, e x))
  have hi : Function.Injective key := by
    intro x y he
    exact e.injective (congrArg (fun z ↦ (ofLex (ofLex z).2).2) he)
  obtain ⟨a, hai, ha, _⟩ := rankBy hi
  have rel (x y : V) : a x < a y ↔ d x < d y ∨ d x = d y ∧
      (r x < r y ∨ r x = r y ∧ e x < e y) := by
    rw [ha]; simp only [key, Prod.Lex.toLex_lt_toLex]
  refine ⟨a, ?_, hai, ?_⟩
  · intro x y hxy hc
    have hm : d x % 3 = d y % 3 := congrArg (fun z ↦ z.1.val) hc
    have := step hxy
    have := step hxy.symm
    exact prop hxy (by omega) (congrArg Prod.snd hc)
  · intro x y u v hxy huv hc hc' hlt
    have h₁ : d x % 3 = d u % 3 := congrArg (fun z ↦ z.1.val) hc
    have h₂ : d y % 3 = d v % 3 := congrArg (fun z ↦ z.1.val) hc'
    have hx : c x = c u := congrArg Prod.snd hc
    have hy : c y = c v := congrArg Prod.snd hc'
    have hstep : d x + d v = d u + d y := by
      have := step hxy
      have := step hxy.symm
      have := step huv
      have := step huv.symm
      omega
    rcases (rel x u).mp hlt with he|⟨he, hr⟩
    · exact ((rel y v).mpr (.inl (by omega))).le
    have hdy : d y = d v := by omega
    have hr' : r x < r u := hr.resolve_right fun heq ↦ hlt.ne (congrArg a (sep he hx heq.1))
    rcases (mono hxy huv he hdy hx hy hr').eq_or_lt with h | h
    · exact (congrArg a (sep hdy hy h)).le
    exact ((rel y v).mpr (.inr ⟨hdy, .inl h⟩)).le

open Classical in
omit [Fintype V] in
private theorem shadowOrder {ι : Type} {H : SimpleGraph V} {d : V → ℕ} {S : V → Finset V}
    (h : Depths H d S) {c : V → ι} {r : V → ℕ} (L : Layout (layers H d) c r)
    {x y u v : V} (hx : x ∈ S y) (hu : u ∈ S v) (he : c x = c u)
    (hc : (S y).image c = (S v).image c) (hr : r x < r u) :
    ∑ a ∈ S y, r a < ∑ b ∈ S v, r b := by
  have clique (w : V) (a : V) (ha : a ∈ S w) (b : V) (hb : b ∈ S w) (hn : a ≠ b) :
      (layers H d).Adj a b :=
    ⟨h.clique w a ha b hb hn, Nat.succ.inj ((h.lower w a ha).trans (h.lower w b hb).symm)⟩
  have inj (w : V) : Set.InjOn c ↑(S w) := by
    intro a ha b hb hab
    exact by_contra fun hn ↦ L.proper (clique w a ha b hb hn) hab
  have eq (w : V) : ∃ f : ι → ℕ, (∀ a ∈ S w, f (c a) = r a) ∧
      ∑ i ∈ (S w).image c, f i = ∑ a ∈ S w, r a := by
    let f (i : ι) := if hi : ∃ a ∈ S w, c a = i then r hi.choose else 0
    have hf (a : V) (ha : a ∈ S w) : f (c a) = r a := by
      have he' : ∃ b ∈ S w, c b = c a := ⟨a, ha, rfl⟩
      unfold f
      rw [dite_eq_left he', inj w he'.choose_spec.1 ha he'.choose_spec.2]
    exact ⟨f, hf, (sum_image (f := f) (inj w)).trans (sum_congr rfl hf)⟩
  obtain ⟨f, hf, ef⟩ := eq y
  obtain ⟨g, hg, eg⟩ := eq v
  rw [← ef, ← eg, ← hc]
  have strict : f (c x) < g (c x) := by rw [hf x hx, he, hg u hu]; exact hr
  refine sum_lt_sum ?_ ⟨c x, mem_image_of_mem _ hx, strict⟩
  intro i hi
  by_cases ei : c x = i
  · exact ei ▸ strict.le
  obtain ⟨a, ha, ea⟩ := mem_image.mp hi
  obtain ⟨b, hb, eb⟩ := mem_image.mp (hc ▸ hi : i ∈ (S v).image c)
  have hxa : x ≠ a := fun e ↦ ei ((congrArg c e).trans ea)
  have hub : u ≠ b := fun e ↦ ei (he.trans ((congrArg c e).trans eb))
  rw [← ea, hf a ha, ea, ← eb, hg b hb]
  exact L.monotone (clique y x hx a ha hxa) (clique v u hu b hb hub) he (ea.trans eb.symm) hr

open Classical in
omit [Fintype V] in
private theorem combine [Finite V] {ι : Type} {H : SimpleGraph V} {d : V → ℕ}
    {S : V → Finset V}
    (h : Depths H d S) {c : V → ι} {o : V → ℕ} (L : Layout (layers H d) c o) :
    ∃ r, Layout H (fun x ↦
      ((⟨d x % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3), (S x).image c, c x)) r := by
  let _ := Fintype.ofFinite V
  let b := univ.sup o + 1
  let body (x : V) (rec : ∀ y, d y < d x → ℕ) :=
    (∑ y ∈ (S x).attach, rec y.val (by have := h.lower x _ y.property; omega)) * b + o x
  let r := (measure d).wf.fix (C := fun _ ↦ ℕ) body
  let w (x : V) := ∑ a ∈ S x, r a
  have eq (x : V) : r x = w x * b + o x := by
    have he : r x = body x (fun y _ ↦ r y) := WellFounded.fix_eq _ _ _
    simpa only [body, w, sum_attach] using he
  have inc {x y : V} (hlt : w x < w y) : r x < r y := by
    have ho : o x < b := Nat.lt_succ_of_le (le_sup (f := o) (mem_univ x))
    have := Nat.mul_le_mul_right b (show (w x).succ ≤ w y from hlt)
    rw [Nat.succ_mul] at this
    rw [eq x, eq y]
    omega
  have hi : Function.Injective r := by
    intro x y he
    rcases lt_trichotomy (w x) (w y) with hh|hh|hh
    · exact ((inc hh).ne he).elim
    · rw [eq x, eq y, hh] at he
      exact L.inj (add_left_cancel he)
    · exact ((inc hh).ne he.symm).elim
  have hw {x y : V} (hh : (layers H d).Adj x y) : w x = w y := by
    unfold w
    rw [h.equal hh.1 hh.2]
  have L' : Layout (layers H d) c r := by
    refine ⟨L.proper, hi, ?_⟩
    intro x y u v hxy huv hx hy hr
    rcases lt_trichotomy (w x) (w u) with hlt|he|hlt
    · exact (inc ((hw hxy) ▸ (hw huv) ▸ hlt : w y < w v)).le
    · rw [eq x, eq u, he] at hr
      rw [eq y, eq v, ← hw hxy, ← hw huv, he]
      exact Nat.add_le_add_left (L.monotone hxy huv hx hy (Nat.lt_of_add_lt_add_left hr)) _
    · exact (hr.asymm (inc hlt)).elim
  refine wrap d r (fun x ↦ ((S x).image c, c x)) h.step ?_ (fun _ _ _ _ e ↦ hi e) ?_
  · intro x y hxy he hc
    exact L.proper ⟨hxy, he⟩ (congrArg Prod.snd hc)
  · intro x y u v hxy huv hx hy a a' hr
    obtain ⟨hs, hc⟩ := Prod.mk.inj a
    obtain ⟨hs', hc'⟩ := Prod.mk.inj a'
    rcases lt_trichotomy (d x) (d y) with hlt|he|hlt
    · exact (inc (shadowOrder h L' (h.prev hxy hlt) (h.prev huv (by omega)) hc hs' hr)).le
    · exact L'.monotone ⟨hxy, he⟩ ⟨huv, by omega⟩ hc hc' hr
    · by_contra! hgt
      exact hr.asymm (inc (shadowOrder h L' (h.prev huv.symm (by omega)) (h.prev hxy.symm hlt)
        hc'.symm hs.symm hgt))

private theorem narrowTracks (k : ℕ) : ∃ t : ℕ, ∀ {W : Type} [Fintype W] (H : SimpleGraph W)
    (o : W → ℕ), narrow H k o → ∃ (c : W → Fin t) (r : W → ℕ), Layout H c r := by
  classical
  induction k with
  | zero =>
    refine ⟨1, ?_⟩
    intro W _ H o h
    have empty (x y : W) (hxy : H.Adj x y) (hlt : o x < o y) : False := by
      have hm : x ∈ univ.filter fun z ↦ H.Adj z y ∧ o z < o y := by simp [hxy, hlt]
      exact (Nat.not_lt_of_ge (h.2 y).1) (card_pos.mpr ⟨x, hm⟩)
    have no (x y : W) (hxy : H.Adj x y) : False :=
      (lt_or_gt_of_ne (h.1.ne hxy.ne)).elim (empty x y hxy) (empty y x hxy.symm)
    exact ⟨fun _ ↦ 0, o, fun _ _ ha ↦ (no _ _ ha).elim, h.1, fun _ _ _ _ ha ↦ (no _ _ ha).elim⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨Fintype.card (Fin 3 × Finset (Fin t) × Fin t), ?_⟩
    intro W _ H o h
    obtain ⟨d, S, hd, hn⟩ := stratify h
    obtain ⟨c, r, L⟩ := ht _ o hn
    obtain ⟨a, La⟩ := combine hd L
    exact encodeLayout La rfl

omit [Fintype V] in
private theorem liftPieces [Finite V] {H : SimpleGraph V} {d : V → ℕ}
    {P : Finset (Finset V)} {o : Finset V → ℕ} (hp : Pieces H d P o)
    (hc : ∀ x, ∃ A ∈ P, x ∈ A) (hs : ∀ ⦃x y⦄, H.Adj x y → d x ≤ d y + 1)
    {t : ℕ} (ht : ∀ {W : Type} [Fintype W] (J : SimpleGraph W) (a : W → ℕ),
      narrow J 3 a → ∃ (c : W → Fin t) (r : W → ℕ), Layout J c r) :
    ∃ (c : V → Fin (9 * t)) (r : V → ℕ), Layout H c r := by
  classical
  let J : SimpleGraph P := {
    Adj := fun A B ↦ A ≠ B ∧ touch H A.val B.val
    symm := by
      constructor
      rintro A B ⟨hn, x, hx, y, hy, e⟩
      exact ⟨hn.symm, y, hy, x, hx, e.symm⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hn : narrow J 3 (fun A ↦ o A.val) := by
    constructor
    · intro A B he
      by_contra hab
      exact (hp.separate A.val A.property B.val B.property (fun e ↦ hab (Subtype.ext e))).2 he
    intro A U
    let T := (near H P A.val).filter fun B ↦ o B < o A.val
    have map (B : P) (hb : B ∈ U) : B.val ∈ T := by
      simp only [U, mem_filter] at hb
      obtain ⟨_, hba, ho⟩ := hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨B.property, hba.2⟩, ho⟩
    obtain ⟨htc, hcl⟩ := hp.past A.val A.property
    exact ⟨(card_le_card_of_injOn Subtype.val (fun _ hb ↦ map _ hb)
      (fun _ _ _ _ e ↦ Subtype.ext e)).trans htc,
      fun B hb C hc' hne ↦ ⟨hne, hcl _ (map B hb) _ (map C hc') (fun e ↦ hne (Subtype.ext e))⟩⟩
  obtain ⟨c, r, L⟩ := ht J _ hn
  choose a ha ha' using hc
  let p (x : V) : P := ⟨a x, ha x⟩
  have edge {x y : V} (hxy : H.Adj x y) (hne : p x ≠ p y) : J.Adj (p x) (p y) :=
    ⟨hne, x, ha' x, y, ha' y, hxy⟩
  let group (A : P) (n : ℕ) := A.val.filter fun v ↦ d v = n
  have embed (A : P) (n : ℕ) : Nonempty (↥(group A n) ↪ Fin 3) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    exact (hp.good A.val A.property).2 n
  let f (A : P) (n : ℕ) := (embed A n).some
  let slot (x : V) := f (p x) (d x) ⟨x, mem_filter.mpr ⟨ha' x, rfl⟩⟩
  have uniqueAux {A B : P} {i k : ℕ} (x : ↥(group A i)) (y : ↥(group B k))
      (e : A = B) (h : i = k) (he : f A i x = f B k y) : x.val = y.val := by
    subst B k
    exact congrArg Subtype.val ((f A i).injective he)
  have unique (x y : V) (hp' : p x = p y) (hd : d x = d y) (he : slot x = slot y) : x = y :=
    uniqueAux ⟨x, mem_filter.mpr ⟨ha' x, rfl⟩⟩ ⟨y, mem_filter.mpr ⟨ha' y, rfl⟩⟩ hp' hd he
  let C (x : V) := (c (p x), slot x)
  have sep {x y : V} (hd : d x = d y) (he : C x = C y) (hr : r (p x) = r (p y)) : x = y :=
    unique x y (L.inj hr) hd (congrArg Prod.snd he)
  have same {x y : V} (hxy : H.Adj x y) (he : c (p x) = c (p y)) : p x = p y := by
    by_contra hne
    exact L.proper (edge hxy hne) he
  have proper : ∀ ⦃x y⦄, H.Adj x y → d x = d y → C x ≠ C y := by
    intro x y hxy hd he
    exact hxy.ne (sep hd he (congrArg r (same hxy (congrArg Prod.fst he))))
  have mono : ∀ ⦃x y u v⦄, H.Adj x y → H.Adj u v → d x = d u → d y = d v →
      C x = C u → C y = C v → r (p x) < r (p u) → r (p y) ≤ r (p v) := by
    intro x y u v hxy huv _ _ he he' hlt
    have hx : c (p x) = c (p u) := congrArg Prod.fst he
    have hy : c (p y) = c (p v) := congrArg Prod.fst he'
    by_cases eq : c (p x) = c (p y)
    · rw [← same hxy eq, ← same huv (hx.symm.trans (eq.trans hy))]
      exact hlt.le
    have ne : c (p u) ≠ c (p v) := by rwa [← hx, ← hy]
    exact L.monotone (edge hxy (fun e ↦ eq (congrArg c e)))
      (edge huv (fun e ↦ ne (congrArg c e))) hx hy hlt
  obtain ⟨b, Lb⟩ := wrap d (fun x ↦ r (p x)) C hs proper (fun _ _ ↦ sep) mono
  exact encodeLayout Lb (by simp [Fintype.card_prod]; ring)

private theorem planarTracks : ∃ t : ℕ, ∀ (W : Type) [Fintype W] [Nonempty W]
    (G : SimpleGraph W), G.IsPlanar → ∃ (c : W → Fin t) (o : W → ℕ), Layout G c o := by
  obtain ⟨t, ht⟩ := narrowTracks 3
  refine ⟨9 * t, ?_⟩
  intro W _ _ G hg
  obtain ⟨D⟩ := drawing_of_planar hg
  obtain ⟨r, F, h, hsub⟩ := sweep D
  obtain ⟨P, o, hp, hc⟩ := decompose h
  have hs : ∀ ⦃x y⦄, (net F).Adj x y → (net F).dist r x ≤ (net F).dist r y + 1 := by
    intro x y hxy
    have he := (shellConnected h).dist_triangle (u := r) (v := y) (w := x)
    rwa [SimpleGraph.dist_eq_one_iff_adj.mpr hxy.symm] at he
  obtain ⟨c, a, L⟩ := liftPieces hp hc hs ht
  exact ⟨c, a, fun _ _ hxy ↦ L.proper (hsub hxy), L.inj,
    fun _ _ _ _ hxy huv ↦ L.monotone (hsub hxy) (hsub huv)⟩

/-! ### Integer coordinates on vertical lines over a parabola

The height on track `a` is congruent to `a³` modulo a stride larger than the absolute value of
any four-track Vandermonde determinant. Thus edges on four distinct tracks cannot intersect.
When tracks repeat, use the projected chords and the absence of reversals in the layout.
-/

private def stride (t : ℕ) : ℕ := t ^ 6 + 1

private def point {t : ℕ} (c : V → Fin t) (j : V → ℕ) (x : V) : Fin 3 → ℤ :=
  let a : ℤ := (c x).val
  ![a, a ^ 2, a ^ 3 + stride t * j x]

private theorem liftIndependent {t : ℕ} (a : Fin 4 → Fin t) (j : Fin 4 → ℕ)
    (ha : Function.Injective a) :
    LinearIndependent ℝ (fun i ↦ (![1, (a i).val, (a i).val ^ 2,
      (a i).val ^ 3 + (stride t : ℝ) * j i] : Fin 4 → ℝ)) := by
  let b : Fin 4 → ℤ := fun i ↦ (a i).val
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i k ↦
    b i ^ k.val + if k.val = 3 then (stride t : ℤ) * j i else 0
  let φ := Int.castRingHom (ZMod (stride t))
  have hm : φ.mapMatrix M = φ.mapMatrix (Matrix.vandermonde b) := by
    ext i k
    change ((M i k : ℤ) : ZMod (stride t)) = ((Matrix.vandermonde b i k : ℤ) : ZMod (stride t))
    simp [M, Matrix.vandermonde_apply, apply_ite]
  have hdet : M.det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det hm
    rw [← RingHom.map_det, ← RingHom.map_det, hz, map_zero] at h
    have hd : (stride t : ℤ) ∣ (Matrix.vandermonde b).det :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.symm
    rw [Matrix.det_vandermonde] at hd
    have hsmall : (∏ i, ∏ k ∈ Ioi i, (b k - b i)).natAbs ≤
        ∏ i : Fin 4, ∏ _k ∈ Ioi i, t := by
      simp only [Int.natAbs_prod]
      refine prod_le_prod fun i _ ↦ prod_le_prod fun k _ ↦ ?_
      dsimp [b]
      omega
    have hpow : (∏ i : Fin 4, ∏ _k ∈ Ioi i, t) = t ^ 6 := by
      simp only [prod_const, prod_pow_eq_pow_sum]
      congr 1
    rw [hpow] at hsmall
    have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      rw [Int.natAbs_natCast]
      exact Nat.lt_succ_of_le hsmall)
    refine (prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun k hk ↦ ?_) he
    exact sub_ne_zero.mpr fun e ↦ (mem_Ioi.mp hk).ne' (ha (Fin.ext (Int.ofNat_inj.mp e)))
  have hreal : (fun i ↦ (![1, (a i).val, (a i).val ^ 2,
      (a i).val ^ 3 + (stride t : ℝ) * j i] : Fin 4 → ℝ)) =
      ((Int.castRingHom ℝ).mapMatrix M).row := by
    funext i k
    change _ = ((M i k : ℤ) : ℝ)
    fin_cases k <;> simp [M, b]
  rw [hreal]
  by_contra h
  have hz := Matrix.det_eq_zero_of_not_linearIndependent_rows h
  rw [← RingHom.map_det] at hz
  exact (Int.cast_ne_zero.mpr hdet : (M.det : ℝ) ≠ 0) hz

private def chord (p q : Fin 3 → ℝ) (s : ℝ) := (1 - s) • p + s • q

private theorem onChord {p q z : Fin 3 → ℝ} (h : z ∈ segment ℝ p q) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ chord p q s = z := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨s, ⟨h₀, h₁⟩, rfl⟩ := h
  exact ⟨s, h₀, h₁, (AffineMap.lineMap_apply_module p q s).symm⟩

private theorem chordEnds {p q z : Fin 3 → ℝ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : chord p q s = z) (hn : z ∉ ({p, q} : Set (Fin 3 → ℝ))) : 0 < s ∧ s < 1 := by
  subst z
  exact ⟨hs.lt_of_ne (by rintro rfl; simp [chord] at hn),
    hs'.lt_of_ne (by rintro rfl; simp [chord] at hn)⟩

private def pos {t : ℕ} (c : V → Fin t) (j : V → ℕ) (x : V) := toReal (point c j x)

section
omit [Fintype V]

private theorem coord {t : ℕ} (c : V → Fin t) (j : V → ℕ) (x : V) :
    pos c j x = (![(c x).val, (c x).val ^ 2,
      (c x).val ^ 3 + (stride t : ℝ) * j x] : Fin 3 → ℝ) := by
  funext k
  fin_cases k <;> simp [pos, toReal, point]

private theorem parabola {t : ℕ} {c : V → Fin t} {j : V → ℕ} {x y w : V}
    (hxy : c x ≠ c y) (h : pos c j w ∈ segment ℝ (pos c j x) (pos c j y)) :
    pos c j w ∈ ({pos c j x, pos c j y} : Set (Fin 3 → ℝ)) := by
  by_contra hn
  obtain ⟨s, hs, hs', he⟩ := onChord h
  obtain ⟨hs₀, hs₁⟩ := chordEnds hs hs' he hn
  have hx := congrFun he 0
  have hy := congrFun he 1
  simp only [chord, coord, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Fin.isValue,
    Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  have hd : ((c x).val : ℝ) ≠ (c y).val := by exact_mod_cast (Fin.val_ne_of_ne hxy)
  rw [← hx] at hy
  nlinarith only [hy, mul_pos (mul_pos hs₀ (sub_pos.mpr hs₁))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))]

private theorem fourDistinct {t : ℕ} {c : V → Fin t} {j : V → ℕ} {x y u v : V}
    (hxy : c x ≠ c y) (huv : c u ≠ c v) (hxu : c x ≠ c u) (hxv : c x ≠ c v)
    (hyu : c y ≠ c u) (hyv : c y ≠ c v) {s r : ℝ}
    (he : chord (pos c j x) (pos c j y) s = chord (pos c j u) (pos c j v) r) : False := by
  let a := ![c x, c y, c u, c v]
  let b := ![j x, j y, j u, j v]
  have ha : Function.Injective a := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [a, *] <;> grind
  let f : Fin 4 → Fin 4 → ℝ := fun i ↦ ![1, (a i).val, (a i).val ^ 2,
    (a i).val ^ 3 + (stride t : ℝ) * b i]
  let w : Fin 4 → ℝ := ![1 - s, s, -(1 - r), -r]
  have he' : (1 - s) • f 0 + s • f 1 = (1 - r) • f 2 + r • f 3 := by
    funext i
    fin_cases i
    · simp [f]
    · simpa [f, a, b, chord, coord] using congrFun he 0
    · simpa [f, a, b, chord, coord] using congrFun he 1
    · simpa [f, a, b, chord, coord] using congrFun he 2
  have hz : ∑ i, w i • f i = 0 := by
    rw [Fin.sum_univ_four]
    change (1 - s) • f 0 + s • f 1 + (-(1 - r)) • f 2 + (-r) • f 3 = 0
    rw [he', neg_smul, neg_smul]
    abel
  have h := Fintype.linearIndependent_iff.mp (liftIndependent a b ha) w hz
  have h₀ : 1 - s = 0 := h 0
  have h₁ : s = 0 := h 1
  linarith

private theorem throughCommon {G : SimpleGraph V} {t : ℕ} {c : V → Fin t} {j : V → ℕ}
    (L : Layout G c j) {x y u v : V} (hxy : G.Adj x y) (huv : G.Adj u v)
    (hxu : c x = c u) {s r : ℝ} (hs : 0 < s) (hs' : s < 1) (hr : 0 < r)
    (he : chord (pos c j x) (pos c j y) s = chord (pos c j u) (pos c j v) r) :
    x = u ∧ y = v := by
  have hx := congrFun he 0
  have hy := congrFun he 1
  have hz := congrFun he 2
  simp only [chord, coord, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Fin.isValue,
    Pi.add_apply, Matrix.cons_val_zero, ← hxu, Matrix.cons_val_one, Matrix.cons_val] at hx hy hz
  have hd : ((c x).val : ℝ) ≠ (c y).val := by exact_mod_cast Fin.val_ne_of_ne (L.proper hxy)
  have hv : ((c x).val : ℝ) ≠ (c v).val := by
    rw [hxu]
    exact_mod_cast Fin.val_ne_of_ne (L.proper huv)
  have hv' : ((c y).val : ℝ) = (c v).val := by
    have eq : r * ((c x).val - (c v).val : ℝ) * ((c y).val - (c v).val : ℝ) = 0 := by
      linear_combination (((c x).val : ℝ) + (c y).val) * hx - hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left
      (mul_ne_zero hr.ne' (sub_ne_zero.mpr hv)))
  have hyv : c y = c v := Fin.ext (by exact_mod_cast hv')
  rw [← hyv] at hx hz
  have hsr : s = r := by
    have : (s - r) * ((c x).val - (c y).val : ℝ) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hd))
  subst r
  have P : 0 < (stride t : ℝ) := by unfold stride; positivity
  have hsum : (1 - s) * (j x : ℝ) + s * j y = (1 - s) * (j u : ℝ) + s * j v := by
    apply mul_left_cancel₀ P.ne'
    linarith only [hz]
  have hje : j x = j u := by
    rcases lt_trichotomy (j x) (j u) with h|h|h
    · have h' := L.monotone hxy huv hxu hyv h
      exact False.elim ((ne_of_lt (add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (by exact_mod_cast h) (sub_pos.mpr hs'))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast h') hs.le))) hsum)
    · exact h
    · have h' := L.monotone huv hxy hxu.symm hyv.symm h
      exact False.elim ((ne_of_lt (add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (by exact_mod_cast h) (sub_pos.mpr hs'))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast h') hs.le))) hsum.symm)
  rw [hje] at hsum
  have hje' : (j y : ℝ) = j v := mul_left_cancel₀ hs.ne' (add_left_cancel hsum)
  exact ⟨L.inj hje, L.inj (by exact_mod_cast hje')⟩

private theorem chordMeeting {G : SimpleGraph V} {t : ℕ} {c : V → Fin t} {j : V → ℕ}
    (L : Layout G c j) {x y u v : V} (hxy : G.Adj x y) (huv : G.Adj u v)
    {s r : ℝ} (hs : 0 < s) (hs' : s < 1) (hr : 0 < r) (hr' : r < 1)
    (he : chord (pos c j x) (pos c j y) s = chord (pos c j u) (pos c j v) r) :
    s(x, y) = s(u, v) := by
  have rev (p q : Fin 3 → ℝ) (a : ℝ) : chord q p (1 - a) = chord p q a := by
    simp [chord, add_comm]
  apply Sym2.eq_iff.mpr
  by_cases hxu : c x = c u
  · exact .inl (throughCommon L hxy huv hxu hs hs' hr he)
  by_cases hxv : c x = c v
  · exact .inr (throughCommon L hxy huv.symm hxv hs hs' (sub_pos.mpr hr')
      (he.trans (rev _ _ r).symm))
  by_cases hyu : c y = c u
  · exact .inr (throughCommon L hxy.symm huv hyu (sub_pos.mpr hs') (by linarith)
      hr ((rev _ _ s).trans he)).symm
  by_cases hyv : c y = c v
  · exact .inl (throughCommon L hxy.symm huv.symm hyv (sub_pos.mpr hs') (by linarith)
      (sub_pos.mpr hr') ((rev _ _ s).trans (he.trans (rev _ _ r).symm))).symm
  exact (fourDistinct (L.proper hxy) (L.proper huv) hxu hxv hyu hyv he).elim

private theorem drawing {G : SimpleGraph V} {t : ℕ} {c : V → Fin t} {j : V → ℕ}
    (L : Layout G c j) : IsGridDrawing3 G (point c j) := by
  have hi : Function.Injective (pos c j) := by
    intro x y he
    have hx := congrFun he 0
    have hz := congrFun he 2
    simp only [Fin.isValue, coord, Matrix.cons_val_zero, Nat.cast_inj, Matrix.cons_val] at hx hz
    have hc : c x = c y := Fin.ext (by exact_mod_cast hx)
    rw [hc] at hz
    have h : 0 < (stride t : ℝ) := by unfold stride; positivity
    have hj : (j x : ℝ) = j y := mul_left_cancel₀ h.ne' (add_left_cancel hz)
    exact L.inj (by exact_mod_cast hj)
  refine ⟨fun x y he ↦ hi (congrArg toReal he), ?_, ?_⟩
  · intro x y w hxy hx hy he
    exact (parabola (L.proper hxy) he).elim (fun h ↦ hx (hi h)) (fun h ↦ hy (hi h))
  intro x y u v hxy huv hne z hz
  have pass (a b m n : V) (hmn : G.Adj m n)
      (h : z ∈ segment ℝ (pos c j m) (pos c j n))
      (e : z ∈ ({pos c j a, pos c j b} : Set (Fin 3 → ℝ))) :
      z ∈ ({pos c j m, pos c j n} : Set (Fin 3 → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e
    rcases e with rfl | rfl <;> exact parabola (L.proper hmn) h
  by_cases h₁ : z ∈ ({pos c j x, pos c j y} : Set (Fin 3 → ℝ))
  · exact ⟨h₁, pass x y u v huv hz.2 h₁⟩
  by_cases h₂ : z ∈ ({pos c j u, pos c j v} : Set (Fin 3 → ℝ))
  · exact ⟨pass u v x y hxy hz.1 h₂, h₂⟩
  obtain ⟨s, hs, hs', he⟩ := onChord hz.1
  obtain ⟨r, hr, hr', hf⟩ := onChord hz.2
  obtain ⟨hs₀, hs₁⟩ := chordEnds hs hs' he h₁
  obtain ⟨hr₀, hr₁⟩ := chordEnds hr hr' hf h₂
  exact (hne (chordMeeting L hxy huv hs₀ hs₁ hr₀ hr₁ (he.trans hf.symm))).elim

end

private theorem volume [Nonempty V] {t : ℕ} (c : V → Fin t) (j : V → ℕ)
    (hj : ∀ v, j v < Fintype.card V) :
    HasVolumeAtMost (point c j) (t ^ 3 * (t ^ 3 + stride t) * Fintype.card V) := by
  let n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  let b : Fin 3 → ℤ := ![(t : ℤ) - 1, (t : ℤ) ^ 2 - 1,
    (t : ℤ) ^ 3 + (stride t : ℤ) * n - 1]
  refine ⟨0, b, ?_, ?_⟩
  · intro v i
    have h := (c v).isLt
    have h₂ := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    have h₃ := Nat.add_lt_add_of_lt_of_le (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0))
      (Nat.mul_le_mul_left (stride t) (hj v).le)
    have box {a b : ℕ} (hlt : a < b) : (0 : ℤ) ≤ a ∧ (a : ℤ) ≤ (b : ℤ) - 1 := by omega
    fin_cases i
    · exact box h
    · have h' := box h₂
      push_cast at h'
      exact h'
    · have h' := box h₃
      push_cast at h'
      exact h'
  · rw [Fin.prod_univ_three]
    change ((t : ℤ) - 1 - 0 + 1) * ((t : ℤ) ^ 2 - 1 - 0 + 1) *
      ((t : ℤ) ^ 3 + (stride t : ℤ) * n - 1 - 0 + 1) ≤ _
    simp only [sub_zero, sub_add_cancel]
    norm_cast
    change t * t ^ 2 * (t ^ 3 + stride t * n) ≤ t ^ 3 * (t ^ 3 + stride t) * n
    have h := Nat.mul_le_mul_left (t ^ 6) hn
    nlinarith only [h]

private theorem compress {ι : Type} {G : SimpleGraph V} {c : V → ι} {o : V → ℕ}
    (L : Layout G c o) : ∃ j, Layout G c j ∧ ∀ v, j v < Fintype.card V := by
  obtain ⟨j, hj, h, hb⟩ := rankBy L.inj
  refine ⟨j, ⟨L.proper, hj, ?_⟩, hb⟩
  intro x y u v hxy huv hx hy hxu
  exact le_of_not_gt fun hvy ↦ (L.monotone hxy huv hx hy ((h x u).mp hxu)).not_gt
    ((h v y).mp hvy)

/--
Resolved true: Dujmović, Joret, Micek, Morin, Ueckerdt and Wood (Theorem 57) prove that every planar
graph with `n` vertices has a 3-dimensional grid drawing with `O(n)` volume. Source: E. D. Demaine,
J. S. B. Mitchell and J. O'Rourke (eds.), The Open Problems Project, Problem 51,
https://topp.openproblem.net/p51; resolution: V. Dujmović, G. Joret, P. Micek, P. Morin, T. Ueckerdt
and D. R. Wood, Planar graphs have bounded queue-number, FOCS 2019 and J. ACM (2020);
arXiv:1904.04791, Theorem 57: every planar graph with n vertices has a 3-dimensional grid drawing
with O(n) volume (§9.3, from bounded queue-number and track layouts), resolving the open problem of
Felsner, Liotta and Wismath, https://arxiv.org/abs/1904.04791.
-/
public theorem planarGraphsHaveLinearVolumeGridDrawings_holds :
    planarGraphsHaveLinearVolumeGridDrawings := by
  obtain ⟨t, ht⟩ := planarTracks
  refine ⟨t ^ 3 * (t ^ 3 + stride t), ?_⟩
  intro W _ _ G hG
  obtain ⟨c, o, L⟩ := ht W G hG
  obtain ⟨j, L', hj⟩ := compress L
  exact ⟨point c j, drawing L', volume c j hj⟩

end MathlibExt.GraphTheory.PlanarGraphLinearVolumeGridDrawingAMR54Problem0051Wanted
