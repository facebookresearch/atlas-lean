/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphsDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SIMPLE MAX CUT for rooted directed path graphs

The theorem `satDec_polyManyOneRed_simpleMaxCutRootedDirectedPathGraphs` gives a polynomial-time
reduction from SAT through 3-COLOR. It represents each color constraint by a triangle and
constructs an intersection graph of paths in a rooted tree. The cut threshold is attainable
exactly when every triangle has vertices on both sides of a cut.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphs

open Cslib.Complexity.Karp
open MaxCut (MaxCutInstance MaxCutFeasible)

private abbrev Edge := ℕ × ℕ
private abbrev Triangle := ℕ × ℕ × ℕ

private def choice (v : ℕ) (c : Fin 3) : ℕ := 1 + 3 * v + c

private def triangles (n : ℕ) (es : List Edge) : List Triangle :=
  ((List.range n).map fun v => (choice v 0, choice v 1, choice v 2)) ++
    es.flatMap fun (u, v) =>
      [(0, choice u 0, choice v 0), (0, choice u 1, choice v 1), (0, choice u 2, choice v 2)]

private def triangleEdges (t : Triangle) : List Edge :=
  [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

private def crossing (a : ℕ → Bool) (e : Edge) : Bool := a e.1 != a e.2

private theorem triangle_count (a : ℕ → Bool) (t : Triangle) :
    (triangleEdges t).countP (crossing a) =
      if a t.1 = a t.2.1 ∧ a t.2.1 = a t.2.2 then 0 else 2 := by
  cases h₁ : a t.1 <;> cases h₂ : a t.2.1 <;> cases h₃ : a t.2.2 <;>
    simp [triangleEdges, crossing, h₁, h₂, h₃]

private theorem triangle_score (a : ℕ → Bool) (ts : List Triangle) :
    (ts.flatMap triangleEdges).countP (crossing a) ≤ 2 * ts.length ∧
      (2 * ts.length ≤ (ts.flatMap triangleEdges).countP (crossing a) ↔
        ∀ t ∈ ts, ¬(a t.1 = a t.2.1 ∧ a t.2.1 = a t.2.2)) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.countP_append, List.length_cons, List.mem_cons,
      forall_eq_or_imp, triangle_count a t]
    obtain ⟨hle, he⟩ := ih
    split_ifs with h
    · simp [h]
      omega
    · simp only [h, not_false_eq_true, true_and]
      constructor
      · omega
      · rw [← he]
        omega

private theorem triangles_correct (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ c, ColProper c es) ↔
      ∃ a : ℕ → Bool, ∀ t ∈ triangles n es, ¬(a t.1 = a t.2.1 ∧ a t.2.1 = a t.2.2) := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    let a (i : ℕ) : Bool :=
      if i = 0 then false else decide (c ((i - 1) / 3) ≠ ⟨(i - 1) % 3, by omega⟩)
    have hz : a 0 = false := rfl
    have ha (v : ℕ) (k : Fin 3) : a (choice v k) = decide (c v ≠ k) := by
      have hk := k.isLt
      have h₁ : (choice v k - 1) / 3 = v := by unfold choice; omega
      have h₂ : (choice v k - 1) % 3 = k.val := by unfold choice; omega
      have h₃ : choice v k ≠ 0 := by unfold choice; omega
      have hf : (⟨(choice v k - 1) % 3, by omega⟩ : Fin 3) = k := Fin.ext h₂
      simp [a, h₁, h₃, hf]
    refine ⟨a, fun t ht => ?_⟩
    simp only [triangles, List.mem_append, List.mem_map, List.mem_flatMap] at ht
    rcases ht with ⟨v, -, rfl⟩ | ⟨⟨u, v⟩, he, ht⟩
    · generalize h : c v = k
      fin_cases k <;> simp [ha, h]
    · have hne : c u ≠ c v := hc _ he
      have haux (k : Fin 3) :
          ¬(a 0 = a (choice u k) ∧ a (choice u k) = a (choice v k)) := by
        rw [hz, ha, ha]
        intro ⟨hu, hv⟩
        have h₁ : c u = k := by simpa using hu.symm
        have h₂ : c v = k := by simpa [← hu] using hv
        exact hne (h₁.trans h₂.symm)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact haux 0
      · exact haux 1
      · exact haux 2
  · rintro ⟨a, ha⟩
    have hv (v : ℕ) (hv : v < n) : ∃ k : Fin 3, a (choice v k) = a 0 := by
      have hn := ha (choice v 0, choice v 1, choice v 2)
        (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩))
      change ¬(a (choice v 0) = a (choice v 1) ∧
        a (choice v 1) = a (choice v 2)) at hn
      by_contra! h
      have h₀ := h 0
      have h₁ := h 1
      have h₂ := h 2
      exact hn
        ⟨(Bool.eq_not_of_ne h₀).trans (Bool.eq_not_of_ne h₁).symm,
          (Bool.eq_not_of_ne h₁).trans (Bool.eq_not_of_ne h₂).symm⟩
    let c (v : ℕ) : Fin 3 := if h : v < n then (hv v h).choose else 0
    have cs (v : ℕ) (h : v < n) : a (choice v (c v)) = a 0 := by
      simpa only [c, dite_eq_left h] using (hv v h).choose_spec
    refine ⟨c, ?_⟩
    rintro ⟨u, v⟩ he h
    have hu := cs u (hb _ he).1
    have hv' := cs v (hb _ he).2.1
    rw [← h] at hv'
    apply ha (0, choice u (c u), choice v (c u)) _ ⟨hu.symm, hu.trans hv'.symm⟩
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(u, v), he, ?_⟩
    generalize c u = k
    fin_cases k <;> simp


open SimpleGraph
open MetaMathlibExt.TreewidthDuality (ParentTree)

private abbrev Comb (s d : ℕ) := Fin ((s + 1) * (d + 1))

private def coord {s d : ℕ} : Comb s d ≃ Fin (s + 1) × Fin (d + 1) :=
  finProdFinEquiv.symm

private def node {s d : ℕ} (i : Fin (s + 1)) (j : Fin (d + 1)) : Comb s d :=
  coord.symm (i, j)

private theorem node_coords {s d : ℕ} (i : Fin (s + 1)) (j : Fin (d + 1)) :
    coord (node i j) = (i, j) :=
  coord.apply_symm_apply _

private def depth {s d : ℕ} (x : Comb s d) : ℕ :=
  (coord x).1.val + (coord x).2.val

private def parent {s d : ℕ} (x : Comb s d) : Comb s d :=
  let (i, j) := coord x
  if _ : j.val = 0 then node ⟨i.val - 1, by omega⟩ ⟨0, Nat.zero_lt_succ _⟩
  else node i ⟨j.val - 1, by omega⟩

private abbrev combTree (s d : ℕ) : ParentTree where
  Node := Comb s d
  root := node 0 0
  parent := parent
  depth := depth
  fixed := by
    simp [parent, node_coords]
  down := by
    intro x hx
    obtain ⟨⟨i, j⟩, rfl⟩ := coord.symm.surjective x
    change node i j ≠ node 0 0 at hx
    change depth (parent (node i j)) < depth (node i j)
    by_cases h : j.val = 0
    · have hi : i.val ≠ 0 := by
        intro hz
        exact hx (congrArg₂ node (Fin.ext hz) (Fin.ext h))
      simp only [parent, node_coords, h, dite_eq_left, depth]
      change i.val - 1 + 0 < i.val + 0
      omega
    · simp only [parent, node_coords, h, dite_false, depth]
      omega

private def combGraph (s d : ℕ) : SimpleGraph (Comb s d) :=
  SimpleGraph.fromRel (fun x y => parent x = y)

private abbrev spine {s d : ℕ} (i : Fin (s + 1)) : Comb s d := node i 0

private theorem spineStep {s d : ℕ} (a b : Fin (s + 1)) (h : a.val + 1 = b.val) :
    (combGraph s d).Adj (spine a) (spine b) := by
  have hp : (combTree s d).parent (spine b) = spine a := by
    change parent (node b 0) = node a 0
    simp only [parent, node_coords, Fin.val_zero, dite_true]
    congr 1
    apply Fin.ext
    dsimp
    omega
  have hr : (spine b : Comb s d) ≠ (combTree s d).root := by
    intro he
    have hh := congrArg (fun x : Comb s d => (coord x).1.val) he
    change (coord (node b 0)).1.val = (coord (node 0 0)).1.val at hh
    simp only [node_coords, Fin.val_zero] at hh
    omega
  rw [← hp]
  exact ((combTree s d).adj_parent hr).symm

private theorem branchStep {s d : ℕ} (i : Fin (s + 1)) (a b : Fin (d + 1))
    (h : a.val + 1 = b.val) : (combGraph s d).Adj (node i a) (node i b) := by
  have hb : b.val ≠ 0 := by omega
  have hp : (combTree s d).parent (node i b) = node i a := by
    change parent (node i b) = node i a
    simp only [parent, node_coords, dite_eq_right hb]
    congr 1
    apply Fin.ext
    dsimp
    omega
  have hr : (node i b : Comb s d) ≠ (combTree s d).root := by
    intro he
    have hh := congrArg (fun x : Comb s d => (coord x).2.val) he
    change (coord (node i b)).2.val = (coord (node 0 0)).2.val at hh
    simp only [node_coords, Fin.val_zero] at hh
    omega
  rw [← hp]
  exact ((combTree s d).adj_parent hr).symm

private theorem monotoneWalk {V : Type} {G : SimpleGraph V} (f : V → ℕ) {u v}
    (p : G.Walk u v) (hp : ∀ e ∈ p.darts, f e.fst < f e.snd) :
    p.IsPath ∧ ∀ x ∈ p.support, f u ≤ f x := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have huv : f u < f v := hp ⟨(u, v), h⟩ (by simp)
    obtain ⟨hpath, hle⟩ := ih (fun e he => hp e (by simp [he]))
    rw [Walk.isPath_def, Walk.support_cons]
    refine ⟨List.nodup_cons.mpr ⟨fun hx => ?_, hpath.support_nodup⟩, ?_⟩
    · exact (not_lt_of_ge (hle u hx)) huv
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact huv.le.trans (hle x hx)

private theorem lineWalk {V : Type} {G : SimpleGraph V} {n : ℕ} (f : Fin n → V)
    (step : ∀ (i j : Fin n), i.val + 1 = j.val → G.Adj (f i) (f j))
    {i j : Fin n} (h : i.val ≤ j.val) :
    ∃ p : G.Walk (f i) (f j),
      (∀ x, x ∈ p.support ↔ ∃ k : Fin n, i.val ≤ k.val ∧ k.val ≤ j.val ∧ f k = x) ∧
      (∀ e ∈ p.darts, ∃ k l : Fin n, k.val + 1 = l.val ∧ f k = e.fst ∧ f l = e.snd) ∧
      p.length = j.val - i.val := by
  classical
  by_cases hh : i = j
  · subst j
    refine ⟨.nil, ?_, by simp, by simp⟩
    intro x
    simp only [Walk.support_nil, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨i, le_rfl, le_rfl, rfl⟩
    · rintro ⟨k, h₁, h₂, rfl⟩
      exact congrArg f (Fin.ext (by omega))
  · have hi : i.val < j.val := lt_of_le_of_ne h (fun e => hh (Fin.ext e))
    let k : Fin n := ⟨i.val + 1, by omega⟩
    obtain ⟨p, hs, hd, hl⟩ := lineWalk f step (i := k) (j := j) (by dsimp [k]; omega)
    let e := step i k rfl
    refine ⟨p.cons e, ?_, ?_, ?_⟩
    · intro x
      rw [Walk.support_cons, List.mem_cons, hs]
      constructor
      · rintro (rfl | ⟨l, h₁, h₂, rfl⟩)
        · exact ⟨i, le_rfl, h, rfl⟩
        · exact ⟨l, by dsimp [k] at h₁; omega, h₂, rfl⟩
      · rintro ⟨l, h₁, h₂, rfl⟩
        by_cases he : l = i
        · subst l
          exact Or.inl rfl
        · right
          exact ⟨l, by have := Fin.val_ne_of_ne he; dsimp [k]; omega, h₂, rfl⟩
    · intro d hd'
      rw [Walk.darts_cons, List.mem_cons] at hd'
      rcases hd' with rfl | hd'
      · exact ⟨i, k, rfl, rfl, rfl⟩
      · exact hd d hd'
    · rw [Walk.length_cons, hl]
      dsimp [k]
      omega
termination_by j.val - i.val
decreasing_by omega

private theorem comb_dist {s d : ℕ} (x : Comb s d) :
    (combGraph s d).dist (spine 0) x = depth x := by
  obtain ⟨⟨i, j⟩, rfl⟩ := coord.symm.surjective x
  change (combGraph s d).dist (spine 0) (node i j) = depth (node i j)
  obtain ⟨p, -, hp, lp⟩ := lineWalk (spine (s := s) (d := d)) spineStep
    (i := 0) (j := i) (by simp)
  obtain ⟨q, -, hq, lq⟩ := lineWalk (node (d := d) i) (branchStep i)
    (i := 0) (j := j) (by simp)
  have hmono : ∀ e ∈ (p.append q).darts, depth e.fst < depth e.snd := by
    intro e he
    rw [Walk.darts_append, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨k, l, hkl, hk, hl⟩ := hp e he
      rw [← hk, ← hl]
      simp [spine, depth, node_coords]
      omega
    · obtain ⟨k, l, hkl, hk, hl⟩ := hq e he
      rw [← hk, ← hl]
      simp [depth, node_coords]
      omega
  have htree : (combGraph s d).IsTree := (combTree s d).isTree
  obtain ⟨r, hr, len⟩ := htree.connected.exists_path_of_dist (spine 0) (node i j)
  have he := (htree.existsUnique_path (spine 0) (node i j)).unique
    (monotoneWalk depth (p.append q) hmono).1 hr
  rw [← len, ← he, Walk.length_append, lp, lq]
  simp [depth, node_coords]


-- A path either starts on the spine and follows a branch, or stays on a single branch.
private abbrev Route := (ℕ × ℕ) × (ℕ × ℕ)

private def Route.valid (s d : ℕ) (p : Route) : Prop :=
  p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ s ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ d

private def Route.visits {s d : ℕ} (p : Route) (x : Comb s d) : Prop :=
  let i := (coord x).1.val
  let j := (coord x).2.val
  (j = 0 ∧ p.2.1 = 0 ∧ p.1.1 ≤ i ∧ i ≤ p.1.2) ∨
    (0 < j ∧ i = p.1.2 ∧ p.2.1 ≤ j ∧ j ≤ p.2.2)

private def Route.meets (p q : Route) : Bool :=
  decide ((p.2.1 = 0 ∧ q.2.1 = 0 ∧ p.1.1 ≤ q.1.2 ∧ q.1.1 ≤ p.1.2) ∨
    (p.1.2 = q.1.2 ∧ max 1 p.2.1 ≤ q.2.2 ∧ max 1 q.2.1 ≤ p.2.2))

private theorem meets_iff {s d : ℕ} {p q : Route} (hp : p.valid s d) (hq : q.valid s d) :
    p.meets q = true ↔ ∃ x : Comb s d, p.visits x ∧ q.visits x := by
  rcases hp with ⟨hp₁, hp₂, hp₃, hp₄⟩
  rcases hq with ⟨hq₁, hq₂, hq₃, hq₄⟩
  rw [Route.meets, decide_eq_true_eq]
  constructor
  · rintro (⟨hp, hq, h₁, h₂⟩ | ⟨h, h₁, h₂⟩)
    · let i : Fin (s + 1) := ⟨max p.1.1 q.1.1, by omega⟩
      refine ⟨node i 0, Or.inl ?_, Or.inl ?_⟩ <;>
        simp [node_coords, i, hp, hq] <;> omega
    · let i : Fin (s + 1) := ⟨p.1.2, by omega⟩
      let j : Fin (d + 1) := ⟨max 1 (max p.2.1 q.2.1), by omega⟩
      refine ⟨node i j, ?_, ?_⟩ <;> apply Or.inr <;>
        simp [node_coords, i, j, h] <;> omega
  · rintro ⟨x, hx, hy⟩
    dsimp only [Route.visits] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · left
      omega
    · omega
    · omega
    · right
      omega

private theorem routeWalk {s d : ℕ} (p : Route) (hp : p.valid s d) :
    ∃ (a b : Comb s d) (w : (combGraph s d).Walk a b), w.IsPath ∧
      (∀ e ∈ w.darts, (combGraph s d).dist (spine 0) e.fst <
        (combGraph s d).dist (spine 0) e.snd) ∧
      ∀ x, x ∈ w.support ↔ p.visits x := by
  obtain ⟨⟨av, bv⟩, ⟨cv, fv⟩⟩ := p
  change av ≤ bv ∧ bv ≤ s ∧ cv ≤ fv ∧ fv ≤ d at hp
  rcases hp with ⟨hab, hb, hcd, hd⟩
  let a : Fin (s + 1) := ⟨av, by omega⟩
  let b : Fin (s + 1) := ⟨bv, by omega⟩
  let c : Fin (d + 1) := ⟨cv, by omega⟩
  let f : Fin (d + 1) := ⟨fv, by omega⟩
  obtain ⟨q, hqs, hqd, -⟩ := lineWalk (node (d := d) b) (branchStep b)
    (i := c) (j := f) hcd
  have hqmono : ∀ e ∈ q.darts, depth e.fst < depth e.snd := by
    intro e he
    obtain ⟨k, l, h, hk, hl⟩ := hqd e he
    rw [← hk, ← hl]
    simp only [depth, node_coords, Nat.add_lt_add_iff_left]
    omega
  have hqvis (x : Comb s d) :
      x ∈ q.support ↔ (coord x).1 = b ∧ c.val ≤ (coord x).2.val ∧
        (coord x).2.val ≤ f.val := by
    rw [hqs]
    constructor
    · rintro ⟨k, h₁, h₂, rfl⟩
      simpa [node_coords] using And.intro h₁ h₂
    · rintro ⟨hx, hl, hu⟩
      refine ⟨(coord x).2, hl, hu, coord.injective ?_⟩
      simp [node_coords, ← hx]
  by_cases hc : cv = 0
  · subst cv
    change (combGraph s d).Walk (spine b) (node b f) at q
    obtain ⟨r, hrs, hrd, -⟩ := lineWalk (spine (s := s) (d := d)) spineStep
      (i := a) (j := b) hab
    have hm : ∀ e ∈ (r.append q).darts, depth e.fst < depth e.snd := by
      intro e he
      rw [Walk.darts_append, List.mem_append] at he
      refine he.elim (fun he' => ?_) (hqmono e)
      obtain ⟨k, l, h, hk, hl⟩ := hrd e he'
      rw [← hk, ← hl]
      simp only [spine, depth, node_coords, Nat.add_lt_add_iff_right]
      omega
    refine ⟨_, _, r.append q, (monotoneWalk depth _ hm).1, ?_, ?_⟩
    · intro e he
      rw [comb_dist e.fst, comb_dist e.snd]
      exact hm e he
    · intro x
      rw [Walk.mem_support_append_iff]
      have hrvis : x ∈ r.support ↔
          (coord x).2.val = 0 ∧ av ≤ (coord x).1.val ∧ (coord x).1.val ≤ bv := by
        rw [hrs x]
        constructor
        · rintro ⟨k, hk, hk', rfl⟩
          rw [show coord (spine k : Comb s d) = (k, 0) from node_coords k 0]
          exact ⟨rfl, hk, hk'⟩
        · rintro ⟨hj, hl, hu⟩
          refine ⟨(coord x).1, hl, hu, coord.injective ?_⟩
          rw [show coord (spine (coord x).1 : Comb s d) = ((coord x).1, 0) from node_coords ..]
          exact Prod.ext rfl ((Fin.ext hj : (coord x).2 = 0).symm)
      refine (or_congr hrvis (hqvis x)).trans ?_
      simp only [Route.visits, Fin.ext_iff, true_and]
      dsimp [b, c, f]
      omega
  · refine ⟨_, _, q, (monotoneWalk depth _ hqmono).1, ?_, ?_⟩
    · intro e he
      rw [comb_dist e.fst, comb_dist e.snd]
      exact hqmono e he
    · intro x
      rw [hqvis x]
      simp only [Route.visits, hc, false_and, and_false, false_or, Fin.ext_iff]
      dsimp [b, c, f]
      omega

private theorem rooted_of_routes {n s d : ℕ} {G : SimpleGraph (Fin n)}
    (paths : Fin n → Route) (valid : ∀ u, (paths u).valid s d)
    (adj : ∀ u v, u ≠ v → (G.Adj u v ↔ (paths u).meets (paths v) = true)) :
    RootedDirectedPathGraphCompletion.IsRootedDirectedPathGraph G := by
  classical
  let S (u : Fin n) := Finset.univ.filter (fun x : Comb s d => (paths u).visits x)
  refine ⟨_, combGraph s d, spine 0, (combTree s d).isTree, S, ?_, ?_⟩
  · intro u
    obtain ⟨a, b, w, hp, hd, hs⟩ := routeWalk (paths u) (valid u)
    refine ⟨a, b, w, hp, hd, ?_⟩
    ext x
    simp [S, hs]
  · intro u v huv
    rw [adj u v huv, meets_iff (valid u) (valid v)]
    simp only [S, Finset.Nonempty, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]


private def crossingList (a : ℕ → Bool) (es : List Edge) : ℕ :=
  es.countP (crossing a)

private theorem feasible_iff_count (n k : ℕ) (es : List Edge)
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    MaxCutFeasible (n, es, k) ↔ ∃ a : ℕ → Bool, k ≤ crossingList a es := by
  classical
  constructor
  · rintro ⟨S, _, cut, hl, hk, hc⟩
    let a : ℕ → Bool := fun v => decide (v ∈ S)
    have hcut : cut.filter (crossing a) = cut := by
      apply List.filter_eq_self.mpr
      intro e he
      rcases hc e he with h | h <;> simp [crossing, a, h.1, h.2]
    refine ⟨a, hk.trans ?_⟩
    have hh := (hl.filter (crossing a)).length_le
    simpa only [crossingList, ← List.countP_eq_length_filter, hcut] using hh
  · rintro ⟨a, ha⟩
    let S := (Finset.range n).filter (fun v => a v)
    refine ⟨S, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
      es.filter (crossing a), List.filter_sublist, ?_, ?_⟩
    · simpa only [crossingList, List.countP_eq_length_filter] using ha
    · intro e he
      obtain ⟨hm, hc⟩ := List.mem_filter.mp he
      obtain ⟨h₁, h₂⟩ := h e hm
      cases hl : a e.1 <;> cases hr : a e.2 <;> simp_all [S, crossing]

private def routedRow (p : Route) (i : ℕ) (qs : List (Route × ℕ)) : List Edge :=
  (qs.filter (fun (q, j) => decide (i < j) && p.meets q)).map fun (_, j) => (i, j)

private def routedEdges (ps : List Route) : List Edge :=
  ps.zipIdx.flatMap fun (p, i) => routedRow p i ps.zipIdx

private theorem row_mem {p : Route} {i : ℕ} {qs : List (Route × ℕ)} {e : Edge} :
    e ∈ routedRow p i qs ↔
      ∃ q j, (q, j) ∈ qs ∧ i < j ∧ p.meets q = true ∧ (i, j) = e := by
  simp only [routedRow, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨q, j⟩, ⟨hm, hi, hp⟩, he⟩
    exact ⟨q, j, hm, hi, hp, he⟩
  · rintro ⟨q, j, hm, hi, hp, he⟩
    exact ⟨(q, j), ⟨hm, hi, hp⟩, he⟩

private theorem routedEdges_mem (ps : List Route) (i j : ℕ) :
    (i, j) ∈ routedEdges ps ↔
      ∃ (hi : i < ps.length) (hj : j < ps.length), i < j ∧ ps[i].meets ps[j] = true := by
  rw [routedEdges, List.mem_flatMap]
  constructor
  · rintro ⟨⟨p, a⟩, hp, h⟩
    obtain ⟨q, b, hq, hlt, hm, he⟩ := row_mem.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hi, hp'⟩ := List.mem_zipIdx' hp
    obtain ⟨hj, hq'⟩ := List.mem_zipIdx' hq
    exact ⟨hi, hj, hlt, by simpa only [hp', hq'] using hm⟩
  · rintro ⟨hi, hj, hlt, hm⟩
    refine ⟨(ps[i], i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), ?_⟩
    exact row_mem.mpr ⟨ps[j], j,
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), hlt, hm, rfl⟩

private theorem routedEdges_simple (ps : List Route) (k : ℕ) :
    MaxCut.WellFormed (ps.length, routedEdges ps, k) := by
  classical
  refine ⟨?_, ?_⟩
  · have hn : (ps.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd, ← List.range_eq_range']
      exact List.nodup_range
    have hu : (ps.zipIdx).Pairwise (fun a b => a.2 ≠ b.2) :=
      List.pairwise_map.mp hn
    unfold routedEdges
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, i⟩ _
      apply List.Nodup.map_on _ ((List.Nodup.of_map _ hn).filter _)
      rintro ⟨q, j⟩ hj ⟨q', j'⟩ hj' h
      exact List.inj_on_of_nodup_map hn (List.mem_filter.mp hj).1
        (List.mem_filter.mp hj').1 (congrArg (fun e : Edge => e.2) h)
    · apply hu.imp
      rintro ⟨p, i⟩ ⟨q, j⟩ h e he hf
      obtain ⟨_, _, _, _, _, he⟩ := row_mem.mp he
      obtain ⟨_, _, _, _, _, hf⟩ := row_mem.mp hf
      exact h ((congrArg Prod.fst he).trans (congrArg Prod.fst hf).symm)
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hj, hij, -⟩ := (routedEdges_mem ps i j).mp h
    refine ⟨hi, hj, hij.ne, fun h => ?_⟩
    exact hij.not_gt ((routedEdges_mem ps j i).mp h).choose_spec.choose_spec.1

private theorem routedEdges_rooted {s d : ℕ} (ps : List Route)
    (valid : ∀ p ∈ ps, p.valid s d) :
    RootedDirectedPathGraphCompletion.IsRootedDirectedPathGraph
      (edgeGraph ps.length (routedEdges ps)) := by
  apply rooted_of_routes (fun i => ps[i]) (fun _ => valid _ (List.getElem_mem _))
  intro i j hne
  rw [edgeGraph, SimpleGraph.fromRel_adj, and_iff_right hne]
  simp only [routedEdges_mem]
  by_cases h : i.val < j.val
  · have h' : ¬j.val < i.val := by omega
    simp [h, h']
  · have h' : j.val < i.val := lt_of_le_of_ne (by omega)
      (fun e => hne (Fin.ext e.symm))
    have comm : Route.meets ps[j.val] ps[i.val] = Route.meets ps[i.val] ps[j.val] := by
      unfold Route.meets
      congr 1
      apply propext
      constructor <;> rintro (⟨a, b, c, d⟩ | ⟨a, b, c⟩)
      · exact Or.inl ⟨b, a, d, c⟩
      · exact Or.inr ⟨a.symm, c, b⟩
      · exact Or.inl ⟨b, a, d, c⟩
      · exact Or.inr ⟨a.symm, c, b⟩
    simp [h, h', comm]

private def width (es : List Edge) : ℕ := 2 * es.length + 1

private def tailSize (es : List Edge) : ℕ := 4 * width es + 2 * es.length + 1

private def variablePaths (l q v : ℕ) : List Route :=
  let b := 6 * v
  List.replicate (2 * l) ((b + 1, b + 3), (0, q)) ++
    List.replicate l ((b, b + 1), (0, q)) ++
    List.replicate l ((b + 2, b + 5), (0, q)) ++
    (List.range q).map (fun k => ((b + 3, b + 3), (k + 1, k + 1))) ++
    (List.range q).map (fun k => ((b + 1, b + 1), (k + 1, k + 1))) ++
    (List.range q).map (fun k => ((b + 5, b + 5), (k + 1, k + 1)))

private def wirePaths (n : ℕ) (e : Edge) (i : ℕ) : List Route :=
  let t := 6 * n + i + 1
  [((6 * e.1 + 2, t), (0, 1)), ((6 * e.2 + 4, t), (0, 1))]

private def routes (n : ℕ) (es : List Edge) : List Route :=
  (List.range n).flatMap (variablePaths (width es) (tailSize es)) ++
    (es.zipIdx.flatMap fun (e, i) => wirePaths n e i) ++
    List.replicate (2 * es.length) ((6 * n, 6 * n), (0, 0)) ++
    (List.range es.length).map fun i =>
      let t := 6 * n + i + 1
      ((t, t), (1, 1))

private theorem routes_valid (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ p ∈ routes n es, p.valid (6 * n + es.length) (tailSize es) := by
  intro p hp
  simp only [routes, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_replicate,
    List.mem_range] at hp
  rcases hp with ((⟨v, hv, hm⟩ | ⟨⟨e, i⟩, hi, hm⟩) | ⟨_, rfl⟩) | ⟨i, hi, rfl⟩
  · simp only [variablePaths, List.mem_append, List.mem_map, List.mem_range,
      List.mem_replicate] at hm
    rcases hm with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨k, hk, rfl⟩) |
      ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) <;> simp [Route.valid] <;> omega
  · obtain ⟨hi, he⟩ := List.mem_zipIdx' hi
    rw [he] at hm
    have he := hb es[i] (List.getElem_mem hi)
    simp only [wirePaths, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp [Route.valid, tailSize] <;> omega
  · simp [Route.valid]
  · simp [Route.valid, tailSize]
    omega


open MetaMathlibExt (BitstringEncoding)
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)

private abbrev UnaryGraph := List Bool × List (List Bool × List Bool)

private def frameBits (w : List Bool) : List Bool := w.flatMap fun b => [true, b]

private theorem frameBits_append (u v : List Bool) :
    frameBits (u ++ v) = frameBits u ++ frameBits v := by
  simp [frameBits]

private theorem delimit_eq_frameBits (w : List Bool) : delimit w = frameBits w ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [delimit, frameBits, ih]

private def unaryParseStep : Fin 3 → Bool → Fin 3 × List Bool
  | ⟨0, _⟩, true => (0, frameBits [true, false, false])
  | ⟨0, _⟩, false => (1, [false])
  | ⟨1, _⟩, true => (1, frameBits (frameBits [true, false, false]))
  | ⟨1, _⟩, false => (2, frameBits [false])
  | ⟨2, _⟩, true => (2, frameBits [true, false, false])
  | ⟨2, _⟩, false => (1, [false])
  | ⟨_ + 3, h⟩, _ => by omega

private def unaryParse : List Bool → List Bool :=
  scan unaryParseStep (fun _ => []) 0

private theorem unaryParse_number (mode : Fin 3) (n : ℕ) (w : List Bool) :
    scan unaryParseStep (fun _ => []) mode (List.replicate n true ++ w) =
      (if mode = 1 then frameBits (frameBits (bitEncode (List.replicate n false)))
        else frameBits (bitEncode (List.replicate n false))) ++
      scan unaryParseStep (fun _ => []) mode w := by
  have hs : (unaryParseStep mode true).1 = mode := by fin_cases mode <;> rfl
  have ho : (unaryParseStep mode true).2 = if mode = 1 then
      frameBits (frameBits [true, false, false]) else frameBits [true, false, false] := by
    fin_cases mode <;> decide
  induction n with
  | zero => split <;> rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, scan, hs, ho, ih,
      PolyRaw.encode_cons, frameBits_append]
    split_ifs <;> simp [List.append_assoc]
    all_goals rfl

private def unaryEdges (es : List Edge) : List (List Bool × List Bool) :=
  es.map fun (u, v) => (List.replicate u false, List.replicate v false)

private theorem unaryParse_edges (es : List Edge) :
    scan unaryParseStep (fun _ => []) 1
      (es.flatMap fun e => List.replicate e.1 true ++
        false :: (List.replicate e.2 true ++ [false])) = bitEncode (unaryEdges es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.append_assoc, List.cons_append, unaryParse_number]
    rw [scan, List.append_assoc, List.cons_append, unaryParse_number]
    simp only [unaryParseStep, Fin.reduceEq, ↓reduceIte, scan, List.nil_append, ih,
      unaryEdges, List.map_cons, PolyRaw.encode_cons, PolyRaw.encode_pair, delimit_eq_frameBits,
      frameBits_append, List.append_assoc]

private theorem unaryParse_encodeE (n : ℕ) (es : List Edge) :
    unaryParse (encodeE n es) =
      bitEncode ((List.replicate n false, unaryEdges es) : UnaryGraph) := by
  unfold unaryParse encodeE
  rw [unaryParse_number]
  simp only [Fin.reduceEq, ↓reduceIte, scan, unaryParseStep, unaryParse_edges,
    PolyRaw.encode_pair, delimit_eq_frameBits, List.append_assoc]

private theorem rawNatLe {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun x => decide (a x ≤ b x)) := by
  exact (PolyRaw.boolOp (fun q _ => !q)
    ((hb.pair ha).comp PolyRaw.natLt) (PolyRaw.const false)).congr (by
      intro x
      by_cases h : a x ≤ b x <;> simp [h, not_lt_of_ge, Nat.lt_of_not_ge])

private theorem rawNatMax {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun x => max (a x) (b x)) :=
  (PolyRaw.ite (rawNatLe ha hb) hb ha).congr fun x => by
    by_cases h : a x ≤ b x
    · simp [h]
    · simp [h, max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge h))]

private theorem rawMeet : PolyRaw (fun x : Route × Route => x.1.meets x.2) := by
  have a : PolyRaw (fun x : Route × Route => x.1.1.1) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)
  have b : PolyRaw (fun x : Route × Route => x.1.1.2) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)
  have c : PolyRaw (fun x : Route × Route => x.1.2.1) :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)
  have d : PolyRaw (fun x : Route × Route => x.1.2.2) :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)
  have e : PolyRaw (fun x : Route × Route => x.2.1.1) :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
  have f : PolyRaw (fun x : Route × Route => x.2.1.2) :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)
  have g : PolyRaw (fun x : Route × Route => x.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have h : PolyRaw (fun x : Route × Route => x.2.2.2) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd)
  have left := PolyRaw.boolOp (· && ·) ((c.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
    (PolyRaw.boolOp (· && ·) ((g.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
      (PolyRaw.boolOp (· && ·) (rawNatLe a f) (rawNatLe e b)))
  have right := PolyRaw.boolOp (· && ·) ((b.pair f).comp PolyRaw.natEq)
    (PolyRaw.boolOp (· && ·) (rawNatLe (rawNatMax (PolyRaw.const 1) c) h)
      (rawNatLe (rawNatMax (PolyRaw.const 1) g) d))
  exact (PolyRaw.boolOp (· || ·) left right).congr (by
    intro x
    simp [Route.meets, Bool.decide_or, Bool.decide_and])

private theorem rawRoutedEdges : PolyRaw routedEdges := by
  let I := Route × ℕ
  have p : PolyRaw (fun x : (List I × I) × I => x.1.2.1) :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)
  have q : PolyRaw (fun x : (List I × I) × I => x.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have i : PolyRaw (fun x : (List I × I) × I => x.1.2.2) :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)
  have j : PolyRaw (fun x : (List I × I) × I => x.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  let block (a : List I × I) (b : I) : List Edge :=
    if decide (a.2.2 < b.2) && a.2.1.meets b.1 then [(a.2.2, b.2)] else []
  have selected : PolyRaw (fun t : (List I × I) × I => block t.1 t.2) :=
    PolyRaw.ite (PolyRaw.boolOp (· && ·)
      ((i.pair j).comp PolyRaw.natLt) ((p.pair q).comp rawMeet))
      (PolyRaw.singleton (i.pair j)) PolyRaw.nil
  have rows := PolyRaw.listFlatMap (f := block) PolyRaw.fst selected
  refine (PolyRaw.zipIdx.comp (PolyRaw.listFlatMap
    (f := fun (a : List I) b => a.flatMap (block (a, b))) PolyRaw.id rows)).congr fun ps => ?_
  simp only [routedEdges]
  apply List.flatMap_congr
  rintro ⟨r, i⟩ _
  generalize ps.zipIdx = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨q, j⟩
    simp only [block, routedRow] at ih
    simp only [block, routedRow, List.flatMap_cons, List.filter_cons]
    split
    · exact congrArg (List.cons (i, j)) ih
    · exact ih


private def sameSide (a b : Bool) : ℕ := (a == b).toNat

private theorem wirePair_bound (l : ℕ) (hl : 1 ≤ l) (a b x y z : Bool) :
    l * (sameSide (!a) x + sameSide b y) + (x != z).toNat + (y != z).toNat ≤
      2 * l + 1 + (a != b).toNat := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;>
    simp [sameSide] <;> omega

private theorem wirePair_eq (l : ℕ) (a b : Bool) :
    l * (sameSide (!a) (!a) + sameSide b b) + ((!a) != a).toNat + (b != a).toNat =
      2 * l + 1 + (a != b).toNat := by
  cases a <;> cases b <;> simp [sameSide] <;> omega

-- The variables a, b, c count entries that differ from the chosen uniform colors.
private theorem variable_loss (l q m a b c : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ l)
    (hc : 0 ≤ c) (hc' : c ≤ l) (hl : m ≤ l) (hq : 4 * l + m ≤ q) :
    a * (2 * l - a) + b * (l - b) + c * (l - c) +
      (2 * l - a) * (l - b) + a * b + (2 * l - a) * (l - c) + a * c +
      q * (4 * l - a) + m * (a + b + c) ≤ 4 * l * l + q * (4 * l) := by
  have h₁ := mul_nonneg ha ha
  have h₂ := mul_nonneg hb hb
  have h₃ := mul_nonneg hc hc
  have h₄ := mul_nonneg ha (sub_nonneg.mpr hb')
  have h₅ := mul_nonneg ha (sub_nonneg.mpr hc')
  have h₆ := mul_nonneg ha (sub_nonneg.mpr hq)
  have h₇ := mul_nonneg hb (sub_nonneg.mpr hl)
  have h₈ := mul_nonneg hc (sub_nonneg.mpr hl)
  nlinarith

private def sideLinks (n : ℕ) (es : List Edge) : ℕ :=
  ((es.flatMap fun e => List.range (n - 1 - e.1) ++ List.range (n - 1 - e.2))).length

private def cutBound (n : ℕ) (es : List Edge) (k : ℕ) : ℕ :=
  let l := width es
  let q := tailSize es
  let m := es.length
  n * (4 * l * l + q * (4 * l)) + (2 * m) * (2 * m) +
    l * (3 * m + 2 * sideLinks n es) + m + k

private def routedInstance (n : ℕ) (es : List Edge) (k : ℕ) : MaxCutInstance :=
  let rs := routes n es
  (rs.length, routedEdges rs, cutBound n es k)

private theorem routedInstance_wellFormed (n : ℕ) (es : List Edge) (k : ℕ) (hn : 0 < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (routedInstance n es k) := by
  refine ⟨routedEdges_simple _ _, routedEdges_rooted (routes n es) (routes_valid n es hb), ?_⟩
  have hw : 0 < width es := by simp [width]
  have h : 0 < n * (4 * width es * width es + tailSize es * (4 * width es)) :=
    Nat.mul_pos hn (Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by omega) hw) hw) _)
  change 0 < cutBound n es k
  dsimp only [cutBound]
  omega

private theorem triangleEndpoints (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ e ∈ (triangles n es).flatMap triangleEdges, e.1 < 3 * n + 1 ∧ e.2 < 3 * n + 1 := by
  have hc (i : ℕ) (hi : i < n) (k : Fin 3) : choice i k < 3 * n + 1 := by
    have := k.isLt
    unfold choice
    omega
  intro e he
  obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp he
  have ht' : t.1 < 3 * n + 1 ∧ t.2.1 < 3 * n + 1 ∧ t.2.2 < 3 * n + 1 := by
    simp only [triangles, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at ht
    rcases ht with ⟨i, hi, rfl⟩ | ⟨⟨u, v⟩, hv, ht⟩
    · exact ⟨hc i hi 0, hc i hi 1, hc i hi 2⟩
    · obtain ⟨hu, hv⟩ := hb _ hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨by omega, hc u hu 0, hc v hv 0⟩
      · exact ⟨by omega, hc u hu 1, hc v hv 1⟩
      · exact ⟨by omega, hc u hu 2, hc v hv 2⟩
  simp only [triangleEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> exact ⟨by tauto, by tauto⟩

private def cutInput (n : ℕ) (es : List Edge) : MaxCutInstance :=
  routedInstance (3 * n + 1) ((triangles n es).flatMap triangleEdges)
    (2 * (triangles n es).length)


private abbrev Colored := Route × Bool

private def linkCrosses (x y : Colored) : Bool := x.1.meets y.1 && x.2 != y.2

private def interScore (xs ys : List Colored) : ℕ :=
  (xs.map fun x => ys.countP (linkCrosses x)).sum

private def internalScore : List Colored → ℕ
  | [] => 0
  | x :: xs => xs.countP (linkCrosses x) + internalScore xs

private theorem meet_symm (x y : Route) : x.meets y = y.meets x := by
  unfold Route.meets
  congr 1
  apply propext
  constructor <;> rintro (⟨a, b, c, d⟩ | ⟨a, b, c⟩)
  · exact Or.inl ⟨b, a, d, c⟩
  · exact Or.inr ⟨a.symm, c, b⟩
  · exact Or.inl ⟨b, a, d, c⟩
  · exact Or.inr ⟨a.symm, c, b⟩

private theorem linkCrosses_symm (x y : Colored) : linkCrosses x y = linkCrosses y x := by
  simp only [linkCrosses, meet_symm x.1 y.1, bne_comm]

private theorem interScore_append_left (xs ys zs : List Colored) :
    interScore (xs ++ ys) zs = interScore xs zs + interScore ys zs := by
  simp [interScore, List.sum_append]

private theorem interScore_append_right (xs ys zs : List Colored) :
    interScore xs (ys ++ zs) = interScore xs ys + interScore xs zs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [interScore, List.map_cons, List.sum_cons, List.countP_append] at ih ⊢
    omega

private theorem interScore_flip (xs ys : List Colored) :
    interScore xs ys = interScore ys xs := by
  induction xs with
  | nil => induction ys <;> simp_all [interScore]
  | cons x xs ih =>
    change ys.countP (linkCrosses x) + interScore xs ys = interScore ys ([x] ++ xs)
    rw [interScore_append_right, ih]
    congr 1
    clear ih
    induction ys with
    | nil => rfl
    | cons y ys ih' =>
      simp only [List.countP_cons, interScore, List.map_cons, List.sum_cons] at ih' ⊢
      rw [ih']
      cases h : linkCrosses x y <;> simp [h, ← linkCrosses_symm x y, Nat.add_comm]

private theorem internalScore_append (xs ys : List Colored) :
    internalScore (xs ++ ys) = internalScore xs + internalScore ys + interScore xs ys := by
  induction xs with
  | nil => simp [internalScore, interScore]
  | cons x xs ih =>
    simp only [List.cons_append, internalScore, List.countP_append, interScore, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

private def paint (a : ℕ → Bool) (xs : List Route) (i : ℕ) : List Colored :=
  (xs.zipIdx i).map fun (r, j) => (r, a j)

private theorem paint_cons (a : ℕ → Bool) (x : Route) (xs : List Route) (i : ℕ) :
    paint a (x :: xs) i = (x, a i) :: paint a xs (i + 1) := by
  simp [paint, List.zipIdx_cons]

private def routedEdgesFrom (ps : List Route) (k : ℕ) : List Edge :=
  (ps.zipIdx k).flatMap fun (p, i) => routedRow p i (ps.zipIdx k)

private theorem routedEdges_score (xs : List Route) (a : ℕ → Bool) (k : ℕ) :
    crossingList a (routedEdgesFrom xs k) = internalScore (paint a xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [paint_cons, internalScore]
    simp only [routedEdgesFrom, List.zipIdx_cons, List.flatMap_cons, crossingList,
      List.countP_append]
    have hrow (p : Route) (i : ℕ) (hi : k ≤ i) :
        routedRow p i ((x, k) :: xs.zipIdx (k + 1)) = routedRow p i (xs.zipIdx (k + 1)) := by
      have hn : ¬i < k := by omega
      simp [routedRow, hn]
    rw [hrow x k le_rfl]
    rw [← ih (k + 1)]
    congr 1
    · rw [routedRow, List.countP_map, List.countP_filter, paint, List.countP_map]
      apply List.countP_congr
      rintro ⟨q, j⟩ h
      have hj := (List.mem_zipIdx h).1
      have hj' : k < j := by omega
      simp [hj', linkCrosses, crossing, and_comm]
    · apply congrArg (crossingList a)
      apply List.flatMap_congr
      rintro ⟨r, i⟩ hi
      exact hrow r i (by have hh := (List.mem_zipIdx hi).1; omega)

private def uniform (p : Route) (xs : List Bool) : List Colored :=
  xs.map fun c => (p, c)

private def countSide (b : Bool) (xs : List Bool) : ℕ := xs.countP (· == b)

private theorem countSide_total (b : Bool) (xs : List Bool) :
    countSide b xs + countSide (!b) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    cases b <;> cases c <;> simp_all [countSide] <;> omega

private theorem rawRangeOfList {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → ℕ} {f : α → List β} (hg : PolyRaw g) (hf : PolyRaw f) (c d : ℕ)
    (bound : ∀ x, g x ≤ c * (f x).length + d) : PolyRaw (fun x => List.range (g x)) := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨p, hp⟩ := IsPolyTime.length_bound hF
  apply hg.range (Polynomial.C c * p + Polynomial.C d)
  intro x
  have hf := PolyRaw.length_le_encode_list (f x)
  rw [← hFe] at hf
  simpa using (bound x).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left c (hf.trans (hp _))) d)

private theorem rawCopies {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {n : α → ℕ} {b : α → β} (hn : PolyRaw (fun x => List.range (n x))) (hb : PolyRaw b) :
    PolyRaw (fun x => List.replicate (n x) (b x)) := by
  apply (PolyRaw.listMap (f := fun x _ => b x) hn (PolyRaw.fst.comp hb)).congr
  intro x
  simp

private abbrev GraphData := List Bool × List Edge

private def readUnaryEndpoints (g : UnaryGraph) : GraphData :=
  (g.1, g.2.map fun p => (p.1.length, p.2.length))

private theorem rawReadUnaryEndpoints : PolyRaw readUnaryEndpoints :=
  PolyRaw.fst.pair (PolyRaw.listMap
    (f := fun _ (p : List Bool × List Bool) => (p.1.length, p.2.length))
    PolyRaw.snd
    ((PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.length)).pair
      (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.length))))

private theorem readUnaryEndpoints_spec (n : ℕ) (es : List Edge) :
    readUnaryEndpoints (List.replicate n false, unaryEdges es) =
      (List.replicate n false, es) := by
  simp [readUnaryEndpoints, unaryEdges, List.map_map, Function.comp_def]

private theorem rawChoice {α : Type} [BitstringEncoding α] {v : α → ℕ} (hv : PolyRaw v)
    (c : Fin 3) : PolyRaw (fun x => choice (v x) c) :=
  ((PolyRaw.const 1).natAdd ((PolyRaw.const 3).natMul hv)).natAdd (PolyRaw.const c.val)

private theorem rawTriangles : PolyRaw (fun g : GraphData => triangles g.1.length g.2) := by
  let vs (v : ℕ) : Triangle := (choice v 0, choice v 1, choice v 2)
  let ts (e : Edge) : List Triangle :=
    [(0, choice e.1 0, choice e.2 0), (0, choice e.1 1, choice e.2 1),
      (0, choice e.1 2, choice e.2 2)]
  have vertex : PolyRaw (fun p : GraphData × ℕ => vs p.2) :=
    (rawChoice PolyRaw.snd 0).pair ((rawChoice PolyRaw.snd 1).pair (rawChoice PolyRaw.snd 2))
  have edge (c : Fin 3) : PolyRaw (fun p : GraphData × Edge =>
      ((0, choice p.2.1 c, choice p.2.2 c) : Triangle)) :=
    (PolyRaw.const 0).pair ((rawChoice (PolyRaw.snd.comp PolyRaw.fst) c).pair
      (rawChoice (PolyRaw.snd.comp PolyRaw.snd) c))
  have edges : PolyRaw (fun p : GraphData × Edge => ts p.2) :=
    PolyRaw.cons (edge 0) (PolyRaw.cons (edge 1) (PolyRaw.singleton (edge 2)))
  exact (PolyRaw.listMap (f := fun _ v => vs v)
    (PolyRaw.fst.comp PolyRaw.rangeLength) vertex).append
    (PolyRaw.listFlatMap (f := fun _ e => ts e) PolyRaw.snd edges)

private theorem rawTriangleEdges :
    PolyRaw (fun ts : List Triangle => ts.flatMap triangleEdges) := by
  let α := List Triangle × Triangle
  have a : PolyRaw (fun x : α => x.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have b : PolyRaw (fun x : α => x.2.2.1) := PolyRaw.snd.comp PolyRaw.snd_fst
  have c : PolyRaw (fun x : α => x.2.2.2) := PolyRaw.snd.comp PolyRaw.snd_snd
  exact PolyRaw.listFlatMap (f := fun _ t => triangleEdges t) PolyRaw.id
    (PolyRaw.cons (a.pair b) (PolyRaw.cons (b.pair c) (PolyRaw.singleton (c.pair a))))

private abbrev LayoutData := List Bool × List Edge × ℕ

private theorem rawLayoutData : PolyRaw (fun g : GraphData =>
    ((List.replicate (3 * g.1.length + 1) false,
      (triangles g.1.length g.2).flatMap triangleEdges, 2 * (triangles g.1.length g.2).length)
      : LayoutData)) := by
  have hl : PolyRaw (fun g : GraphData => g.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hn := ((PolyRaw.const 3).natMul hl).natAdd (PolyRaw.const 1)
  have hr := rawRangeOfList hn PolyRaw.fst 3 1 (fun _ => le_rfl)
  exact (rawCopies hr (PolyRaw.const false)).pair ((rawTriangles.comp rawTriangleEdges).pair
    ((PolyRaw.const 2).natMul (rawTriangles.comp PolyRaw.length)))

private theorem rawWidth {α : Type} [BitstringEncoding α] {es : α → List Edge}
    (he : PolyRaw es) : PolyRaw (fun x => width (es x)) :=
  ((PolyRaw.const 2).natMul (he.comp PolyRaw.length)).natAdd (PolyRaw.const 1)

private theorem rawTailSize {α : Type} [BitstringEncoding α] {es : α → List Edge}
    (he : PolyRaw es) : PolyRaw (fun x => tailSize (es x)) :=
  (((PolyRaw.const 4).natMul (rawWidth he)).natAdd
    ((PolyRaw.const 2).natMul (he.comp PolyRaw.length))).natAdd (PolyRaw.const 1)

private theorem rawVariablePaths : PolyRaw (fun p : LayoutData × ℕ =>
    variablePaths (width p.1.2.1) (tailSize p.1.2.1) p.2) := by
  let α := LayoutData × ℕ
  have he : PolyRaw (fun p : α => p.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
  have hl := rawWidth he
  have hq := rawTailSize he
  have hv : PolyRaw (fun p : α => 6 * p.2) := (PolyRaw.const 6).natMul PolyRaw.snd
  have add (c : ℕ) : PolyRaw (fun p : α => 6 * p.2 + c) := hv.natAdd (PolyRaw.const c)
  have group (a b : ℕ) : PolyRaw (fun p : α => ((6 * p.2 + a, 6 * p.2 + b),
      (0, tailSize p.1.2.1))) :=
    (add a |>.pair (add b)).pair ((PolyRaw.const 0).pair hq)
  have l := rawRangeOfList hl he 2 1 (fun _ => le_rfl)
  have ll := rawRangeOfList ((PolyRaw.const 2).natMul hl) he 4 2
    (fun x => by simp [width]; omega)
  have q := rawRangeOfList hq he 10 5 (fun x => by simp [tailSize, width]; omega)
  let leaves (b : ℕ) (p : α) :=
    (List.range (tailSize p.1.2.1)).map fun k =>
      ((6 * p.2 + b, 6 * p.2 + b), (k + 1, k + 1))
  have hleaves (b : ℕ) : PolyRaw (leaves b) := by
    have h : PolyRaw (fun p : α × ℕ => 6 * p.1.2 + b) := PolyRaw.fst.comp (add b)
    have hk : PolyRaw (fun p : α × ℕ => p.2 + 1) :=
      PolyRaw.snd.natAdd (PolyRaw.const 1)
    exact PolyRaw.listMap (f := fun p k => ((6 * p.2 + b, 6 * p.2 + b), (k + 1, k + 1)))
      q ((h.pair h).pair (hk.pair hk))
  apply (((((rawCopies ll (group 1 3)).append (rawCopies l (group 0 1))).append
    (rawCopies l (group 2 5))).append (hleaves 3)).append (hleaves 1)).append (hleaves 5)
    |>.congr
  intro p
  simp [variablePaths, leaves, List.append_assoc]

set_option maxHeartbeats 1200000 in
-- Elaborating the composition for the four lists of routes exceeds the default budget.
private theorem rawRoutes : PolyRaw (fun d : LayoutData => routes d.1.length d.2.1) := by
  have hn : PolyRaw (fun d : LayoutData => 6 * d.1.length) :=
    (PolyRaw.const 6).natMul (PolyRaw.fst.comp PolyRaw.length)
  have hs : PolyRaw (fun d : LayoutData => d.2.1) := PolyRaw.snd_fst
  have hm := hs.comp PolyRaw.length
  have indices := hs.comp PolyRaw.rangeLength
  have vparts := PolyRaw.listFlatMap
    (f := fun (d : LayoutData) (v : ℕ) => variablePaths (width d.2.1) (tailSize d.2.1) v)
    (PolyRaw.fst.comp PolyRaw.rangeLength) rawVariablePaths
  let α := LayoutData × (Edge × ℕ)
  have tail : PolyRaw (fun p : α => 6 * p.1.1.length + p.2.2 + 1) :=
    ((PolyRaw.fst.comp hn).natAdd PolyRaw.snd_snd).natAdd (PolyRaw.const 1)
  have endpoint₁ : PolyRaw (fun p : α => p.2.1.1) :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
  have endpoint₂ : PolyRaw (fun p : α => p.2.1.2) :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)
  have b₁ := ((PolyRaw.const 6).natMul endpoint₁).natAdd (PolyRaw.const 2)
  have b₂ := ((PolyRaw.const 6).natMul endpoint₂).natAdd (PolyRaw.const 4)
  have wires := PolyRaw.listFlatMapIdx
    (f := fun (d : LayoutData) (e : Edge × ℕ) => wirePaths d.1.length e.1 e.2) hs
    (PolyRaw.cons ((b₁.pair tail).pair (PolyRaw.const (0, 1)))
      (PolyRaw.singleton ((b₂.pair tail).pair (PolyRaw.const (0, 1)))))
  have hd := rawRangeOfList ((PolyRaw.const 2).natMul hm) hs 2 0 (fun _ => by simp)
  have dummies := rawCopies hd ((hn.pair hn).pair (PolyRaw.const (0, 0)))
  have t : PolyRaw (fun p : LayoutData × ℕ => 6 * p.1.1.length + p.2 + 1) :=
    ((PolyRaw.fst.comp hn).natAdd PolyRaw.snd).natAdd (PolyRaw.const 1)
  have probes := PolyRaw.listMap (f := fun (d : LayoutData) (i : ℕ) =>
    ((6 * d.1.length + i + 1, 6 * d.1.length + i + 1), (1, 1))) indices
    ((t.pair t).pair (PolyRaw.const (1, 1)))
  exact (((vparts.append wires).append dummies).append probes).congr fun d => by
    simp [routes, List.append_assoc]

set_option maxHeartbeats 800000 in
-- The nested encoded products in the endpoint calculation require extra unification steps.
private theorem rawSideLinks : PolyRaw (fun d : LayoutData => sideLinks d.1.length d.2.1) := by
  let α := LayoutData × Edge
  have tape : PolyRaw (fun x : α => x.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have n : PolyRaw (fun x : α => x.1.1.length - 1) :=
    (tape.comp PolyRaw.length).natSub (PolyRaw.const 1)
  have u : PolyRaw (fun x : α => x.1.1.length - 1 - x.2.1) :=
    n.natSub (PolyRaw.snd.comp PolyRaw.fst)
  have v : PolyRaw (fun x : α => x.1.1.length - 1 - x.2.2) :=
    n.natSub (PolyRaw.snd.comp PolyRaw.snd)
  have U := rawRangeOfList u tape 1 0 (fun _ => by omega)
  have V := rawRangeOfList v tape 1 0 (fun _ => by omega)
  exact (PolyRaw.listFlatMap (f := fun (d : LayoutData) (e : Edge) =>
    List.range (d.1.length - 1 - e.1) ++ List.range (d.1.length - 1 - e.2)) PolyRaw.snd_fst
      (U.append V)).comp PolyRaw.length

private theorem rawCutBound : PolyRaw (fun d : LayoutData => cutBound d.1.length d.2.1 d.2.2) := by
  have n : PolyRaw (fun d : LayoutData => d.1.length) := PolyRaw.fst.comp PolyRaw.length
  have e : PolyRaw (fun d : LayoutData => d.2.1) := PolyRaw.snd_fst
  have l := rawWidth e
  have q := rawTailSize e
  have m := e.comp PolyRaw.length
  have big := (PolyRaw.const 4).natMul l
  have w := (PolyRaw.const 2).natMul m
  have mid := ((PolyRaw.const 3).natMul m).natAdd ((PolyRaw.const 2).natMul rawSideLinks)
  exact ((((n.natMul ((big.natMul l).natAdd (q.natMul big))).natAdd (w.natMul w)).natAdd
    (l.natMul mid)).natAdd m).natAdd PolyRaw.snd_snd

private theorem rawInstance : PolyRaw (fun d : LayoutData =>
    routedInstance d.1.length d.2.1 d.2.2) :=
  (rawRoutes.comp PolyRaw.length).pair ((rawRoutes.comp rawRoutedEdges).pair rawCutBound)

private theorem polynomialCut : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ n es, f (encodeE n es) = bitEncode (cutInput n es) := by
  have h := (rawReadUnaryEndpoints.comp rawLayoutData).comp rawInstance
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨f ∘ unaryParse, (polyScan _ _ _).comp hf, fun n es => ?_⟩
  rw [Function.comp_apply, unaryParse_encodeE, hs]
  dsimp only
  rw [readUnaryEndpoints_spec]
  simp [cutInput]


private theorem paint_forget (xs : List Route) (a : ℕ → Bool) (k : ℕ) :
    (paint a xs k).map Prod.fst = xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons r rs ih => simp [paint_cons, ih]

private theorem paint_realize (xs : List Colored) (k : ℕ) :
    ∃ a, paint a (xs.map Prod.fst) k = xs := by
  induction xs generalizing k with
  | nil => exact ⟨fun _ => false, rfl⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := ih (k + 1)
    let b := fun i => if i = k then x.2 else a i
    refine ⟨b, ?_⟩
    rw [List.map_cons, paint_cons]
    have he : paint b (List.map Prod.fst xs) (k + 1) =
        paint a (List.map Prod.fst xs) (k + 1) := by
      unfold paint
      apply List.map_congr_left
      rintro ⟨r, i⟩ hi
      have h := (List.mem_zipIdx hi).1
      simp [b, show i ≠ k by omega]
    simp only [he, ha, b, ite_eq_left rfl, Prod.eta]

private theorem splitColor {xs : List Colored} {p q : List Route}
    (h : xs.map Prod.fst = p ++ q) :
    ∃ X Y, xs = X ++ Y ∧ X.map Prod.fst = p ∧ Y.map Prod.fst = q := by
  refine ⟨xs.take p.length, xs.drop p.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · rw [List.map_take, h, List.take_left]
  · rw [List.map_drop, h, List.drop_left]

private theorem count_cross (x : Colored) (ys : List Colored)
    (h : ∀ y ∈ ys, x.1.meets y.1 = true) :
    ys.countP (linkCrosses x) = countSide (!x.2) (ys.map Prod.snd) := by
  simp only [countSide, List.countP_map]
  apply List.countP_congr
  intro y hy
  have hh := h y hy
  rcases x with ⟨r, a⟩
  rcases y with ⟨s, b⟩
  cases a <;> cases b <;> simp [linkCrosses, hh]

private theorem interScore_zero {xs ys : List Colored}
    (h : ∀ x ∈ xs, ∀ y ∈ ys, x.1.meets y.1 = false) : interScore xs ys = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ys.countP (linkCrosses x) + interScore xs ys = 0
    rw [ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), Nat.add_zero]
    apply List.countP_eq_zero.mpr
    intro y hy
    simp [linkCrosses, h x (by simp) y hy]

private theorem internalScore_zero {xs : List Colored}
    (h : xs.Pairwise (fun x y => linkCrosses x y = false)) : internalScore xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
    change xs.countP (linkCrosses x) + internalScore xs = 0
    rw [ih h₂, Nat.add_zero]
    exact List.countP_eq_zero.mpr (by simpa using h₁)

private theorem interScore_complete {xs ys : List Colored} (b : Bool)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, x.1.meets y.1 = true) :
    interScore xs ys =
      countSide b (xs.map Prod.snd) * countSide (!b) (ys.map Prod.snd) +
      countSide (!b) (xs.map Prod.snd) * countSide b (ys.map Prod.snd) := by
  induction xs with
  | nil => simp [interScore, countSide]
  | cons x xs ih =>
    change ys.countP (linkCrosses x) + interScore xs ys = _
    rw [count_cross x ys (h x (by simp)), ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    rcases x with ⟨p, x⟩
    cases b <;> cases x <;> simp [countSide, Nat.add_mul] <;> omega

private theorem internalScore_complete {xs : List Colored} (b : Bool)
    (h : xs.Pairwise (fun x y => x.1.meets y.1 = true)) :
    internalScore xs = countSide b (xs.map Prod.snd) * countSide (!b) (xs.map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
    change xs.countP (linkCrosses x) + internalScore xs = _
    rw [count_cross x xs h₁, ih h₂]
    rcases x with ⟨p, x⟩
    cases b <;> cases x <;> simp [countSide, Nat.mul_add, Nat.add_mul] <;> omega

private theorem countSide_le (b : Bool) (xs : List Bool) : countSide b xs ≤ xs.length :=
  List.countP_le_length

private theorem countSide_choice (xs : List Bool) :
    ∃ b, countSide (!b) xs ≤ countSide b xs := by
  rcases le_total (countSide true xs) (countSide false xs) with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem countSide_replicate (x b : Bool) (n : ℕ) :
    countSide b (List.replicate n x) = if x = b then n else 0 := by
  induction n with
  | zero => simp [countSide]
  | succ n ih =>
    cases x <;> cases b <;> simp_all [List.replicate_succ, countSide]

private theorem interScore_guard {xs ys : List Colored} (b : Bool)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, x.1.meets y.1 = true)
    (hle : countSide (!b) (xs.map Prod.snd) ≤ countSide b (xs.map Prod.snd)) :
    interScore xs ys ≤ ys.length * countSide b (xs.map Prod.snd) := by
  rw [interScore_complete b h]
  have h₁ := Nat.mul_le_mul_right (countSide b (ys.map Prod.snd)) hle
  have h₂ := countSide_total b (ys.map Prod.snd)
  rw [List.length_map] at h₂
  rw [← h₂, Nat.add_mul]
  nlinarith


private def leftOffset : Fin 3 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2
  | ⟨_ + 3, h⟩ => by omega

private def rightOffset : Fin 3 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 5
  | ⟨_ + 3, h⟩ => by omega

private def stem (v q : ℕ) (g : Fin 3) : Route :=
  ((6 * v + leftOffset g, 6 * v + rightOffset g), (0, q))

private def guardRoute (v : ℕ) (g : Fin 3) (i : ℕ) : Route :=
  let w := 6 * v + rightOffset g
  ((w, w), (i + 1, i + 1))

private def wireRoute (n v i : ℕ) (a : Bool) : Route :=
  ((6 * v + (if a then 2 else 4), 6 * n + i + 1), (0, 1))

private def fillerRoute (n : ℕ) : Route := ((6 * n, 6 * n), (0, 0))

private def probeRoute (n i : ℕ) : Route :=
  let w := 6 * n + i + 1
  ((w, w), (1, 1))

private theorem stem_meets_stem (v w q : ℕ) (p r : Fin 3) :
    (stem v q p).meets (stem w q r) = true ↔ v = w ∧ (p = 0 ∨ r = 0 ∨ p = r) := by
  fin_cases p <;> fin_cases r <;>
    simp [stem, Route.meets, leftOffset, rightOffset, Fin.ext_iff] <;> omega

private theorem stem_meets_guard (v w q i : ℕ) (p r : Fin 3) :
    (stem v q p).meets (guardRoute w r i) = true ↔ v = w ∧ p = r ∧ i < q := by
  fin_cases p <;> fin_cases r <;>
    simp [stem, guardRoute, Route.meets, rightOffset, Fin.ext_iff] <;> omega

private theorem guard_meets_guard (v w i j : ℕ) (p r : Fin 3) :
    (guardRoute v p i).meets (guardRoute w r j) = true ↔ v = w ∧ p = r ∧ i = j := by
  fin_cases p <;> fin_cases r <;>
    simp [guardRoute, Route.meets, rightOffset, Fin.ext_iff] <;> omega

private theorem stem_meets_wire (n v w q i : ℕ) (g : Fin 3) (a : Bool) (hv : v < n) :
    (stem v q g).meets (wireRoute n w i a) = true ↔
      w < v ∨ (w = v ∧ (g = 2 ∨ (a = true ∧ g = 0))) := by
  fin_cases g <;> cases a <;>
    simp [stem, wireRoute, Route.meets, leftOffset, rightOffset, Fin.ext_iff] <;> omega

private theorem guard_meets_wire (n v w i j : ℕ) (g : Fin 3) (a : Bool) (hv : v < n) :
    (guardRoute v g i).meets (wireRoute n w j a) = false := by
  fin_cases g <;>
    simp [guardRoute, wireRoute, Route.meets, rightOffset] <;> omega

private theorem wire_meets_wire (n v w i j : ℕ) (a b : Bool) (hv : v < n) (hw : w < n) :
    (wireRoute n v i a).meets (wireRoute n w j b) = true := by
  cases a <;> cases b <;> simp [wireRoute, Route.meets] <;> omega

private theorem stem_meets_filler (n v q : ℕ) (g : Fin 3) (hv : v < n) :
    (stem v q g).meets (fillerRoute n) = false := by
  fin_cases g <;> simp [stem, fillerRoute, Route.meets, rightOffset] <;> omega

private theorem guard_meets_filler (n v i : ℕ) (g : Fin 3) :
    (guardRoute v g i).meets (fillerRoute n) = false := by
  simp [guardRoute, fillerRoute, Route.meets]

private theorem wire_meets_filler (n v i : ℕ) (a : Bool) (hv : v < n) :
    (wireRoute n v i a).meets (fillerRoute n) = true := by
  cases a <;> simp [wireRoute, fillerRoute, Route.meets] <;> omega

private theorem stem_meets_probe (n v q i : ℕ) (g : Fin 3) (hv : v < n) :
    (stem v q g).meets (probeRoute n i) = false := by
  fin_cases g <;> simp [stem, probeRoute, Route.meets, rightOffset] <;> omega

private theorem guard_meets_probe (n v i j : ℕ) (g : Fin 3) (hv : v < n) :
    (guardRoute v g i).meets (probeRoute n j) = false := by
  fin_cases g <;> simp [guardRoute, probeRoute, Route.meets, rightOffset] <;> omega

private theorem wire_meets_probe (n v i j : ℕ) (a : Bool) :
    (wireRoute n v i a).meets (probeRoute n j) = true ↔ i = j := by
  simp [wireRoute, probeRoute, Route.meets]

private theorem filler_meets_probe (n i : ℕ) :
    (fillerRoute n).meets (probeRoute n i) = false := by
  simp [fillerRoute, probeRoute, Route.meets]

private theorem probe_meets_probe (n i j : ℕ) :
    (probeRoute n i).meets (probeRoute n j) = true ↔ i = j := by
  simp [probeRoute, Route.meets]

private theorem variablePaths_eq (l q v : ℕ) :
    variablePaths l q v =
      List.replicate (2 * l) (stem v q 0) ++ List.replicate l (stem v q 1) ++
      List.replicate l (stem v q 2) ++ (List.range q).map (guardRoute v 0) ++
      (List.range q).map (guardRoute v 1) ++ (List.range q).map (guardRoute v 2) := by
  rfl

private structure VariableCut (l q v : ℕ) where
  a : List Colored
  b : List Colored
  c : List Colored
  ga : List Colored
  gb : List Colored
  gc : List Colored
  a_routes : a.map Prod.fst = List.replicate (2 * l) (stem v q 0)
  b_routes : b.map Prod.fst = List.replicate l (stem v q 1)
  c_routes : c.map Prod.fst = List.replicate l (stem v q 2)
  ga_routes : ga.map Prod.fst = (List.range q).map (guardRoute v 0)
  gb_routes : gb.map Prod.fst = (List.range q).map (guardRoute v 1)
  gc_routes : gc.map Prod.fst = (List.range q).map (guardRoute v 2)

private def VariableCut.vertices {l q v : ℕ} (X : VariableCut l q v) : List Colored :=
  X.a ++ X.b ++ X.c ++ X.ga ++ X.gb ++ X.gc

private theorem VariableCut.routes {l q v : ℕ} (X : VariableCut l q v) :
    X.vertices.map Prod.fst = variablePaths l q v := by
  simp only [VariableCut.vertices, List.map_append, X.a_routes, X.b_routes, X.c_routes,
    X.ga_routes, X.gb_routes, X.gc_routes, variablePaths_eq]

private theorem VariableCut.of_vertices {l q v : ℕ} {xs : List Colored}
    (hx : xs.map Prod.fst = variablePaths l q v) :
    ∃ X : VariableCut l q v, X.vertices = xs := by
  rw [variablePaths_eq] at hx
  obtain ⟨xs, gc, rfl, hx, hgc⟩ := splitColor hx
  obtain ⟨xs, gb, rfl, hx, hgb⟩ := splitColor hx
  obtain ⟨xs, ga, rfl, hx, hga⟩ := splitColor hx
  obtain ⟨xs, c, rfl, hx, hc⟩ := splitColor hx
  obtain ⟨a, b, rfl, ha, hb⟩ := splitColor hx
  exact ⟨⟨a, b, c, ga, gb, gc, ha, hb, hc, hga, hgb, hgc⟩, rfl⟩

private def paintConst (b : Bool) (rs : List Route) : List Colored :=
  rs.map fun r => (r, b)

private theorem paintConst_forget (b : Bool) (rs : List Route) :
    (paintConst b rs).map Prod.fst = rs := by
  simp [paintConst, List.map_map, Function.comp_def]

private def VariableCut.normal (l q v : ℕ) (s : Bool) : VariableCut l q v :=
  ⟨paintConst s (List.replicate (2 * l) (stem v q 0)),
    paintConst (!s) (List.replicate l (stem v q 1)),
    paintConst (!s) (List.replicate l (stem v q 2)),
    paintConst (!s) ((List.range q).map (guardRoute v 0)),
    paintConst s ((List.range q).map (guardRoute v 1)),
    paintConst s ((List.range q).map (guardRoute v 2)),
    paintConst_forget _ _, paintConst_forget _ _, paintConst_forget _ _,
    paintConst_forget _ _, paintConst_forget _ _, paintConst_forget _ _⟩

private theorem stem_of_mem {l : ℕ} {xs : List Colored} {r : Route}
    (h : xs.map Prod.fst = List.replicate l r) {x : Colored} (hx : x ∈ xs) : x.1 = r := by
  have hh := List.mem_map_of_mem (f := Prod.fst) hx
  rw [h, List.mem_replicate] at hh
  exact hh.2

private theorem guard_of_mem {v q : ℕ} {g : Fin 3} {xs : List Colored}
    (h : xs.map Prod.fst = (List.range q).map (guardRoute v g)) {x : Colored} (hx : x ∈ xs) :
    ∃ i < q, x.1 = guardRoute v g i := by
  have hh := List.mem_map_of_mem (f := Prod.fst) hx
  rw [h, List.mem_map] at hh
  obtain ⟨i, hi, he⟩ := hh
  exact ⟨i, List.mem_range.mp hi, he.symm⟩


private def VariableCut.stems {l q v : ℕ} (X : VariableCut l q v) (i : Fin 3) :=
  if i = 0 then X.a else if i = 1 then X.b else X.c

private def VariableCut.guards {l q v : ℕ} (X : VariableCut l q v) (i : Fin 3) :=
  if i = 0 then X.ga else if i = 1 then X.gb else X.gc

private def stemSize (l : ℕ) (g : Fin 3) : ℕ := if g = 0 then 2 * l else l

private theorem stemRoutes {l q v : ℕ} (X : VariableCut l q v) (g : Fin 3) :
    (X.stems g).map Prod.fst = List.replicate (stemSize l g) (stem v q g) := by
  fin_cases g <;> simpa [VariableCut.stems, stemSize] using
    (by first | exact X.a_routes | exact X.b_routes | exact X.c_routes)

private theorem guardRoutes {l q v : ℕ} (X : VariableCut l q v) (g : Fin 3) :
    (X.guards g).map Prod.fst = (List.range q).map (guardRoute v g) := by
  fin_cases g <;> simpa [VariableCut.guards] using
    (by first | exact X.ga_routes | exact X.gb_routes | exact X.gc_routes)

private def VariableCut.stemCount {l q v : ℕ} (X : VariableCut l q v) (g : Fin 3)
    (s : Bool) := countSide s ((X.stems g).map Prod.snd)

private theorem stemCount_total {l q v : ℕ} (X : VariableCut l q v) (g : Fin 3) (b : Bool) :
    X.stemCount g b + X.stemCount g (!b) = stemSize l g := by
  have h : (X.stems g).length = stemSize l g := by simpa using congrArg List.length (stemRoutes X g)
  simpa [VariableCut.stemCount, h] using countSide_total b ((X.stems g).map Prod.snd)

private theorem guardLength {l q v : ℕ} (X : VariableCut l q v) (g : Fin 3) :
    (X.guards g).length = q := by
  simpa using congrArg List.length (guardRoutes X g)

private theorem pairwise_of_mem {α : Type*} {R : α → α → Prop} {xs : List α}
    (h : ∀ x ∈ xs, ∀ y ∈ xs, R x y) : xs.Pairwise R := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (fun y hy => h x (by simp) y (List.mem_cons_of_mem _ hy))
      (ih fun u hu v hv => h u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))

private theorem stem_internal {l q v : ℕ} (X : VariableCut l q v) (g : Fin 3) (s : Bool) :
    internalScore (X.stems g) = X.stemCount g s * X.stemCount g (!s) := by
  apply internalScore_complete s
  have hi : ∀ x ∈ X.stems g, ∀ y ∈ X.stems g, (x.1.meets y.1) = true := by
    intro x hx y hy
    rw [stem_of_mem (stemRoutes X g) hx, stem_of_mem (stemRoutes X g) hy, stem_meets_stem]
    exact ⟨rfl, Or.inr (Or.inr rfl)⟩
  exact pairwise_of_mem hi

private theorem stems_inter {l q v w : ℕ} (X : VariableCut l q v) (Y : VariableCut l q w)
    (g h : Fin 3) (s : Bool) :
    interScore (X.stems g) (Y.stems h) =
      if v = w ∧ (g = 0 ∨ h = 0 ∨ g = h) then
        X.stemCount g s * Y.stemCount h (!s) + X.stemCount g (!s) * Y.stemCount h s else 0 := by
  have hr (x : Colored) (hx : x ∈ X.stems g) (y : Colored) (hy : y ∈ Y.stems h) :
      x.1.meets y.1 = true ↔ v = w ∧ (g = 0 ∨ h = 0 ∨ g = h) := by
    rw [stem_of_mem (stemRoutes X g) hx, stem_of_mem (stemRoutes Y h) hy, stem_meets_stem]
  split
  next H =>
    exact interScore_complete s (fun x hx y hy => (hr x hx y hy).mpr H)
  next H =>
    apply interScore_zero
    intro x hx y hy
    exact Bool.eq_false_iff.mpr fun he => H ((hr x hx y hy).mp he)

private theorem guards_inter_zero {l q v w : ℕ} (X : VariableCut l q v)
    (Y : VariableCut l q w) (g h : Fin 3) (hne : v ≠ w ∨ g ≠ h) :
    interScore (X.guards g) (Y.guards h) = 0 := by
  apply interScore_zero
  intro x hx y hy
  obtain ⟨i, _, hxi⟩ := guard_of_mem (guardRoutes X g) hx
  obtain ⟨j, _, hyj⟩ := guard_of_mem (guardRoutes Y h) hy
  rw [hxi, hyj]
  exact Bool.eq_false_iff.mpr fun H =>
    hne.elim (fun hv => hv ((guard_meets_guard ..).mp H).1)
      (fun hg => hg ((guard_meets_guard ..).mp H).2.1)

private theorem stem_guard_zero {l q v w : ℕ} (X : VariableCut l q v)
    (Y : VariableCut l q w) (g h : Fin 3) (hne : v ≠ w ∨ g ≠ h) :
    interScore (X.stems g) (Y.guards h) = 0 := by
  apply interScore_zero
  intro x hx y hy
  obtain ⟨i, _, hyi⟩ := guard_of_mem (guardRoutes Y h) hy
  rw [stem_of_mem (stemRoutes X g) hx, hyi]
  exact Bool.eq_false_iff.mpr fun H =>
    hne.elim (fun hv => hv ((stem_meets_guard ..).mp H).1)
      (fun hg => hg ((stem_meets_guard ..).mp H).2.1)

private theorem stem_guard_adjacent {l q v : ℕ} (X : VariableCut l q v) (g : Fin 3) :
    ∀ x ∈ X.stems g, ∀ y ∈ X.guards g, x.1.meets y.1 = true := by
  intro x hx y hy
  obtain ⟨i, hi, hyi⟩ := guard_of_mem (guardRoutes X g) hy
  rw [stem_of_mem (stemRoutes X g) hx, hyi, stem_meets_guard]
  exact ⟨rfl, rfl, hi⟩

private theorem guard_internal {l q v : ℕ} (X : VariableCut l q v) (g : Fin 3) :
    internalScore (X.guards g) = 0 := by
  have hn : ((X.guards g).map Prod.fst).Nodup := by
    rw [guardRoutes]
    apply List.Nodup.map_on _ List.nodup_range
    intro i _ j _ h
    exact Nat.add_right_cancel (congrArg (fun r : Route => r.2.1) h)
  apply internalScore_zero
  have hp : (X.guards g).Pairwise (fun x y => x.1 ≠ y.1) := List.pairwise_map.mp hn
  apply hp.imp_of_mem
  intro x y hx hy hne
  obtain ⟨i, _, hxi⟩ := guard_of_mem (guardRoutes X g) hx
  obtain ⟨j, _, hyj⟩ := guard_of_mem (guardRoutes X g) hy
  have hij : i ≠ j := fun h => hne (hxi.trans (h ▸ hyj.symm))
  have hf : x.1.meets y.1 = false := by
    rw [hxi, hyj]
    exact Bool.eq_false_iff.mpr fun h => hij ((guard_meets_guard ..).mp h).2.2
  simp [linkCrosses, hf]

private theorem localScore {l q v : ℕ} (X : VariableCut l q v) (s : Bool) :
    internalScore X.vertices =
      let a := X.stemCount 0 (!s)
      let a' := X.stemCount 0 s
      let b := X.stemCount 1 s
      let b' := X.stemCount 1 (!s)
      let c := X.stemCount 2 s
      let c' := X.stemCount 2 (!s)
      a * a' + b * b' + c * c' + (a' * b' + a * b) + (a' * c' + a * c) +
        interScore (X.stems 0) (X.guards 0) + interScore (X.stems 1) (X.guards 1) +
        interScore (X.stems 2) (X.guards 2) := by
  have ha : X.vertices =
      X.stems 0 ++ X.stems 1 ++ X.stems 2 ++ X.guards 0 ++ X.guards 1 ++ X.guards 2 := rfl
  have hsg (g h : Fin 3) (h' : g ≠ h) :
      interScore (X.stems g) (X.guards h) = 0 := stem_guard_zero X X g h (Or.inr h')
  have hgg (g h : Fin 3) (h' : g ≠ h) :
      interScore (X.guards g) (X.guards h) = 0 := guards_inter_zero X X g h (Or.inr h')
  rw [ha]
  simp only [internalScore_append, interScore_append_left, stem_internal X _ s,
    stems_inter X X _ _ s, guard_internal, hsg 0 1 (by decide), hsg 0 2 (by decide),
    hsg 1 0 (by decide), hsg 1 2 (by decide), hsg 2 0 (by decide), hsg 2 1 (by decide),
    hgg 0 1 (by decide), hgg 0 2 (by decide), hgg 1 2 (by decide), Nat.add_zero, Nat.zero_add]
  simp only [true_and, true_or, ite_true, ite_false, and_self,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, false_or]
  ac_rfl

private theorem normalCount {v l q : ℕ} (g : Fin 3) (b s : Bool) :
    (VariableCut.normal l q v s).stemCount g b =
      if b = (if g = 0 then s else !s) then stemSize l g else 0 := by
  fin_cases g <;> cases b <;> cases s <;>
    simp [VariableCut.normal, VariableCut.stemCount, VariableCut.stems, paintConst,
      List.map_map, countSide_replicate, stemSize, Function.comp_def]

private theorem variable_inter_zero {l q v w : ℕ} (X : VariableCut l q v) (Y : VariableCut l q w)
    (h : v ≠ w) : interScore X.vertices Y.vertices = 0 := by
  have hx : X.vertices =
      X.stems 0 ++ X.stems 1 ++ X.stems 2 ++ X.guards 0 ++ X.guards 1 ++ X.guards 2 := rfl
  have hy : Y.vertices =
      Y.stems 0 ++ Y.stems 1 ++ Y.stems 2 ++ Y.guards 0 ++ Y.guards 1 ++ Y.guards 2 := rfl
  simp only [hx, hy, interScore_append_left, interScore_append_right, stems_inter X Y _ _ false,
    h, false_and, ite_false, stem_guard_zero X Y _ _ (Or.inl h),
    guards_inter_zero X Y _ _ (Or.inl h), interScore_flip (X.guards _) (Y.stems _),
    stem_guard_zero Y X _ _ (Or.inl h.symm), Nat.add_zero]


private structure Wire where
  source : ℕ
  edge : ℕ
  first : Bool
  color : Bool

private def Wire.draw (n : ℕ) (w : Wire) : Colored :=
  (wireRoute n w.source w.edge w.first, w.color)

private def Wire.touches (v : ℕ) (g : Fin 3) (w : Wire) : Bool :=
  decide (w.source < v ∨ (w.source = v ∧ (g = 2 ∨ (w.first = true ∧ g = 0))))

private def contacts (v : ℕ) (g : Fin 3) (ws : List Wire) : List Bool :=
  (ws.filter (Wire.touches v g)).map Wire.color

private theorem interScore_stem_wires {l q n v : ℕ} (X : VariableCut l q v) (hv : v < n)
    (g : Fin 3) (s : Bool) (ws : List Wire) :
    interScore (X.stems g) (ws.map (Wire.draw n)) =
      X.stemCount g s * countSide (!s) (contacts v g ws) +
      X.stemCount g (!s) * countSide s (contacts v g ws) := by
  induction ws with
  | nil => simp [interScore, countSide, contacts]
  | cons w ws ih =>
    have h (x : Colored) (hx : x ∈ X.stems g) :
        x.1.meets (w.draw n).1 = true ↔ w.touches v g = true := by
      rw [stem_of_mem (stemRoutes X g) hx, Wire.draw]
      simpa [Wire.touches] using stem_meets_wire n v w.source q w.edge g w.first hv
    rw [List.map_cons, ← List.singleton_append, interScore_append_right, ih]
    cases hw : w.touches v g with
    | false =>
      rw [interScore_zero (xs := X.stems g) (ys := [w.draw n])]
      · simp [contacts, hw]
      · intro x hx y hy
        obtain rfl := List.mem_singleton.mp hy
        exact Bool.eq_false_iff.mpr (by simp [h x hx, hw])
    | true =>
      rw [interScore_complete s (xs := X.stems g) (ys := [w.draw n])]
      · cases s <;> cases hc : w.color <;>
          simp [contacts, hw, hc, Wire.draw, countSide, VariableCut.stemCount, Nat.mul_add] <;>
          omega
      · intro x hx y hy
        obtain rfl := List.mem_singleton.mp hy
        exact (h x hx).mpr hw

private theorem guard_wires_zero {l q n v : ℕ} (X : VariableCut l q v) (hv : v < n)
    (g : Fin 3) (ws : List Wire) : interScore (X.guards g) (ws.map (Wire.draw n)) = 0 := by
  apply interScore_zero
  intro x hx y hy
  obtain ⟨j, _, hj⟩ := guard_of_mem (guardRoutes X g) hx
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
  rw [hj]
  exact guard_meets_wire n v w.source j w.edge g w.first hv

private theorem wires_of_variable {l q n v : ℕ} (X : VariableCut l q v) (hv : v < n)
    (ws : List Wire) (s : Bool) :
    interScore X.vertices (ws.map (Wire.draw n)) =
      ∑ g : Fin 3, (X.stemCount g s * countSide (!s) (contacts v g ws) +
        X.stemCount g (!s) * countSide s (contacts v g ws)) := by
  have hx : X.vertices =
      X.stems 0 ++ X.stems 1 ++ X.stems 2 ++ X.guards 0 ++ X.guards 1 ++ X.guards 2 := rfl
  rw [hx]
  simp only [interScore_append_left, interScore_stem_wires X hv _ s, guard_wires_zero X hv,
    Nat.add_zero, Fin.sum_univ_three]

private theorem normal_guards {l q v : ℕ} (g : Fin 3) (s : Bool) :
    interScore ((VariableCut.normal l q v s).stems g)
      ((VariableCut.normal l q v s).guards g) = stemSize l g * q := by
  let X := VariableCut.normal l q v s
  rw [interScore_complete s (stem_guard_adjacent X g)]
  change X.stemCount g s * _ + X.stemCount g (!s) * _ = _
  dsimp only [X]
  rw [normalCount, normalCount]
  fin_cases g <;> cases s <;> simp [VariableCut.guards, VariableCut.normal,
    paintConst, List.map_map, Function.comp_def, countSide_replicate, stemSize]

private theorem normal_internal (l q v : ℕ) (s : Bool) :
    internalScore (VariableCut.normal l q v s).vertices = 4 * l * l + q * (4 * l) := by
  rw [localScore _ s]
  simp only [normal_guards, normalCount, stemSize]
  cases s <;> simp <;> ring

private theorem normalize_variable {l q n v : ℕ} (X : VariableCut l q v) (hv : v < n)
    (ws : List Wire) (hl : ws.length ≤ l) (hq : 4 * l + ws.length ≤ q) :
    ∃ s, internalScore X.vertices + interScore X.vertices (ws.map (Wire.draw n)) ≤
      internalScore (VariableCut.normal l q v s).vertices +
        interScore (VariableCut.normal l q v s).vertices (ws.map (Wire.draw n)) := by
  obtain ⟨s, hs⟩ := countSide_choice ((X.stems 0).map Prod.snd)
  let Y := VariableCut.normal l q v s
  refine ⟨s, ?_⟩
  let a := X.stemCount 0 (!s)
  let b := X.stemCount 1 s
  let c := X.stemCount 2 s
  have hA : X.stemCount 0 s + a = 2 * l := by simpa [a, stemSize] using stemCount_total X 0 s
  have hB : b + X.stemCount 1 (!s) = l := by simpa [b, stemSize] using stemCount_total X 1 s
  have hC : c + X.stemCount 2 (!s) = l := by simpa [c, stemSize] using stemCount_total X 2 s
  have hG₀ : interScore (X.stems 0) (X.guards 0) ≤ q * X.stemCount 0 s := by
    simpa only [guardLength, VariableCut.stemCount] using
      interScore_guard s (stem_guard_adjacent X 0) hs
  have hG (g : Fin 3) (hg : stemSize l g = l) :
      interScore (X.stems g) (X.guards g) ≤ q * l := by
    obtain ⟨t, ht⟩ := countSide_choice ((X.stems g).map Prod.snd)
    have hu := interScore_guard t (stem_guard_adjacent X g) ht
    rw [guardLength] at hu
    apply hu.trans
    apply Nat.mul_le_mul_left q
    have H := stemCount_total X g t
    change X.stemCount g t ≤ l
    omega
  have hG₁ := hG 1 (by simp [stemSize])
  have hG₂ := hG 2 (by simp [stemSize])
  have hy : internalScore Y.vertices = 4 * l * l + q * (4 * l) :=
    normal_internal l q v s
  have hwire : interScore X.vertices (ws.map (Wire.draw n)) ≤
      interScore Y.vertices (ws.map (Wire.draw n)) + ws.length * (a + b + c) := by
    rw [wires_of_variable X hv ws s, wires_of_variable Y hv ws s, Fin.sum_univ_three,
      Fin.sum_univ_three]
    have cap (g : Fin 3) (t : Bool) : countSide t (contacts v g ws) ≤ ws.length := by
      have hh := countSide_le t (contacts v g ws)
      simpa [contacts] using hh.trans (by simp [contacts, List.length_filter_le])
    have h₀ := Nat.mul_le_mul_left a (cap 0 s)
    have h₁ := Nat.mul_le_mul_left b (cap 1 (!s))
    have h₂ := Nat.mul_le_mul_left c (cap 2 (!s))
    have h₃ := Nat.mul_le_mul_right (countSide (!s) (contacts v 0 ws))
      (show X.stemCount 0 s ≤ 2 * l by omega)
    have h₄ := Nat.mul_le_mul_right (countSide s (contacts v 1 ws))
      (show X.stemCount 1 (!s) ≤ l by omega)
    have h₅ := Nat.mul_le_mul_right (countSide s (contacts v 2 ws))
      (show X.stemCount 2 (!s) ≤ l by omega)
    have h₆ : ws.length * (a + b + c) = a * ws.length + b * ws.length + c * ws.length := by
      ring
    rw [h₆]
    dsimp only [Y]
    simp only [normalCount, stemSize]
    dsimp only [a, b, c] at h₀ h₁ h₂ ⊢
    cases s <;> simp at h₀ h₁ h₂ h₃ h₄ h₅ ⊢ <;> omega
  change internalScore X.vertices + _ ≤ internalScore Y.vertices + _
  rw [localScore X s, hy]
  have lim : (a : ℤ) * (2 * l - a) + b * (l - b) + c * (l - c) +
      (2 * l - a) * (l - b) + a * b + (2 * l - a) * (l - c) + a * c +
      q * (4 * l - a) + ws.length * (a + b + c) ≤ 4 * l * l + q * (4 * l) :=
    variable_loss l q ws.length a b c (by positivity) (by positivity) (by omega)
      (by positivity) (by omega) (by exact_mod_cast hl) (by exact_mod_cast hq)
  zify at hA hB hC hG₀ hG₁ hG₂ hwire ⊢
  have h₁ : (X.stemCount 0 s : ℤ) = 2 * l - a := by omega
  have h₂ : (X.stemCount 1 (!s) : ℤ) = l - b := by omega
  have h₃ : (X.stemCount 2 (!s) : ℤ) = l - c := by omega
  rw [h₁] at hG₀
  rw [h₁, h₂, h₃]
  nlinarith only [lim, hG₀, hG₁, hG₂, hwire]


private def wireList (es : List Edge) (i : ℕ) (a b : ℕ → Bool) : List Wire :=
  (es.zipIdx i).flatMap fun (e, j) => [⟨e.1, j, true, a j⟩, ⟨e.2, j, false, b j⟩]

private def probes (n m i : ℕ) (c : ℕ → Bool) : List Colored :=
  (List.range' i m).map fun j => (probeRoute n j, c j)

private theorem wireList_length (es : List Edge) (i : ℕ) (a b : ℕ → Bool) :
    (wireList es i a b).length = 2 * es.length := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    simp only [wireList, List.zipIdx_cons, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil]
    change 2 + (wireList es (i + 1) a b).length = _
    rw [ih]
    omega

private theorem wireList_forget (n : ℕ) (es : List Edge) (i : ℕ) (a b : ℕ → Bool) :
    ((wireList es i a b).map (Wire.draw n)).map Prod.fst =
      (es.zipIdx i).flatMap fun (e, j) => wirePaths n e j := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    rw [wireList, List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons]
    simp only [List.map_append, List.map_cons, List.map_nil]
    change wirePaths n e i ++ ((wireList es (i + 1) a b).map (Wire.draw n)).map Prod.fst = _
    rw [ih]

private theorem wireList_source {es : List Edge} {n i : ℕ} {a b : ℕ → Bool}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {w : Wire} (hw : w ∈ wireList es i a b) :
    w.source < n := by
  obtain ⟨⟨e, j⟩, hm, he⟩ := List.mem_flatMap.mp hw
  have hin : e ∈ es := by
    have := List.mem_map_of_mem (f := Prod.fst) hm
    simpa using this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact (hb e hin).1
  · exact (hb e hin).2

private theorem wireList_edge {es : List Edge} {i : ℕ} {a b : ℕ → Bool}
    {w : Wire} (hw : w ∈ wireList es i a b) : i ≤ w.edge := by
  obtain ⟨⟨e, j⟩, hm, he⟩ := List.mem_flatMap.mp hw
  have h := (List.mem_zipIdx hm).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact h

private theorem paint_wires (n : ℕ) (es : List Edge) (i k : ℕ) (a : ℕ → Bool) :
    paint a ((es.zipIdx i).flatMap fun (e, j) => wirePaths n e j) k =
      (wireList es i (fun j => a (k + 2 * (j - i)))
        (fun j => a (k + 2 * (j - i) + 1))).map (Wire.draw n) := by
  induction es generalizing i k with
  | nil => rfl
  | cons e es ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons, wirePaths, List.cons_append, List.nil_append,
      paint_cons]
    have step := ih (i + 1) (k + 1 + 1)
    simp only [wirePaths] at step
    rw [step]
    simp only [wireList, List.zipIdx_cons, List.flatMap_cons, List.map_cons,
      Nat.sub_self, Nat.mul_zero, Nat.add_zero, List.cons_append, List.nil_append]
    apply congrArg (List.cons _)
    apply congrArg (List.cons _)
    apply congrArg (List.map (Wire.draw n))
    apply List.flatMap_congr
    rintro ⟨p, j⟩ hj
    have hj' := (List.mem_zipIdx hj).1
    have hs : k + 1 + 1 + 2 * (j - (i + 1)) = k + 2 * (j - i) := by omega
    simp [hs]

private theorem paint_probes (n m i k : ℕ) (a : ℕ → Bool) :
    paint a ((List.range' i m).map (probeRoute n)) k =
      probes n m i (fun j => a (k + (j - i))) := by
  induction m generalizing i k with
  | zero => rfl
  | succ m ih =>
    simp only [List.range'_succ, List.map_cons, paint_cons, probes,
      Nat.sub_self, Nat.add_zero]
    rw [ih]
    congr 1
    apply List.map_congr_left
    intro j hj
    obtain ⟨z, _, hz⟩ := List.mem_range'.mp hj
    have heq : k + 1 + (j - (i + 1)) = k + (j - i) := by omega
    exact congrArg (fun off => (probeRoute n j, a off)) heq

private theorem probes_internal (n m i : ℕ) (c : ℕ → Bool) :
    internalScore (probes n m i c) = 0 := by
  apply internalScore_zero
  unfold probes
  rw [List.pairwise_map]
  apply (List.nodup_range' (s := i) (n := m) (step := 1)).imp
  intro j k h
  have hf : (probeRoute n j).meets (probeRoute n k) = false :=
    Bool.eq_false_iff.mpr (fun H => h ((probe_meets_probe n j k).mp H))
  simp [linkCrosses, hf]

private def probeScore (j : ℕ) (a b c : ℕ → Bool) : ℕ :=
  (a j != c j).toNat + (b j != c j).toNat

private theorem wireProbe_score (n : ℕ) (es : List Edge) (i : ℕ) (a b c : ℕ → Bool) :
    interScore ((wireList es i a b).map (Wire.draw n)) (probes n es.length i c) =
      ((List.range' i es.length).map fun j => probeScore j a b c).sum := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    rw [wireList, List.zipIdx_cons, List.flatMap_cons, List.map_append, List.length_cons,
      probes, List.range'_succ, List.map_cons]
    change interScore
        ([Wire.mk e.1 i true (a i), Wire.mk e.2 i false (b i)].map (Wire.draw n) ++
          (wireList es (i + 1) a b).map (Wire.draw n))
        ([(probeRoute n i, c i)] ++ probes n es.length (i + 1) c) = _
    rw [interScore_append_left, interScore_append_right, interScore_append_right, ih]
    have h₁ : interScore ([Wire.mk e.1 i true (a i), Wire.mk e.2 i false (b i)].map
        (Wire.draw n)) (probes n es.length (i + 1) c) = 0 := by
      apply interScore_zero
      intro x hx y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, _, hz⟩ := List.mem_range'.mp hj
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> apply Bool.eq_false_iff.mpr <;>
        intro hh <;> have heq : i = j := (wire_meets_probe _ _ _ _ _).mp hh <;> omega
    have h₂ : interScore ((wireList es (i + 1) a b).map (Wire.draw n))
        [(probeRoute n i, c i)] = 0 := by
      apply interScore_zero
      intro x hx y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain rfl := List.mem_singleton.mp hy
      have hj := wireList_edge hw
      exact Bool.eq_false_iff.mpr fun H => (by
        have := (wire_meets_probe _ _ _ _ _).mp H
        omega)
    have h₃ : interScore ([Wire.mk e.1 i true (a i), Wire.mk e.2 i false (b i)].map
        (Wire.draw n)) [(probeRoute n i, c i)] = probeScore i a b c := by
      have ha := (wire_meets_probe n e.1 i i true).mpr rfl
      have hb := (wire_meets_probe n e.2 i i false).mpr rfl
      cases ha' : a i <;> cases hb' : b i <;> cases hc' : c i <;>
        simp [interScore, linkCrosses, Wire.draw, ha, hb, probeScore, ha', hb', hc']
    rw [h₁, h₂, h₃]
    simp

private theorem paint_append (a : ℕ → Bool) (xs ys : List Route) (k : ℕ) :
    paint a (xs ++ ys) k = paint a xs k ++ paint a ys (k + xs.length) := by
  simp [paint, List.zipIdx_append]


private def normalVars (l q r : ℕ) (s : ℕ → Bool) : List Colored :=
  (List.range r).flatMap fun v => (VariableCut.normal l q v (s v)).vertices

private theorem normalVars_routes (l q r : ℕ) (s : ℕ → Bool) :
    (normalVars l q r s).map Prod.fst = (List.range r).flatMap (variablePaths l q) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [normalVars, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.map_append, VariableCut.routes] at ih ⊢
    rw [ih]

private theorem earlierVars_zero {l q v : ℕ} (X : VariableCut l q v) (r : ℕ) (h : r ≤ v)
    (ys : List Colored) (hy : ys.map Prod.fst = (List.range r).flatMap (variablePaths l q)) :
    interScore ys X.vertices = 0 := by
  induction r generalizing ys with
  | zero =>
    have hn : ys = [] := by simpa using hy
    subst ys
    rfl
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at hy
    obtain ⟨A, B, rfl, ha, hb⟩ := splitColor hy
    obtain ⟨Y, rfl⟩ := VariableCut.of_vertices hb
    rw [interScore_append_left, ih (by omega) _ ha,
      variable_inter_zero Y X (by omega)]

private theorem vars_normalize (n l q r : ℕ) (hr : r ≤ n) (ys : List Colored)
    (hy : ys.map Prod.fst = (List.range r).flatMap (variablePaths l q))
    (ws : List Wire) (hl : ws.length ≤ l) (hq : 4 * l + ws.length ≤ q) :
    ∃ s, internalScore ys + interScore ys (ws.map (Wire.draw n)) ≤
      internalScore (normalVars l q r s) +
        interScore (normalVars l q r s) (ws.map (Wire.draw n)) := by
  induction r generalizing ys with
  | zero =>
    have h : ys = [] := by simpa using hy
    exact ⟨fun _ => false, by simp [h, normalVars]⟩
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at hy
    obtain ⟨A, B, rfl, ha, hb⟩ := splitColor hy
    obtain ⟨X, rfl⟩ := VariableCut.of_vertices hb
    obtain ⟨s, hs⟩ := ih (by omega) _ ha
    obtain ⟨t, ht⟩ := normalize_variable X (by omega : r < n) ws hl hq
    let s' (i : ℕ) := if i = r then t else s i
    have hs' : normalVars l q r s' = normalVars l q r s := by
      unfold normalVars
      apply List.flatMap_congr
      intro v hv
      have hh := List.mem_range.mp hv
      simp [s', show v ≠ r by omega]
    have hn : normalVars l q (r + 1) s' =
        normalVars l q r s ++ (VariableCut.normal l q r t).vertices := by
      unfold normalVars at hs' ⊢
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hs']
      simp [s']
    refine ⟨s', ?_⟩
    rw [hn, internalScore_append, internalScore_append, interScore_append_left,
      interScore_append_left, earlierVars_zero X r (by omega) A ha,
      earlierVars_zero (VariableCut.normal l q r t) r (by omega) _
        (normalVars_routes l q r s)]
    omega

private theorem normalVars_score (l q r : ℕ) (s : ℕ → Bool) :
    internalScore (normalVars l q r s) = r * (4 * l * l + q * (4 * l)) := by
  induction r with
  | zero => simp [normalVars, internalScore]
  | succ r ih =>
    change internalScore
      ((List.range (r + 1)).flatMap fun v => (VariableCut.normal l q v (s v)).vertices) = _
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, internalScore_append]
    change internalScore (normalVars l q r s) +
      internalScore (VariableCut.normal l q r (s r)).vertices +
      interScore (normalVars l q r s) (VariableCut.normal l q r (s r)).vertices = _
    rw [ih, normal_internal, earlierVars_zero _ r le_rfl _ (normalVars_routes l q r s)]
    ring

private def wireOne (l r : ℕ) (s : ℕ → Bool) (w : Wire) : ℕ :=
  2 * l * (r - 1 - w.source) + if w.source < r then
    (if w.first then l else 0) +
      l * sameSide (if w.first then !(s w.source) else s w.source) w.color else 0

private theorem normalVars_wire (n l q r : ℕ) (hr : r ≤ n) (s : ℕ → Bool) (w : Wire) :
    interScore (normalVars l q r s) [w.draw n] = wireOne l r s w := by
  induction r with
  | zero => simp [normalVars, interScore, wireOne]
  | succ r ih =>
    have hv : r < n := by omega
    have hx : normalVars l q (r + 1) s =
        normalVars l q r s ++ (VariableCut.normal l q r (s r)).vertices := by
      simp [normalVars, List.range_succ, List.flatMap_append]
    rw [hx, interScore_append_left, ih hv.le]
    have he := wires_of_variable (VariableCut.normal l q r (s r)) hv [w] (s r)
    rw [List.map_singleton, Fin.sum_univ_three] at he
    rw [he]
    rcases lt_trichotomy w.source r with h | h | h
    · have h' : w.source < r + 1 := by omega
      have hsub : r + 1 - 1 - w.source = r - 1 - w.source + 1 := by omega
      have hit (g : Fin 3) : contacts r g [w] = [w.color] := by
        simp [contacts, Wire.touches, h]
      simp only [wireOne, h, h', ↓reduceIte, hsub, normalCount, stemSize, hit]
      cases s r <;> cases w.color <;> simp [countSide] <;> ring
    · cases hf : w.first <;> cases hc : w.color <;> cases hs : s r <;>
        simp [wireOne, h, normalCount, stemSize, contacts, Wire.touches,
          countSide, sameSide, hf, hc, hs] <;> omega
    · have hn : ¬w.source < r := by omega
      have hn' : ¬w.source < r + 1 := by omega
      have hs : r - 1 - w.source = 0 := by omega
      have hs' : r - w.source = 0 := by omega
      have hne : w.source ≠ r := by omega
      simp [wireOne, hn, hn', hs, hs', contacts, Wire.touches, hne, normalCount, countSide]

private theorem normalVars_wires (n l q : ℕ) (s : ℕ → Bool) (ws : List Wire) :
    interScore (normalVars l q n s) (ws.map (Wire.draw n)) =
      (ws.map (wireOne l n s)).sum := by
  induction ws with
  | nil => simp [interScore]
  | cons w ws ih =>
    rw [List.map_cons, ← List.singleton_append, interScore_append_right, ih,
      normalVars_wire _ _ _ _ le_rfl]
    rfl

private theorem wire_budget (n l : ℕ) (hl : 1 ≤ l) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (i : ℕ) (s a b c : ℕ → Bool) :
    ((wireList es i a b).map (wireOne l n s)).sum +
      ((List.range' i es.length).map fun j => probeScore j a b c).sum ≤
      l * (3 * es.length + 2 * sideLinks n es) + es.length + crossingList s es := by
  induction es generalizing i with
  | nil => simp [wireList, sideLinks, crossingList]
  | cons e es ih =>
    have he := hb e (by simp)
    have he' := ih (fun p hp => hb p (List.mem_cons_of_mem _ hp)) (i + 1)
    have hp := wirePair_bound l hl (s e.1) (s e.2) (a i) (b i) (c i)
    unfold sideLinks at he' ⊢
    simp only [wireList, List.zipIdx_cons, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.range'_succ, List.length_append, List.length_range, crossingList, List.countP_cons]
    simp only [wireOne, he.1, he.2, ↓reduceIte, probeScore, Bool.false_eq_true,
      Nat.mul_add]
    simp only [probeScore, Nat.mul_add] at he' hp
    have bit (t : Bool) : (if t then 1 else 0) = t.toNat := by cases t <;> rfl
    rw [bit]
    simp only [wireList, crossingList, crossing] at he' ⊢
    nlinarith only [he', hp]

private theorem wire_budget_attained (n l : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (i : ℕ) (s a b c : ℕ → Bool)
    (h : ∀ (e : Edge) (j : ℕ), (e, j) ∈ es.zipIdx i →
      a j = !(s e.1) ∧ b j = s e.2 ∧ c j = s e.1) :
    ((wireList es i a b).map (wireOne l n s)).sum +
      ((List.range' i es.length).map fun j => probeScore j a b c).sum =
      l * (3 * es.length + 2 * sideLinks n es) + es.length + crossingList s es := by
  induction es generalizing i with
  | nil => simp [wireList, sideLinks, crossingList]
  | cons e es ih =>
    have he := hb e (by simp)
    have he' := ih (fun p hp => hb p (List.mem_cons_of_mem _ hp)) (i + 1)
      (fun e j hj => h e j (by simp [List.zipIdx_cons, hj]))
    obtain ⟨ha, hb', hc⟩ := h e i (by simp [List.zipIdx_cons])
    have hp := wirePair_eq l (s e.1) (s e.2)
    unfold sideLinks at he' ⊢
    simp only [wireList, List.zipIdx_cons, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.range'_succ, List.length_append, List.length_range, crossingList, List.countP_cons]
    simp only [wireOne, he.1, he.2, ↓reduceIte, probeScore, ha, hb', hc, Bool.false_eq_true,
      Nat.mul_add]
    simp only [probeScore, Nat.mul_add] at he' hp
    have bit (t : Bool) : (if t then 1 else 0) = t.toNat := by cases t <;> rfl
    rw [bit]
    simp only [wireList, crossingList, crossing] at he' ⊢
    nlinarith only [he', hp]


private theorem variable_off_spine {n l q : ℕ} {V D : List Colored} (m : ℕ)
    (hV : V.map Prod.fst = (List.range n).flatMap (variablePaths l q))
    (hD : D.map Prod.fst = List.replicate m (fillerRoute n)) (P : List Colored)
    (hP : ∀ p ∈ P, ∃ j, p.1 = probeRoute n j) :
    interScore V D = 0 ∧ interScore V P = 0 := by
  have hv (v : ℕ) (hv : v < n) (x : Route) (hx : x ∈ variablePaths l q v) :
      x.meets (fillerRoute n) = false ∧ ∀ j, x.meets (probeRoute n j) = false := by
    simp only [variablePaths_eq, List.mem_append, List.mem_replicate, List.mem_map] at hx
    rcases hx with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨i, _, rfl⟩) |
      ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩)
    · exact ⟨stem_meets_filler n v q 0 hv, fun j => stem_meets_probe n v q j 0 hv⟩
    · exact ⟨stem_meets_filler n v q 1 hv, fun j => stem_meets_probe n v q j 1 hv⟩
    · exact ⟨stem_meets_filler n v q 2 hv, fun j => stem_meets_probe n v q j 2 hv⟩
    · exact ⟨guard_meets_filler n v i 0, fun j => guard_meets_probe n v i j 0 hv⟩
    · exact ⟨guard_meets_filler n v i 1, fun j => guard_meets_probe n v i j 1 hv⟩
    · exact ⟨guard_meets_filler n v i 2, fun j => guard_meets_probe n v i j 2 hv⟩
  have hh (x : Colored) (hx : x ∈ V) :
      x.1.meets (fillerRoute n) = false ∧ ∀ j, x.1.meets (probeRoute n j) = false := by
    have he := List.mem_map_of_mem (f := Prod.fst) hx
    rw [hV] at he
    obtain ⟨v, hv', h⟩ := List.mem_flatMap.mp he
    exact hv v (List.mem_range.mp hv') x.1 h
  constructor
  · apply interScore_zero
    intro x hx y hy
    rw [stem_of_mem hD hy]
    exact (hh x hx).1
  · apply interScore_zero
    intro x hx y hy
    obtain ⟨j, hj⟩ := hP y hy
    rw [hj]
    exact (hh x hx).2 j

private theorem assembledScore {n l q : ℕ} (es : List Edge) (V D : List Colored)
    (hV : V.map Prod.fst = (List.range n).flatMap (variablePaths l q))
    (hD : D.map Prod.fst = List.replicate (2 * es.length) (fillerRoute n))
    (a b c : ℕ → Bool) :
    let W := (wireList es 0 a b).map (Wire.draw n)
    let P := probes n es.length 0 c
    internalScore (V ++ W ++ D ++ P) =
      internalScore V + interScore V W + internalScore (W ++ D) + interScore W P := by
  dsimp only
  let P := probes n es.length 0 c
  obtain ⟨hVD, hVP⟩ := variable_off_spine (2 * es.length) hV hD P fun p hp => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨j, rfl⟩
  have hDP : interScore D P = 0 := by
    apply interScore_zero
    intro x hx p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    rw [stem_of_mem hD hx]
    exact filler_meets_probe n j
  have hP : internalScore P = 0 := probes_internal n es.length 0 c
  have hb : V ++ (wireList es 0 a b).map (Wire.draw n) ++ D =
      V ++ ((wireList es 0 a b).map (Wire.draw n) ++ D) := List.append_assoc ..
  rw [hb, internalScore_append, internalScore_append, hP, interScore_append_left,
    interScore_append_left, interScore_append_right, hVD, hVP, hDP]
  omega

private theorem wireClique {n : ℕ} {es : List Edge} (a b : ℕ → Bool) (D : List Colored)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hD : D.map Prod.fst = List.replicate (2 * es.length) (fillerRoute n)) :
    let W := (wireList es 0 a b).map (Wire.draw n)
    internalScore (W ++ D) =
      countSide true ((W ++ D).map Prod.snd) * countSide false ((W ++ D).map Prod.snd) := by
  apply internalScore_complete true
  have hh : (fillerRoute n).meets (fillerRoute n) = true := by
    simp [fillerRoute, Route.meets]
  apply pairwise_of_mem
  intro x hx y hy
  rw [List.mem_append] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact wire_meets_wire n _ _ _ _ _ _ (wireList_source hb hu) (wireList_source hb hv)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rw [stem_of_mem hD hy]
    exact wire_meets_filler n _ _ _ (wireList_source hb hu)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    rw [stem_of_mem hD hx, meet_symm]
    exact wire_meets_filler n _ _ _ (wireList_source hb hv)
  · rw [stem_of_mem hD hx, stem_of_mem hD hy, hh]

private theorem wireClique_bound {n : ℕ} {es : List Edge} (a b : ℕ → Bool)
    (D : List Colored) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hD : D.map Prod.fst = List.replicate (2 * es.length) (fillerRoute n)) :
    internalScore ((wireList es 0 a b).map (Wire.draw n) ++ D) ≤
      (2 * es.length) * (2 * es.length) := by
  rw [wireClique a b D hb hD]
  have hd : D.length = 2 * es.length := by simpa using congrArg List.length hD
  let xs := (((wireList es 0 a b).map (Wire.draw n) ++ D).map Prod.snd)
  change countSide true xs * countSide false xs ≤ _
  have h := countSide_total true xs
  simp only [xs, List.length_map, List.length_append, wireList_length, hd] at h
  have hZ : (countSide true xs : ℤ) + countSide false xs = 2 * es.length + 2 * es.length := by
    exact_mod_cast h
  zify
  nlinarith [sq_nonneg ((countSide true xs : ℤ) - countSide false xs)]

private theorem wireClique_attained {n : ℕ} {es : List Edge} (a b : ℕ → Bool)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∃ D : List Colored, D.map Prod.fst = List.replicate (2 * es.length) (fillerRoute n) ∧
      internalScore ((wireList es 0 a b).map (Wire.draw n) ++ D) =
        (2 * es.length) * (2 * es.length) := by
  let X := ((wireList es 0 a b).map (Wire.draw n)).map Prod.snd
  let u := countSide true X
  let v := countSide false X
  have huv : u + v = 2 * es.length := by
    simpa only [u, v, X, Bool.not_true, List.length_map, wireList_length] using
      countSide_total true X
  let D := uniform (fillerRoute n) (List.replicate u false ++ List.replicate v true)
  have hd : D.map Prod.fst = List.replicate (2 * es.length) (fillerRoute n) := by
    simp [D, uniform, huv]
  refine ⟨D, hd, ?_⟩
  rw [wireClique a b D hb hd, List.map_append]
  change countSide true (X ++ D.map Prod.snd) * countSide false (X ++ D.map Prod.snd) = _
  have hc (t : Bool) : countSide t (X ++ D.map Prod.snd) = 2 * es.length := by
    have split (p r : List Bool) : countSide t (p ++ r) = countSide t p + countSide t r :=
      List.countP_append
    have colors : D.map Prod.snd = List.replicate u false ++ List.replicate v true := by
      simp [D, uniform]
    rw [colors, split, split, countSide_replicate, countSide_replicate]
    cases t <;> simpa [u, v, Nat.add_comm] using huv
  rw [hc, hc]

private theorem routes_optimum (n : ℕ) (es : List Edge) (k : ℕ)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    MaxCutFeasible (routedInstance n es k) ↔ ∃ s, k ≤ crossingList s es := by
  let l := width es
  let q := tailSize es
  let R := (List.range n).flatMap (variablePaths l q)
  let S := es.zipIdx.flatMap fun (e, i) => wirePaths n e i
  let T := List.replicate (2 * es.length) (fillerRoute n)
  let U := (List.range es.length).map (probeRoute n)
  have hR : routes n es = R ++ S ++ T ++ U := rfl
  have hEnds := (routedEdges_simple (routes n es) (cutBound n es k)).2
  change MaxCutFeasible ((routes n es).length, routedEdges (routes n es), cutBound n es k) ↔ _
  rw [feasible_iff_count _ _ _ (fun e he => ⟨(hEnds e he).1, (hEnds e he).2.1⟩)]
  have convertScore (a : ℕ → Bool) :
      crossingList a (routedEdges (routes n es)) = internalScore (paint a (routes n es) 0) :=
    routedEdges_score (routes n es) a 0
  constructor
  · rintro ⟨f, h⟩
    rw [convertScore, hR, paint_append, paint_append, paint_append] at h
    let a (j : ℕ) := f (R.length + 2 * j)
    let b (j : ℕ) := f (R.length + 2 * j + 1)
    let c (j : ℕ) := f ((R ++ S ++ T).length + j)
    let V := paint f R 0
    let D := paint f T (R ++ S).length
    let W := wireList es 0 a b
    have hV : V.map Prod.fst = R := paint_forget R f 0
    have hD : D.map Prod.fst = T := paint_forget T f _
    simp only [S, U, Nat.zero_add, List.range_eq_range', paint_wires, paint_probes,
      Nat.sub_zero] at h
    change cutBound n es k ≤
      internalScore (V ++ W.map (Wire.draw n) ++ D ++ probes n es.length 0 c) at h
    rw [assembledScore es V D hV hD a b c, wireProbe_score] at h
    obtain ⟨s, hs⟩ := vars_normalize n l q n le_rfl V hV W
      (by rw [show W.length = 2 * es.length from wireList_length es 0 a b]; simp [l, width])
      (by rw [show W.length = 2 * es.length from wireList_length es 0 a b]; simp [q, l, tailSize])
    rw [normalVars_score, normalVars_wires] at hs
    dsimp only [W] at hs
    have h₁ := wireClique_bound a b D hb hD
    have h₂ := wire_budget n l (by simp [l, width]) es hb 0 s a b c
    refine ⟨s, ?_⟩
    change n * (4 * l * l + q * (4 * l)) + (2 * es.length) * (2 * es.length) +
      l * (3 * es.length + 2 * sideLinks n es) + es.length + k ≤ _ at h
    omega
  · rintro ⟨s, hs⟩
    let a (j : ℕ) := !(s (es[j]?.getD (0, 0)).1)
    let b (j : ℕ) := s (es[j]?.getD (0, 0)).2
    let c (j : ℕ) := s (es[j]?.getD (0, 0)).1
    let V := normalVars l q n s
    let W := (wireList es 0 a b).map (Wire.draw n)
    let P := probes n es.length 0 c
    obtain ⟨D, hD, hd⟩ := wireClique_attained a b hb
    have hV : V.map Prod.fst = R := normalVars_routes l q n s
    have hC : (V ++ W ++ D ++ P).map Prod.fst = routes n es := by
      rw [hR]
      simp only [List.map_append, hV, hD, W, wireList_forget]
      congr 1
      simp [P, probes, U, List.map_map, Function.comp_def, List.range_eq_range']
    obtain ⟨f, hf⟩ := paint_realize (V ++ W ++ D ++ P) 0
    refine ⟨f, ?_⟩
    rw [convertScore, ← hC, hf, assembledScore es V D hV hD a b c, hd,
      normalVars_score, normalVars_wires, wireProbe_score]
    have he := wire_budget_attained n l es hb 0 s a b c (fun e j hj => by
      have h := List.mk_mem_zipIdx_iff_getElem?.mp hj
      simp [a, b, c, h])
    change n * (4 * l * l + q * (4 * l)) + (2 * es.length) * (2 * es.length) +
      l * (3 * es.length + 2 * sideLinks n es) + es.length + k ≤ _
    omega

private theorem cutInput_correct (n : ℕ) (es : List Edge)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      simpleMaxCutRootedDirectedPathGraphsDec (bitEncode (cutInput n es)) := by
  classical
  have h₁ : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have h₂ := triangleEndpoints n es h₁
  have hw := routedInstance_wellFormed (3 * n + 1) ((triangles n es).flatMap triangleEdges)
    (2 * (triangles n es).length) (by omega) h₂
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right h₁,
    colorable_iff_exists_colProper hb, triangles_correct n es hb,
    simpleMaxCutRootedDirectedPathGraphsDec, bitDecode_bitEncode, decide_eq_true_eq, cutInput,
    and_iff_right hw, routes_optimum _ _ _ h₂]
  exact exists_congr fun s => (triangle_score s (triangles n es)).2.symm

/-- **SAT reduces to SIMPLE MAX CUT for rooted directed path graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), Table 1; de Figueiredo, de Melo, Sasaki and
Silva (2022); Adhikary, Bose, Mukherjee and Roy (2023). -/
public theorem satDec_polyManyOneRed_simpleMaxCutRootedDirectedPathGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec simpleMaxCutRootedDirectedPathGraphsDec
    := by
  obtain ⟨f, hf, hs⟩ := polynomialCut
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol]
  simp only [Function.comp_apply, reduceCol]
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    rw [noCol, hs]
    exact cutInput_correct _ _ (by decide)
  | some φ =>
    change col3Dec (encodeE (colSt φ).next (colSt φ).em.reverse) =
      simpleMaxCutRootedDirectedPathGraphsDec (f (encodeE (colSt φ).next (colSt φ).em.reverse))
    rw [hs]
    exact cutInput_correct _ _ fun e he => (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutRootedDirectedPathGraphs
