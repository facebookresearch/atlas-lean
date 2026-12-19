/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MonochromaticTriangleDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MONOCHROMATIC TRIANGLE

* `satDec_polyManyOneRed_monochromaticTriangle` proves polynomial-time many-one reducibility.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle

section Helpers

open Cslib.Complexity.Karp

private def TriangleFreeColors {V : Type} (G : SimpleGraph V) (b : V → V → Bool) : Prop :=
  (∀ x y, b x y = b y x) ∧ ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
    b x y = b x z → b x z ≠ b y z

private theorem cliqueFree_iff_no_triangle {V : Type} {G : SimpleGraph V} :
    G.CliqueFree 3 ↔ ∀ x y z, G.Adj x y → G.Adj x z → ¬G.Adj y z := by
  classical
  constructor
  · intro h x y z hxy hxz hyz
    exact h _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  · intro h s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact h x y z hxy hxz hyz

private theorem feasible_iff_colors (i : MonochromaticTriangleInstance) :
    MonochromaticTriangleFeasible i ↔ ∃ b, TriangleFreeColors (Graph i) b := by
  classical
  constructor
  · rintro ⟨H, _, hH, hD⟩
    refine ⟨fun x y => decide (H.Adj x y), fun x y => Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩), ?_⟩
    intro x y z hxy hxz hyz e₁ e₂
    by_cases h : H.Adj x y
    · have e₁' : H.Adj x z := by simpa [h] using e₁.symm
      have e₂' : H.Adj y z := by simpa [e₁'] using e₂.symm
      exact cliqueFree_iff_no_triangle.mp hH x y z h e₁' e₂'
    · have e₁' : ¬H.Adj x z := by simpa [h] using e₁.symm
      have e₂' : ¬H.Adj y z := by simpa [e₁'] using e₂.symm
      exact cliqueFree_iff_no_triangle.mp hD x y z ⟨hxy, h⟩ ⟨hxz, e₁'⟩ ⟨hyz, e₂'⟩
  · rintro ⟨b, hs, ht⟩
    let H : SimpleGraph (Fin i.1) :=
      { Adj := fun x y => (Graph i).Adj x y ∧ b x y = true
        symm := ⟨fun _ _ h => ⟨h.1.symm, (hs _ _).symm.trans h.2⟩⟩
        loopless := ⟨fun _ h => (Graph i).loopless.irrefl _ h.1⟩ }
    refine ⟨H, fun _ _ h => h.1, cliqueFree_iff_no_triangle.mpr ?_,
      cliqueFree_iff_no_triangle.mpr ?_⟩
    · intro x y z hxy hxz hyz
      exact ht x y z hxy.1 hxz.1 hyz.1 (hxy.2.trans hxz.2.symm) (hxz.2.trans hyz.2.symm)
    · intro x y z hxy hxz hyz
      have hf {u v} (h : (Graph i \ H).Adj u v) : b u v = false :=
        Bool.eq_false_iff.mpr (fun hb => h.2 ⟨h.1, hb⟩)
      exact ht x y z hxy.1 hxz.1 hyz.1 ((hf hxy).trans (hf hxz).symm)
        ((hf hxz).trans (hf hyz).symm)

-- Vertices 0 and 1 are shared anchors. Each source edge receives a fresh common
-- neighbor so that its endpoints and the anchors belong to the same five-clique.
private def spokes (v : ℕ) : List (ℕ × ℕ) := [(0, v), (1, v)]

private def completeEdges : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | c, (u, v) :: es =>
    [(u + 2, v + 2), (u + 2, c), (v + 2, c)] ++ spokes c ++ completeEdges (c + 1) es

private def target (n : ℕ) (es : List (ℕ × ℕ)) : MonochromaticTriangleInstance :=
  (n + 2 + es.length, (0, 1) :: ((List.range n).flatMap fun u => spokes (u + 2)) ++
    completeEdges (n + 2) es)

private def InnerEdge (n : ℕ) (es : List (ℕ × ℕ)) (x y : ℕ) : Prop :=
  (∃ u v, (u, v) ∈ es ∧ x = u + 2 ∧ y = v + 2) ∨
  ∃ j : Fin es.length, (x = es[j].1 + 2 ∨ x = es[j].2 + 2) ∧ y = n + 2 + j

private theorem mem_completeEdges {c : ℕ} (es : List (ℕ × ℕ)) (x y : ℕ) :
    (x, y) ∈ completeEdges c es ↔
      (∃ u v, (u, v) ∈ es ∧ x = u + 2 ∧ y = v + 2) ∨
      (∃ j : Fin es.length, (x = es[j].1 + 2 ∨ x = es[j].2 + 2) ∧ y = c + j) ∨
      ((x = 0 ∨ x = 1) ∧ c ≤ y ∧ y < c + es.length) := by
  induction es generalizing c with
  | nil => simp [completeEdges]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have hget (j : Fin ((u, v) :: es).length) :
        j = ⟨0, by simp⟩ ∨ ∃ k : Fin es.length, j = k.succ := by
      exact Fin.cases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) j
    have hp : (∃ j : Fin ((u, v) :: es).length,
        (x = ((u, v) :: es)[j].1 + 2 ∨ x = ((u, v) :: es)[j].2 + 2) ∧ y = c + j) ↔
        ((x = u + 2 ∨ x = v + 2) ∧ y = c) ∨
        ∃ j : Fin es.length, (x = es[j].1 + 2 ∨ x = es[j].2 + 2) ∧ y = c + 1 + j := by
      constructor
      · rintro ⟨j, hj⟩
        rcases hget j with rfl | ⟨k, rfl⟩
        · exact Or.inl (by simpa using hj)
        · exact Or.inr ⟨k, by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hj⟩
      · rintro (h | ⟨k, hk⟩)
        · exact ⟨⟨0, by simp⟩, by simpa using h⟩
        · exact ⟨k.succ, by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hk⟩
    have hr : (c ≤ y ∧ y < c + ((u, v) :: es).length) ↔
        y = c ∨ (c + 1 ≤ y ∧ y < c + 1 + es.length) := by
      simp only [List.length_cons]
      omega
    simp only [completeEdges, spokes, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq, ih, hp, hr]
    aesop

private theorem mem_target (n : ℕ) (es : List (ℕ × ℕ)) (x y : ℕ) :
    (x, y) ∈ (target n es).2 ↔ (x = 0 ∧ y = 1) ∨
      ((x = 0 ∨ x = 1) ∧ 2 ≤ y ∧ y < (target n es).1) ∨ InnerEdge n es x y := by
  have hs : (x, y) ∈ (List.range n).flatMap (fun u => spokes (u + 2)) ↔
      (x = 0 ∨ x = 1) ∧ 2 ≤ y ∧ y < n + 2 := by
    simp only [List.mem_flatMap, List.mem_range, spokes, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨u, hu, h | h⟩ <;> omega
    · intro h
      exact ⟨y - 2, by omega, by rcases h.1 with h₀ | h₁ <;> [left; right] <;> omega⟩
  have hr : (2 ≤ y ∧ y < n + 2 + es.length) ↔
      (2 ≤ y ∧ y < n + 2) ∨ (n + 2 ≤ y ∧ y < n + 2 + es.length) := by omega
  simp only [target, List.mem_cons, Prod.mk.injEq, List.mem_append, hs, mem_completeEdges, hr,
    InnerEdge]
  aesop

private theorem innerEdge_bounds {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {x y : ℕ}
    (h : InnerEdge n es x y) :
    2 ≤ x ∧ x < n + 2 ∧ 2 ≤ y ∧ y < n + 2 + es.length ∧ x ≠ y := by
  rcases h with ⟨u, v, huv, rfl, rfl⟩ | ⟨j, hx, rfl⟩
  · have := hb _ huv
    dsimp only at this
    omega
  · obtain ⟨h₁, h₂, _⟩ := hb es[j] (List.getElem_mem j.isLt)
    have := j.isLt
    omega

-- In a five-clique with no monochromatic triangle, two vertices outside the
-- anchor pair have distinct ordered pairs of colors at the anchors.
private theorem signature_distinct :
    ∀ ab ax ay az bx byy bz xy xz yz : Bool,
      (ab = ax → ax ≠ bx) → (ab = ay → ay ≠ byy) → (ab = az → az ≠ bz) →
      (ax = ay → ay ≠ xy) → (ax = az → az ≠ xz) → (ay = az → az ≠ yz) →
      (bx = byy → byy ≠ xy) → (bx = bz → bz ≠ xz) → (byy = bz → bz ≠ yz) →
      (xy = xz → xz ≠ yz) → (ax, bx) ≠ (ay, byy) := by
  intro ab ax ay az bx byy bz xy xz yz habx _ habz haxy haxz hayz hbxy hbxz hbyz hxyz he
  obtain ⟨hA, hB⟩ := Prod.mk.inj he
  subst ay
  subst byy
  have h₁ := haxy rfl
  have h₂ := hbxy rfl
  cases ab <;> cases ax <;> cases bx <;> cases xy <;> simp_all

private def signature (ab ax bx : Bool) : Fin 3 :=
  if ax = ab then 0 else if bx = ab then 1 else 2

private theorem signature_inj :
    ∀ ab ax bx ay byy : Bool,
      (ab = ax → ax ≠ bx) → (ab = ay → ay ≠ byy) →
      signature ab ax bx = signature ab ay byy → (ax, bx) = (ay, byy) := by decide

private def cycleColor (x y : Fin 5) : Bool :=
  decide (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
    (x.val = 0 ∧ y.val = 4) ∨ (y.val = 0 ∧ x.val = 4))

private theorem cycleColor_symm (x y : Fin 5) : cycleColor x y = cycleColor y x := by
  simp only [cycleColor]
  congr 1
  exact propext (by tauto)

private theorem cycleColor_valid :
    ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      cycleColor x y = cycleColor x z → cycleColor x z ≠ cycleColor y z := by decide

private theorem third_color :
    ∀ u v : Fin 3, u ≠ v → ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by decide

private theorem targetAdj (n : ℕ) (es : List (ℕ × ℕ)) {x y : Fin (target n es).1} :
    (Graph (target n es)).Adj x y ↔
      x ≠ y ∧ (x.val < 2 ∨ y.val < 2 ∨
        InnerEdge n es x.val y.val ∨ InnerEdge n es y.val x.val) := by
  rw [Graph, edgeGraph, SimpleGraph.fromRel_adj, mem_target, mem_target]
  have hx := x.isLt
  have hy := y.isLt
  have hd : x ≠ y → x.val ≠ y.val := fun h e => h (Fin.ext e)
  constructor
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, ?_⟩
      rcases h with h | h | h
      · left; omega
      · left; omega
      · exact Or.inr (Or.inr (Or.inl h))
    · refine ⟨hne, ?_⟩
      rcases h with h | h | h
      · right; left; omega
      · right; left; omega
      · exact Or.inr (Or.inr (Or.inr h))
  · rintro ⟨hne, hx' | hy' | h | h⟩
    · refine ⟨hne, ?_⟩
      have := hd hne
      by_cases h : y.val < 2
      · have : (x.val = 0 ∧ y.val = 1) ∨ (y.val = 0 ∧ x.val = 1) := by omega
        aesop
      · exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega, hy⟩))
    · refine ⟨hne, ?_⟩
      have := hd hne
      by_cases h : x.val < 2
      · have : (x.val = 0 ∧ y.val = 1) ∨ (y.val = 0 ∧ x.val = 1) := by omega
        aesop
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hx⟩))
    · exact ⟨hne, Or.inl (Or.inr (Or.inr h))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr h))⟩

private theorem colors_of_proper {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {f : ℕ → Fin 3}
    (hf : ColProper f es) :
    ∃ b, TriangleFreeColors (Graph (target n es)) b := by
  classical
  have hthird (j : Fin es.length) : ∃ w : Fin 3,
      w ≠ f es[j].1 ∧ w ≠ f es[j].2 := third_color _ _ (hf _ (List.getElem_mem j.isLt))
  let g (x : ℕ) : Fin 3 :=
    if h : x - (n + 2) < es.length then
      if x < n + 2 then f (x - 2) else (hthird ⟨x - (n + 2), h⟩).choose
    else f (x - 2)
  have gold (x : ℕ) (hx : x < n + 2) : g x = f (x - 2) := by
    simp [g, hx]
  have gfresh (j : Fin es.length) :
      g (n + 2 + j) ≠ f es[j].1 ∧ g (n + 2 + j) ≠ f es[j].2 := by
    have hj : n + 2 + (j : ℕ) - (n + 2) = j.val := by omega
    simpa [g, hj, j.isLt] using (hthird j).choose_spec
  let q (x : Fin (target n es).1) : Fin 5 :=
    if hx : x.val < 2 then ⟨x.val, by omega⟩ else ⟨(g x).val + 2, by have := (g x).isLt; omega⟩
  have hin {x y : ℕ} (h : InnerEdge n es x y) : g x ≠ g y := by
    rcases h with ⟨u, v, huv, rfl, rfl⟩ | ⟨j, hj, rfl⟩
    · obtain ⟨hu, hv, _⟩ := hb _ huv
      rw [gold _ (by omega), gold _ (by omega)]
      simpa using hf _ huv
    · obtain ⟨hu, hv, _⟩ := hb es[j] (List.getElem_mem j.isLt)
      rcases hj with rfl | rfl
      · rw [gold _ (by omega)]
        simpa using (gfresh j).1.symm
      · rw [gold _ (by omega)]
        simpa using (gfresh j).2.symm
  have q_anchor (x : Fin (target n es).1) (hx : x.val < 2) : (q x).val = x.val := by
    simp only [q, hx, ↓reduceDIte]
  have q_inner (x : Fin (target n es).1) (hx : ¬ x.val < 2) :
      (q x).val = (g x).val + 2 := by
    simp only [q, hx, ↓reduceDIte]
  have hq {x y} (h : (Graph (target n es)).Adj x y) : q x ≠ q y := by
    obtain ⟨hne, h⟩ := (targetAdj n es).mp h
    intro he
    have hv := congrArg Fin.val he
    by_cases hx : x.val < 2 <;> by_cases hy : y.val < 2
    · rw [q_anchor _ hx, q_anchor _ hy] at hv
      exact hne (Fin.ext hv)
    · rw [q_anchor _ hx, q_inner _ hy] at hv
      omega
    · rw [q_inner _ hx, q_anchor _ hy] at hv
      omega
    · rw [q_inner _ hx, q_inner _ hy] at hv
      have hg : g x = g y := Fin.ext (by omega)
      rcases h with h | h | h | h
      · exact hx h
      · exact hy h
      · exact hin h hg
      · exact hin h hg.symm
  exact ⟨fun x y => cycleColor (q x) (q y), fun _ _ => cycleColor_symm _ _,
    fun x y z hxy hxz hyz => cycleColor_valid (q x) (q y) (q z) (hq hxy) (hq hxz) (hq hyz)⟩

private theorem proper_of_colors {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {b}
    (h : TriangleFreeColors (Graph (target n es)) b) : ∃ f, ColProper f es := by
  let a : Fin (target n es).1 := ⟨0, by simp [target]⟩
  let d : Fin (target n es).1 := ⟨1, by change 1 < n + 2 + es.length; omega⟩
  let old (u : ℕ) (hu : u < n) : Fin (target n es).1 := ⟨u + 2, by simp [target]; omega⟩
  let fresh (j : Fin es.length) : Fin (target n es).1 :=
    ⟨n + 2 + j, by simpa only [target, Nat.add_lt_add_iff_left] using j.isLt⟩
  have leftAdj (x : Fin (target n es).1) (hx : 0 < x.val) :
      (Graph (target n es)).Adj a x :=
    (targetAdj n es).mpr ⟨fun he => by have := congrArg Fin.val he; dsimp [a] at this; omega,
      Or.inl (by change 0 < 2; decide)⟩
  have rightAdj (x : Fin (target n es).1) (hx : 1 < x.val) :
      (Graph (target n es)).Adj d x :=
    (targetAdj n es).mpr ⟨fun he => by have := congrArg Fin.val he; dsimp [d] at this; omega,
      Or.inl (by change 1 < 2; decide)⟩
  refine ⟨fun u => if hu : u < n then signature (b a d) (b a (old u hu)) (b d (old u hu))
    else 0, ?_⟩
  rintro ⟨u, v⟩ huv
  obtain ⟨hu, hv, hne⟩ := hb _ huv
  simp only [hu, hv, dite_true]
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp huv
  let k : Fin es.length := ⟨j, hj⟩
  have hk : es[k] = (u, v) := he
  let x := old u hu
  let y := old v hv
  let z := fresh k
  have ad := leftAdj d (by change 0 < 1; decide)
  have ax := leftAdj x (by dsimp [x, old]; omega)
  have ay := leftAdj y (by dsimp [y, old]; omega)
  have az := leftAdj z (by dsimp [z, fresh]; omega)
  have dx := rightAdj x (by dsimp [x, old]; omega)
  have dy := rightAdj y (by dsimp [y, old]; omega)
  have dz := rightAdj z (by dsimp [z, fresh]; omega)
  have xy : (Graph (target n es)).Adj x y := (targetAdj n es).mpr
    ⟨fun he => hne (by have := congrArg Fin.val he; dsimp [x, y, old] at this; omega),
      Or.inr (Or.inr (Or.inl (Or.inl ⟨u, v, huv, rfl, rfl⟩)))⟩
  have xz : (Graph (target n es)).Adj x z := (targetAdj n es).mpr
    ⟨fun he => by have := congrArg Fin.val he; dsimp [x, z, old, fresh] at this; omega,
      Or.inr (Or.inr (Or.inl (Or.inr ⟨k, Or.inl (by simp [x, old, hk]), rfl⟩)))⟩
  have yz : (Graph (target n es)).Adj y z := (targetAdj n es).mpr
    ⟨fun he => by have := congrArg Fin.val he; dsimp [y, z, old, fresh] at this; omega,
      Or.inr (Or.inr (Or.inl (Or.inr ⟨k, Or.inr (by simp [y, old, hk]), rfl⟩)))⟩
  intro he
  apply signature_distinct (b a d) (b a x) (b a y) (b a z) (b d x) (b d y) (b d z)
    (b x y) (b x z) (b y z) (h.2 _ _ _ ad ax dx) (h.2 _ _ _ ad ay dy) (h.2 _ _ _ ad az dz)
    (h.2 _ _ _ ax ay xy) (h.2 _ _ _ ax az xz) (h.2 _ _ _ ay az yz)
    (h.2 _ _ _ dx dy xy) (h.2 _ _ _ dx dz xz) (h.2 _ _ _ dy dz yz) (h.2 _ _ _ xy xz yz)
  exact signature_inj _ _ _ _ _ (h.2 _ _ _ ad ax dx) (h.2 _ _ _ ad ay dy) he

private theorem completeEdges_nodup (n : ℕ) (es : List (ℕ × ℕ)) (c : ℕ)
    (hc : n + 2 ≤ c) (hn : es.Nodup) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (completeEdges c es).Nodup := by
  induction es generalizing c with
  | nil => simp [completeEdges]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have ⟨hu, hv, huv⟩ := hb (u, v) (by simp)
    have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 :=
      fun e he => hb e (List.mem_cons_of_mem _ he)
    obtain ⟨hne, hn'⟩ := List.nodup_cons.mp hn
    have aux (x y : ℕ) (hy : y ≤ c) (h : (x, y) ∈ completeEdges (c + 1) es) :
        ∃ u v, (u, v) ∈ es ∧ x = u + 2 ∧ y = v + 2 := by
      rcases (mem_completeEdges es x y).mp h with h | ⟨j, _, hj⟩ | ⟨_, h⟩
      · exact h
      · omega
      · omega
    change ([(u + 2, v + 2), (u + 2, c), (v + 2, c), (0, c), (1, c)] ++
      completeEdges (c + 1) es).Nodup
    rw [List.nodup_append]
    refine ⟨?_, ih _ (by omega) hn' hb', ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, not_or, not_false_eq_true]
      dsimp only at hu hv huv
      omega
    · intro e he _ ht heq
      subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      dsimp only at hu hv huv
      rcases he with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨u', v', h, h₁, h₂⟩ := aux _ _ (by omega) ht
        have : (u', v') = (u, v) := by ext <;> omega
        exact hne (this ▸ h)
      · obtain ⟨u', v', hh, _, h₂⟩ := aux _ _ le_rfl ht
        have := (hb' (u', v') hh).2.1
        dsimp only at this
        omega
      · obtain ⟨u', v', hh, _, h₂⟩ := aux _ _ le_rfl ht
        have := (hb' (u', v') hh).2.1
        dsimp only at this
        omega
      · obtain ⟨_, _, _, h₁, _⟩ := aux _ _ le_rfl ht
        omega
      · obtain ⟨_, _, _, h₁, _⟩ := aux _ _ le_rfl ht
        omega

private theorem spokes_mem {n x y : ℕ} :
    (x, y) ∈ (List.range n).flatMap (fun u => spokes (u + 2)) →
      (x = 0 ∨ x = 1) ∧ 2 ≤ y ∧ y < n + 2 := by
  simp only [List.mem_flatMap, List.mem_range, spokes, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  rintro ⟨u, hu, h | h⟩ <;> omega

private theorem spokes_nodup (n : ℕ) :
    ((List.range n).flatMap (fun u => spokes (u + 2))).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
    refine ⟨ih, by simp [spokes], ?_⟩
    rintro ⟨x, y⟩ h _ h' rfl
    have := spokes_mem h
    simp [spokes] at h'
    omega

private theorem wellFormed_target {n : ℕ} {es : List (ℕ × ℕ)}
    (hn : es.Nodup) (hr : ∀ u v, (u, v) ∈ es → (v, u) ∉ es)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (target n es) := by
  constructor
  · change ((0, 1) :: (((List.range n).flatMap fun u => spokes (u + 2)) ++
      completeEdges (n + 2) es)).Nodup
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, spokes_nodup n, completeEdges_nodup n es _ le_rfl hn hb, ?_⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · have := spokes_mem h
        omega
      · rcases (mem_completeEdges es 0 1).mp h with ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
        · omega
        · omega
        · omega
    · rintro ⟨x, y⟩ hm _ ht rfl
      obtain ⟨hx, hy, hy'⟩ := spokes_mem hm
      rcases (mem_completeEdges es x y).mp ht with ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
      · omega
      · omega
      · omega
  · rintro ⟨x, y⟩ h
    change x < (target n es).1 ∧ y < (target n es).1 ∧ x ≠ y ∧ (y, x) ∉ (target n es).2
    rw [mem_target] at h
    have hb0 : 2 ≤ (target n es).1 := by change 2 ≤ n + 2 + es.length; omega
    have lower {a b : ℕ} (h : InnerEdge n es a b) :
        2 ≤ a ∧ a < n + 2 ∧ 2 ≤ b ∧ b < (target n es).1 ∧ a ≠ b :=
      innerEdge_bounds hb h
    have bounds {a b : ℕ} (h : InnerEdge n es a b) :
        a < (target n es).1 ∧ b < (target n es).1 ∧ a ≠ b := by
      have := lower h
      have : n + 2 ≤ (target n es).1 := by simp [target]
      omega
    have hh : x < (target n es).1 ∧ y < (target n es).1 ∧ x ≠ y := by
      rcases h with h | h | h
      · omega
      · omega
      · exact bounds h
    refine ⟨hh.1, hh.2.1, hh.2.2, ?_⟩
    rw [mem_target]
    rintro (h' | h' | h')
    · rcases h with h | h | h
      · omega
      · omega
      · have := lower h; omega
    · rcases h with h | h | h
      · omega
      · omega
      · have := lower h; omega
    · have hy := lower h'
      rcases h with h | h | h
      · omega
      · omega
      · have hx := lower h
        rcases h with ⟨u, v, huv, rfl, rfl⟩ | ⟨j, _, he⟩
        · rcases h' with ⟨v', u', hmem, h₁, h₂⟩ | ⟨j, _, he⟩
          · have : (v', u') = (v, u) := by ext <;> omega
            exact hr u v huv (this ▸ hmem)
          · omega
        · omega

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.ZipXor
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private abbrev Bits := List Bool

private def inc : Bits → Bits :=
  scan (fun carry b => (carry && b, [xor carry b]))
    (fun carry => if carry then [true] else []) true

private theorem inc_encodeNat (n : ℕ) : inc (encodeNat n) = encodeNat (n + 1) := by
  have noCarry (x : Bits) :
      scan (fun carry b => (carry && b, [xor carry b]))
        (fun carry => if carry then [true] else []) false x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => cases b <;> simp [scan, ih]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      rfl
    have hdiv : n / 2 < n := by omega
    by_cases he : n % 2 = 0
    · have hp : 0 < n / 2 := by omega
      nth_rw 1 [show n = 2 * (n / 2) by omega]
      rw [Emit3.encodeNat_bit0 _ hp, show n + 1 = 2 * (n / 2) + 1 by omega,
        Emit3.encodeNat_bit1]
      simp [inc, scan, noCarry]
    · rw [show n + 1 = 2 * (n / 2 + 1) by omega,
        Emit3.encodeNat_bit0 _ (by omega)]
      nth_rw 1 [show n = 2 * (n / 2) + 1 by omega]
      rw [Emit3.encodeNat_bit1]
      change false :: inc (encodeNat (n / 2)) = _
      rw [ih _ hdiv]

private theorem polyInc : IsPolyTime inc := polyScan _ _ _

private def edgeBits (u v : Bits) : Bits := delimit (delimit u ++ v)

private def spokeBits (v : Bits) : Bits := edgeBits [] v ++ edgeBits [true] v

private def blockBits (u v c : Bits) : Bits :=
  edgeBits u v ++ (edgeBits u c ++ (edgeBits v c ++ spokeBits c))

private theorem polyEdgeBits {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => edgeBits (f x) (g x)) :=
  (polyPack hf hg).comp polyDelimit

private theorem polySpokeBits {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => spokeBits (f x)) :=
  polyAppend (polyEdgeBits (polyConst []) hf) (polyEdgeBits (polyConst [true]) hf)

private def work (i n es out : Bits) : Bits :=
  delimit i ++ (delimit n ++ (delimit es ++ out))

private def workStep (s : Bits) : Bits :=
  let i := firstFrame s
  let n := firstFrame (afterFrame s)
  let es := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  let c := inc (inc i)
  let e := firstFrame es
  let u := inc (inc (firstFrame e))
  let v := inc (inc (afterFrame e))
  if decodeNat i < decodeNat n then work (inc i) n es (out ++ spokeBits c)
  else if es.isEmpty then s
  else work (inc i) n (afterFrame es) (out ++ blockBits u v c)

private theorem polyWorkStep : IsPolyTime workStep := by
  let i := firstFrame
  let n := firstFrame ∘ afterFrame
  let es := firstFrame ∘ afterFrame ∘ afterFrame
  let out := afterFrame ∘ afterFrame ∘ afterFrame
  have hi : IsPolyTime i := polyFirstFrame
  have hn : IsPolyTime n := polyAfterFrame.comp polyFirstFrame
  have he : IsPolyTime es := polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)
  have ho : IsPolyTime out := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  have hc := hi.comp (polyInc.comp polyInc)
  have hu := he.comp (polyFirstFrame.comp (polyFirstFrame.comp (polyInc.comp polyInc)))
  have hv := he.comp (polyFirstFrame.comp (polyAfterFrame.comp (polyInc.comp polyInc)))
  have hblock := polyAppend (polyEdgeBits hu hv)
    (polyAppend (polyEdgeBits hu hc) (polyAppend (polyEdgeBits hv hc) (polySpokeBits hc)))
  have hspoke := polyPack (hi.comp polyInc) (polyPack hn
    (polyPack he (polyAppend ho (polySpokeBits hc))))
  have hedge := polyPack (hi.comp polyInc) (polyPack hn
    (polyPack (he.comp polyAfterFrame) (polyAppend ho hblock)))
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h := polyIte (polyNatLt hi hn) hspoke (polyIte (he.comp polyIsEmpty) hid hedge)
  convert h using 1
  funext s
  simp only [workStep, work, blockBits, i, n, es, out, Function.comp_apply, id_eq,
    decide_eq_true_eq]

-- A fixed-width representation lets a step write several edges while preserving
-- the length required by the polynomial-time iteration lemma.
private def pad (width : ℕ) (s : Bits) : Bits :=
  List.zipWith xor (delimit s ++ List.replicate width false) (List.replicate width false)

private theorem pad_length (width : ℕ) (s : Bits) : (pad width s).length = width := by
  simp [pad, List.length_zipWith]

private theorem firstFrame_pad {width : ℕ} {s : Bits} (h : (delimit s).length ≤ width) :
    firstFrame (pad width s) = s := by
  have zip (p : Bits) (w : ℕ) (hp : p.length ≤ w) :
      List.zipWith xor (p ++ List.replicate w false) (List.replicate w false) =
        p ++ List.replicate (w - p.length) false := by
    have aux (p : Bits) (w m : ℕ) (hp : p.length ≤ w) (hm : w ≤ m) :
        List.zipWith xor (p ++ List.replicate m false) (List.replicate w false) =
          p ++ List.replicate (w - p.length) false := by
      induction p generalizing w with
      | nil =>
        simp [List.zipWith_replicate, Nat.min_eq_right hm]
      | cons b p ih =>
        cases w with
        | zero => simp at hp
        | succ w =>
          simp only [List.length_cons, Nat.add_le_add_iff_right] at hp
          simp [List.replicate_succ, ih w hp (by omega)]
    exact aux p w w hp le_rfl
  rw [pad, zip _ _ h, firstFrame_delimit]

private def step (s : Bits) : Bits := pad s.length (workStep (firstFrame s))

private theorem polyPad {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => List.zipWith xor (delimit (f x) ++ g x) (g x)) :=
  (polyPair (polyAppend (hf.comp polyDelimit) hg) hg).comp isPolyTime_zipWith_xor

private theorem polyStep : IsPolyTime step := by
  have hs : IsPolyTime (fun s : Bits => List.replicate s.length false) := by
    simpa using polySize Polynomial.X
  exact polyPad (polyFirstFrame.comp polyWorkStep) hs

private def initial (s : Bits) : Bits :=
  let g := GraphColoring.Transducer.convF s
  work [] (firstFrame g) (firstFrame (afterFrame g)) (edgeBits [] [true])

private theorem polyInitial : IsPolyTime initial :=
  polyPack (polyConst []) (polyPack
    (GraphColoring.Transducer.isPolyTime_convF.comp polyFirstFrame)
    (polyPack (GraphColoring.Transducer.isPolyTime_convF.comp (polyAfterFrame.comp polyFirstFrame))
      (polyConst _)))

private def width (l : ℕ) : ℕ := 50000 * (l + 1) ^ 2

private def finish (s : Bits) : Bits :=
  let w := firstFrame s
  delimit (inc (inc (firstFrame w))) ++ afterFrame (afterFrame (afterFrame w))

private def iter (t : Bits) : Bits := step^[(bitEncode t).length + 1] t

private def convert (s : Bits) : Bits :=
  finish (iter (pad (width s.length) (initial s)))

private theorem polyWidth : IsPolyTime (fun s : Bits => List.replicate (width s.length) false) := by
  have h := polySize (Polynomial.C 50000 * (Polynomial.X + 1) ^ 2)
  have e : (fun x : Bits => List.replicate
      ((Polynomial.C 50000 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval x.length) false) =
      fun s : Bits => List.replicate (width s.length) false := by
    funext s
    simp [width]
  rw [e] at h
  exact h

private theorem polyIter : IsPolyTime iter :=
  IsPolyTime.iterate polyStep 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, step, pad_length]
    exact Nat.le_add_right _ _)

private theorem polyFinish : IsPolyTime finish := polyPack
  (polyFirstFrame.comp (polyFirstFrame.comp (polyInc.comp polyInc)))
  (polyFirstFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)))

private theorem polyConvert : IsPolyTime convert := by
  have hpad : IsPolyTime (fun s : Bits => pad (width s.length) (initial s)) :=
    polyPad polyInitial polyWidth
  have h := (hpad.comp polyIter).comp polyFinish
  exact h

private def state (i n : ℕ) (es out : List (ℕ × ℕ)) : Bits :=
  work (encodeNat i) (encodeNat n) (bitEncode es) (bitEncode out)

private theorem encode_append (xs ys : List (ℕ × ℕ)) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten =
    ((xs.map bitEncode).map delimit).flatten ++ ((ys.map bitEncode).map delimit).flatten
  simp

private theorem encode_edge_cons (u v : ℕ) (es : List (ℕ × ℕ)) :
    bitEncode ((u, v) :: es) = edgeBits (encodeNat u) (encodeNat v) ++ bitEncode es := rfl

private theorem encode_spokes (c : ℕ) :
    bitEncode (spokes c) = spokeBits (encodeNat c) := by
  rw [spokes, encode_edge_cons, encode_edge_cons]
  simp only [spokeBits, show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl, List.append_nil]
  rfl

private theorem workStep_spoke {i n : ℕ} (es out : List (ℕ × ℕ)) (h : i < n) :
    workStep (state i n es out) = state (i + 1) n es (out ++ spokes (i + 2)) := by
  simp only [workStep, state, work, firstFrame_delimit, afterFrame_delimit,
    decode_encodeNat, h, ite_true, inc_encodeNat, Nat.add_assoc, encode_append, encode_spokes]

private theorem workStep_edge {i n u v : ℕ} (es out : List (ℕ × ℕ)) (h : n ≤ i) :
    workStep (state i n ((u, v) :: es) out) = state (i + 1) n es
      (out ++ [(u + 2, v + 2), (u + 2, i + 2), (v + 2, i + 2)] ++ spokes (i + 2)) := by
  have he : bitEncode ((u, v) :: es) = delimit (delimit (encodeNat u) ++ encodeNat v) ++
      bitEncode es := encode_edge_cons _ _ _
  have hn : (delimit (delimit (encodeNat u) ++ encodeNat v) ++ bitEncode es).isEmpty = false := by
    cases encodeNat u <;> rfl
  calc
    workStep (state i n ((u, v) :: es) out) =
        work (encodeNat (i + 1)) (encodeNat n) (bitEncode es)
          (bitEncode out ++ blockBits (encodeNat (u + 2)) (encodeNat (v + 2))
            (encodeNat (i + 2))) := by
      simp only [workStep, state, work, firstFrame_delimit, afterFrame_delimit,
        decode_encodeNat, Nat.not_lt.mpr h, ite_false, he, hn, Bool.false_eq_true, inc_encodeNat,
        Nat.add_assoc]
    _ = _ := by
      simp only [state, encode_append, encode_edge_cons, encode_spokes, blockBits,
        show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl, List.nil_append, List.append_assoc]

private theorem workStep_done {i n : ℕ} (out : List (ℕ × ℕ)) (h : n ≤ i) :
    workStep (state i n [] out) = state i n [] out := by
  simp [workStep, state, work, decode_encodeNat, Nat.not_lt.mpr h,
    show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl]

private def EndsBounded (M : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ es, e.1 ≤ M + 2 ∧ e.2 ≤ M + 2

private theorem encodeNat_length_le (n : ℕ) : (encodeNat n).length ≤ n := by
  rw [BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))

private theorem listEncoding_le (M : ℕ) (es : List (ℕ × ℕ)) (h : EndsBounded M es) :
    (bitEncode es).length ≤ (6 * M + 15) * es.length := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    have h₁ := encodeNat_length_le e.1
    have h₂ := encodeNat_length_le e.2
    change (delimit (delimit (encodeNat e.1) ++ encodeNat e.2) ++ bitEncode es).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.mul_succ]
    omega

private theorem state_fits {M w i n : ℕ} {es out : List (ℕ × ℕ)}
    (hw : 200 * (M + 1) ^ 2 ≤ w) (hi : i ≤ M) (hn : n ≤ M)
    (he : es.length ≤ M) (ho : out.length ≤ 5 * M + 1)
    (hb : EndsBounded M es) (hb' : EndsBounded M out) :
    (delimit (state i n es out)).length ≤ w := by
  apply le_trans _ hw
  have h₁ := encodeNat_length_le i
  have h₂ := encodeNat_length_le n
  have h₃ := (listEncoding_le M es hb).trans (Nat.mul_le_mul_left _ he)
  have h₄ := (listEncoding_le M out hb').trans (Nat.mul_le_mul_left _ ho)
  simp only [state, work, List.length_append, length_delimit]
  nlinarith

private theorem step_pad {w : ℕ} {s : Bits} (h : (delimit s).length ≤ w) :
    step (pad w s) = pad w (workStep s) := by
  rw [step, pad_length, firstFrame_pad h]

private theorem edges_run {M w n : ℕ} (hw : 200 * (M + 1) ^ 2 ≤ w) :
    ∀ (es out : List (ℕ × ℕ)) (i : ℕ), n ≤ i → i + es.length ≤ M →
      out.length ≤ 5 * i + 1 → (∀ e ∈ es, e.1 ≤ M ∧ e.2 ≤ M) → EndsBounded M out →
      step^[es.length] (pad w (state i n es out)) =
        pad w (state (i + es.length) n [] (out ++ completeEdges (i + 2) es)) := by
  intro es
  induction es with
  | nil => simp [completeEdges]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    intro out i hni hM hlen hb ho
    simp only [List.length_cons] at hM
    have hb' : EndsBounded M ((u, v) :: es) := by
      intro e he
      obtain ⟨h₁, h₂⟩ := hb e he
      omega
    have hsize : ((u, v) :: es).length ≤ M := by
      simp only [List.length_cons]
      omega
    have hfit := state_fits hw (by omega : i ≤ M) (by omega : n ≤ M)
      hsize (by omega : out.length ≤ 5 * M + 1) hb' ho
    have huv := hb (u, v) (by simp)
    let out' := out ++ [(u + 2, v + 2), (u + 2, i + 2), (v + 2, i + 2)] ++ spokes (i + 2)
    have hin (e : ℕ × ℕ) (he : e ∈ es) := hb e (List.mem_cons_of_mem _ he)
    have hout : EndsBounded M out' := by
      intro e he
      simp only [out', List.mem_append, spokes, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (he | rfl | rfl | rfl) | rfl | rfl
      · exact ho e he
      all_goals dsimp only at huv ⊢; omega
    rw [List.length_cons, Function.iterate_succ_apply, step_pad hfit, workStep_edge es out hni]
    rw [ih out' (i + 1) (by omega) (by omega) (by simp [out', spokes]; omega) hin hout]
    simp [completeEdges, out', List.append_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem spokes_run {M w n : ℕ} (hw : 200 * (M + 1) ^ 2 ≤ w)
    (es : List (ℕ × ℕ)) (he : es.length ≤ M) (hb : EndsBounded M es) :
    ∀ (k i : ℕ) (out : List (ℕ × ℕ)), i + k ≤ n → n ≤ M →
      out.length ≤ 5 * i + 1 → EndsBounded M out →
      step^[k] (pad w (state i n es out)) =
        pad w (state (i + k) n es (out ++
          ((List.range' i k).flatMap fun u => spokes (u + 2)))) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro i out hk hn ho ho'
    have hfit := state_fits hw (by omega : i ≤ M) hn he (by omega : out.length ≤ 5 * M + 1) hb ho'
    have ht : EndsBounded M (out ++ spokes (i + 2)) := by
      intro e h
      simp only [List.mem_append, spokes, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact ho' e h
      all_goals dsimp only; omega
    rw [Function.iterate_succ_apply, step_pad hfit, workStep_spoke es out (by omega),
      ih (i + 1) (out ++ spokes (i + 2)) (by omega) hn (by simp [spokes]; omega) ht]
    simp [List.range'_succ, List.append_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem initial_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    initial (encodeE n es) = state 0 (n + 3 * es.length) (GraphColoring.Hardness.gad n es)
      [(0, 1)] := by
  rw [initial, GraphColoring.Hardness.convF_encodeE]
  unfold GraphColoring.Hardness.target
  rw [show bitEncode ((n + 3 * es.length, GraphColoring.Hardness.gad n es, 3) :
      GraphColoring.GraphColoringInstance) =
    delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (GraphColoring.Hardness.gad n es)) ++ bitEncode (3 : ℕ)) from rfl]
  simp only [firstFrame_delimit, afterFrame_delimit]
  rfl

private theorem gad_length (n : ℕ) (es : List (ℕ × ℕ)) :
    (GraphColoring.Hardness.gad n es).length = 6 * es.length := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp only [GraphColoring.Hardness.gad, GraphColoring.Hardness.gadget, List.length_append,
      List.length_cons, List.length_nil, ih, Nat.mul_succ]
    omega

private theorem encodeE_length_lower (n : ℕ) (es : List (ℕ × ℕ)) :
    n + es.length ≤ (encodeE n es).length := by
  have h (xs : List (ℕ × ℕ)) :
      xs.length ≤ (xs.flatMap fun e => List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ [false])).length := by
    induction xs with
    | nil => simp
    | cons e xs ih => simp only [List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons]; omega
  simp only [encodeE, List.length_append, List.length_replicate, List.length_cons]
  have := h es
  omega

private theorem convert_encodeE {n₀ : ℕ} {es₀ : List (ℕ × ℕ)}
    (hb₀ : ∀ e ∈ es₀, e.1 < n₀ ∧ e.2 < n₀ ∧ e.1 ≠ e.2) :
    convert (encodeE n₀ es₀) =
      bitEncode (target (n₀ + 3 * es₀.length) (GraphColoring.Hardness.gad n₀ es₀)) := by
  let n := n₀ + 3 * es₀.length
  let es := GraphColoring.Hardness.gad n₀ es₀
  let M := n + es.length
  let l := (encodeE n₀ es₀).length
  let w := width l
  let out := (0, 1) :: (List.range n).flatMap (fun u => spokes (u + 2))
  let last := state M n [] (out ++ completeEdges (n + 2) es)
  have hM : M ≤ 9 * l := by
    have := encodeE_length_lower n₀ es₀
    dsimp [M, n, es, l]
    rw [gad_length]
    omega
  have hw : 200 * (M + 1) ^ 2 ≤ w := by
    have hm : M + 1 ≤ 9 * (l + 1) := by omega
    have hp := Nat.pow_le_pow_left hm 2
    unfold w width
    calc
      200 * (M + 1) ^ 2 ≤ 200 * (9 * (l + 1))^2 := Nat.mul_le_mul_left _ hp
      _ ≤ _ := by rw [mul_pow]; norm_num; omega
  obtain ⟨_, hg⟩ := GraphColoring.Hardness.gad_good n₀ es₀ n₀ le_rfl
    (fun e he => ⟨(hb₀ e he).1, (hb₀ e he).2.1⟩)
  have hsource (e : ℕ × ℕ) (he : e ∈ es) : e.1 ≤ M ∧ e.2 ≤ M := by
    obtain ⟨_, h₁, h₂, _, _⟩ := hg e he
    dsimp [M, n]
    omega
  have hb : EndsBounded M es := by
    intro e he
    obtain ⟨h₁, h₂⟩ := hsource e he
    omega
  have h₀ : EndsBounded M [(0, 1)] := by
    rintro e he
    simp only [List.mem_singleton] at he
    subst e
    dsimp
    omega
  have hout : EndsBounded M out := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h₀ _ (by simp)
    · obtain ⟨hx, _, hy⟩ := spokes_mem he
      dsimp [M]
      omega
  have hlen (k : ℕ) : ((List.range k).flatMap (fun u => spokes (u + 2))).length = 2 * k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      change 2 * k + 2 = 2 * (k + 1)
      omega
  have hlastEdges : EndsBounded M (out ++ completeEdges (n + 2) es) := by
    rintro ⟨x, y⟩ he
    rcases List.mem_append.mp he with he | he
    · exact hout _ he
    · have h' := (mem_target n es x y).mp (by
        change (x, y) ∈ (0, 1) :: (_ ++ completeEdges (n + 2) es)
        exact List.mem_cons_of_mem _ (List.mem_append_right _ he))
      have hval : (target n es).1 = M + 2 := by simp [target, M, Nat.add_right_comm]
      rcases h' with h' | h' | h'
      · dsimp; omega
      · dsimp; omega
      · have hh := innerEdge_bounds (n := n) (es := es) (by
          intro e he
          obtain ⟨_, h₁, h₂, h₃, _⟩ := hg e he
          exact ⟨h₁, h₂, h₃⟩) h'
        dsimp [M] at *; omega
  have hlastLen : (out ++ completeEdges (n + 2) es).length ≤ 5 * M + 1 := by
    have aux (xs : List (ℕ × ℕ)) (c : ℕ) : (completeEdges c xs).length = 5 * xs.length := by
      induction xs generalizing c with
      | nil => rfl
      | cons e xs ih =>
        obtain ⟨u, v⟩ := e
        simp only [completeEdges, spokes, List.length_append, List.length_cons, List.length_nil,
          ih, Nat.mul_succ]
        omega
    simp only [out, List.length_append, List.length_cons, hlen, aux, M]
    omega
  have hf : (delimit last).length ≤ w :=
    state_fits hw le_rfl (Nat.le_add_right _ _) (by simp) hlastLen (by simp [EndsBounded])
      hlastEdges
  have hfixed : step (pad w last) = pad w last := by
    rw [step_pad hf]
    unfold last
    rw [workStep_done _ (Nat.le_add_right n es.length)]
  have hrun : step^[M] (pad w (state 0 n es [(0, 1)])) = pad w last := by
    change step^[(n + es.length)] (pad w (state 0 n es [(0, 1)])) = _
    rw [Nat.add_comm n es.length, Function.iterate_add_apply]
    have hs := spokes_run (n := n) hw es (by dsimp [M]; omega) hb n 0 [(0, 1)] (by omega)
      (by dsimp [M]; omega) (by simp) h₀
    simp only [Nat.zero_add, ← List.range_eq_range'] at hs
    rw [hs]
    change step^[es.length] (pad w (state n n es out)) = _
    exact edges_run hw es out n le_rfl le_rfl (by simp [out, hlen]; omega) hsource hout
  have hsteps : M ≤ (bitEncode (pad w (state 0 n es [(0, 1)]))).length + 1 := by
    rw [length_bitEncode_bits, pad_length]
    have h' : M ≤ 200 * (M + 1) ^ 2 := by nlinarith
    omega
  unfold convert
  rw [initial_encodeE]
  change finish (step^[(bitEncode (pad w (state 0 n es [(0, 1)]))).length + 1]
    (pad w (state 0 n es [(0, 1)]))) = _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hsteps
  rw [hk, Nat.add_comm M k, Function.iterate_add_apply, hrun, Function.iterate_fixed hfixed]
  rw [finish, firstFrame_pad hf]
  simp only [last, state, work, firstFrame_delimit, afterFrame_delimit,
    inc_encodeNat, Nat.add_assoc]
  change delimit (encodeNat (M + 2)) ++ bitEncode (out ++ completeEdges (n + 2) es) =
    bitEncode (target n es)
  rw [show M + 2 = n + 2 + es.length by dsimp [M]; omega]
  rfl

private theorem reduce_correct (x : List Bool) :
    Cslib.CookLevin.satDec x = monochromaticTriangleDec (convert (reduceCol x)) := by
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  let es' := GraphColoring.Hardness.gad n es
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  obtain ⟨hn, hg⟩ := GraphColoring.Hardness.gad_good n es n le_rfl hb'
  have hg' : ∀ e ∈ es', e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩
  have hw := wellFormed_target (n := n + 3 * es.length) (es := es') hn
    (fun u v he => (hg (u, v) he).2.2.2.2) hg'
  apply Bool.eq_iff_iff.mpr
  rw [satDec_eq_col3Dec_reduceCol, hx, col3Dec_encodeE_eq_true, convert_encodeE hb]
  simp only [monochromaticTriangleDec, bitDecode_bitEncode, decide_eq_true_eq]
  change ((∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧ (edgeGraph n es).Colorable 3) ↔
    WellFormed (target (n + 3 * es.length) es') ∧
    MonochromaticTriangleFeasible (target (n + 3 * es.length) es')
  rw [and_iff_right hb', and_iff_right hw, feasible_iff_colors]
  have hc := GraphColoring.Hardness.colorable_target_iff hb
  change (edgeGraph (n + 3 * es.length) es').Colorable 3 ↔ (edgeGraph n es).Colorable 3 at hc
  rw [← hc, colorable_iff_exists_colProper hg']
  exact ⟨fun ⟨f, hf⟩ => colors_of_proper hg' hf, fun ⟨_, h⟩ => proper_of_colors hg' h⟩

end Helpers

/-- **SAT reduces to MONOCHROMATIC TRIANGLE.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT6] (S. A. Burr, 1976). -/
public theorem satDec_polyManyOneRed_monochromaticTriangle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec monochromaticTriangleDec
    := by
  exact ⟨convert ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp polyConvert, reduce_correct⟩


end MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle
