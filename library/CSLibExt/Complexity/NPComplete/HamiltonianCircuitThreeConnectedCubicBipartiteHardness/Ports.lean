/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm

/-!
# Tours described by their directed edges

The two projections of an edge list enumerate the vertices without repetition. The
condition on cuts rules out a disjoint union of cycles. With this representation,
contracting blocks only requires counting crossing edges, not rotating a listing.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

variable {V W : Type*} {D : V → Prop} {R : V → V → Prop} {e : List (V × V)}

/-- Each vertex of the domain occurs exactly once and no other vertex occurs. -/
@[expose] public def Lists (D : V → Prop) (l : List V) : Prop :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ D x

/-- A list of edges of `R` with one source and target at every vertex of `D` and
no nontrivial cut of `D` avoiding the listed edges. -/
public structure Route (D : V → Prop) (R : V → V → Prop) (e : List (V × V)) : Prop where
  src : Lists D (e.map Prod.fst)
  dst : Lists D (e.map Prod.snd)
  step : ∀ ⦃u v⦄, (u, v) ∈ e → R u v
  connected : ∀ P : V → Prop, (∀ ⦃u v⦄, (u, v) ∈ e → (P u ↔ P v)) →
    ∀ ⦃u v⦄, D u → D v → P u → P v

namespace Route

/-- The first endpoint of every edge listed in a route on `D` belongs to `D`. -/
public theorem left (h : Route D R e) {u v} (he : (u, v) ∈ e) : D u :=
  (h.src.2 u).mp (List.mem_map.mpr ⟨_, he, rfl⟩)

/-- The second endpoint of every edge listed in a route on `D` belongs to `D`. -/
public theorem right (h : Route D R e) {u v} (he : (u, v) ∈ e) : D v :=
  (h.dst.2 v).mp (List.mem_map.mpr ⟨_, he, rfl⟩)

/-- Each vertex in the domain of a route has an outgoing edge in that route. -/
public theorem out (h : Route D R e) {u} (hu : D u) : ∃ v, (u, v) ∈ e := by
  obtain ⟨⟨_, v⟩, he, rfl⟩ := List.mem_map.mp ((h.src.2 u).mpr hu)
  exact ⟨v, he⟩

/-- Each vertex in the domain of a route has an incoming edge in that route. -/
public theorem inc (h : Route D R e) {v} (hv : D v) : ∃ u, (u, v) ∈ e := by
  obtain ⟨⟨u, _⟩, he, rfl⟩ := List.mem_map.mp ((h.dst.2 v).mpr hv)
  exact ⟨u, he⟩

/-- Two edges in the same route with the same source have the same target. -/
public theorem out_eq (h : Route D R e) {x y z} (a : (x, y) ∈ e) (b : (x, z) ∈ e) : y = z := by
  have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst h.src.1)).mp h.src.1
  exact congrArg Prod.snd (inj _ a _ b rfl)

/-- Two edges in the same route with the same target have the same source. -/
public theorem inc_eq (h : Route D R e) {x y z} (a : (y, x) ∈ e) (b : (z, x) ∈ e) : y = z := by
  have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.snd h.dst.1)).mp h.dst.1
  exact congrArg Prod.fst (inj _ a _ b rfl)

/-- Cyclic form of `List.isChain_cons_append_singleton_iff_forall₂` via `List.forall₂_iff_zip`. -/
private theorem zip_chain {l : List V} {a : V} (hs : l.head? = some a) :
    (l ++ [a]).IsChain R ↔ ∀ ⦃u v⦄, (u, v) ∈ l.zip (l.tail ++ [a]) → R u v := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hs
  rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  simp

/-- If `l` lists `D` without repetitions, starts at `a`, and follows `R` back to `a`,
pairing each vertex with its cyclic successor gives a route on `D` in `R`. -/
public theorem of_list {l : List V} {a : V} (hl : Lists D l) (hs : l.head? = some a)
    (hc : (l ++ [a]).IsChain R) : Route D R (l.zip (l.tail ++ [a])) := by
  have hp : (l.tail ++ [a]).Perm l := by
    obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.mp hs
    exact List.perm_append_comm
  refine ⟨?_, ?_, (zip_chain hs).mp hc, ?_⟩
  · rwa [List.map_fst_zip hp.length_eq.ge]
  · rw [List.map_snd_zip hp.length_eq.le]
    exact ⟨hp.nodup_iff.mpr hl.1, fun x => hp.mem_iff.trans (hl.2 x)⟩
  · intro P h u v hu hv hpu
    have hchain := ((zip_chain (R := fun x y => P x ↔ P y) hs).mpr h).left_of_append
    have hP : ∀ x ∈ l, P a ↔ P x := by
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hs
      suffices ∀ (q : List V) (s : V), (s :: q).IsChain (fun i j => P i ↔ P j) →
          ∀ x ∈ s :: q, P s ↔ P x from this t a hchain
      intro q
      induction q with
      | nil => simp
      | cons z q ih =>
        intro s h x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact h.rel.trans (ih z h.tail x hx)
    exact (hP v ((hl.2 v).mpr hv)).mp ((hP u ((hl.2 u).mpr hu)).mpr hpu)

/-- For a route on `D` and any `a` in `D`, there is a list starting at `a` that visits
exactly the vertices of `D` once each and follows the route's edges back to `a`. -/
public theorem listing (h : Route D R e) {a} (ha : D a) :
    ∃ l : List V, Lists D l ∧ l.head? = some a ∧
      (l ++ [a]).IsChain (fun u v => (u, v) ∈ e) := by
  classical
  let E : V → V → Prop := fun u v => (u, v) ∈ e
  suffices ∀ (n : ℕ) (p : List V), p.Nodup → (∀ x ∈ p, D x) → p.head? = some a →
      p.IsChain E → e.length ≤ p.length + n →
      ∃ l : List V, Lists D l ∧ l.head? = some a ∧ (l ++ [a]).IsChain E by
    exact this e.length [a] (by simp) (by simpa) rfl (List.isChain_singleton _) (by simp)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hd hm hs hc hn
    have np : p ≠ [] := by rintro rfl; simp at hs
    let x := p.getLast np
    obtain ⟨y, hy⟩ := h.out (hm x (List.getLast_mem _))
    have append : (p ++ [y]).IsChain E := by
      apply hc.append (List.isChain_singleton _)
      rw [List.getLast?_eq_some_getLast np]
      simpa using (show E x y from hy)
    by_cases my : y ∈ p
    · have eq : y = a := by
        obtain ⟨q, r, rfl⟩ := List.mem_iff_append.mp my
        by_cases hq : q = []
        · simpa [hq] using hs
        have hprev : (q.getLast hq, y) ∈ e := hc.rel_getLast_head_of_append hq (by simp)
        have hx : x ∈ y :: r := by
          unfold x
          rw [List.getLast_append_of_ne_nil _ (by simp : y :: r ≠ [])]
          exact List.getLast_mem _
        exact ((List.nodup_append.mp hd).2.2 _ (List.getLast_mem hq) _ hx
          (h.inc_eq hprev hy)).elim
      subst y
      have sub := of_list (D := fun z => z ∈ p) ⟨hd, fun _ => Iff.rfl⟩ hs append
      refine ⟨p, ⟨hd, fun z => ⟨hm z, ?_⟩⟩, hs, append⟩
      intro hz
      refine h.connected (· ∈ p) ?_ ha hz (List.mem_of_mem_head? hs)
      intro u v edge
      constructor
      · intro hu
        obtain ⟨w, hw⟩ := sub.out hu
        exact h.out_eq (sub.step hw) edge ▸ sub.right hw
      · intro hv
        obtain ⟨w, hw⟩ := sub.inc hv
        exact h.inc_eq (sub.step hw) edge ▸ sub.left hw
    · have hd' : (p ++ [y]).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨hd, by simp, ?_⟩
        intro u hu v hv eq
        exact my ((eq.trans (List.mem_singleton.mp hv)) ▸ hu)
      have hm' : ∀ z ∈ p ++ [y], D z := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hm z hz
        · rw [List.mem_singleton.mp hz]; exact h.right hy
      have len := (hd'.subperm (l₂ := e.map Prod.fst)
        (fun z hz => (h.src.2 z).mpr (hm' _ hz))).length_le
      simp only [List.length_append, List.length_singleton, List.length_map] at len
      exact ih (n - 1) (by omega) _ hd' hm' ((List.head?_append_of_ne_nil p np).trans hs)
        append (by simp; omega)

/-- A pair of opposite edges in one route accounts for the entire domain. -/
public theorem two (h : Route D R e) {x y} (a : (x, y) ∈ e) (b : (y, x) ∈ e)
    {z} (hz : D z) : z = x ∨ z = y := by
  apply h.connected (fun v => v = x ∨ v = y) _ (h.left a) hz (.inl rfl)
  intro u v edge
  constructor
  · rintro (rfl | rfl)
    · exact .inr (h.out_eq edge a)
    · exact .inl (h.out_eq edge b)
  · rintro (rfl | rfl)
    · exact .inr (h.inc_eq edge b)
    · exact .inl (h.inc_eq edge a)

/-- Given decidable equality on `W`, keep only edges between distinct fibers of `f : V → W`
and apply `f` to both endpoints. -/
@[expose] public def project [DecidableEq W] (f : V → W) (e : List (V × V)) : List (W × W) :=
  (e.filter fun a => decide (f a.1 ≠ f a.2)).map (fun a => (f a.1, f a.2))

/-- Assume `W` has decidable equality and `f : V → W` maps the route domain `D` into `B`.
At each listed edge inside a fiber let the two integer weights sum to zero. At each listed crossing
let both weights be one and the projected edge lie in `A`. If every fiber over `B` has weight one,
then the projected crossings give a route on `B` with edges in `A`. -/
public theorem contract [DecidableEq W] (h : Route D R e) (f : V → W) (w : V → ℤ)
    {B : W → Prop} {A : W → W → Prop} (hf : ∀ x, D x → B (f x))
    (balance : ∀ b, B b → ∀ l : List V, Lists D l →
      (l.map fun x => if f x = b then w x else 0).sum = 1)
    (localEdge : ∀ ⦃x y⦄, (x, y) ∈ e → f x = f y → w x + w y = 0)
    (exit : ∀ ⦃x y⦄, (x, y) ∈ e → f x ≠ f y → w x = 1 ∧ w y = 1 ∧ A (f x) (f y)) :
    Route B A (project f e) := by
  classical
  have cnt (b : W) : ((project f e).map Prod.fst).count b = (if B b then 1 else 0) ∧
      ((project f e).map Prod.snd).count b = (if B b then 1 else 0) := by
    let g (x : V) : ℤ := if f x = b then w x else 0
    have sum (l : List V) (hl : Lists D l) : (l.map g).sum = if B b then 1 else 0 := by
      split
      next hb => exact balance b hb l hl
      next hb =>
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hz
        have hne : f x ≠ b := fun eq => hb (eq ▸ hf x ((hl.2 _).mp hmem))
        simp [g, hne]
    have audit (l : List (V × V)) (hl : l ⊆ e) :
        (((project f l).map Prod.fst).count b : ℤ) + ((project f l).map Prod.snd).count b =
          ((l.map Prod.fst).map g).sum + ((l.map Prod.snd).map g).sum ∧
        ((project f l).map Prod.fst).count b + ((l.map Prod.snd).map f).count b =
          ((project f l).map Prod.snd).count b + ((l.map Prod.fst).map f).count b := by
      induction l with
      | nil => simp [project]
      | cons z l ih =>
        obtain ⟨x, y⟩ := z
        specialize ih (fun _ h => hl (List.mem_cons_of_mem _ h))
        have hxy : (x, y) ∈ e := hl List.mem_cons_self
        have hcons : project f ((x, y) :: l) =
            if f x = f y then project f l else (f x, f y) :: project f l := by
          by_cases e : f x = f y <;> simp [project, e]
        rw [hcons]
        simp only [g] at ih
        by_cases h' : f x = f y
        · have hw := localEdge hxy h'
          by_cases hby : f y = b <;>
            simp only [h', List.map_cons, List.count_cons, List.sum_cons, g,
              hby, ↓reduceIte] <;> omega
        · obtain ⟨hx, hy, -⟩ := exit hxy h'
          simp only [h', ↓reduceIte, List.map_cons, List.count_cons, List.sum_cons, g, hx, hy,
            beq_iff_eq]
          split_ifs <;> omega
    have hp : (e.map Prod.fst).Perm (e.map Prod.snd) :=
      (List.perm_ext_iff_of_nodup h.src.1 h.dst.1).mpr fun x =>
        (h.src.2 x).trans (h.dst.2 x).symm
    have both := audit e (fun _ h => h)
    rw [sum _ h.src, sum _ h.dst, (hp.map f).count_eq] at both
    split_ifs at * <;> omega
  have covers (l : List W) (hc : ∀ b, l.count b = if B b then 1 else 0) : Lists B l := by
    refine ⟨List.nodup_iff_count_le_one.mpr ?_, ?_⟩
    · intro b
      rw [hc]
      split <;> omega
    · intro b
      rw [← List.count_pos_iff, hc]
      by_cases hb : B b <;> simp [hb]
  have src := covers _ fun b => (cnt b).1
  have dst := covers _ fun b => (cnt b).2
  have pre {b} (hb : B b) : ∃ x, D x ∧ f x = b := by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp ((src.2 b).mpr hb)
    obtain ⟨⟨x, y⟩, he, eq⟩ := List.mem_map.mp huv
    exact ⟨x, h.left (List.mem_filter.mp he).1, congrArg Prod.fst eq⟩
  refine ⟨src, dst, ?_, ?_⟩
  · intro u v huv
    obtain ⟨⟨x, y⟩, he, eq⟩ := List.mem_map.mp huv
    cases eq
    obtain ⟨hmem, hne⟩ := List.mem_filter.mp he
    exact (exit hmem (of_decide_eq_true hne)).2.2
  · intro P hP u v hu hv
    obtain ⟨x, hx, rfl⟩ := pre hu
    obtain ⟨y, hy, rfl⟩ := pre hv
    refine h.connected (fun z => P (f z)) ?_ hx hy
    intro x y hxy
    by_cases he : f x = f y
    · rw [he]
    · exact hP (List.mem_map.mpr ⟨(x, y), List.mem_filter.mpr
        ⟨hxy, decide_eq_true he⟩, rfl⟩)

/-- Assume `W` has decidable equality. If `l` lists `D` and `p` lists the fiber of `f : V → W`
over `b` in `D`, both without repetitions, the sum of integer weights on `p` equals the sum on
`l` with zero weights off that fiber, by `List.sum_map_ite` and permutation invariance. -/
public theorem fiber_sum [DecidableEq W] {f : V → W} {b : W} {w : V → ℤ} {p l : List V}
    (hl : Lists D l) (hp : Lists (fun x => D x ∧ f x = b) p) :
    (l.map fun x => if f x = b then w x else 0).sum = (p.map w).sum := by
  let q := l.filter fun x => decide (f x = b)
  have perm : q.Perm p := by
    apply (List.perm_ext_iff_of_nodup (hl.1.filter _) hp.1).mpr
    intro x
    rw [List.mem_filter, hl.2, hp.2, decide_eq_true_eq]
  rw [← (perm.map w).sum_eq]
  simp [List.sum_map_ite, q]

/-- Let `f` map `B` into the domain `D` of a nonempty route. Replace each vertex of `D`
by a spanning `A`-path in its fiber with prescribed endpoints. If every route edge links
the last endpoint to the next first endpoint by `A`, there is a route on `B` in `A`. -/
public theorem expand (h : Route D R e) {a} (ha : D a) {B : W → Prop} {A : W → W → Prop}
    (f : W → V) (hf : ∀ y, B y → D (f y)) (first last : V → W)
    (paths : ∀ x, D x → ∃ p : List W, Lists (fun y => B y ∧ f y = x) p ∧
      p.IsChain A ∧ p.head? = some (first x) ∧ p.getLast? = some (last x))
    (links : ∀ ⦃x y⦄, (x, y) ∈ e → A (last x) (first y)) : ∃ g, Route B A g := by
  classical
  let p := fun x => if hx : D x then (paths x hx).choose else []
  have hp (x) (hx : D x) : Lists (fun y => B y ∧ f y = x) (p x) ∧ (p x).IsChain A ∧
      (p x).head? = some (first x) ∧ (p x).getLast? = some (last x) := by
    simpa [p, hx] using (paths x hx).choose_spec
  obtain ⟨l, hl, hs, hc⟩ := h.listing ha
  have hm (x) (hx : x ∈ l) := hp x ((hl.2 x).mp hx)
  have full : Lists B (l.flatMap p) := by
    constructor
    · apply List.nodup_flatMap.mpr
      refine ⟨fun x hx => (hm x hx).1.1, hl.1.imp_of_mem ?_⟩
      intro x y hx hy hne
      apply List.disjoint_left.mpr
      intro z hz hz'
      have h₁ := ((hm x hx).1.2 z).mp hz
      have h₂ := ((hm y hy).1.2 z).mp hz'
      exact hne (h₁.2.symm.trans h₂.2)
    · intro y
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨x, hx, hy⟩
        exact (((hm x hx).1.2 y).mp hy).1
      · intro hy
        exact ⟨f y, (hl.2 _).mpr (hf y hy), ((hp _ (hf y hy)).1.2 y).mpr ⟨hy, rfl⟩⟩
  have inD (x) (hx : x ∈ l ++ [a]) : D x := by
    rcases List.mem_append.mp hx with h | h
    · exact (hl.2 _).mp h
    · rwa [List.mem_singleton.mp h]
  have chain : ((l ++ [a]).flatMap p).IsChain A := by
    have hn : [] ∉ (l ++ [a]).map p := by
      intro hem
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hem
      have hh := (hp x (inD _ hx)).2.2.1
      rw [he] at hh
      contradiction
    rw [List.flatMap_def, List.isChain_flatten hn, List.isChain_map]
    constructor
    · intro q hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      exact (hp _ (inD _ hx)).2.1
    · apply hc.imp
      intro x y hxy
      rw [(hp x (h.left hxy)).2.2.2, (hp y (h.right hxy)).2.2.1]
      simpa using links hxy
  obtain ⟨r, hr⟩ := List.head?_eq_some_iff.mp (hp a ha).2.2.1
  have head : (l.flatMap p).head? = some (first a) := by
    obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.mp hs
    rw [List.flatMap_cons, hr, List.cons_append]; rfl
  rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hr,
    List.isChain_split] at chain
  exact ⟨_, of_list full head chain.1⟩

/-- A route has predecessor and successor functions defined at every vertex in its domain. -/
public theorem functions (h : Route D R e) : ∃ prev next : V → V,
    ∀ x, D x → (prev x, x) ∈ e ∧ (x, next x) ∈ e := by
  classical
  refine ⟨fun x => if hx : D x then (h.inc hx).choose else x,
    fun x => if hx : D x then (h.out hx).choose else x, fun x hx => ?_⟩
  simpa [hx] using And.intro (h.inc hx).choose_spec (h.out hx).choose_spec

end Route

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
