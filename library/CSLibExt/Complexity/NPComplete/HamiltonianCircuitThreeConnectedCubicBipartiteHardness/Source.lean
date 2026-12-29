/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Cubic
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Ports
public import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Subperm

/-!
# From a directed path to the active edges

Close a directed path through an extra vertex. The two selectors at each directed
vertex meet at a mandatory bridge. In a tour each selector has only one further
contact because its positive color class is larger by one. Orient those remaining
connections from outgoing to incoming, independently of the traversal direction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open Selector Cslib.Complexity Cslib.Complexity.Karp

/-- For endpoints below `n`, close the path through `n`, ignoring loops. A spanning
cycle cannot use an extra edge into the start because `n` has only that successor. -/
@[expose] public def closed (s t n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  decide (i ≠ j ∧ ((i = n ∧ j = s) ∨ (i = t ∧ j = n) ∨
    (i < n ∧ j < n ∧ (j = s ∨ (i, j) ∈ es))))

/-- Existence of an arc route on the indices below `k`. For `k ≥ 2` this describes
a directed spanning cycle, including a two-cycle when `k = 2`. -/
@[expose] public def circuit (k : ℕ) (arc : ℕ → ℕ → Bool) : Prop :=
  ∃ e, Route (· < k) (fun i j => arc i j = true) e

/-- For valid endpoints the directed path problem is equivalent to the closed tour problem. -/
public theorem close_iff {s t n : ℕ} (hs : s < n) (ht : t < n) (es : List (ℕ × ℕ)) :
    (∃ p, IsHamPath n es s t p) ↔ circuit (n + 1) (closed s t n es) := by
  let R := fun i j => closed s t n es i j = true
  constructor
  · rintro ⟨p, hd, hl, hm, h₁, h₂, hc⟩
    have perm := (hd.subperm (l₂ := List.range n) (fun x hx =>
      List.mem_range.mpr (hm _ hx))).perm_of_length_le (by simp [hl])
    have full : Lists (· < n + 1) (n :: p) := by
      refine ⟨List.nodup_cons.mpr ⟨fun h => (hm n h).false, hd⟩, fun x => ?_⟩
      rw [List.mem_cons, perm.mem_iff, List.mem_range]
      omega
    have cc : p.IsChain R := by
      rw [List.isChain_iff_getElem] at hc ⊢
      intro i hi
      obtain ⟨h, hu, hv⟩ := hc i hi
      have hne : p[i] ≠ p[i+1] := fun eq => by have := hd.getElem_inj_iff.mp eq; omega
      exact decide_eq_true ⟨hne, .inr (.inr ⟨hu, hv, .inr h⟩)⟩
    have start : (n :: p).IsChain R := by
      rw [List.isChain_cons, h₁]
      exact ⟨by simp [R, closed, hs.ne'], cc⟩
    refine ⟨_, Route.of_list full (a := n) rfl (start.append (List.isChain_singleton n) ?_)⟩
    have hn : p ≠ [] := by rintro rfl; simp at h₁
    have last : (n :: p).getLast? = some t :=
      (List.getLast?_append_of_ne_nil [n] hn).trans h₂
    simp [last, R, closed, ht.ne]
  · rintro ⟨e, h⟩
    obtain ⟨l, hl, hs', hc⟩ := h.listing (Nat.lt_succ_self n)
    obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.mp hs'
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hl.1
    have mem (v) : v ∈ p ↔ v < n := by
      have hv := hl.2 v
      rw [List.mem_cons] at hv
      by_cases e : v = n
      · subst v; simp [hn]
      · simp only [e, false_or] at hv
        rw [hv]; omega
    have perm := (List.perm_ext_iff_of_nodup hd (List.nodup_range (n := n))).mpr
      (fun x => (mem x).trans List.mem_range.symm)
    have np := List.ne_nil_of_mem ((mem s).mpr hs)
    have chain : (n :: (p ++ [n])).IsChain R := hc.imp fun _ _ h' => h.step h'
    obtain ⟨first, cp⟩ := List.isChain_cons.mp chain
    rw [List.head?_append_of_ne_nil p np, List.head?_eq_some_head np] at first
    obtain ⟨inside, -, last⟩ := List.isChain_append.mp cp
    have edge₁ := first _ rfl
    have edge₂ := last _ (List.getLast_mem_getLast? np) n rfl
    simp only [R, closed, decide_eq_true_eq] at edge₁ edge₂
    have a : p.head np = s := by omega
    have b : p.getLast np = t := by omega
    refine ⟨p, hd, by simpa using perm.length_eq, fun v hv => (mem v).mp hv,
      by rw [List.head?_eq_some_head np, a], by rw [List.getLast?_eq_some_getLast np, b], ?_⟩
    apply inside.imp_of_mem_tail_imp
    intro x y hx hy hxy
    have hy' := (mem y).mp (List.mem_of_mem_tail hy)
    have hx' := (mem x).mp hx
    have hys : y ≠ s := by
      obtain ⟨q, hq⟩ := List.head?_eq_some_iff.mp ((List.head?_eq_some_head np).trans
        (congrArg some a))
      rw [hq] at hd hy
      exact fun e => (List.nodup_cons.mp hd).1 (e ▸ hy)
    simpa [Path.arc, R, closed, hx'.ne, hy'.ne, hys, hx', hy', and_comm,
      show x ≠ y from (of_decide_eq_true hxy).1] using hxy

namespace Selector

variable {k : ℕ} {arc : ℕ → ℕ → Bool}

private abbrev Track := Bool × ℕ

private def tr (x : Site) : Track := (x.1, x.2.1)

private def place (b : Track) (p : ℕ) : Site := (b.1, b.2, p)

private def sign (x : Site) : ℤ := if light x.2.2 then 1 else -1

private def joins (arc : ℕ → ℕ → Bool) (a b : Track) : Prop :=
  a.1 ≠ b.1 ∧ (a.2 = b.2 ∨ (if a.1 then arc b.2 a.2 else arc a.2 b.2) = true)

private theorem balance (b : Track) (hb : b.2 < k) (l : List Site) (hl : Lists (belongs k) l) :
    (l.map fun x => if tr x = b then sign x else 0).sum = 1 := by
  have full : Lists (fun x => belongs k x ∧ tr x = b)
      ((List.range (width k)).map (place b)) := by
    refine ⟨List.nodup_range.map (by intro x y h; exact congrArg (fun z : Site => z.2.2) h), ?_⟩
    rintro ⟨s, i, p⟩
    obtain ⟨t, j⟩ := b
    simp only [List.mem_map, List.mem_range, place, Prod.mk.injEq, belongs, tr]
    grind
  rw [Route.fiber_sum hl full, List.map_map]
  suffices ∀ n, ((List.range (6 * n + 3)).map (sign ∘ place b)).sum = 1 from this k
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 6 * (n + 1) + 3 = 6 * n + 3 + 6 by omega]
    simp only [List.sum_range_succ, ih]
    have ev (i : ℕ) (hi : 3 ≤ i) : sign (place b i) = if i % 2 = 1 then 1 else -1 := by
      simp [sign, light, place, hi, show i ≠ 0 by omega, show i ≠ 2 by omega]
    simp only [Function.comp_apply]
    repeat' rw [ev _ (by omega)]
    split_ifs <;> omega

/-- Interchanging the sites of an active edge preserves adjacency. -/
public theorem active_symm {x y} (h : active k arc x y) : active k arc y x := by
  rcases h with ⟨a, b, c⟩ | ⟨a, b⟩
  · exact .inl ⟨a.symm, b.symm, c.symm⟩
  · refine .inr ⟨Ne.symm a, ?_⟩
    rcases b with ⟨h, h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
    · exact .inl ⟨h.symm, h₂, h₁⟩
    · refine .inr ⟨h₂, h₁, ?_⟩
      unfold allowed at h₃ ⊢
      cases hx : x.1 <;> cases hy : y.1 <;> simp_all

private theorem compressed {e} (h : Route (belongs k) (active k arc) e) :
    Route (fun b => b.2 < k) (joins arc) (Route.project tr e) := by
  refine h.contract tr sign (fun _ hx => hx.1) balance ?_ ?_
  · intro x y he eq
    have e₁ : x.1 = y.1 := congrArg (fun z : Track => z.1) eq
    have hn := ((h.step he).resolve_right (fun h => h.1 e₁)).2.2
    unfold near forward at hn
    have hk : 1 ≤ k := by have := (h.left he).1; omega
    unfold sign light
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  · intro x y he ne
    obtain ⟨h₁, h₂⟩ := (h.step he).resolve_left fun h => ne (Prod.ext h.1 h.2.1)
    rcases h₂ with ⟨hi, hx, hy⟩ | ⟨hx, hy, ha⟩
    · exact ⟨by simp [sign, hx, light], by simp [sign, hy, light], h₁, .inl hi⟩
    · have pos (b : Site) (j : ℕ) (h : b.2.2 = leaf j) : sign b = 1 := by
        simp only [sign, light, h, leaf, decide_eq_true_eq]; split <;> omega
      exact ⟨pos _ _ hx, pos _ _ hy, h₁, .inr ha⟩

private def touch {V : Type} (e : List (V × V)) (x y : V) : Prop :=
  (x, y) ∈ e ∨ (y, x) ∈ e

private theorem bridge {e} (h : Route (belongs k) (active k arc) e) (i : ℕ) (hi : i < k) :
    touch (Route.project tr e) (false, i) (true, i) := by
  let x : Site := (false, i, 0)
  let y : Site := (true, i, 0)
  have hx : belongs k x := ⟨hi, by simp [x, width]⟩
  have neigh (v : Site) (hv : active k arc x v) : v = y ∨ v = (false, i, 1) := by
    obtain ⟨b, j, p⟩ := v
    cases b <;> simp only [x, y, active, near, forward, leaf, Prod.mk.injEq] at hv ⊢ <;>
      simp at hv ⊢ <;> grind
  obtain ⟨b, hb⟩ := h.inc hx
  obtain ⟨a, ha⟩ := h.out hx
  have hxy : touch e x y := by
    rcases neigh _ (h.step ha) with rfl | he
    · exact .inl ha
    rcases neigh _ (active_symm (h.step hb)) with rfl | he'
    · exact .inr hb
    rw [he] at ha
    rw [he'] at hb
    have h₂ := h.two ha hb (show belongs k y from ⟨hi, by simp [y, width]⟩)
    simp [x, y] at h₂
  rcases hxy with hxy | hxy
  · exact .inl (List.mem_map.mpr ⟨(x, y), List.mem_filter.mpr ⟨hxy, by simp [x, y, tr]⟩, rfl⟩)
  · exact .inr (List.mem_map.mpr ⟨(y, x), List.mem_filter.mpr ⟨hxy, by simp [x, y, tr]⟩, rfl⟩)

private theorem other {V : Type} {D : V → Prop} {R : V → V → Prop} {e} (h : Route D R e)
    {x y z} (a : touch e x y) (hz : D z) (h₁ : z ≠ x) (h₂ : z ≠ y) :
    ∃! u, touch e x u ∧ u ≠ y := by
  have not_both (b : (x, y) ∈ e) (c : (y, x) ∈ e) := (h.two b c hz).elim h₁ h₂
  rcases a with a | a
  · obtain ⟨u, hu⟩ := h.inc (h.left a)
    refine ⟨u, ⟨.inr hu, ?_⟩, ?_⟩
    · rintro rfl; exact not_both a hu
    · rintro v ⟨hv | hv, hn⟩
      · exact (hn (h.out_eq hv a)).elim
      · exact h.inc_eq hv hu
  · obtain ⟨u, hu⟩ := h.out (h.right a)
    refine ⟨u, ⟨.inl hu, ?_⟩, ?_⟩
    · rintro rfl; exact not_both hu a
    · rintro v ⟨hv | hv, hn⟩
      · exact h.out_eq hv hu
      · exact (hn (h.inc_eq hv a)).elim

private theorem read_arcs (hk : 2 ≤ k) {e} (h : Route (fun b => b.2 < k) (joins arc) e)
    (bridges : ∀ i, i < k → touch e (false, i) (true, i)) : circuit k arc := by
  have edge {i j} (ht : touch e (false, i) (true, j)) (hne : i ≠ j) :
      i < k ∧ j < k ∧ arc i j = true := by
    rcases ht with he | he
    · exact ⟨h.left he, h.right he, (h.step he).2.resolve_left hne⟩
    · exact ⟨h.right he, h.left he, (h.step he).2.resolve_left hne.symm⟩
  have partner (b : Bool) (i : ℕ) (hi : i < k) :
      ∃! u, touch e (b, i) u ∧ u ≠ (!b, i) := by
    let j := if i = 0 then 1 else 0
    have hj : j < k := by unfold j; split <;> omega
    have ne : j ≠ i := by unfold j; split <;> omega
    apply other h (z := (false, j)) _ hj (by simp [ne]) (by simp [ne])
    cases b
    · exact bridges i hi
    · exact Or.symm (bridges i hi)
  have exists_other (b : Bool) (i) (hi : i < k) :
      ∃ j, touch e (b, i) (!b, j) ∧ i ≠ j := by
    obtain ⟨⟨c, j⟩, ⟨hc, hne⟩, -⟩ := partner b i hi
    have hbc : b ≠ c := hc.elim (fun he => (h.step he).1) (fun he => (h.step he).1.symm)
    have eq : c = !b := by cases c <;> cases b <;> simp_all
    subst c
    exact ⟨j, hc, fun h' => hne (by rw [h'])⟩
  let g (i) := if hi : i < k then (exists_other false i hi).choose else 0
  have hg (i) (hi : i < k) : touch e (false, i) (true, g i) ∧ i ≠ g i := by
    simpa [g, hi] using (exists_other false i hi).choose_spec
  have eqg {i j} (ht : touch e (false, i) (true, j)) (hne : i ≠ j) : g i = j := by
    have hi := (edge ht hne).1
    have h' := (partner false i hi).unique
      (show touch e (false, i) (true, g i) ∧ (true, g i) ≠ (!false, i) from
        ⟨(hg i hi).1, by simp [(hg i hi).2.symm]⟩) ⟨ht, by simp [hne.symm]⟩
    exact congrArg Prod.snd h'
  have c (i) (hi : i < k) := edge (hg i hi).1 (hg i hi).2
  let l := (List.range k).map fun i => (i, g i)
  have mem (i j) : (i, j) ∈ l ↔ i < k ∧ g i = j := by simp [l]
  have sd : Lists (· < k) (l.map Prod.fst) := by
    simp [l, Lists, Function.comp_def, List.nodup_range]
  have td : Lists (· < k) (l.map Prod.snd) := by
    change Lists (· < k) (((List.range k).map fun i => (i, g i)).map Prod.snd)
    rw [List.map_map]
    change Lists (· < k) ((List.range k).map g)
    constructor
    · apply List.nodup_range.map_on
      intro i hi j hj eij
      rw [List.mem_range] at hi hj
      have eq := (partner true (g i) (c i hi).2.1).unique
        (show touch e (true, g i) (false, i) ∧ (false, i) ≠ (!true, g i) from
          ⟨Or.symm (hg i hi).1, by simp [(hg i hi).2]⟩)
        (show touch e (true, g i) (false, j) ∧ (false, j) ≠ (!true, g i) by
          rw [eij]; exact ⟨Or.symm (hg j hj).1, by simp [(hg j hj).2]⟩)
      exact congrArg Prod.snd eq
    · intro j
      rw [List.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (c i (List.mem_range.mp hi)).2.1
      · intro hj
        obtain ⟨i, hji, hn⟩ := exists_other true j hj
        have he : touch e (false, i) (true, j) := Or.symm hji
        exact ⟨i, List.mem_range.mpr (edge he hn.symm).1, eqg he hn.symm⟩
  refine ⟨l, sd, td, ?_, ?_⟩
  · intro i j h
    obtain ⟨hi, rfl⟩ := (mem i j).mp h
    exact (c _ hi).2.2
  · intro P hP i j hi hj
    refine h.connected (fun q => P q.2) ?_ (u := (false, i)) (v := (false, j)) hi hj
    rintro ⟨b, x⟩ ⟨d, y⟩ hxy
    change P x ↔ P y
    by_cases hn : x = y
    · rw [hn]
    have bd : b ≠ d := (h.step hxy).1
    cases b <;> cases d
    · exact (bd rfl).elim
    · exact hP ((mem x y).mpr ⟨h.left hxy, eqg (.inl hxy) hn⟩)
    · exact (hP ((mem y x).mpr ⟨h.right hxy, eqg (.inr hxy) (Ne.symm hn)⟩)).symm
    · exact (bd rfl).elim

private theorem lift_arcs (hk : 2 ≤ k) (h : circuit k arc) :
    ∃ e, Route (belongs k) (active k arc) e := by
  obtain ⟨e, h⟩ := h
  obtain ⟨prev, next, he⟩ := h.functions
  let f (x : Site) := if x.1 then prev x.2.1 else x.2.1
  have hf (x) (hx : belongs k x) : f x < k := by
    unfold f
    split
    · exact h.left (he _ hx.1).1
    · exact hx.1
  refine h.expand (a := 0) (by omega) f hf (fun i => (false, i, 0))
    (fun i => (true, next i, 0)) ?_ ?_
  · intro i hi
    let j := next i
    have ij : (i, j) ∈ e := (he i hi).2
    have hj := h.right ij
    obtain ⟨p, hp, cp, hp₁, hp₂⟩ := path hj
    obtain ⟨q, hq, cq, hq₁, hq₂⟩ := path hi
    let a := place (false, i)
    let b := place (true, j)
    have pm (x) : x ∈ p ↔ x < width k := hp.mem_iff.trans List.mem_range
    have qm (x) : x ∈ q ↔ x < width k := hq.mem_iff.trans List.mem_range
    have aj : prev j = i := h.inc_eq (he j hj).1 ij
    have edge : active k arc (a (leaf j)) (b (leaf i)) :=
      .inr ⟨by simp [a, b, place], .inr ⟨rfl, rfl, h.step ij⟩⟩
    refine ⟨p.map a ++ (q.map b).reverse, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [List.nodup_append, List.nodup_reverse]
      refine ⟨(hp.nodup_iff.mpr List.nodup_range).map ?_,
        (hq.nodup_iff.mpr List.nodup_range).map ?_, ?_⟩
      · intro x y hxy; exact congrArg (fun t : Site => t.2.2) hxy
      · intro x y hxy; exact congrArg (fun t : Site => t.2.2) hxy
      · intro x hx y hy hxy
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
        simp [a, b, place] at hxy
    · rintro ⟨c, d, r⟩
      cases c
      · simp only [List.mem_append, List.mem_reverse, List.mem_map, a, b, place, belongs,
          f, pm, qm, Prod.mk.injEq]
        grind
      · have iff' : d < k ∧ prev d = i ↔ d = j := by
          refine ⟨?_, fun hd => by subst d; exact ⟨hj, aj⟩⟩
          rintro ⟨hd, eq⟩
          have hd' := (he d hd).1
          rw [eq] at hd'
          exact h.out_eq hd' ij
        simp only [List.mem_append, List.mem_reverse, List.mem_map, a, b, place, belongs,
          f, pm, qm, Prod.mk.injEq]
        grind
    · apply List.IsChain.append
      · rw [List.isChain_map]
        exact cp.imp fun _ _ he => .inl ⟨rfl, rfl, he⟩
      · rw [List.isChain_reverse, List.isChain_map]
        exact cq.imp fun _ _ he => active_symm (.inl ⟨rfl, rfl, he⟩)
      · simp only [List.getLast?_map, hp₂, List.head?_reverse, hq₂, Option.map_some]
        simpa using edge
    · rw [List.head?_append, List.head?_map, hp₁]; rfl
    · rw [List.getLast?_append, List.getLast?_reverse, List.head?_map, hq₁]; rfl
  · intro i j ij
    exact .inr ⟨by simp, .inl ⟨h.out_eq (he i (h.left ij)).2 ij, rfl, rfl⟩⟩

end Selector

/-- A directed graph on at least two vertices has a spanning directed cycle exactly
when the active edges of its paired selectors support a tour. -/
public theorem circuit_iff_active {k : ℕ} (hk : 2 ≤ k) (arc : ℕ → ℕ → Bool) :
    circuit k arc ↔ ∃ e, Route (belongs k) (active k arc) e := by
  refine ⟨lift_arcs hk, ?_⟩
  rintro ⟨e, h⟩
  exact read_arcs hk (compressed h) (bridge h)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
