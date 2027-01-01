/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Labels
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Scaffold
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteHardness.Templates
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Tours of the rendered graph

First delete forbidden links, one white fragment at a time. A tour of the resulting
graph contracts to a tour of the active selector graph since the weight of each
fragment is one. Conversely expand a selector tour with the certified paths between
its pairs of contacts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open Selector HamiltonianCycleUndirected

namespace Layout

variable {k : ℕ} {arc : ℕ → ℕ → Bool} {x y : Vertex k} {u v : Site}

/-- The graph on the numbered vertices. -/
public noncomputable abbrev output (k : ℕ) (arc : ℕ → ℕ → Bool) : SimpleGraph (Vertex k) :=
  Graph (render k arc)

/-- The label of the contact at `u` for a link to `v`. A black site has one vertex. -/
@[expose] public def port (arc : ℕ → ℕ → Bool) (u v : Site) : ℕ :=
  if white u then terminal (locked arc u) (slot u v) else 1

/-- The link endpoint at every site lies in its label range. -/
public theorem port_proper (arc : ℕ → ℕ → Bool) (u v : Site) : proper u (port arc u v) := by
  unfold proper port
  split
  · exact (Fragment.terminal_mem _ (slot_lt _ _)).1
  · rfl

/-- Two incident links at a white site have distinct contacts unless their other
endpoints are the same site. -/
private theorem port_inj (arc : ℕ → ℕ → Bool) {w : Site} (hu : belongs k u) (hv : belongs k v)
    (hw : belongs k w) (col : white u = true) (a : scaffold k u v) (b : scaffold k u w)
    (he : port arc u v = port arc u w) : v = w := by
  simp only [port, col, ↓reduceIte] at he
  have he' := Fragment.terminal_inj (slot_lt _ _) (slot_lt _ _) he
  exact (link_slot hu hv a).symm.trans ((congrArg (link k u) he').trans (link_slot hu hw b))

private theorem white_iff (x : Vertex k) : white (home x) = true ↔ x.val % 66 ≠ 0 := by
  have h := (valid x).2
  unfold proper mark at h
  cases he : white (home x) <;> simp [he] at h ⊢ <;> omega

private theorem raw : joined k arc x y ↔
    (white (home x) = true ∧ white (home y) = true ∧ home x = home y ∧
      internal (locked arc (home x)) (mark x) (mark y)) ∨
    (white (home x) = false ∧ white (home y) = true ∧ scaffold k (home x) (home y) ∧
      mark y = terminal (locked arc (home y)) (slot (home y) (home x))) := by
  have bx : white (home x) = false ↔ x.val % 66 = 0 := by
    rw [← Bool.not_eq_true, white_iff, not_not]
  rw [bx, white_iff, white_iff]
  rfl

/-- If both endpoints of an edge have the same site, that site is white and their labels
are adjacent in its selected template. -/
public theorem within (h : (output k arc).Adj x y) (he : home x = home y) :
    white (home x) = true ∧ internal (locked arc (home x)) (mark x) (mark y) := by
  rw [output, adjacent, raw, raw] at h
  rcases h.2 with (⟨w, -, -, a⟩ | ⟨b, w, -⟩) | (⟨w, -, -, a⟩ | ⟨b, w, -⟩)
  · exact ⟨w, a⟩
  · simp [he, w] at b
  · rw [he]
    exact ⟨w, Fragment.internal_symm a⟩
  · simp [← he, w] at b

/-- All template edges occur at each white site. -/
public theorem inside_edge (he : home x = home y) (hc : white (home x) = true)
    (h : internal (locked arc (home x)) (mark x) (mark y)) : (output k arc).Adj x y := by
  have hw : white (home y) = true := he ▸ hc
  have hx := (valid x).2
  have hy := (valid y).2
  simp only [proper, hc, hw, ↓reduceIte] at hx hy
  have col := Fragment.internal_color hx hy h
  rw [output, adjacent, raw]
  refine ⟨?_, .inl (.inl ⟨hc, hw, he, h⟩)⟩
  intro e
  exact col (congrArg (Fragment.positive _) (congrArg mark e))

/-- For `k > 0`, different sites are linked exactly at the specified scaffold sockets. -/
public theorem across (hk : 0 < k) (hne : home x ≠ home y) : (output k arc).Adj x y ↔
    scaffold k (home x) (home y) ∧ mark x = port arc (home x) (home y) ∧
      mark y = port arc (home y) (home x) := by
  rw [output, adjacent, raw, raw]
  have ne : x ≠ y := fun e => hne (congrArg home e)
  have rev : scaffold k (home y) (home x) ↔ scaffold k (home x) (home y) :=
    ⟨scaffold_symm, scaffold_symm⟩
  have hx := (valid x).2
  have hy := (valid y).2
  have hue := fun h => scaffold_color hk (x := home x) (y := home y) h
  cases h₁ : white (home x) <;> cases h₂ : white (home y) <;>
    simp only [proper, port, h₁, h₂, rev, ↓reduceIte, Bool.false_eq_true] at hx hy hue ⊢ <;>
    grind

private def forbidden (arc : ℕ → ℕ → Bool) (s : Finset Site) (x y : Vertex k) : Prop :=
  home x ∈ s ∧ white (home x) = true ∧ locked arc (home x) = true ∧
    mark x = 9 ∧ home x ≠ home y

private def prune (k : ℕ) (arc : ℕ → ℕ → Bool) (s : Finset Site) : SimpleGraph (Vertex k) where
  Adj x y := (output k arc).Adj x y ∧ ¬forbidden arc s x y ∧ ¬forbidden arc s y x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem delete (hk : 0 < k) [Nontrivial (Vertex k)] (h : (output k arc).IsHamiltonian)
    (s : Finset Site) : (prune k arc s).IsHamiltonian := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply SimpleGraph.IsHamiltonian.mono _ h
    intro x y hxy
    exact ⟨hxy, by simp [forbidden], by simp [forbidden]⟩
  | @insert u s _ ih =>
    have old {x y : Vertex k} (h : ¬ forbidden arc s x y)
        (h' : forbidden arc (insert u s) x y) : home x = u ∧ white u = true ∧
        locked arc u = true ∧ mark x = 9 ∧ home x ≠ home y := by
      obtain ⟨m, h'⟩ := h'
      have he := (Finset.mem_insert.mp m).resolve_right fun ms => h ⟨ms, h'⟩
      exact ⟨he, by rw [← he]; exact h'⟩
    by_cases hex : ∃ x : Vertex k, home x = u ∧ white u = true ∧ locked arc u = true
    · obtain ⟨v, hv, hu, hl⟩ := hex
      have validu : belongs k u := hv ▸ (valid v).1
      obtain ⟨w, hw, hwc, hwne⟩ : ∃ w, belongs k w ∧ white w = true ∧ w ≠ u := by
        by_cases h₀ : u = (false, 0, 0)
        · exact ⟨(false, 0, 2), ⟨hk, by simp [Selector.width]⟩, rfl, by simp [h₀]⟩
        · exact ⟨(false, 0, 0), ⟨hk, by simp [Selector.width]⟩, rfl, Ne.symm h₀⟩
      let root := number hk w 2
      have hr : home root = w := (decode hk hw (p := 2) (by simp [proper, hwc])).1
      have cross {x a : Vertex k} (c : Crossing (prune k arc s).Adj (fun z => home z = u) x a) :
          scaffold k u (home x) ∧ mark a = port arc u (home x) ∧ mark x = port arc (home x) u := by
        have ne : home a ≠ home x := fun e => c.1 (e.symm.trans c.2.1)
        have raw := (across hk ne).mp c.2.2.1.symm
        rwa [c.2.1] at raw
      refine Fragment.remove_dormant (S := fun x => home x = u) (f := mark) ih ?_ ?_ ?_ ?_ ?_
        root (by change home root ≠ u; rwa [hr]) ?_ ?_
      · intro x y hx hy he
        exact ext hk (hx.trans hy.symm) he
      · intro p
        constructor
        · rintro ⟨x, hx, rfl⟩
          have a := (valid x).2
          simp only [proper, hx, hu, ↓reduceIte] at a
          exact a
        · intro hp
          have a := decode hk validu (p := p) (by simpa [proper, hu] using hp)
          exact ⟨_, a⟩
      · intro x y hx hy hxy
        have a := (within hxy.1 (hx.trans hy.symm)).2
        rw [hx, hl] at a
        exact a
      · intro x a c
        rw [(cross c).2.1, port, hu, hl]
        simp only [↓reduceIte, terminal]
        split_ifs <;> simp
      · intro x y a c d
        obtain ⟨sx, ma, mx⟩ := cross c
        obtain ⟨sy, ma', my⟩ := cross d
        have he := port_inj arc validu (valid x).1 (valid y).1 hu sx sy (ma.symm.trans ma')
        exact ext hk he (by rw [mx, my, he])
      · intro x hxy hx
        have ne : home root ≠ home x := by rwa [hr, hx]
        have c := scaffold_color hk ((across hk ne).mp hxy.1).1
        exact c (by rw [hr, hx, hu, hwc])
      · intro x y e hy hx
        refine ⟨e.1, fun h => ?_, fun h => ?_⟩
        · obtain ⟨he, -, -, hm, hn⟩ := old e.2.1 h
          exact hx (fun eq => hn (he.trans eq.symm)) he hm
        · obtain ⟨he, -, -, hm, hn⟩ := old e.2.2 h
          exact hy (fun eq => hn (he.trans eq.symm)) he hm
    · apply SimpleGraph.IsHamiltonian.mono _ ih
      intro x y e
      refine ⟨e.1, fun h => ?_, fun h => ?_⟩
      · obtain ⟨he, hw, hl, -⟩ := old e.2.1 h
        exact hex ⟨x, he, hw, hl⟩
      · obtain ⟨he, hw, hl, -⟩ := old e.2.2 h
        exact hex ⟨y, he, hw, hl⟩

private theorem routed {G : SimpleGraph (Vertex k)} [Nontrivial (Vertex k)]
    (h : G.IsHamiltonian) : ∃ e, Route (fun _ => True) G.Adj e := by
  obtain ⟨r⟩ := (inferInstance : Nonempty (Vertex k))
  obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle r
  have ht := hp.isHamiltonian_tail
  have hs : p.tail.support.head? = some p.snd := by
    rw [List.head?_eq_some_head p.tail.support_ne_nil, p.tail.head_support]
  have he : p.tail.support.getLast? = some r := by
    rw [List.getLast?_eq_some_getLast p.tail.support_ne_nil, p.tail.getLast_support]
  refine ⟨_, Route.of_list ⟨ht.isPath.support_nodup, fun x => iff_true_intro (ht.mem_support x)⟩
    hs (p.tail.isChain_adj_support.append (List.isChain_singleton _) ?_)⟩
  simp [he, p.adj_snd hp.isCycle.not_nil]

private theorem of_routed (hk : 0 < k) {G : SimpleGraph (Vertex k)} {e}
    (h : Route (fun _ => True) G.Adj e) : G.IsHamiltonian := by
  let a : Vertex k := ⟨0, by have := large hk; omega⟩
  obtain ⟨l, hl, hh, hc⟩ := h.listing (a := a) trivial
  obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.mp hh
  have hp : (p ++ [a]).Perm (a :: p) := List.perm_append_comm
  have hm (x) : x ∈ p ++ [a] := hp.mem_iff.mpr ((hl.2 x).mpr trivial)
  have len : Fintype.card (Vertex k) = (p ++ [a]).length := by
    have eq : (p ++ [a]).toFinset = Finset.univ := by
      ext x
      simpa only [List.mem_toFinset, Finset.mem_univ, iff_true] using hm x
    rw [← Finset.card_univ, ← eq, List.toFinset_card_of_nodup (hp.nodup_iff.mpr hl.1)]
  refine SimpleGraph.IsHamiltonian.of_cyclic_list G (a :: (p ++ [a])) (by simp) ?_
    (hc.imp fun _ _ h' => h.step h') (hp.nodup_iff.mpr hl.1) hm ?_
  · change a = ((a :: p) ++ [a]).getLast _
    simp
  · rw [Fintype.card_fin] at len
    simp only [List.length_cons, Nat.add_sub_cancel, ← len]
    exact (large hk).le

private def weight (arc : ℕ → ℕ → Bool) (x : Vertex k) : ℤ :=
  if white (home x) then if Fragment.positive (locked arc (home x)) (mark x) then 1 else -1
  else 1

private theorem contract (hk : 0 < k) (h : (output k arc).IsHamiltonian) :
    ∃ e, Route (belongs k) (active k arc) e := by
  classical
  let inst : Nontrivial (Vertex k) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]; have := large hk; omega)
  let s : Finset Site := Finset.univ.image (@home k)
  obtain ⟨e, route⟩ := routed (delete hk h s)
  refine ⟨_, route.contract home (weight arc) (fun x _ => (valid x).1) ?_ ?_ ?_⟩
  · intro u hu l hl
    cases hc : white u with
    | false =>
      have h₁ : Lists (proper u) [1] := by simp [Lists, proper, hc]
      rw [Route.fiber_sum hl (fiber hk hu h₁)]
      have hm := (decode hk hu ((h₁.2 1).mp (by simp))).1
      simp [weight, hm, hc]
    | true =>
      have h₁ : Lists (proper u) (List.range' 2 65) := by
        simpa only [proper, hc, ↓reduceIte, Fragment.inside, Lists] using Fragment.labels
      rw [Route.fiber_sum hl (fiber hk hu h₁), List.map_map, ← Fragment.surplus (locked arc u)]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      obtain ⟨hm, ht⟩ := decode hk hu ((h₁.2 _).mp hp)
      simp [weight, hm, ht, hc]
  · intro x y hxy he
    obtain ⟨hw, hed⟩ := within (route.step hxy).1 he
    have hx := (valid x).2
    have hy := (valid y).2
    simp only [proper, ← he, hw, ↓reduceIte] at hx hy
    have hcol := Fragment.internal_color hx hy hed
    simp only [weight, ← he, hw, ↓reduceIte]
    split_ifs <;> simp_all only [Bool.not_eq_true, ne_eq, eq_self, not_true_eq_false] <;> omega
  · intro x y hxy ne
    obtain ⟨adj, hx, hy⟩ := route.step hxy
    obtain ⟨hs, hmx, hmy⟩ := (across hk ne).mp adj
    have pos {z : Vertex k} {a} (hm : mark z = port arc (home z) a) : weight arc z = 1 := by
      unfold weight
      cases hw : white (home z) with
      | false => rfl
      | true => simp [hm, port, hw, (Fragment.terminal_mem _ (slot_lt _ _)).2]
    have act {z t : Vertex k} (hs : scaffold k (home z) (home t)) (hc : white (home z) = true)
        (hm : mark z = port arc (home z) (home t)) (hn : ¬ forbidden arc s z t)
        (he : home z ≠ home t) : active k arc (home z) (home t) := by
      apply (active_iff (valid z).1 (valid t).1 hs).mpr
      rintro ⟨hl, h₂⟩
      exact hn ⟨Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, hc, hl,
        by rw [hm, port, hc, hl, h₂]; rfl, he⟩
    refine ⟨pos hmx, pos hmy, ?_⟩
    cases hw : white (home x)
    · have col := scaffold_color hk hs
      have hwy : white (home y) = true := by rw [hw] at col; simpa using col
      exact active_symm (act (scaffold_symm hs) hwy hmy hy (Ne.symm ne))
    · exact act hs hw hmx hx ne

private theorem expand (hk : 2 ≤ k) {e} (h : Route (belongs k) (active k arc) e) :
    (output k arc).IsHamiltonian := by
  have hk' : 0 < k := by omega
  obtain ⟨prev, next, edges⟩ := h.functions
  let point (u v : Site) := number hk' u (port arc u v)
  have correct {u} (hu : belongs k u) (v) : home (point u v) = u ∧ mark (point u v) =
      port arc u v := decode hk' hu (port_proper _ _ _)
  have hne (u) (hu : belongs k u) : prev u ≠ next u := by
    intro eq
    have he := (edges u hu).1
    rw [eq] at he
    have sub (p : ℕ) (hp : p < 3) := h.two (edges u hu).2 he
      (show belongs k (false, 0, p) from ⟨hk', by change p < 6 * k + 3; omega⟩)
    have eq' (p : ℕ) (hp : p < 3) : p = u.2.2 ∨ p = (next u).2.2 :=
      (sub p hp).imp (congrArg (fun z : Site => z.2.2)) (congrArg (fun z : Site => z.2.2))
    have := eq' 0 (by decide)
    have := eq' 1 (by decide)
    have := eq' 2 (by decide)
    omega
  suffices ∃ g, Route (fun _ => True) (output k arc).Adj g from of_routed hk' this.choose_spec
  refine h.expand (a := (false, 0, 0)) ⟨hk', by simp [width]⟩ home (fun z _ => (valid z).1)
    (fun u => point u (prev u)) (fun u => point u (next u)) ?_ ?_
  · intro u hu
    cases col : white u with
    | false =>
      have list : Lists (proper u) [1] := by simp [Lists, proper, col]
      refine ⟨_, fiber hk' hu list, List.isChain_singleton _, ?_, ?_⟩ <;> simp [point, port, col]
    | true =>
      obtain ⟨hp, hn⟩ := edges u hu
      have ap := active_symm (h.step hp)
      have an := h.step hn
      have sp := active_scaffold ap
      have sn := active_scaffold an
      have hv := h.left hp
      have hw := h.right hn
      have diff : slot u (prev u) ≠ slot u (next u) := fun eq => hne u hu
        ((link_slot hu hv sp).symm.trans ((congrArg (link k u) eq).trans (link_slot hu hw sn)))
      obtain ⟨p, lp, cp, head, last⟩ := Fragment.passage (slot_lt _ _) (slot_lt _ _) diff
        ((active_iff hu hv sp).mp ap) ((active_iff hu hw sn).mp an)
      have full : Lists (proper u) p := by
        simpa only [Lists, proper, col, ↓reduceIte, Fragment.inside] using lp
      refine ⟨_, fiber hk' hu full, ?_, ?_, ?_⟩
      · rw [List.isChain_map]
        apply cp.imp_of_mem_imp
        intro i j hi hj hij
        obtain ⟨ei, mi⟩ := decode hk' hu ((full.2 _).mp hi)
        obtain ⟨ej, mj⟩ := decode hk' hu ((full.2 _).mp hj)
        apply inside_edge (ei.trans ej.symm) (by rwa [ei])
        rwa [ei, mi, mj]
      · simp [List.head?_map, head, point, port, col]
      · simp [List.getLast?_map, last, point, port, col]
  · intro u v he
    have s := active_scaffold (h.step he)
    have neq : u ≠ v := fun e => scaffold_color hk' s (congrArg white e)
    have p := correct (h.left he) v
    have q := correct (h.right he) u
    rw [h.out_eq (edges u (h.left he)).2 he, h.inc_eq (edges v (h.right he)).1 he]
    apply (across hk' (by rwa [p.1, q.1])).mpr
    rw [p.1, q.1]
    exact ⟨s, p.2, q.2⟩

/-- On at least two directed vertices the rendered graph is Hamiltonian if and only if
there is a directed spanning cycle. -/
public theorem tours (hk : 2 ≤ k) (arc : ℕ → ℕ → Bool) :
    circuit k arc ↔ HamiltonianCycleUndirectedFeasible (render k arc) := by
  rw [circuit_iff_active hk, HamiltonianCycleUndirectedFeasible]
  exact ⟨fun ⟨_, h⟩ => ⟨(large (k := k) (by omega)).le, expand hk h⟩,
    fun h => contract (by omega) h.2⟩

end Layout

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
