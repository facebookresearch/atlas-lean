/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TotalColoringDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# TOTAL COLORING is NP-hard

`MetaMathlibExt.Complexity.NPComplete.TotalColoring.satDec_polyManyOneRed_totalColoring`
composes SAT to 3-COLOR with a reduction to total four-colorability.

A copy of the complete bipartite graph on two and three vertices forces
the three edges leaving its degree-two vertices to share a color. Chains
of these gadgets carry one color per source vertex and one reference
color. A junction for each source edge sees the two endpoint colors and
the reference color, so they must be distinct.

Two polynomial-time loops emit the edge list. The endpoint labels use
framed coordinates, and the declared vertex count leaves unused labels
as isolated vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoring

open BitstringEncoding Cslib.Complexity.Karp

private def Compatible (a b x y t : Fin 4) : Prop :=
  x ≠ y ∧ ∃ p : Fin 4, p ≠ a ∧ p ≠ b ∧ p ≠ x ∧ p ≠ y ∧ t ≠ p ∧ t ≠ x ∧ t ≠ y

private instance instDecidableCompatible (a b x y t : Fin 4) :
    Decidable (Compatible a b x y t) := by unfold Compatible; infer_instance

private def Distinct (a b c d : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

private instance instDecidableDistinct (a b c d : Fin 4) :
    Decidable (Distinct a b c d) := by unfold Distinct; infer_instance

private theorem splitter :
    ∀ a b x₀ x₁ x₂ : Fin 4, Distinct a x₀ x₁ x₂ →
    ∀ y₀ y₁ y₂ : Fin 4, Distinct b y₀ y₁ y₂ →
    ∀ t₀ : Fin 4, Compatible a b x₀ y₀ t₀ →
    ∀ t₁ : Fin 4, Compatible a b x₁ y₁ t₁ →
    ∀ t₂ : Fin 4, Compatible a b x₂ y₂ t₂ →
    t₀ = t₁ ∧ t₁ = t₂ := by
  decide +kernel

private structure IsTotal {V : Type} (A : V → V → Prop) (cv : V → Fin 4)
    (ce : V → V → Fin 4) : Prop where
  vertex : ∀ {x y}, A x y → cv x ≠ cv y
  endpoint : ∀ {x y}, A x y → ce x y ≠ cv x
  symm : ∀ {x y}, A x y → ce x y = ce y x
  edge : ∀ {x y z}, A x y → A x z → ce x y = ce x z → y = z

private theorem total_iff {n : ℕ} {es : List (ℕ × ℕ)} :
    TotalColoringFeasible (n, es, 4) ↔
      ∃ cv ce, IsTotal (edgeGraph n es).Adj cv ce := by
  classical
  constructor
  · rintro ⟨cv, ce, he⟩
    let edge (u v : Fin n) (h : (edgeGraph n es).Adj u v) : (edgeGraph n es).edgeSet :=
      ⟨s(u, v), h⟩
    let c (u v : Fin n) := if h : (edgeGraph n es).Adj u v then ce (edge u v h) else 0
    have color {u v} (h : (edgeGraph n es).Adj u v) : c u v = ce (edge u v h) := dite_eq_left h
    refine ⟨cv, c, ⟨cv.valid, ?_, ?_, ?_⟩⟩
    · intro x y h
      rw [color h]
      exact he _ _ (by simp [edge])
    · intro x y h
      rw [color h, color h.symm]
      congr 1
      exact Subtype.ext Sym2.eq_swap
    · intro x y z h k hc
      rw [color h, color k] at hc
      by_contra! hn
      apply ce.valid _ hc
      exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun heq => hn (Sym2.congr_right.mp (congrArg Subtype.val heq)),
          x, by simp [edge], by simp [edge]⟩
  · rintro ⟨cv, ce, hc⟩
    let color : Sym2 (Fin n) → Fin 4 :=
      Sym2.lift ⟨fun x y => if (edgeGraph n es).Adj x y then ce x y else 0, by
        intro x y
        by_cases h : (edgeGraph n es).Adj x y
        · simp [h, h.symm, hc.symm h]
        · have hyx : ¬ (edgeGraph n es).Adj y x := fun h' => h h'.symm
          simp [h, hyx]⟩
    have onEdge {x y : Fin n} (h : (edgeGraph n es).Adj x y) :
        color s(x, y) = ce x y := ite_eq_left h
    have atVertex (e : (edgeGraph n es).edgeSet) (x : Fin n) (hx : x ∈ e.val) :
        ∃ y, ∃ h : (edgeGraph n es).Adj x y, e.val = s(x, y) ∧ color e.val = ce x y := by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ u v =>
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ⟨v, he, rfl, onEdge he⟩
        · exact ⟨u, he.symm, Sym2.eq_swap, (onEdge he).trans (hc.symm he)⟩
    refine ⟨SimpleGraph.Coloring.mk cv hc.vertex, SimpleGraph.Coloring.mk
      (fun e => color e.val) ?_, ?_⟩
    · intro e f hef heq
      obtain ⟨hne, x, hx, hy⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hef
      obtain ⟨y, hxy, h₁, h₂⟩ := atVertex e x hx
      obtain ⟨z, hxz, h₃, h₄⟩ := atVertex f x hy
      have hyz := hc.edge hxy hxz (h₂.symm.trans (heq.trans h₄))
      exact hne (Subtype.ext (h₁.trans (hyz ▸ h₃.symm)))
    · intro e x hx
      obtain ⟨y, hxy, -, he⟩ := atVertex e x hx
      change color e.val ≠ cv x
      rw [he]
      exact hc.endpoint hxy

private inductive Node
  | central (r j : ℕ) (a : Fin 2)
  | port (r j : ℕ) (p : Fin 3)
  | stub (r j : ℕ) (p : Fin 3)
  | join (j : ℕ)
  deriving DecidableEq

open Node

private def touches (es : List (ℕ × ℕ)) (r j : ℕ) : Bool :=
  match es[j]? with
  | none => false
  | some (u, v) => r == 0 || r == u + 1 || r == v + 1

private def socket (es : List (ℕ × ℕ)) (m r j : ℕ) : Fin 3 → Node
  | 0 => if j = 0 then stub r j 0 else port r (j - 1) 1
  | 1 => if j + 1 = m then stub r j 1 else port r (j + 1) 0
  | 2 => if touches es r j then join j else stub r j 2

private def cell (es : List (ℕ × ℕ)) (m r j : ℕ) : List (Node × Node) :=
  [(central r j 0, port r j 0), (central r j 0, port r j 1), (central r j 0, port r j 2),
   (central r j 1, port r j 0), (central r j 1, port r j 1), (central r j 1, port r j 2),
   (port r j 1, socket es m r j 1), (port r j 2, socket es m r j 2)] ++
    (if j = 0 then [(port r j 0, stub r j 0)] else [])

private def network (es : List (ℕ × ℕ)) (n m : ℕ) : List (Node × Node) :=
  (List.range n).flatMap fun r => (List.range m).flatMap fun j => cell es m r j

private def Adj (es : List (ℕ × ℕ)) (n m : ℕ) (x y : Node) : Prop :=
  (x, y) ∈ network es n m ∨ (y, x) ∈ network es n m

private theorem arc_iff {es : List (ℕ × ℕ)} {n m : ℕ} {x y : Node} :
    (x, y) ∈ network es n m ↔
      ∃ r < n, ∃ j < m, (x, y) ∈ cell es m r j := by
  simp [network, List.mem_flatMap]

private theorem cell_edges {es : List (ℕ × ℕ)} {m r j : ℕ} {e : Node × Node} :
    e ∈ cell es m r j ↔
      (∃ a : Fin 2, ∃ p : Fin 3, e = (central r j a, port r j p)) ∨
      e = (port r j 1, socket es m r j 1) ∨ e = (port r j 2, socket es m r j 2) ∨
      (j = 0 ∧ e = (port r j 0, stub r j 0)) := by
  have two (P : Fin 2 → Prop) : (∃ a, P a) ↔ P 0 ∨ P 1 := by
    constructor
    · rintro ⟨a, ha⟩
      fin_cases a
      · exact Or.inl ha
      · exact Or.inr ha
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  have three (P : Fin 3 → Prop) : (∃ a, P a) ↔ P 0 ∨ P 1 ∨ P 2 := by
    constructor
    · rintro ⟨a, ha⟩
      fin_cases a
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ha)
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  rw [two]
  by_cases hj : j = 0 <;> simp [cell, hj, three, or_assoc]

-- Every listed edge goes up in rank, including the link from a right port to a left port.
private def rank : Node → ℕ
  | central .. => 0
  | port _ _ p => if p = 1 then 1 else 2
  | stub .. | join .. => 3

private theorem arc_rank {es : List (ℕ × ℕ)} {n m : ℕ} {x y : Node}
    (h : (x, y) ∈ network es n m) : rank x < rank y := by
  obtain ⟨r, _, j, _, h⟩ := arc_iff.mp h
  rcases cell_edges.mp h with ⟨a, p, h⟩ | h | h | ⟨_, h⟩
  · cases h
    fin_cases p <;> simp [rank]
  · cases h
    by_cases hj : j + 1 = m <;> simp [socket, hj, rank]
  · cases h
    by_cases hj : touches es r j <;> simp [socket, hj, rank]
  · cases h
    simp [rank]

private theorem adjacent_symm {es : List (ℕ × ℕ)} {n m : ℕ} {x y : Node} :
    Adj es n m x y → Adj es n m y x := Or.symm

private theorem central_edges {es : List (ℕ × ℕ)} {n m r j : ℕ} (hr : r < n) (hj : j < m)
    (a : Fin 2) (p : Fin 3) : Adj es n m (central r j a) (port r j p) :=
  Or.inl (arc_iff.mpr ⟨r, hr, j, hj, cell_edges.mpr (Or.inl ⟨a, p, rfl⟩)⟩)

private theorem port_edges {es : List (ℕ × ℕ)} {n m r j : ℕ} (hr : r < n) (hj : j < m)
    (p : Fin 3) : Adj es n m (port r j p) (socket es m r j p) := by
  fin_cases p
  · by_cases h : j = 0
    · exact Or.inl (arc_iff.mpr ⟨r, hr, j, hj, cell_edges.mpr
        (Or.inr (Or.inr (Or.inr ⟨h, by simp [socket, h]⟩)))⟩)
    · apply Or.inr
      refine arc_iff.mpr ⟨r, hr, j - 1, by omega, cell_edges.mpr (Or.inr (Or.inl ?_))⟩
      have hs : j - 1 + 1 = j := by omega
      simp [socket, h, hs, Nat.ne_of_lt hj]
  · exact Or.inl (arc_iff.mpr ⟨r, hr, j, hj, cell_edges.mpr (Or.inr (Or.inl rfl))⟩)
  · exact Or.inl (arc_iff.mpr ⟨r, hr, j, hj, cell_edges.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩)

private theorem socket_ne_central {es : List (ℕ × ℕ)} {m r j r' j' : ℕ} {p : Fin 3} {a : Fin 2} :
    socket es m r j p ≠ central r' j' a := by
  fin_cases p <;> simp only [socket] <;> split <;> simp

private theorem fan {es : List (ℕ × ℕ)} {n m r j : ℕ} {cv : Node → Fin 4} {ce : Node → Node → Fin 4}
    (h : IsTotal (Adj es n m) cv ce) (hr : r < n) (hj : j < m) :
    ce (port r j 0) (socket es m r j 0) = ce (port r j 1) (socket es m r j 1) ∧
    ce (port r j 1) (socket es m r j 1) = ce (port r j 2) (socket es m r j 2) := by
  let x (a : Fin 2) (p : Fin 3) := ce (central r j a) (port r j p)
  have edge₁ (a p) := central_edges (es := es) hr hj a p
  have edge₂ (a p) := adjacent_symm (edge₁ a p)
  have distinct (a : Fin 2) : Distinct (cv (central r j a)) (x a 0) (x a 1) (x a 2) := by
    have hd (p q : Fin 3) (hpq : p ≠ q) : x a p ≠ x a q := by
      intro he
      exact hpq (Node.port.inj (h.edge (edge₁ a p) (edge₁ a q) he)).2.2
    exact ⟨(h.endpoint (edge₁ a 0)).symm, (h.endpoint (edge₁ a 1)).symm,
      (h.endpoint (edge₁ a 2)).symm, hd 0 1 (by decide), hd 0 2 (by decide), hd 1 2 (by decide)⟩
  have compat (p : Fin 3) : Compatible (cv (central r j 0)) (cv (central r j 1))
      (x 0 p) (x 1 p) (ce (port r j p) (socket es m r j p)) := by
    have hp := port_edges (es := es) hr hj p
    have hx (a : Fin 2) : ce (port r j p) (central r j a) = x a p := h.symm (edge₂ a p)
    have different (a : Fin 2) : socket es m r j p ≠ central r j a := socket_ne_central
    refine ⟨?_, cv (port r j p), h.vertex (edge₂ 0 p), h.vertex (edge₂ 1 p),
      ?_, ?_, h.endpoint hp, ?_, ?_⟩
    · rw [← hx 0, ← hx 1]
      intro he
      have ht := (Node.central.inj (h.edge (edge₂ 0 p) (edge₂ 1 p) he)).2.2
      exact (by decide : (0 : Fin 2) ≠ 1) ht
    · rw [← hx 0]; exact (h.endpoint (edge₂ 0 p)).symm
    · rw [← hx 1]; exact (h.endpoint (edge₂ 1 p)).symm
    · rw [← hx 0]; exact fun he => different 0 (h.edge hp (edge₂ 0 p) he)
    · rw [← hx 1]; exact fun he => different 1 (h.edge hp (edge₂ 1 p) he)
  exact splitter _ _ _ _ _ (distinct 0) _ _ _ (distinct 1)
    _ (compat 0) _ (compat 1) _ (compat 2)

private def rowColor {es : List (ℕ × ℕ)} {m : ℕ} (ce : Node → Node → Fin 4) (r : ℕ) : Fin 4 :=
  ce (port r 0 1) (socket es m r 0 1)

private theorem row_color {es : List (ℕ × ℕ)} {n m r : ℕ} {cv : Node → Fin 4}
    {ce : Node → Node → Fin 4} (h : IsTotal (Adj es n m) cv ce) (hr : r < n) :
    ∀ j < m, ce (port r j 1) (socket es m r j 1) = rowColor (es := es) (m := m) ce r := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hprev : j < m := by omega
    have hwire := h.symm (port_edges (es := es) hr hprev 1)
    have hnext : socket es m r j 1 = port r (j + 1) 0 := by
      simp [socket, Nat.ne_of_lt hj]
    rw [hnext] at hwire
    have hs : socket es m r (j + 1) 0 = port r j 1 := by simp [socket]
    calc
      _ = ce (port r (j + 1) 0) (socket es m r (j + 1) 0) := (fan h hr hj).1.symm
      _ = ce (port r j 1) (socket es m r j 1) := by rw [hs, ← hwire, hnext]
      _ = _ := ih hprev

private theorem touches_eq {es : List (ℕ × ℕ)} {r j u v : ℕ} (h : es[j]? = some (u, v)) :
    touches es r j = true ↔ r = 0 ∨ r = u + 1 ∨ r = v + 1 := by
  simp [touches, h, or_assoc]

private theorem constraint_colors {es : List (ℕ × ℕ)} {n m j u v : ℕ} {cv : Node → Fin 4}
    {ce : Node → Node → Fin 4} (h : IsTotal (Adj es n m) cv ce)
    (hm : j < m) (hn : 0 < n) (hu : u + 1 < n) (hv : v + 1 < n) (hne : u ≠ v)
    (he : es[j]? = some (u, v)) :
    Distinct (cv (join j)) (rowColor (es := es) (m := m) ce 0)
      (rowColor (es := es) (m := m) ce (u + 1)) (rowColor (es := es) (m := m) ce (v + 1)) := by
  let Adjacent := Adj es n m
  have link (r : ℕ) (hr : r < n) (ht : r = 0 ∨ r = u + 1 ∨ r = v + 1) :
      Adjacent (join j) (port r j 2) := by
    have hs : socket es m r j 2 = join j := by simp [socket, (touches_eq he).2 ht]
    rw [← hs]
    exact adjacent_symm (port_edges hr hm 2)
  have eq (r : ℕ) (hr : r < n) (ht : r = 0 ∨ r = u + 1 ∨ r = v + 1) :
      ce (join j) (port r j 2) = rowColor (es := es) (m := m) ce r := by
    have hs : socket es m r j 2 = join j := by simp [socket, (touches_eq he).2 ht]
    exact (h.symm (link r hr ht)).trans
      ((congrArg (ce (port r j 2)) hs.symm).trans
        ((fan h hr hm).2.symm.trans (row_color h hr j hm)))
  have h₀ := link 0 hn (Or.inl rfl)
  have h₁ := link (u + 1) hu (Or.inr (Or.inl rfl))
  have h₂ := link (v + 1) hv (Or.inr (Or.inr rfl))
  rw [← eq 0 hn (Or.inl rfl), ← eq (u + 1) hu (Or.inr (Or.inl rfl)),
    ← eq (v + 1) hv (Or.inr (Or.inr rfl))]
  exact ⟨(h.endpoint h₀).symm, (h.endpoint h₁).symm, (h.endpoint h₂).symm,
    fun heq => by have := (Node.port.inj (h.edge h₀ h₁ heq)).1; omega,
    fun heq => by have := (Node.port.inj (h.edge h₀ h₂ heq)).1; omega,
    fun heq => by
      have := (Node.port.inj (h.edge h₁ h₂ heq)).1; omega⟩

private inductive Step (es : List (ℕ × ℕ)) (n m : ℕ) : Node → Node → Prop
  | inside {r j} (hr : r < n) (hj : j < m) (a : Fin 2) (p : Fin 3) :
      Step es n m (central r j a) (port r j p)
  | outside {r j} (hr : r < n) (hj : j < m) (p : Fin 3) :
      Step es n m (port r j p) (socket es m r j p)

private theorem adj_steps {es : List (ℕ × ℕ)} {n m : ℕ} {x y : Node} (h : Adj es n m x y) :
    Step es n m x y ∨ Step es n m y x := by
  have direction {z w} (h : (z, w) ∈ network es n m) : Step es n m z w := by
    obtain ⟨r, hr, j, hj, hc⟩ := arc_iff.mp h
    rcases cell_edges.mp hc with ⟨a, p, h⟩ | h | h | ⟨h₀, h⟩
    · cases h
      exact .inside hr hj a p
    · cases h
      exact .outside hr hj 1
    · cases h
      exact .outside hr hj 2
    · cases h
      simpa [socket, h₀] using Step.outside (es := es) hr hj 0
  exact h.imp direction direction

private theorem socket_return {es : List (ℕ × ℕ)} {m r j r' j' : ℕ} {p p' : Fin 3}
    (hj : j < m) (h : socket es m r j p = port r' j' p') :
    socket es m r' j' p' = port r j p := by
  fin_cases p
  · by_cases h₀ : j = 0
    · simp [socket, h₀] at h
    · have e : port r (j - 1) 1 = port r' j' p' := by simpa [socket, h₀] using h
      obtain ⟨rfl, rfl, rfl⟩ := Node.port.inj e
      have hp : j - 1 + 1 = j := by omega
      simp [socket, hp, Nat.ne_of_lt hj]
  · by_cases hm : j + 1 = m
    · simp [socket, hm] at h
    · have e : port r (j + 1) 0 = port r' j' p' := by simpa [socket, hm] using h
      obtain ⟨rfl, rfl, rfl⟩ := Node.port.inj e
      simp [socket]
  · by_cases h₂ : touches es r j <;> simp [socket, h₂] at h

private theorem socket_to_stub {es : List (ℕ × ℕ)} {m r j r' j' : ℕ} {p p' : Fin 3}
    (h : socket es m r j p = stub r' j' p') : port r j p = port r' j' p' := by
  have lift {a b c d : ℕ} {u v : Fin 3} (he : stub a b u = stub c d v) :
      port a b u = port c d v := by
    obtain ⟨rfl, rfl, rfl⟩ := Node.stub.inj he
    rfl
  fin_cases p <;> simp only [socket] at h <;> split at h <;>
    first | exact lift h | cases h

private theorem socket_to_join {es : List (ℕ × ℕ)} {m r j j' : ℕ} {p : Fin 3}
    (h : socket es m r j p = join j') : j = j' ∧ p = 2 ∧ touches es r j = true := by
  fin_cases p <;> simp only [socket] at h <;> split at h <;> simp_all

private theorem adj_central {es : List (ℕ × ℕ)} {n m r j : ℕ} {a : Fin 2} {y : Node}
    (h : Adj es n m (central r j a) y) : ∃ p, y = port r j p := by
  rcases adj_steps h with h | h
  · cases h with | inside _ _ _ p => exact ⟨p, rfl⟩
  · generalize hx : central r j a = x at h
    cases h with
    | inside _ _ _ _ => cases hx
    | outside _ _ p => exact (socket_ne_central (p := p) hx.symm).elim

private theorem adj_port {es : List (ℕ × ℕ)} {n m r j : ℕ} {p : Fin 3} {y : Node}
    (h : Adj es n m (port r j p) y) :
    (∃ a, y = central r j a) ∨ y = socket es m r j p := by
  rcases adj_steps h with h | h
  · cases h with | outside _ _ _ => exact Or.inr rfl
  · generalize hx : port r j p = x at h
    cases h with
    | inside _ _ a q =>
      obtain ⟨rfl, rfl, rfl⟩ := Node.port.inj hx
      exact Or.inl ⟨a, rfl⟩
    | outside _ hj q =>
      exact Or.inr (socket_return hj hx.symm).symm

private theorem adj_stub {es : List (ℕ × ℕ)} {n m r j : ℕ} {p : Fin 3} {y : Node}
    (h : Adj es n m (stub r j p) y) : y = port r j p := by
  rcases adj_steps h with h | h
  · cases h
  · generalize hx : stub r j p = x at h
    cases h with
    | inside _ _ _ _ => cases hx
    | outside _ _ _ => exact socket_to_stub hx.symm

private theorem adj_join {es : List (ℕ × ℕ)} {n m j : ℕ} {y : Node}
    (h : Adj es n m (join j) y) :
    ∃ r, touches es r j = true ∧ y = port r j 2 := by
  rcases adj_steps h with h | h
  · cases h
  · generalize hx : join j = x at h
    cases h with
    | inside _ _ _ _ => cases hx
    | outside _ _ _ =>
      obtain ⟨rfl, rfl, ht⟩ := socket_to_join hx.symm
      exact ⟨_, ht, rfl⟩

-- Port zero always uses the same offset within a row. Port two avoids the junction color.
private def palette (s t : Fin 4) : Fin 3 → Fin 4
  | 0 => s + 1
  | 1 => if s + 2 = t then s + 2 else s + 3
  | 2 => if s + 2 = t then s + 3 else s + 2

private theorem palette_ne (s t : Fin 4) (p : Fin 3) : palette s t p ≠ s := by
  revert s t p
  decide +kernel

private theorem palette_injective (s t : Fin 4) : Function.Injective (palette s t) := by
  revert s t
  decide +kernel

private theorem palette_port : ∀ s t : Fin 4, palette s t 2 ≠ t := by
  decide +kernel

private def offset (a : Fin 2) : Fin 3 := ⟨a.val + 1, by omega⟩

private theorem offset_ne_zero (a : Fin 2) : offset a ≠ 0 := by
  fin_cases a <;> decide

private theorem offset_injective : Function.Injective offset := by
  decide

private def paint (f g : ℕ → Fin 4) : Node → Fin 4
  | central r _ _ => f r
  | port r j p => palette (f r) (g j) p
  | stub r j p => palette (f r) (g j) (p + 1)
  | join j => g j

private def tint (f g : ℕ → Fin 4) : Node → Node → Fin 4
  | central r j a, port _ _ p | port _ _ p, central r j a =>
      palette (f r) (g j) (p + offset a)
  | port r _ _, _ | _, port r _ _ => f r
  | _, _ => 0

private theorem outside_paint {es : List (ℕ × ℕ)} {m r j : ℕ} {f g : ℕ → Fin 4}
    (h : ∀ j u v, es[j]? = some (u, v) → Distinct (g j) (f 0) (f (u + 1)) (f (v + 1)))
    (p : Fin 3) :
    tint f g (port r j p) (socket es m r j p) = f r ∧
    tint f g (socket es m r j p) (port r j p) = f r ∧
    paint f g (port r j p) ≠ paint f g (socket es m r j p) ∧
    f r ≠ paint f g (socket es m r j p) := by
  have stubbed (p : Fin 3) : paint f g (port r j p) ≠ paint f g (stub r j p) :=
    fun he => (by decide : (1 : Fin 3) ≠ 0)
      (add_left_cancel ((palette_injective _ _ he).symm.trans (add_zero _).symm))
  fin_cases p
  · by_cases hj : j = 0
    · exact ⟨by simp [socket, hj, tint], by simp [socket, hj, tint],
        by simpa [socket, hj] using stubbed 0,
        by simpa [socket, hj, paint] using (palette_ne (f r) (g j) (0 + 1)).symm⟩
    · simp only [socket, hj, ite_false, tint, paint]
      exact ⟨True.intro, True.intro, by
        change f r + 1 ≠ palette (f r) (g (j - 1)) 1
        exact fun he => (by decide : (0 : Fin 3) ≠ 1) (palette_injective _ _ he),
        (palette_ne _ _ _).symm⟩
  · by_cases hj : j + 1 = m
    · exact ⟨by simp [socket, hj, tint], by simp [socket, hj, tint],
        by simpa [socket, hj] using stubbed 1,
        by simpa [socket, hj, paint] using (palette_ne (f r) (g j) (1 + 1)).symm⟩
    · simp only [socket, hj, ite_false, tint, paint]
      exact ⟨True.intro, True.intro, by
        change palette (f r) (g j) 1 ≠ f r + 1
        exact fun he => (by decide : (1 : Fin 3) ≠ 0) (palette_injective _ _ he),
        (palette_ne _ _ _).symm⟩
  · by_cases ht : touches es r j
    · simp only [socket, ht, ite_true, tint, paint]
      refine ⟨True.intro, True.intro, palette_port _ _, ?_⟩
      cases he : es[j]? with
      | none => simp [touches, he] at ht
      | some e =>
        obtain ⟨u, v⟩ := e
        rcases (touches_eq he).mp ht with rfl | rfl | rfl
        · exact (h j u v he).1.symm
        · exact (h j u v he).2.1.symm
        · exact (h j u v he).2.2.1.symm
    · exact ⟨by simp [socket, ht, tint], by simp [socket, ht, tint],
        by simpa [socket, ht] using stubbed 2,
        by simpa [socket, ht, paint] using (palette_ne (f r) (g j) (2 + 1)).symm⟩

private theorem total_paint {es : List (ℕ × ℕ)} {n m : ℕ} {f g : ℕ → Fin 4}
    (h : ∀ j u v, es[j]? = some (u, v) → Distinct (g j) (f 0) (f (u + 1)) (f (v + 1))) :
    IsTotal (Adj es n m) (paint f g) (tint f g) := by
  have onStep {x y} (hs : Step es n m x y) :
      paint f g x ≠ paint f g y ∧ tint f g x y = tint f g y x ∧
      tint f g x y ≠ paint f g x ∧ tint f g y x ≠ paint f g y := by
    cases hs with
    | inside hr hj a p =>
      exact ⟨(palette_ne _ _ _).symm, rfl, palette_ne _ _ _,
        fun he => offset_ne_zero a
          (add_left_cancel ((palette_injective _ _ he).trans (add_zero p).symm))⟩
    | outside hr hj p =>
      obtain ⟨hxy, hyx, hv, he⟩ := outside_paint (m := m) h p
      exact ⟨hv, hxy.trans hyx.symm, hxy.symm ▸ (palette_ne _ _ _).symm, hyx.symm ▸ he⟩
  refine ⟨fun hxy => (adj_steps hxy).elim (fun t => (onStep t).1)
    (fun t => (onStep t).1.symm), fun hxy => (adj_steps hxy).elim
    (fun t => (onStep t).2.2.1) (fun t => (onStep t).2.2.2),
    fun hxy => (adj_steps hxy).elim (fun t => (onStep t).2.1)
      (fun t => (onStep t).2.1.symm), ?_⟩
  intro x y z hy hz he
  cases x with
  | central r j a =>
    obtain ⟨p, rfl⟩ := adj_central hy
    obtain ⟨q, rfl⟩ := adj_central hz
    exact congrArg (port r j) (add_right_cancel (palette_injective _ _ he))
  | port r j p =>
    rcases adj_port hy with ⟨a, rfl⟩ | rfl <;>
      rcases adj_port hz with ⟨b, rfl⟩ | rfl
    · exact congrArg (central r j) (offset_injective (add_left_cancel (palette_injective _ _ he)))
    · rw [(outside_paint h p).1] at he
      exact (palette_ne _ _ _ he).elim
    · rw [(outside_paint h p).1] at he
      exact (palette_ne _ _ _ he.symm).elim
    · rfl
  | stub r j p => exact (adj_stub hy).trans (adj_stub hz).symm
  | join j =>
    obtain ⟨r, hr, rfl⟩ := adj_join hy
    obtain ⟨s, hs, rfl⟩ := adj_join hz
    change f r = f s at he
    cases hj : es[j]? with
    | none => simp [touches, hj] at hr
    | some e =>
      obtain ⟨u, v⟩ := e
      obtain ⟨-, -, -, h01, h02, h12⟩ := h j u v hj
      rcases (touches_eq hj).mp hr with rfl | rfl | rfl <;>
        rcases (touches_eq hj).mp hs with rfl | rfl | rfl <;>
        first | rfl | contradiction | exact absurd he.symm (by assumption)

private def project (ref c : Fin 4) : Fin 3 := ⟨(c - ref).val - 1, by omega⟩

private theorem project_inj :
    ∀ ref a b : Fin 4, a ≠ ref → b ≠ ref → project ref a = project ref b → a = b := by
  decide +kernel

private theorem spare : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b →
    Distinct (2 - a - b) 0 a b := by
  decide +kernel

private def signal (c : ℕ → Fin 3) : ℕ → Fin 4
  | 0 => 0
  | u + 1 => ⟨(c u).val + 1, by omega⟩

private def sink (es : List (ℕ × ℕ)) (f : ℕ → Fin 4) (j : ℕ) : Fin 4 :=
  match es[j]? with
  | none => 0
  | some (u, v) => 2 - f (u + 1) - f (v + 1)

private theorem network_iff {es : List (ℕ × ℕ)} {n m : ℕ}
    (hn : 0 < n) (hm : es.length ≤ m)
    (hb : ∀ e ∈ es, e.1 + 1 < n ∧ e.2 + 1 < n ∧ e.1 ≠ e.2) :
    (∃ cv ce, IsTotal (Adj es n m) cv ce) ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨cv, ce, h⟩
    let f := rowColor (es := es) (m := m) ce
    refine ⟨fun u => project (f 0) (f (u + 1)), fun e he heq => ?_⟩
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv, huv⟩ := hb (u, v) he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    have hjm : j < m := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).choose hm
    obtain ⟨-, -, -, h₁, h₂, h₃⟩ := constraint_colors h hjm hn hu hv huv hj
    exact h₃ (project_inj (f 0) _ _ h₁.symm h₂.symm heq)
  · rintro ⟨c, hc⟩
    refine ⟨paint (signal c) (sink es (signal c)), tint (signal c) (sink es (signal c)),
      total_paint fun j u v he => ?_⟩
    rw [sink, he]
    apply spare
    · intro h
      have h' := congrArg Fin.val h
      change (c u).val + 1 = 0 at h'
      omega
    · intro h
      have h' := congrArg Fin.val h
      change (c v).val + 1 = 0 at h'
      omega
    · intro h
      have h' := congrArg Fin.val h
      change (c u).val + 1 = (c v).val + 1 at h'
      have hne : c u ≠ c v := hc (u, v) (List.mem_iff_getElem?.mpr ⟨j, he⟩)
      exact hne (Fin.ext (by omega))

/-! ### Encoding the graph -/

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private def Node.row : Node → ℕ
  | central r _ _ | port r _ _ | stub r _ _ => r
  | join _ => 0

private def Node.col : Node → ℕ
  | central _ j _ | port _ j _ | stub _ j _ | join j => j

private def Node.tag : Node → ℕ
  | central _ _ a => a.val
  | port _ _ p => 2 + p.val
  | stub _ _ p => 5 + p.val
  | join _ => 8

private theorem tag_bound (x : Node) : x.tag < 9 := by
  cases x <;> simp only [Node.tag] <;> omega

private theorem coordinates {x y : Node} (hr : x.row = y.row) (hc : x.col = y.col)
    (ht : x.tag = y.tag) : x = y := by
  cases x <;> cases y <;>
    simp only [Node.row, Node.col, Node.tag, Node.central.injEq, Node.port.injEq,
      Node.stub.injEq, Node.join.injEq, Fin.ext_iff] at * <;> omega

private theorem cell_source {es : List (ℕ × ℕ)} {m r j : ℕ} {e : Node × Node}
    (h : e ∈ cell es m r j) : e.1.row = r ∧ e.1.col = j := by
  rcases cell_edges.mp h with ⟨a, p, rfl⟩ | rfl | rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩

private theorem cell_nodup (es : List (ℕ × ℕ)) (m r j : ℕ) : (cell es m r j).Nodup := by
  by_cases hj : j = 0 <;> simp [cell, hj]

private theorem network_nodup (es : List (ℕ × ℕ)) (n m : ℕ) : (network es n m).Nodup := by
  unfold network
  refine List.nodup_flatMap.mpr ⟨fun r _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun j _ => cell_nodup es m r j, ?_⟩
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    apply List.disjoint_left.mpr
    intro e he₁ he₂
    have hp := (cell_source he₁).2.symm.trans (cell_source he₂).2
    simp at hp
    omega
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    apply List.disjoint_left.mpr
    intro e he₁ he₂
    obtain ⟨_, _, h₁⟩ := List.mem_flatMap.mp he₁
    obtain ⟨_, _, h₂⟩ := List.mem_flatMap.mp he₂
    have hp := (cell_source h₁).1.symm.trans (cell_source h₂).1
    simp at hp
    omega

private theorem adjacent_bounds {es : List (ℕ × ℕ)} {n m : ℕ} {x y : Node}
    (h : Adj es n m x y) : (x.row < n ∧ x.col < m) ∧ (y.row < n ∧ y.col < m) := by
  have bounds {z w} (hs : Step es n m z w) :
      (z.row < n ∧ z.col < m) ∧ (w.row < n ∧ w.col < m) := by
    cases hs with
    | inside hr hj a p => exact ⟨⟨hr, hj⟩, hr, hj⟩
    | outside hr hj p =>
      refine ⟨⟨hr, hj⟩, ?_⟩
      fin_cases p <;> simp only [socket] <;> split <;>
        simp only [Node.row, Node.col] <;> omega
  exact (adj_steps h).elim bounds fun hs => (bounds hs).symm

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)

private def label (x : Node) : Bits :=
  delimit (List.replicate x.row false) ++
    (delimit (List.replicate x.col false) ++ (List.replicate x.tag false ++ [true]))

private def code (x : Node) : ℕ := TM2Recursive.bitsVal (label x)

private theorem bitEncode_code (x : Node) : bitEncode (code x) = label x :=
  EmitSS.encodeNat_bitsVal _ (by simp [label])

private theorem code_injective : Function.Injective code := by
  intro x y hxy
  have h : label x = label y := by rw [← bitEncode_code, ← bitEncode_code, hxy]
  apply coordinates
  · simpa [label] using congrArg (fun w => (firstFrame w).length) h
  · simpa [label] using congrArg (fun w => (firstFrame (afterFrame w)).length) h
  · simpa [label] using congrArg (fun w => (afterFrame (afterFrame w)).length) h

private def count (n m : ℕ) : ℕ := 2 ^ (2 * n + 2 * m + 11)

private theorem code_bound {n m : ℕ} {x : Node} (hr : x.row < n) (hc : x.col < m) :
    code x < count n m := by
  have ht := tag_bound x
  rw [count, ← Nat.size_le, ← BinaryNatEncoding.length_bitEncode, bitEncode_code]
  simp only [label, List.length_append, length_delimit, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private def target (es : List (ℕ × ℕ)) (n m : ℕ) : TotalColoringInstance :=
  (count n m, (network es n m).map (Prod.map code code), 4)

private theorem target_wellFormed (es : List (ℕ × ℕ)) (n m : ℕ) :
    WellFormed (target es n m) := by
  refine ⟨⟨(network_nodup es n m).map ?_, ?_⟩, by change 0 < 4; decide⟩
  · intro x y h
    exact Prod.ext (code_injective (congrArg Prod.fst h)) (code_injective (congrArg Prod.snd h))
  · intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩ := adjacent_bounds (Or.inl hxy)
    have hr := arc_rank hxy
    refine ⟨code_bound hx₁ hx₂, code_bound hy₁ hy₂, fun h => ?_, fun h => ?_⟩
    · cases code_injective h
      exact (lt_irrefl _ hr).elim
    · obtain ⟨⟨z, w⟩, hzw, h⟩ := List.mem_map.mp h
      have hz : z = y := code_injective (congrArg Prod.fst h)
      have hw : w = x := code_injective (congrArg Prod.snd h)
      exact (not_lt_of_ge hr.le) (hz ▸ hw ▸ arc_rank hzw)

private theorem encoded_iff {es : List (ℕ × ℕ)} {n m : ℕ} :
    TotalColoringFeasible (target es n m) ↔ ∃ cv ce, IsTotal (Adj es n m) cv ce := by
  classical
  let G := edgeGraph (count n m) ((network es n m).map (Prod.map code code))
  change TotalColoringFeasible (count n m, (network es n m).map (Prod.map code code), 4) ↔ _
  rw [total_iff]
  let idx (x : Node) : Fin (count n m) :=
    if hx : code x < count n m then ⟨code x, hx⟩ else ⟨0, by unfold count; positivity⟩
  have val_idx {x : Node} (h : x.row < n ∧ x.col < m) : (idx x).val = code x := by
    simp [idx, code_bound h.1 h.2]
  have link {x y} (h : Adj es n m x y) : G.Adj (idx x) (idx y) := by
    obtain ⟨hx, hy⟩ := adjacent_bounds h
    change idx x ≠ idx y ∧
      (((idx x).val, (idx y).val) ∈ (network es n m).map (Prod.map code code) ∨
      ((idx y).val, (idx x).val) ∈ (network es n m).map (Prod.map code code))
    rw [val_idx hx, val_idx hy]
    refine ⟨fun he => ?_, Or.imp (fun ha => List.mem_map.mpr ⟨(x, y), ha, rfl⟩)
      (fun ha => List.mem_map.mpr ⟨(y, x), ha, rfl⟩) h⟩
    have he' := code_injective ((val_idx hx).symm.trans ((congrArg Fin.val he).trans (val_idx hy)))
    subst y
    exact (lt_irrefl _) (arc_rank (h.elim id id))
  let instNonemptyNode : Nonempty Node := ⟨join 0⟩
  let read (x : Fin (count n m)) := Function.invFun code x.val
  have undo (x : Node) : Function.invFun code (code x) = x :=
    Function.leftInverse_invFun code_injective x
  have lift {x y : Fin (count n m)} (h : G.Adj x y) :
      Adj es n m (read x) (read y) ∧ code (read x) = x.val ∧ code (read y) = y.val := by
    have one {u v : Fin (count n m)} (hu :
        (u.val, v.val) ∈ (network es n m).map (Prod.map code code)) :
        (read u, read v) ∈ network es n m ∧ code (read u) = u.val ∧ code (read v) = v.val := by
      obtain ⟨⟨a, b⟩, hab, he⟩ := List.mem_map.mp hu
      have ea : code a = u.val := congrArg Prod.fst he
      have eb : code b = v.val := congrArg Prod.snd he
      have hra : read u = a := (congrArg (Function.invFun code) ea).symm.trans (undo a)
      have hrb : read v = b := (congrArg (Function.invFun code) eb).symm.trans (undo b)
      rw [hra, hrb]
      exact ⟨hab, ea, eb⟩
    change x ≠ y ∧
      ((x.val, y.val) ∈ (network es n m).map (Prod.map code code) ∨
      (y.val, x.val) ∈ (network es n m).map (Prod.map code code)) at h
    rcases h.2 with hxy | hyx
    · obtain ⟨hxy, hx, hy⟩ := one hxy
      exact ⟨Or.inl hxy, hx, hy⟩
    · obtain ⟨hyx, hy, hx⟩ := one hyx
      exact ⟨Or.inr hyx, hx, hy⟩
  constructor
  · rintro ⟨cv, ce, h⟩
    refine ⟨cv ∘ idx, fun x y => ce (idx x) (idx y),
      ⟨fun ha => h.vertex (link ha), fun ha => h.endpoint (link ha),
        fun ha => h.symm (link ha), ?_⟩⟩
    intro x y z hy hz he
    exact code_injective ((val_idx (adjacent_bounds hy).2).symm.trans
      ((congrArg Fin.val (h.edge (link hy) (link hz) he)).trans (val_idx (adjacent_bounds hz).2)))
  · rintro ⟨cv, ce, h⟩
    refine ⟨cv ∘ read, fun x y => ce (read x) (read y),
      ⟨fun ha => h.vertex (lift ha).1, fun ha => h.endpoint (lift ha).1,
        fun ha => h.symm (lift ha).1, ?_⟩⟩
    intro x y z hy hz he
    exact Fin.ext ((lift hy).2.2.symm.trans
      ((congrArg code (h.edge (lift hy).1 (lift hz).1 he)).trans (lift hz).2.2))

/-! ### Polynomial-time emission -/

open ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode polyLengthLe polySize)
open Polynomial
open GraphColoring.Transducer (convF isPolyTime_convF)
open GraphColoring.Hardness (convF_encodeE gad gad_good reduceCol_range)

-- A descending clock lets each iteration prepend the next block of the output.
private def collect (body : Bits → Bits) (x : Bits) : Bits → Bits
  | [] => []
  | _ :: rest => collect body x rest ++ body (delimit x ++ rest)

-- The first frame is the argument for the loop body: a framed input and a unary index.
-- Padding pays for the block written at each step, so each genuine step shortens the state.
private def meter (q : Polynomial ℕ) (arg out : Bits) : Bits :=
  delimit arg ++ (delimit (List.replicate (arg.length * q.eval arg.length) false) ++ out)

private theorem polyMeter (q : Polynomial ℕ) {arg out : Bits → Bits}
    (ha : IsPolyTime arg) (ho : IsPolyTime out) : IsPolyTime fun s => meter q (arg s) (out s) := by
  convert polyPack ha (polyPack (ha.comp (polySize (X * q))) ho) using 2 with s
  simp [meter, Function.comp_apply]

private def consume (q : Polynomial ℕ) (body : Bits → Bits) (s : Bits) : Bits :=
  let arg := firstFrame s
  let shorter := delimit (firstFrame arg) ++ (afterFrame arg).tail
  meter q shorter (body shorter ++ afterFrame (afterFrame s))

-- On arbitrary bit strings the tentative update is used only when it shortens the state.
private def contract (f : Bits → Bits) (s : Bits) : Bits :=
  if s.length ≤ (f s).length then s else f s

private theorem polyConsume (q : Polynomial ℕ) {body : Bits → Bits} (hb : IsPolyTime body) :
    IsPolyTime (contract (consume q body)) := by
  have rest := polyFirstFrame.comp polyAfterFrame
  have shorter := polyPack (polyFirstFrame.comp polyFirstFrame) (rest.comp polyTail)
  have update : IsPolyTime (consume q body) :=
    polyMeter q shorter (polyAppend (shorter.comp hb) (polyAfterFrame.comp polyAfterFrame))
  have ident : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode
  convert polyIte ((polyPair update ident).comp polyLengthLe) ident update using 2 with s
  simp [contract, Function.comp_apply]

private theorem collect_run {q : Polynomial ℕ} {body : Bits → Bits}
    (h : ∀ z, (body z).length ≤ q.eval z.length) (x w a : Bits) (k : ℕ) (hk : w.length ≤ k) :
    (contract (consume q body))^[k] (meter q (delimit x ++ w) a) =
      meter q (delimit x ++ []) (collect body x w ++ a) := by
  have advance (ws out : Bits) :
      consume q body (meter q (delimit x ++ ws) out) =
        meter q (delimit x ++ ws.tail) (body (delimit x ++ ws.tail) ++ out) := by
    simp [consume, meter]
  induction k generalizing w a with
  | zero =>
    have hw := List.length_eq_zero_iff.mp (Nat.le_zero.mp hk)
    subst w
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases w with
    | nil =>
      have stays : contract (consume q body) (meter q (delimit x ++ []) a) =
          meter q (delimit x ++ []) a := by
        rw [contract, advance]
        apply ite_eq_left
        simp [meter, Nat.add_assoc]
      rw [stays]
      exact ih [] a (by simp)
    | cons b w =>
      let arg := delimit x ++ w
      have hl : (delimit x ++ b :: w).length = arg.length + 1 := by
        simp [arg, Nat.add_assoc]
      have hb := h arg
      have hm : q.eval arg.length ≤ q.eval (arg.length + 1) :=
        TM2Composition.eval_mono q (by omega)
      have hpad := Nat.mul_le_mul_left (arg.length + 1) hm
      rw [Nat.add_mul, one_mul] at hpad
      have shrinks : (meter q arg (body arg ++ a)).length <
          (meter q (delimit x ++ b :: w) a).length := by
        simp only [meter, List.length_append, length_delimit, List.length_replicate, hl]
        omega
      rw [contract, advance, List.tail_cons, ite_eq_right (Nat.not_le.mpr shrinks),
        ih w _ (by simpa using hk)]
      simp [collect, List.append_assoc]

private theorem polyCollect {timer body : Bits → Bits}
    (ht : IsPolyTime timer) (hb : IsPolyTime body) :
    IsPolyTime fun x => collect body x (timer x) := by
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hb
  have hstep := IsPolyTime.iterate (polyConsume q hb) 0 (fun s => by
    simp only [contract, length_bitEncode_bits]
    split <;> omega)
  have ident : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode
  have init := polyMeter q (polyPack ident ht) (polyConst [])
  have run := (init.comp hstep).comp (polyAfterFrame.comp polyAfterFrame)
  convert run using 2 with x
  simp only [Function.comp_apply, id_eq]
  rw [collect_run hq _ _ _ _ (by
    simp only [length_bitEncode_bits, meter, List.length_append, length_delimit]
    omega)]
  simp [meter]

private theorem collect_range (body : ℕ → Bits) (f : Bits → Bits) (x w : Bits)
    (hf : ∀ v, f (delimit x ++ v) = body v.length) :
    collect f x w = (List.range w.length).flatMap body := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [collect, hf, ih, List.length_cons, List.range_succ, List.flatMap_append]
    simp

-- Read the binary length from the vertex-count field of the converted edgeless graph.
private theorem polyBinaryLength : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  have framed := polyDelimit.comp (polyBlocks [] (fun _ => [true]) (fun _ => [false]))
  have unary (x : Bits) : blocks [] (fun _ => [true]) (fun _ => [false]) (delimit x) =
      encodeE x.length [] := by
    have ones : x.flatMap (fun _ => [true]) = List.replicate x.length true := by
      induction x with
      | nil => rfl
      | cons b xs ih => simp [ih, List.replicate_succ]
    simpa [ones, encodeE_eq, edgeBits] using
      blocks_frame [] (fun _ => [true]) (fun _ => [false]) x []
  convert (framed.comp isPolyTime_convF).comp polyFirstFrame using 2 with x
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, unary, convF_encodeE]
  change _ = firstFrame (delimit (bitEncode (x.length + 3 * (0 : ℕ))) ++ _)
  simp

private theorem isEmpty_decide (x : Bits) : x.isEmpty = decide (x.length = 0) := by
  cases x <;> rfl

private def selected (es : Bits) (r j : ℕ) : Bool :=
  let p := frameAt (encodeNat j) es
  frameLt (encodeNat j) es && ((decide (r = 0) ||
    decide (r - 1 = decodeNat (firstFrame p))) ||
    decide (r - 1 = decodeNat (afterFrame p)))

private theorem selected_encode (es : List (ℕ × ℕ)) (r j : ℕ) :
    selected (bitEncode es) r j = touches es r j := by
  unfold selected
  rw [frameLt_decode (bitDecode_bitEncode es), decode_encodeNat]
  by_cases hj : j < es.length
  · have hidx : decodeNat (encodeNat j) < es.length := by simpa only [decode_encodeNat] using hj
    have hd : bitDecode (α := ℕ × ℕ) (frameAt (encodeNat j) (bitEncode es)) = some es[j] := by
      simpa only [decode_encodeNat] using frameAt_decode (bitDecode_bitEncode es) hidx
    cases hpair : es[j] with
    | mk u v =>
      rw [hpair] at hd
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hd
      change some (decodeNat _) = some u at h₁
      change some (decodeNat _) = some v at h₂
      cases r with
      | zero => simp [touches, hpair, hj]
      | succ r =>
        by_cases hu : r = u <;> by_cases hv : r = v <;>
          simp [touches, hpair, hj, Option.some.inj h₁, Option.some.inj h₂, hu, hv]
  · simp [touches, hj]

private theorem polySelected {es r j : Bits → Bits} (he : IsPolyTime es) (hr : IsPolyTime r)
    (hj : IsPolyTime j) : IsPolyTime fun s => selected (es s) (r s).length (j s).length := by
  have hj' := hj.comp polyBinaryLength
  have hp := polyFrameAt hj' he
  have pred := (hr.comp polyTail).comp polyBinaryLength
  have h := IsPolyTime.combine Bool.and (polyFrameLt hj' he)
    (IsPolyTime.combine Bool.or
      (IsPolyTime.combine Bool.or (hr.comp polyIsEmpty)
        (polyNatEq pred (hp.comp polyFirstFrame))) (polyNatEq pred (hp.comp polyAfterFrame)))
  simpa [selected, Function.comp_def, decode_encodeNat, List.length_tail,
    isEmpty_decide] using h

private def tagBits (r j p : ℕ) : Bits :=
  delimit (List.replicate r false) ++
    (delimit (List.replicate j false) ++ (List.replicate p false ++ [true]))

private def writeEdge (r j p r' j' p' : ℕ) : Bits :=
  delimit (delimit (tagBits r j p) ++ tagBits r' j' p')

private def draw (es : Bits) (m r j : ℕ) : Bits :=
  writeEdge r j 0 r j 2 ++ writeEdge r j 0 r j 3 ++ writeEdge r j 0 r j 4 ++
  writeEdge r j 1 r j 2 ++ writeEdge r j 1 r j 3 ++ writeEdge r j 1 r j 4 ++
  (if j + 1 = m then writeEdge r j 3 r j 6 else writeEdge r j 3 r (j + 1) 2) ++
  (if selected es r j then writeEdge r j 4 0 j 8 else writeEdge r j 4 r j 7) ++
  (if j = 0 then writeEdge r j 2 r j 5 else [])

private def emit (e : Node × Node) : Bits :=
  delimit (delimit (label e.1) ++ label e.2)

private theorem draw_encode (es : List (ℕ × ℕ)) (m r j : ℕ) :
    draw (bitEncode es) m r j = (cell es m r j).flatMap emit := by
  rw [draw, selected_encode]
  simp only [cell, socket]
  split_ifs <;>
    simp [emit, writeEdge, label, tagBits, Node.row, Node.col, Node.tag, List.append_assoc]

private theorem polyTag {r j : Bits → Bits} (hr : IsPolyTime r) (hj : IsPolyTime j) (p : ℕ) :
    IsPolyTime fun s => tagBits (r s).length (j s).length p := by
  have lengthWord := polySize X
  simpa only [tagBits, polyPack, Function.comp_def, Polynomial.eval_X] using
    polyPack (hr.comp lengthWord) (polyPack (hj.comp lengthWord)
      (polyConst (List.replicate p false ++ [true])))

private theorem polyWrite {r j r' j' : Bits → Bits} (hr : IsPolyTime r) (hj : IsPolyTime j)
    (hr' : IsPolyTime r') (hj' : IsPolyTime j') (p p' : ℕ) :
    IsPolyTime fun s => writeEdge (r s).length (j s).length p (r' s).length (j' s).length p' :=
  (polyPack (polyTag hr hj p) (polyTag hr' hj' p')).comp polyDelimit

private theorem polyDraw {es m r j : Bits → Bits} (he : IsPolyTime es) (hm : IsPolyTime m)
    (hr : IsPolyTime r) (hj : IsPolyTime j) :
    IsPolyTime fun s => draw (es s) (m s).length (r s).length (j s).length := by
  have hj' := polyAppend hj (polyConst [false])
  have bend : IsPolyTime fun s => decide ((j s).length + 1 = (m s).length) := by
    simpa [Function.comp_def, decode_encodeNat] using
      polyNatEq (hj'.comp polyBinaryLength) (hm.comp polyBinaryLength)
  have same := polyWrite hr hj hr hj
  have row := polyWrite hr hj (polyConst []) hj
  have next : IsPolyTime fun s =>
      writeEdge (r s).length (j s).length 3 (r s).length ((j s).length + 1) 2 := by
    simpa using polyWrite hr hj hr hj' 3 2
  have first : IsPolyTime fun s => decide ((j s).length = 0) := by
    simpa [Function.comp_def, isEmpty_decide] using hj.comp polyIsEmpty
  have internal := polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (same 0 2)
    (same 0 3)) (same 0 4)) (same 1 2)) (same 1 3)) (same 1 4)
  have outgoing := polyAppend (polyAppend internal (polyIte bend (same 3 6) next))
    (polyIte (polySelected he hr hj) (row 4 8) (same 4 7))
  convert polyAppend outgoing (polyIte first (same 2 5) (polyConst [])) using 2 with s
  simp only [draw, List.length_nil, decide_eq_true_eq]

private def table (x : Bits) : Bits := firstFrame (afterFrame (convF x))

private theorem table_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    table (encodeE n es) = bitEncode (gad n es) := by
  unfold table
  rw [convF_encodeE]
  change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
    (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
  simp

private def side (x : Bits) : ℕ := 4 * x.length + 1

private def clockWord (x : Bits) : Bits := List.replicate (side x) false

private def context (x : Bits) : Bits := delimit (table x) ++ clockWord x

private theorem polyClockWord : IsPolyTime clockWord := by
  convert polySize (C 4 * X + C 1) using 2 with x
  simp [clockWord, side]

private theorem polyContext : IsPolyTime context :=
  polyPack (isPolyTime_convF.comp (polyAfterFrame.comp polyFirstFrame)) polyClockWord

private def columns (s : Bits) : Bits := afterFrame (firstFrame s)

private def rowWord (row : Bits) : Bits :=
  collect (fun s =>
    let ctx := firstFrame (firstFrame s)
    draw (firstFrame ctx) (afterFrame ctx).length (columns s).length (afterFrame s).length)
    row (columns row)

private def matrix (s : Bits) : Bits := collect rowWord s (afterFrame s)

private theorem polyMatrix : IsPolyTime matrix := by
  have row := polyFirstFrame
  have ctx := row.comp polyFirstFrame
  have hcell := polyDraw (ctx.comp polyFirstFrame) (ctx.comp polyAfterFrame)
    (row.comp polyAfterFrame) polyAfterFrame
  have hrow : IsPolyTime rowWord := polyCollect (polyFirstFrame.comp polyAfterFrame) hcell
  exact polyCollect polyAfterFrame hrow

private theorem matrix_eq (es : Bits) (w : Bits) :
    matrix (delimit es ++ w) =
      (List.range w.length).flatMap (fun r =>
        (List.range w.length).flatMap fun j => draw es w.length r j) := by
  unfold matrix
  rw [afterFrame_delimit]
  apply collect_range
  intro r
  unfold rowWord columns
  simp only [firstFrame_delimit, afterFrame_delimit]
  apply collect_range
  intro j
  simp

private theorem encode_edges (l : List (Node × Node)) :
    bitEncode (l.map (Prod.map code code)) = l.flatMap emit := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change delimit (delimit (bitEncode (code e.1)) ++ bitEncode (code e.2)) ++
      bitEncode (l.map (Prod.map code code)) = _
    rw [ih, bitEncode_code, bitEncode_code]
    rfl

private theorem encode_pow_two (k : ℕ) :
    bitEncode (2 ^ k : ℕ) = List.replicate k false ++ [true] := by
  let zeros := List.replicate k false
  have hz : TM2Recursive.bitsVal zeros = 0 :=
    EmitSS.bitsVal_eq_zero (fun b hb => (List.mem_replicate.mp hb).2)
  have value : TM2Recursive.bitsVal (zeros ++ [true]) = 2 ^ k := by
    rw [EmitSS.bitsVal_append, hz]
    simp [zeros]
  rw [BinaryNatEncoding.bitEncode_nat, ← value]
  exact EmitSS.encodeNat_bitsVal _ (by simp)

private def convert (x : Bits) : Bits :=
  delimit (bitEncode (count (side x) (side x))) ++
    (delimit (matrix (context x)) ++ bitEncode (4 : ℕ))

private theorem polyConvert : IsPolyTime convert := by
  have size := polyAppend (polySize (C 16 * X + C 15)) (polyConst [true])
  have vertexCount : IsPolyTime (fun x : Bits => bitEncode (count (side x) (side x))) := by
    convert size using 2 with x
    rw [count, encode_pow_two]
    simp only [side, eval_add, eval_mul, eval_C, eval_X]
    congr 2
    omega
  exact polyPack vertexCount
    (polyPack (polyContext.comp polyMatrix) (polyConst (bitEncode (4 : ℕ))))

private theorem convert_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    convert (encodeE n es) =
      bitEncode (target (gad n es) (side (encodeE n es)) (side (encodeE n es))) := by
  unfold convert context
  rw [table_encode, matrix_eq]
  change _ = delimit (bitEncode (count (side (encodeE n es)) (side (encodeE n es)))) ++
    (delimit (bitEncode ((network (gad n es) (side (encodeE n es))
      (side (encodeE n es))).map (Prod.map code code))) ++ bitEncode (4 : ℕ))
  rw [encode_edges]
  simp [clockWord, network, draw_encode, List.flatMap_assoc]

private theorem encoded_length (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 1 + 2 * es.length ≤ (encodeE n es).length := by
  rw [encodeE_eq]
  have h : 2 * es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_replicate, List.length_nil] at *
      omega
  simp only [List.length_append, List.length_cons, List.length_replicate]
  omega

private theorem gad_length (n : ℕ) (es : List (ℕ × ℕ)) : (gad n es).length = 6 * es.length := by
  induction es generalizing n with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp [gad, GraphColoring.Hardness.gadget, ih, Nat.mul_succ, Nat.add_comm]
    omega

private theorem convert_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = totalColoringDec (convert (encodeE n es)) := by
  have hl := encoded_length n es
  have hs : 0 < side (encodeE n es) := by simp [side]
  have hm : (gad n es).length ≤ side (encodeE n es) := by
    rw [gad_length, side]
    omega
  have bounds (e) (he : e ∈ gad n es) :
      e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    obtain ⟨-, h₁, h₂, h₃, -⟩ :=
      (gad_good n es n le_rfl (fun e he => ⟨(hb e he).1, (hb e he).2.1⟩)).2 e he
    exact ⟨h₁, h₂, h₃⟩
  have hbounds (e) (he : e ∈ gad n es) :
      e.1 + 1 < side (encodeE n es) ∧ e.2 + 1 < side (encodeE n es) ∧ e.1 ≠ e.2 := by
    obtain ⟨h₁, h₂, h₃⟩ := bounds e he
    unfold side
    exact ⟨by omega, by omega, h₃⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, convert_encode]
  simp only [totalColoringDec, bitDecode_bitEncode, decide_eq_true_eq, target_wellFormed,
    true_and, encoded_iff, network_iff hs hm hbounds]
  rw [← colorable_iff_exists_colProper bounds]
  have hc := GraphColoring.Hardness.colorable_target_iff hb
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _ at hc
  exact ⟨fun h => hc.mpr h.2, fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, hc.mp h⟩⟩

/-- **SAT reduces to TOTAL COLORING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Sánchez-Arroyo (1989); McDiarmid and Sánchez-Arroyo (1994).
-/
public theorem satDec_polyManyOneRed_totalColoring :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec totalColoringDec
    := by
  refine ⟨convert ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact convert_correct hb

end MetaMathlibExt.Complexity.NPComplete.TotalColoring
