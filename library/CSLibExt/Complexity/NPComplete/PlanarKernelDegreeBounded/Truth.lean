/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Grid

/-!
# Kernels and signal propagation in the array

When there is a row, each column receives one free input bit. The circuit copies it
down the column. Along a row the bit starts false and accumulates
the disjunction of that row's selected literals. When there is at
least one column, the rightmost test triangle forces this disjunction
to be true in each row. Conversely any such inputs give a kernel.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

open Kernel

namespace Grid.ArrayData

variable (g : ArrayData) (s : ℕ → Bool) {r c i : ℕ}

/-- Accumulated horizontal signal just before column `c`, starting at
false. For `r < g.rows` and `0 < g.cols`, the value at `c = g.cols`
is the output of the entire row. -/
def scan (x : ℕ → Bool) (r : ℕ) : ℕ → Bool
  | 0 => false
  | c + 1 => Tile.east (g.mode r c) (x c) (scan x r c)

private def Law (x : ℕ) : Prop :=
  s x = true ↔ ¬∃ y, (x,y) ∈ g.arcs ∧ s y = true

private def bit (r c i : ℕ) : Bool := s (g.label r c i)

private theorem internal_law (hr : r < g.rows) (hc : c < g.cols) (lo : 2 ≤ i) (hi : i < 36) :
    g.Law s (g.label r c i) ↔
      (g.bit s r c i = true ↔ ¬∃ j, (i,j) ∈ Tile.core (g.mode r c) ∧ g.bit s r c j = true) := by
  have eq (y : ℕ) : (g.label r c i,y) ∈ g.arcs ↔
      ∃ j, (i,j) ∈ Tile.core (g.mode r c) ∧ y = g.label r c j := by
    rw [g.outgoing hr hc (by omega : i < 40)]
    simp [Local, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 36 by omega,
      show i ≠ 37 by omega, show i ≠ 38 by omega, show i ≠ 39 by omega]
  simp [Law, bit, eq]

private theorem outside (hr : r < g.rows) (hc : c < g.cols) (hi : i < 40)
    (h : i < 2 ∨ 36 ≤ i) : g.Law s (g.label r c i) ↔
    (g.bit s r c i = true ↔ ¬(
      (r = 0 ∧ ((i = 0 ∧ g.bit s r c 36 = true) ∨ (i = 36 ∧ g.bit s r c 0 = true))) ∨
      (c + 1 = g.cols ∧ ((i = 37 ∧ g.bit s r c 38 = true) ∨
        (i = 38 ∧ g.bit s r c 39 = true) ∨ (i = 39 ∧ g.bit s r c 37 = true) ∨
        (i = 37 ∧ g.bit s r c 35 = true))) ∨
      (i = 1 ∧ 0 < c ∧ g.bit s r (c-1) 35 = true) ∨
      (i = 0 ∧ 0 < r ∧ g.bit s (r-1) c 25 = true))) := by
  have none (j : ℕ) : (i,j) ∉ Tile.core (g.mode r c) := by
    intro he
    obtain ⟨a, _, b⟩ := Tile.earlier he
    change 2 ≤ i at a
    change i < 36 at b
    omega
  simp only [Law, g.outgoing hr hc hi, Local, none, false_or, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false, bit, or_and_right, and_or_left, and_assoc, exists_or,
    exists_and_left, exists_eq_left, or_assoc]

private def Rules (r c : ℕ) : Prop :=
  let f := g.bit s r c
  Tile.Gates (g.mode r c) f ∧
  f 0 = (!(if r = 0 then f 36 else g.bit s (r-1) c 25)) ∧
  f 1 = (!(if c = 0 then false else g.bit s r (c-1) 35)) ∧
  f 36 = (if r = 0 then !f 0 else true) ∧
  (if c + 1 = g.cols then
    (f 37 = (!(f 38 || f 35)) ∧ f 38 = (!f 39) ∧ f 39 = (!f 37))
   else (f 37 = true ∧ f 38 = true ∧ f 39 = true))

private theorem rules_iff (hr : r < g.rows) (hc : c < g.cols) :
    (∀ i < 40, g.Law s (g.label r c i)) ↔ g.Rules s r c := by
  have split : (∀ i < 40, g.Law s (g.label r c i)) ↔
      (Tile.Gates (g.mode r c) (g.bit s r c) ∧
        g.Law s (g.label r c 0) ∧ g.Law s (g.label r c 1) ∧
        g.Law s (g.label r c 36) ∧ g.Law s (g.label r c 37) ∧
        g.Law s (g.label r c 38) ∧ g.Law s (g.label r c 39)) := by
    constructor
    · intro h
      exact ⟨fun i a b => (g.internal_law s hr hc a b).mp (h i (by omega)),
        h _ (by decide), h _ (by decide), h _ (by decide),
        h _ (by decide), h _ (by decide), h _ (by decide)⟩
    rintro ⟨hg, h₀, h₁, h₆, h₇, h₈, h₉⟩ i hi
    by_cases e : 2 ≤ i ∧ i < 36
    · exact (g.internal_law s hr hc e.1 e.2).mpr (hg _ e.1 e.2)
    obtain rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 := by omega
    all_goals assumption
  rw [split, Rules]
  apply and_congr_right
  intro _
  rw [g.outside s hr hc (by decide : 0 < 40) (by decide)]
  rw [g.outside s hr hc (by decide : 1 < 40) (by decide)]
  rw [g.outside s hr hc (by decide : 36 < 40) (by decide)]
  rw [g.outside s hr hc (by decide : 37 < 40) (by decide)]
  rw [g.outside s hr hc (by decide : 38 < 40) (by decide)]
  rw [g.outside s hr hc (by decide : 39 < 40) (by decide)]
  apply and_congr
  · rw [Bool.eq_iff_iff]
    by_cases e : r = 0 <;> simp [e, Nat.pos_iff_ne_zero]
  apply and_congr
  · rw [Bool.eq_iff_iff]
    by_cases e : c = 0 <;> simp [e, Nat.pos_iff_ne_zero]
  apply and_congr
  · rw [Bool.eq_iff_iff]
    by_cases e : r = 0 <;> simp [e]
  have eq (a b c : Bool) : (a = true ↔ b = false ∧ c = false) ↔ a = (!b && !c) := by
    cases a <;> cases b <;> cases c <;> decide
  by_cases e : c + 1 = g.cols <;> simp [e, eq]

private theorem rules_of_solution (hs : Solves g.arcs s) (hr : r < g.rows) (hc : c < g.cols) :
    g.Rules s r c := (g.rules_iff s hr hc).mp fun _ _ => hs _

private theorem vertical (hs : Solves g.arcs s) (hr : r < g.rows) (hc : c < g.cols) :
    g.bit s r c 0 = g.bit s 0 c 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hr' : r < g.rows := by omega
    have h := (g.rules_of_solution s hs hr' hc).1
    let f := g.bit s r c
    have he := h.unique (x := !f 0) (y := !f 1) (by simp [f]) (by simp [f]) 25 (by decide)
    rw [(Tile.ports _ _ _).2.2.1] at he
    rw [(g.rules_of_solution s hs hr hc).2.1]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, he]
    simpa [f] using ih hr'

private def inputs (c : ℕ) := !(g.bit s 0 c 0)

private theorem horizontal (hs : Solves g.arcs s) (hr : r < g.rows) (hc : c < g.cols) :
    g.bit s r c 35 = g.scan (g.inputs s) r (c+1) := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    have h := g.rules_of_solution s hs hr hc
    have hw : g.bit s r c 1 = !(g.scan (g.inputs s) r c) := by
      rw [h.2.2.1]
      cases c with
      | zero => simp [scan]
      | succ c => simp [ih c (by omega) (by omega)]
    have hn : g.bit s r c 0 = !(g.inputs s c) := by
      simp [inputs, g.vertical s hs hr hc]
    rw [h.1.unique hn hw 35 (by decide), (Tile.ports _ _ _).2.2.2, scan]

private theorem forward (hw : ∀ r, r < g.rows → 0 < g.cols) (hs : Solves g.arcs s) :
    ∀ r < g.rows, g.scan (g.inputs s) r g.cols = true := by
  intro r hr
  have h := hw r hr
  let c := g.cols - 1
  have hc : c < g.cols := by unfold c; omega
  have eq : c + 1 = g.cols := Nat.sub_add_cancel h
  have ht := (g.rules_of_solution s hs hr hc).2.2.2.2
  simp only [eq, ↓reduceIte] at ht
  have he := g.horizontal s hs hr hc
  rw [eq] at he
  rw [← he]
  exact (Tile.terminal _).mp ⟨_, _, _, ht⟩

variable (x : ℕ → Bool)

private def value (r c i : ℕ) : Bool :=
  if i < 36 then Tile.state (g.mode r c) (x c) (g.scan x r c) i
  else if i = 36 then (if r = 0 then x c else true)
  else if c + 1 = g.cols then i == 39 else true

private def assign (a : ℕ) : Bool :=
  if a < g.size then g.value x (g.row a) (g.col a) (a % 40) else true

private theorem eval (hr : r < g.rows) (hc : c < g.cols) (hi : i < 40) :
    g.bit (g.assign x) r c i = g.value x r c i := by
  obtain ⟨e, f, h⟩ := g.address r hc hi
  simp [bit, assign, g.label_lt hr hc hi, e, f, h]

private theorem eval_gate (hr : r < g.rows) (hc : c < g.cols) (hi : i < 36) :
    g.bit (g.assign x) r c i = Tile.state (g.mode r c) (x c) (g.scan x r c) i := by
  rw [g.eval x hr hc (by omega : i < 40)]
  simp [value, hi]

private theorem eval_east (hr : r < g.rows) (hc : c < g.cols) :
    g.bit (g.assign x) r c 35 = g.scan x r (c+1) := by
  rw [g.eval_gate x hr hc (by decide : 35 < 36), (Tile.ports _ _ _).2.2.2, scan]

private theorem eval_rules (pass : ∀ r < g.rows, g.scan x r g.cols = true)
    (hr : r < g.rows) (hc : c < g.cols) : g.Rules (g.assign x) r c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i lo hi
    rw [g.eval_gate x hr hc hi, Tile.gates _ _ _ i lo hi]
    apply not_congr
    refine exists_congr fun j => and_congr_right fun hj => ?_
    have h : j < i := (Tile.earlier hj).2.1
    rw [g.eval_gate x hr hc (h.trans hi)]
  · rw [g.eval_gate x hr hc (by decide : 0 < 36), (Tile.ports _ _ _).1]
    cases r with
    | zero => simp [g.eval x hr hc (by decide : 36 < 40), value]
    | succ r =>
      have h := g.eval_gate x (by omega : r < g.rows) hc (by decide : 25 < 36)
      simp [h, (Tile.ports _ _ _).2.2.1]
  · rw [g.eval_gate x hr hc (by decide : 1 < 36), (Tile.ports _ _ _).2.1]
    cases c with
    | zero => simp [scan]
    | succ c => simp [g.eval_east x hr (by omega : c < g.cols)]
  · rw [g.eval_gate x hr hc (by decide : 0 < 36), (Tile.ports _ _ _).1,
      g.eval x hr hc (by decide : 36 < 40)]
    simp [value]
  rw [g.eval_east x hr hc, g.eval x hr hc (by decide : 37 < 40),
    g.eval x hr hc (by decide : 38 < 40), g.eval x hr hc (by decide : 39 < 40)]
  by_cases e : c + 1 = g.cols <;> simp [e, value, pass r hr]

private theorem backward (pass : ∀ r < g.rows, g.scan x r g.cols = true) :
    Solves g.arcs (g.assign x) := by
  intro a
  by_cases ha : a < g.size
  · obtain ⟨hr, hc, hi, e⟩ := g.split_label ha
    have h := (g.rules_iff _ hr hc).mpr (g.eval_rules x pass hr hc) _ hi
    rwa [e] at h
  have hn (b : ℕ) (he : (a,b) ∈ g.arcs) : False := ha (g.kernel_wf.2 _ he).1
  simp [assign, ha, show ∀ b, (a,b) ∉ g.arcs from hn]

/-- For an array with at least one column whenever there is a row,
a kernel exists exactly when a single choice of column bits makes all
the final horizontal signals true. -/
theorem feasible_iff (hw : ∀ r, r < g.rows → 0 < g.cols) :
    KernelFeasible g.graph ↔ ∃ x : ℕ → Bool, ∀ r < g.rows, g.scan x r g.cols = true := by
  rw [kernel_iff g.kernel_wf]
  exact ⟨fun ⟨s, hs⟩ => ⟨_, g.forward s hw hs⟩, fun ⟨x, hx⟩ => ⟨_, g.backward x hx⟩⟩

end Grid.ArrayData

end MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
