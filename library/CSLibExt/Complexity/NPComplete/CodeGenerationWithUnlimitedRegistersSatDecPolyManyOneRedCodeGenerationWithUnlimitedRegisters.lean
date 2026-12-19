/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegistersDefs

import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to code generation with unlimited registers

* `satDec_polyManyOneRed_codeGenerationWithUnlimitedRegisters`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegisters

section Helpers

open Cslib.Complexity Cslib.Complexity.Karp BitstringEncoding

/-- A computation trace, including the starting contents and the root requirement. -/
private structure Trace (i : CodeGenerationWithUnlimitedRegistersInstance) where
  program : List Instruction
  state : Fin (program.length + 1) → Registers i.1
  initial : ∀ r u, state 0 r = some u → IsLeaf i u
  unique : ∀ u, IsLeaf i u → ∃! r, state 0 r = some u
  step : ∀ k : Fin program.length, Step i (state k.castSucc) program[k] (state k.succ)
  root : ∀ v, (∀ w, ¬ (Graph i).Adj w v) → ∃ k r, state k r = some v

variable {i : CodeGenerationWithUnlimitedRegistersInstance}

/-- The vertex and kind of the write at a given instruction. -/
private def Trace.effect (t : Trace i) (k : Fin t.program.length) : Bool × Option (Fin i.1) :=
  match t.program[k] with
  | .copy _ b => (false, t.state k.castSucc b)
  | .op a _ => (true, t.state k.succ a)

private theorem Trace.operation (t : Trace i) {k : Fin t.program.length} {v : Fin i.1}
    (h : t.effect k = (true, some v)) :
    ∃ a b u w, t.state k.castSucc a = some u ∧ t.state k.castSucc b = some w ∧
      (v.val, u.val, true) ∈ i.2.1 ∧ (v.val, w.val, false) ∈ i.2.1 ∧
      t.state k.succ = Function.update (t.state k.castSucc) a (some v) := by
  have hs := t.step k
  cases he : t.program[k] with
  | copy a b => simp [Trace.effect, he] at h
  | op a b =>
    rw [he] at hs
    obtain ⟨v', u, w, ha, hb, hl, hr, hn⟩ := hs
    have heq : v' = v := by simpa [Trace.effect, he, hn] using h
    subst v'
    exact ⟨a, b, u, w, ha, hb, hl, hr, hn⟩

private theorem Trace.previous_or_write (t : Trace i) {k : Fin t.program.length}
    {r : ℕ} {v : Fin i.1} (h : t.state k.succ r = some v) :
    t.state k.castSucc r = some v ∨
      t.effect k = (false, some v) ∨ t.effect k = (true, some v) := by
  have hs := t.step k
  cases he : t.program[k] with
  | copy a b =>
    rw [he] at hs
    change t.state k.succ = Function.update (t.state k.castSucc) a (t.state k.castSucc b) at hs
    by_cases hr : r = a
    · subst r
      have hb : t.state k.castSucc b = some v := by simpa [hs] using h
      exact Or.inr (Or.inl (by simp [Trace.effect, he, hb]))
    · exact Or.inl (by simpa [hs, Function.update_of_ne hr] using h)
  | op a b =>
    rw [he] at hs
    obtain ⟨v', u, w, ha, hb, hl, hr, hn⟩ := hs
    by_cases hreg : r = a
    · subst r
      have heq : v' = v := by simpa [hn] using h
      subst v'
      exact Or.inr (Or.inr (by simp [Trace.effect, he, hn]))
    · exact Or.inl (by simpa [hn, Function.update_of_ne hreg] using h)

private theorem Trace.copy_input (t : Trace i) {k : Fin t.program.length} {v : Fin i.1}
    (h : t.effect k = (false, some v)) : ∃ b, t.state k.castSucc b = some v := by
  cases he : t.program[k] with
  | copy a b => exact ⟨b, by simpa [Trace.effect, he] using h⟩
  | op a b => simp [Trace.effect, he] at h

/-- A nonleaf already in a register was produced by an earlier operation. -/
private theorem Trace.produced_before (t : Trace i) {v : Fin i.1} (hv : ¬ IsLeaf i v)
    (j : Fin (t.program.length + 1)) :
    (∃ r, t.state j r = some v) →
      ∃ k : Fin t.program.length, k.val < j.val ∧ t.effect k = (true, some v) := by
  induction j using Fin.induction with
  | zero =>
    rintro ⟨r, hr⟩
    exact (hv (t.initial r v hr)).elim
  | succ k ih =>
    rintro ⟨r, hr⟩
    rcases t.previous_or_write hr with h | h | h
    · obtain ⟨l, hl, he⟩ := ih ⟨r, h⟩
      exact ⟨l, by simpa using Nat.lt_succ_of_lt hl, he⟩
    · obtain ⟨l, hl, he⟩ := ih (t.copy_input h)
      exact ⟨l, by simpa using Nat.lt_succ_of_lt hl, he⟩
    · exact ⟨k, Nat.lt_succ_self _, h⟩

private theorem Trace.leaf_previous (t : Trace i) {v : Fin i.1} (hv : IsLeaf i v)
    (hc : ∀ k, t.effect k ≠ (false, some v)) (j : Fin (t.program.length + 1)) :
    ∀ l : Fin (t.program.length + 1), l ≤ j → ∀ r,
      t.state j r = some v → t.state l r = some v := by
  induction j using Fin.induction with
  | zero =>
    intro l hl r hr
    have : l = 0 := le_antisymm hl (Fin.zero_le _)
    simpa [this] using hr
  | succ k ih =>
    intro l hl r hr
    by_cases he : l = k.succ
    · simpa [he] using hr
    have hl' : l ≤ k.castSucc := by
      have hlt := lt_of_le_of_ne hl he
      exact Nat.le_of_lt_succ hlt
    apply ih l hl' r
    have hs := t.step k
    cases hin : t.program[k] with
    | copy a b =>
      have hstep : t.state k.succ =
          Function.update (t.state k.castSucc) a (t.state k.castSucc b) := by
        rw [hin] at hs
        exact hs
      by_cases ha : r = a
      · subst r
        have hval : t.state k.castSucc b = some v := by simpa [hstep] using hr
        exact (hc k (by simp [Trace.effect, hin, hval])).elim
      · simpa [hstep, Function.update_of_ne ha] using hr
    | op a b =>
      rw [hin] at hs
      obtain ⟨v', u, w, _, _, ha, _, hn⟩ := hs
      by_cases hreg : r = a
      · subst r
        have heq : v' = v := by simpa [hn] using hr
        subst v'
        exact (hv u ⟨true, ha⟩).elim
      · simpa [hn, Function.update_of_ne hreg] using hr

/-- An uncopied leaf cannot be read again after its register is overwritten. -/
private theorem Trace.read_le_consumption (t : Trace i) {v w : Fin i.1} (hv : IsLeaf i v)
    (hc : ∀ k, t.effect k ≠ (false, some v)) {a b : ℕ} {j k : Fin t.program.length}
    (ha : t.state k.castSucc a = some v)
    (hb : t.state j.castSucc b = some v)
    (hw : t.state k.succ a = some w) (hne : w ≠ v) :
    j.val ≤ k.val := by
  by_contra! h
  obtain ⟨r, _, hu⟩ := t.unique v hv
  have h₁ := hu a (t.leaf_previous hv hc k.castSucc 0 (Fin.zero_le _) a ha)
  have h₂ := hu b (t.leaf_previous hv hc j.castSucc 0 (Fin.zero_le _) b hb)
  have ht : k.succ ≤ j.castSucc := h
  have hz := t.leaf_previous hv hc j.castSucc k.succ ht b hb
  rw [h₂.trans h₁.symm, hw] at hz
  exact hne (Option.some.inj hz)

/-- The two arc lists of the three kinds of operations. The unused labels are isolated. -/
private def gadget {n : ℕ} (darts : List (Fin n × Fin n)) (k : ℕ) :
    CodeGenerationWithUnlimitedRegistersInstance :=
  (5 * (n + darts.length) + 1,
    (List.finRange n).flatMap (fun v =>
      [(5 * v.val + 2, 5 * v.val + 1, true), (5 * v.val + 2, 0, false)]) ++
    (List.finRange darts.length).flatMap (fun j =>
      [(5 * j.val + 4, 5 * j.val + 3, true), (5 * j.val + 4, 5 * darts[j].1.val + 2, false),
       (5 * j.val + 5, 5 * j.val + 4, true), (5 * j.val + 5, 5 * darts[j].2.val + 1, false)]),
    n + 2 * darts.length + k)

variable {n k : ℕ} {darts : List (Fin n × Fin n)}

/-- The leaf consumed at a vertex of the input graph. -/
private def endpoint (darts : List (Fin n × Fin n)) (k : ℕ) (v : Fin n) :
    Fin (gadget darts k).1 :=
  ⟨5 * v.val + 1, by have := v.isLt; change _ < 5 * (n + darts.length) + 1; omega⟩

/-- The result of consuming an endpoint leaf. -/
private def visit (darts : List (Fin n × Fin n)) (k : ℕ) (v : Fin n) :
    Fin (gadget darts k).1 :=
  ⟨5 * v.val + 2, by have := v.isLt; change _ < 5 * (n + darts.length) + 1; omega⟩

/-- The first operation for a directed edge reads the visit result of its source. -/
private def prepare (darts : List (Fin n × Fin n)) (k : ℕ) (j : Fin darts.length) :
    Fin (gadget darts k).1 :=
  ⟨5 * j.val + 4, by have := j.isLt; change _ < 5 * (n + darts.length) + 1; omega⟩

/-- The second operation for a directed edge reads the endpoint leaf of its target. -/
private def checkEdge (darts : List (Fin n × Fin n)) (k : ℕ) (j : Fin darts.length) :
    Fin (gadget darts k).1 :=
  ⟨5 * j.val + 5, by have := j.isLt; change _ < 5 * (n + darts.length) + 1; omega⟩

private theorem mem_gadget {v w : ℕ} {b : Bool} :
    (v, w, b) ∈ (gadget darts k).2.1 ↔
      (∃ x : Fin n, v = 5 * x.val + 2 ∧
        ((w = 5 * x.val + 1 ∧ b = true) ∨ (w = 0 ∧ b = false))) ∨
      ∃ j : Fin darts.length,
        (v = 5 * j.val + 4 ∧
          ((w = 5 * j.val + 3 ∧ b = true) ∨ (w = 5 * darts[j].1.val + 2 ∧ b = false))) ∨
        (v = 5 * j.val + 5 ∧
          ((w = 5 * j.val + 4 ∧ b = true) ∨ (w = 5 * darts[j].2.val + 1 ∧ b = false))) := by
  simp only [gadget, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨x, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ |
      ⟨j, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inl ⟨x, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨x, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨j, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact Or.inr ⟨j, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    · exact Or.inr ⟨j, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact Or.inr ⟨j, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
  · rintro (⟨x, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨j, ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩)
    · exact Or.inl ⟨x, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact Or.inl ⟨x, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · exact Or.inr ⟨j, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact Or.inr ⟨j, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · exact Or.inr ⟨j, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    · exact Or.inr ⟨j, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩

private theorem endpoint_leaf (v : Fin n) : IsLeaf (gadget darts k) (endpoint darts k v) := by
  intro w h
  obtain ⟨b, hb⟩ := h
  have hmem := mem_gadget.mp hb
  simp only [endpoint] at hmem
  rcases hmem with ⟨x, hx, _⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, _⟩⟩ <;> omega

private theorem visit_nonleaf (v : Fin n) : ¬ IsLeaf (gadget darts k) (visit darts k v) :=
  fun h => h (endpoint darts k v) ⟨true, mem_gadget.mpr (Or.inl ⟨v, rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩

private theorem prepare_nonleaf (j : Fin darts.length) :
    ¬ IsLeaf (gadget darts k) (prepare darts k j) :=
  fun h => h (visit darts k darts[j].1)
    ⟨false, mem_gadget.mpr (Or.inr ⟨j, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩)⟩

private theorem checkEdge_nonleaf (j : Fin darts.length) :
    ¬ IsLeaf (gadget darts k) (checkEdge darts k j) :=
  fun h => h (prepare darts k j)
    ⟨true, mem_gadget.mpr (Or.inr ⟨j, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩)⟩

private theorem checkEdge_root (j : Fin darts.length) (v : Fin (gadget darts k).1) :
    ¬ (Graph (gadget darts k)).Adj v (checkEdge darts k j) := by
  rintro ⟨b, hb⟩
  have hm := mem_gadget.mp hb
  simp only [checkEdge] at hm
  rcases hm with ⟨x, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
    ⟨y, ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩⟩ <;> omega

private theorem visit_root_or_source (v : Fin n) :
    (∀ w, ¬ (Graph (gadget darts k)).Adj w (visit darts k v)) ∨
      ∃ j : Fin darts.length, darts[j].1 = v := by
  by_cases h : ∃ j : Fin darts.length, darts[j].1 = v
  · exact Or.inr h
  · refine Or.inl fun w hw => ?_
    obtain ⟨b, hb⟩ := hw
    have hm := mem_gadget.mp hb
    simp only [visit] at hm
    rcases hm with ⟨x, _, ⟨he, _⟩ | ⟨he, _⟩⟩ |
      ⟨j, ⟨_, ⟨he, _⟩ | ⟨he, _⟩⟩ | ⟨_, ⟨he, _⟩ | ⟨he, _⟩⟩⟩ <;> try omega
    exact h ⟨j, Fin.ext (by omega)⟩

private theorem visit_left (v : Fin n) (w : Fin (gadget darts k).1)
    (h : ((visit darts k v).val, w.val, true) ∈ (gadget darts k).2.1) :
    w = endpoint darts k v := by
  have hm := mem_gadget.mp h
  apply Fin.ext
  simp only [visit, endpoint] at hm ⊢
  rcases hm with ⟨x, hx, ⟨he, _⟩ | ⟨_, he⟩⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, _⟩⟩
  all_goals first | omega | contradiction

private theorem prepare_right (j : Fin darts.length) (w : Fin (gadget darts k).1)
    (h : ((prepare darts k j).val, w.val, false) ∈ (gadget darts k).2.1) :
    w = visit darts k darts[j].1 := by
  have hm := mem_gadget.mp h
  apply Fin.ext
  simp only [prepare, visit] at hm ⊢
  rcases hm with ⟨x, hx, _⟩ | ⟨y, ⟨hy, ⟨_, he⟩ | ⟨hw, _⟩⟩ | ⟨hy, _⟩⟩
  · omega
  · contradiction
  · have hyj : y = j := Fin.ext (by omega)
    simpa [hyj] using hw
  · omega

private theorem checkEdge_inputs (j : Fin darts.length) (u w : Fin (gadget darts k).1)
    (hl : ((checkEdge darts k j).val, u.val, true) ∈ (gadget darts k).2.1)
    (hr : ((checkEdge darts k j).val, w.val, false) ∈ (gadget darts k).2.1) :
    u = prepare darts k j ∧ w = endpoint darts k darts[j].2 := by
  have h₁ := mem_gadget.mp hl
  have h₂ := mem_gadget.mp hr
  simp only [checkEdge] at h₁ h₂
  constructor
  · apply Fin.ext
    change u.val = 5 * j.val + 4
    rcases h₁ with ⟨x, hx, _⟩ | ⟨y, ⟨hy, _⟩ | ⟨hy, ⟨hw, _⟩ | ⟨_, he⟩⟩⟩
    all_goals first | omega | contradiction
  · apply Fin.ext
    change w.val = 5 * darts[j].2.val + 1
    rcases h₂ with ⟨x, hx, _⟩ | ⟨y, ⟨hy, _⟩ | ⟨hy, ⟨_, he⟩ | ⟨hw, _⟩⟩⟩
    · omega
    · omega
    · contradiction
    · have hyj : y = j := Fin.ext (by omega)
      simpa [hyj] using hw

private theorem Trace.visit_operation (t : Trace (gadget darts k)) (v : Fin n)
    {j : Fin t.program.length} (hj : t.effect j = (true, some (visit darts k v))) :
    ∃ a, t.state j.castSucc a = some (endpoint darts k v) ∧
      t.state j.succ a = some (visit darts k v) := by
  obtain ⟨a, b, u, w, ha, _, hl, _, hn⟩ := t.operation hj
  exact ⟨a, visit_left v u hl ▸ ha, by simp [hn]⟩

private theorem Trace.edge_order (t : Trace (gadget darts k)) (d : Fin darts.length)
    {j : Fin t.program.length} (hj : t.effect j = (true, some (checkEdge darts k d))) :
    ∃ l : Fin t.program.length, l.val < j.val ∧
      t.effect l = (true, some (visit darts k darts[d].1)) ∧
      ∃ b, t.state j.castSucc b = some (endpoint darts k darts[d].2) := by
  obtain ⟨a, b, u, w, ha, hb, hl, hr, _⟩ := t.operation hj
  obtain ⟨rfl, rfl⟩ := checkEdge_inputs d u w hl hr
  obtain ⟨m, hm, hpm⟩ := t.produced_before (prepare_nonleaf d) j.castSucc ⟨a, ha⟩
  obtain ⟨_, b', _, w', _, hb', _, hr', _⟩ := t.operation hpm
  have hw' := prepare_right d w' hr'
  obtain ⟨l, hl', hvl⟩ :=
    t.produced_before (visit_nonleaf darts[d].1) m.castSucc ⟨b', hw' ▸ hb'⟩
  exact ⟨l, Nat.lt_trans hl' hm, hvl, b, hb⟩

/-- In a feasible computation the copied endpoint leaves form a vertex cover. -/
private theorem gadget_sound
    (symm : ∀ d : Fin darts.length, ∃ e : Fin darts.length,
      darts[e] = (darts[d].2, darts[d].1))
    (h : CodeGenerationWithUnlimitedRegistersFeasible (gadget darts k)) :
    ∃ c : Finset (Fin n), c.card ≤ k ∧
      ∀ j : Fin darts.length, darts[j].1 ∈ c ∨ darts[j].2 ∈ c := by
  classical
  obtain ⟨p, hp, s, h₀, hu, hs, hr⟩ := h
  let t : Trace (gadget darts k) := ⟨p, s, h₀, hu, hs, hr⟩
  have hchecks (j : Fin darts.length) :
      ∃ l, t.effect l = (true, some (checkEdge darts k j)) := by
    obtain ⟨time, htime⟩ := t.root (checkEdge darts k j) (checkEdge_root j)
    obtain ⟨l, _, hl⟩ := t.produced_before (checkEdge_nonleaf j) time htime
    exact ⟨l, hl⟩
  have hprepare (j : Fin darts.length) :
      ∃ l, t.effect l = (true, some (prepare darts k j)) := by
    obtain ⟨l, hl⟩ := hchecks j
    obtain ⟨a, _, u, w, ha, _, hleft, hright, _⟩ := t.operation hl
    have he := (checkEdge_inputs j u w hleft hright).1
    obtain ⟨m, _, hm⟩ := t.produced_before (prepare_nonleaf j) l.castSucc ⟨a, he ▸ ha⟩
    exact ⟨m, hm⟩
  have hvisits (v : Fin n) : ∃ l, t.effect l = (true, some (visit darts k v)) := by
    rcases visit_root_or_source (darts := darts) (k := k) v with hv | ⟨j, hj⟩
    · obtain ⟨time, htime⟩ := t.root (visit darts k v) hv
      obtain ⟨l, _, hl⟩ := t.produced_before (visit_nonleaf v) time htime
      exact ⟨l, hl⟩
    · obtain ⟨m, hm⟩ := hchecks j
      obtain ⟨l, _, hl, _⟩ := t.edge_order j hm
      exact ⟨l, hj ▸ hl⟩
  let c : Finset (Fin n) := Finset.univ.filter fun v =>
    ∃ l, t.effect l = (false, some (endpoint darts k v))
  have hmem (v : Fin n) :
      v ∈ c ↔ ∃ l, t.effect l = (false, some (endpoint darts k v)) := by simp [c]
  choose vTime hvTime using hvisits
  choose pTime hpTime using hprepare
  choose cTime hcTime using hchecks
  have hcopies (v : {v // v ∈ c}) :
      ∃ l, t.effect l = (false, some (endpoint darts k v.val)) := (hmem v.val).mp v.property
  choose xTime hxTime using hcopies
  let schedule : Fin n ⊕ (Fin darts.length ⊕ (Fin darts.length ⊕ {v // v ∈ c})) →
      Fin t.program.length :=
    Sum.elim vTime (Sum.elim pTime (Sum.elim cTime xTime))
  have hinj : Function.Injective schedule := by
    intro x y hxy
    have he := congrArg t.effect hxy
    rcases x with x | (x | (x | x)) <;> rcases y with y | (y | (y | y)) <;>
      simp only [schedule, Sum.elim_inl, Sum.elim_inr, hvTime, hpTime, hcTime, hxTime,
        Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
        Fin.ext_iff, endpoint, visit, prepare, checkEdge] at he ⊢ <;>
      first | omega | (apply Subtype.ext; apply Fin.ext; omega)
  have hbound := Fintype.card_le_of_injective schedule hinj
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, t] at hbound
  refine ⟨c, by change p.length ≤ n + 2 * darts.length + k at hp; omega, ?_⟩
  intro j
  by_contra! hj
  have edge_lt (d : Fin darts.length) (hx : darts[d].1 ∉ c) (hy : darts[d].2 ∉ c) :
      (vTime darts[d].1).val < (vTime darts[d].2).val := by
    obtain ⟨l, hl, hvl, b, hb⟩ := t.edge_order d (hcTime d)
    obtain ⟨a, ha, hw⟩ := t.visit_operation darts[d].1 hvl
    obtain ⟨a', ha', hw'⟩ := t.visit_operation darts[d].1 (hvTime darts[d].1)
    obtain ⟨a'', ha'', hw''⟩ := t.visit_operation darts[d].2 (hvTime darts[d].2)
    have hne (v : Fin n) : visit darts k v ≠ endpoint darts k v := by
      intro heq
      have := congrArg Fin.val heq
      simp only [visit, endpoint] at this
      omega
    have h₁ := t.read_le_consumption (endpoint_leaf _) (not_exists.mp (mt (hmem _).mpr hx))
      ha ha' hw (hne _)
    have h₂ := t.read_le_consumption (endpoint_leaf _) (not_exists.mp (mt (hmem _).mpr hy))
      ha'' hb hw'' (hne _)
    exact lt_of_le_of_lt h₁ (lt_of_lt_of_le hl h₂)
  obtain ⟨e, he⟩ := symm j
  have h₁ := edge_lt j hj.1 hj.2
  have h₂ := edge_lt e (by simpa [he] using hj.2) (by simpa [he] using hj.1)
  rw [he] at h₂
  exact (Nat.lt_asymm h₁ h₂)

/-- An instruction list with prescribed starting and ending registers. -/
private inductive Execution (i : CodeGenerationWithUnlimitedRegistersInstance) :
    Registers i.1 → List Instruction → Registers i.1 → Prop
  | nil (s) : Execution i s [] s
  | cons {s m t a p} : Step i s a m → Execution i m p t → Execution i s (a :: p) t

private theorem Execution.append {s m t : Registers i.1} {p q : List Instruction}
    (hp : Execution i s p m) (hq : Execution i m q t) : Execution i s (p ++ q) t := by
  induction hp with
  | nil => exact hq
  | cons hstep _ ih => exact .cons hstep (ih hq)

private theorem Execution.indexed {s t : Registers i.1} {p : List Instruction}
    (h : Execution i s p t) :
    ∃ states : Fin (p.length + 1) → Registers i.1, states 0 = s ∧ states (Fin.last _) = t ∧
      ∀ j : Fin p.length, Step i (states j.castSucc) p[j] (states j.succ) := by
  induction h with
  | nil s => exact ⟨fun _ => s, rfl, rfl, fun j => absurd j.isLt (Nat.not_lt_zero _)⟩
  | @cons s m t a p hstep _ ih =>
    obtain ⟨states, h₀, hend, hs⟩ := ih
    refine ⟨Fin.cases (motive := fun _ => Registers i.1) s states, rfl, hend, ?_⟩
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · change Step i s a (states 0)
      rw [h₀]
      exact hstep
    · simpa using hs k

/-- Run a list of blocks, each of which writes one register by the end of the block. -/
private def batch {α : Type} (reg : α → ℕ) (value : α → Option (Fin i.1))
    (xs : List α) (s : Registers i.1) : Registers i.1 :=
  xs.foldl (fun t x => Function.update t (reg x) (value x)) s

private theorem batch_preserve {α : Type} (reg : α → ℕ) (value : α → Option (Fin i.1))
    (xs : List α) {s : Registers i.1} {r : ℕ}
    (h : ∀ x ∈ xs, r ≠ reg x) : batch reg value xs s r = s r := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [show batch reg value (x :: xs) s = batch reg value xs
      (Function.update s (reg x) (value x)) from rfl]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), Function.update_of_ne]
    exact h x List.mem_cons_self

private theorem batch_written {α : Type} (reg : α → ℕ) (value : α → Option (Fin i.1))
    (hinj : Function.Injective reg) (xs : List α) {s : Registers i.1} {x : α}
    (hx : x ∈ xs) : batch reg value xs s (reg x) = value x := by
  induction xs generalizing s with
  | nil => simp at hx
  | cons y ys ih =>
    rw [show batch reg value (y :: ys) s = batch reg value ys
      (Function.update s (reg y) (value y)) from rfl]
    by_cases h : x ∈ ys
    · exact ih h
    · have he : x = y := (List.mem_cons.mp hx).resolve_right h
      subst y
      rw [batch_preserve, Function.update_self]
      exact fun z hz he => h ((hinj he).symm ▸ hz)

/-- Execute independent blocks from the same snapshot of their input registers. -/
private theorem batch_execution {α : Type} (reg : α → ℕ) (value : α → Option (Fin i.1))
    (program : α → List Instruction) (xs : List α) (s : Registers i.1)
    (hn : xs.Nodup)
    (h : ∀ x ∈ xs, ∀ t : Registers i.1,
      (∀ r, (∀ y ∈ xs, y ≠ x → r ≠ reg y) → t r = s r) →
      Execution i t (program x) (Function.update t (reg x) (value x))) :
    Execution i s (xs.flatMap program) (batch reg value xs s) := by
  induction xs generalizing s with
  | nil => exact .nil _
  | cons x xs ih =>
    have h₁ := h x List.mem_cons_self s (fun _ _ => rfl)
    obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
    refine h₁.append (ih _ hn ?_)
    intro y hy t hagree
    apply h y (List.mem_cons_of_mem _ hy) t
    intro r hr
    rw [hagree r (fun z hz hne => hr z (List.mem_cons_of_mem _ hz) hne)]
    exact Function.update_of_ne (hr x List.mem_cons_self (fun he => hnot (he.symm ▸ hy))) _ _

/-- The shared right operand of each visit. -/
private def zeroLeaf (darts : List (Fin n × Fin n)) (k : ℕ) : Fin (gadget darts k).1 :=
  ⟨0, by change 0 < 5 * (n + darts.length) + 1; omega⟩

/-- The initial left operand of the two operations for a directed edge. -/
private def edgeLeaf (darts : List (Fin n × Fin n)) (k : ℕ) (j : Fin darts.length) :
    Fin (gadget darts k).1 :=
  ⟨5 * j.val + 3, by have := j.isLt; change _ < 5 * (n + darts.length) + 1; omega⟩

private theorem zeroLeaf_isLeaf : IsLeaf (gadget darts k) (zeroLeaf darts k) := by
  rintro w ⟨b, hb⟩
  have hm := mem_gadget.mp hb
  simp only [zeroLeaf] at hm
  rcases hm with ⟨x, hx, _⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, _⟩⟩ <;> omega

private theorem edgeLeaf_isLeaf (j : Fin darts.length) :
    IsLeaf (gadget darts k) (edgeLeaf darts k j) := by
  rintro w ⟨b, hb⟩
  have hm := mem_gadget.mp hb
  simp only [edgeLeaf] at hm
  rcases hm with ⟨x, hx, _⟩ | ⟨d, ⟨hd, _⟩ | ⟨hd, _⟩⟩ <;> omega

open Classical in
/-- Initially, each leaf is stored in the register with the same index. -/
private noncomputable def initial (darts : List (Fin n × Fin n)) (k : ℕ) :
    Registers (gadget darts k).1 :=
  fun r => if hr : r < (gadget darts k).1 then
    if IsLeaf (gadget darts k) ⟨r, hr⟩ then some ⟨r, hr⟩ else none
  else none

private theorem initial_some {r : ℕ} {v : Fin (gadget darts k).1} :
    initial darts k r = some v ↔ r = v.val ∧ IsLeaf (gadget darts k) v := by
  classical
  unfold initial
  split
  · rename_i hr
    by_cases hl : IsLeaf (gadget darts k) ⟨r, hr⟩
    · simp only [hl, ite_true, Option.some.injEq, Fin.ext_iff]
      exact ⟨fun h => ⟨h, (Fin.ext h : (⟨r, hr⟩ : Fin (gadget darts k).1) = v) ▸ hl⟩,
        And.left⟩
    · simp only [hl, ite_false]
      refine ⟨by simp, fun ⟨h, hv⟩ => ?_⟩
      have he : (⟨r, hr⟩ : Fin (gadget darts k).1) = v := Fin.ext h
      exact (hl (he.symm ▸ hv)).elim
  · rename_i hr
    exact ⟨by simp, fun ⟨h, _⟩ => (hr (h ▸ v.isLt)).elim⟩

/-- Copy the selected leaves into the registers reserved for keeping them. -/
private def copyProgram (v : Fin n) : List Instruction :=
  [.copy (5 * v.val + 2) (5 * v.val + 1)]

private theorem copy_batch (vs : List (Fin n)) (hn : vs.Nodup) :
    Execution (gadget darts k) (initial darts k) (vs.flatMap copyProgram)
      (batch (fun v => 5 * v.val + 2)
        (fun v => some (endpoint darts k v)) vs (initial darts k)) := by
  apply batch_execution (hn := hn)
  intro v _ s hs
  have hval : s (5 * v.val + 1) = some (endpoint darts k v) := by
    rw [hs _ (fun w _ _ => by omega)]
    exact initial_some.mpr ⟨rfl, endpoint_leaf v⟩
  refine Execution.cons ?_ (.nil _)
  change Function.update s (5 * v.val + 2) (some (endpoint darts k v)) =
    Function.update s (5 * v.val + 2) (s (5 * v.val + 1))
  rw [hval]

/-- Visit the vertices in a batch using their original endpoint registers. -/
private def visitProgram (v : Fin n) : List Instruction := [.op (5 * v.val + 1) 0]

private theorem visit_batch (vs : List (Fin n)) (hn : vs.Nodup)
    (s : Registers (gadget darts k).1)
    (hzero : s 0 = some (zeroLeaf darts k))
    (hread : ∀ v ∈ vs, s (5 * v.val + 1) = some (endpoint darts k v)) :
    Execution (gadget darts k) s (vs.flatMap visitProgram)
      (batch (fun v => 5 * v.val + 1) (fun v => some (visit darts k v)) vs s) := by
  apply batch_execution (hn := hn)
  intro v hv t ht
  have hl : t (5 * v.val + 1) = some (endpoint darts k v) := by
    rw [ht _ (fun w _ hne he => hne (Fin.ext (by omega)))]
    exact hread v hv
  have hr : t 0 = some (zeroLeaf darts k) := by
    rw [ht _ (fun w _ _ => by omega)]
    exact hzero
  refine Execution.cons ⟨visit darts k v, endpoint darts k v, zeroLeaf darts k, hl, hr,
    mem_gadget.mpr (Or.inl ⟨v, rfl, Or.inl ⟨rfl, rfl⟩⟩),
    mem_gadget.mpr (Or.inl ⟨v, rfl, Or.inr ⟨rfl, rfl⟩⟩), rfl⟩ (.nil _)

/-- The register read for an endpoint is its copy when available. -/
private def readEndpoint (c : Finset (Fin n)) (v : Fin n) : ℕ :=
  if v ∈ c then 5 * v.val + 2 else 5 * v.val + 1

/-- Compute the two operations associated with a directed edge. -/
private def edgeProgram (c : Finset (Fin n)) (j : Fin darts.length) : List Instruction :=
  [.op (5 * j.val + 3) (5 * darts[j].1.val + 1),
   .op (5 * j.val + 3) (readEndpoint c darts[j].2)]

private theorem edge_batch (c : Finset (Fin n)) (ds : List (Fin darts.length)) (hn : ds.Nodup)
    (s : Registers (gadget darts k).1)
    (hwork : ∀ j ∈ ds, s (5 * j.val + 3) = some (edgeLeaf darts k j))
    (hsource : ∀ j ∈ ds, s (5 * darts[j].1.val + 1) = some (visit darts k darts[j].1))
    (htarget : ∀ j ∈ ds, s (readEndpoint c darts[j].2) = some (endpoint darts k darts[j].2)) :
    Execution (gadget darts k) s (ds.flatMap (edgeProgram c))
      (batch (fun j => 5 * j.val + 3) (fun j => some (checkEdge darts k j)) ds s) := by
  apply batch_execution (hn := hn)
  intro j hj t ht
  have h₁ : t (5 * j.val + 3) = some (edgeLeaf darts k j) := by
    rw [ht _ (fun d _ hne he => hne (Fin.ext (by omega)))]
    exact hwork j hj
  have h₂ : t (5 * darts[j].1.val + 1) = some (visit darts k darts[j].1) := by
    rw [ht _ (fun _ _ _ => by omega)]
    exact hsource j hj
  have hne (j' : Fin darts.length) : readEndpoint c darts[j].2 ≠ 5 * j'.val + 3 := by
    unfold readEndpoint
    split <;> omega
  have h₃ : t (readEndpoint c darts[j].2) = some (endpoint darts k darts[j].2) := by
    rw [ht _ (fun d _ _ => hne d)]
    exact htarget j hj
  let u := Function.update t (5 * j.val + 3) (some (prepare darts k j))
  apply Execution.cons (m := u)
  · exact ⟨prepare darts k j, edgeLeaf darts k j, visit darts k darts[j].1, h₁, h₂,
      mem_gadget.mpr (Or.inr ⟨j, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩),
      mem_gadget.mpr (Or.inr ⟨j, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩), rfl⟩
  · refine Execution.cons ⟨checkEdge darts k j, prepare darts k j, endpoint darts k darts[j].2,
      Function.update_self .., ?_,
      mem_gadget.mpr (Or.inr ⟨j, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩),
      mem_gadget.mpr (Or.inr ⟨j, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩), ?_⟩ (.nil _)
    · rwa [show u (readEndpoint c darts[j].2) = t (readEndpoint c darts[j].2)
        from Function.update_of_ne (hne j) ..]
    · simp [u, Function.update_idem]

private theorem root_kind {v : Fin (gadget darts k).1}
    (hr : ∀ w, ¬ (Graph (gadget darts k)).Adj w v) (hl : ¬ IsLeaf (gadget darts k) v) :
    (∃ x, v = visit darts k x) ∨ ∃ j, v = checkEdge darts k j := by
  classical
  have he : ∃ w, (Graph (gadget darts k)).Adj v w := not_forall_not.mp hl
  obtain ⟨w, b, hw⟩ := he
  rcases mem_gadget.mp hw with ⟨x, hx, _⟩ | ⟨j, ⟨hj, _⟩ | ⟨hj, _⟩⟩
  · exact Or.inl ⟨x, Fin.ext hx⟩
  · have hv : v = prepare darts k j := Fin.ext hj
    subst v
    exact (hr (checkEdge darts k j)
      ⟨true, mem_gadget.mpr (Or.inr ⟨j, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩)⟩).elim
  · exact Or.inr ⟨j, Fin.ext hj⟩

private theorem sum_map_const {α : Type} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = c * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]
    omega

private theorem filter_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun a => !p a).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx] <;> omega

/-- Preserve the cover leaves, then finish the cover vertices and their edges before the rest. -/
private theorem gadget_complete (c : Finset (Fin n)) (hc : c.card ≤ k)
    (hcover : ∀ j : Fin darts.length, darts[j].1 ∈ c ∨ darts[j].2 ∈ c) :
    CodeGenerationWithUnlimitedRegistersFeasible (gadget darts k) := by
  classical
  let selected := (List.finRange n).filter fun v => decide (v ∈ c)
  let remaining := (List.finRange n).filter fun v => !decide (v ∈ c)
  let early := (List.finRange darts.length).filter fun j => decide (darts[j].1 ∈ c)
  let late := (List.finRange darts.length).filter fun j => !decide (darts[j].1 ∈ c)
  have hsel (v : Fin n) : v ∈ selected ↔ v ∈ c := by simp [selected]
  have hrem (v : Fin n) : v ∈ remaining ↔ v ∉ c := by simp [remaining]
  have hear (j : Fin darts.length) : j ∈ early ↔ darts[j].1 ∈ c := by simp [early]
  have hlate (j : Fin darts.length) : j ∈ late ↔ darts[j].1 ∉ c := by simp [late]
  have hn := List.nodup_finRange n
  have hd := List.nodup_finRange darts.length
  let vreg (v : Fin n) := 5 * v.val + 1
  let creg (v : Fin n) := 5 * v.val + 2
  let dreg (j : Fin darts.length) := 5 * j.val + 3
  let s₀ := initial darts k
  let s₁ := batch creg (fun v => some (endpoint darts k v)) selected s₀
  let s₂ := batch vreg (fun v => some (visit darts k v)) selected s₁
  let s₃ := batch dreg (fun j => some (checkEdge darts k j)) early s₂
  let s₄ := batch vreg (fun v => some (visit darts k v)) remaining s₃
  let s₅ := batch dreg (fun j => some (checkEdge darts k j)) late s₄
  have vi : Function.Injective vreg := fun _ _ h => Fin.ext (by dsimp [vreg] at h; omega)
  have ci : Function.Injective creg := fun _ _ h => Fin.ext (by dsimp [creg] at h; omega)
  have di : Function.Injective dreg := fun _ _ h => Fin.ext (by dsimp [dreg] at h; omega)
  have keep₁ {r : ℕ} (hr : ∀ v ∈ selected, r ≠ creg v) : s₁ r = s₀ r :=
    batch_preserve _ _ _ hr
  have keep₂ {r : ℕ} (hr : ∀ v ∈ selected, r ≠ vreg v) : s₂ r = s₁ r :=
    batch_preserve _ _ _ hr
  have keep₃ {r : ℕ} (hr : ∀ j ∈ early, r ≠ dreg j) : s₃ r = s₂ r :=
    batch_preserve _ _ _ hr
  have keep₄ {r : ℕ} (hr : ∀ v ∈ remaining, r ≠ vreg v) : s₄ r = s₃ r :=
    batch_preserve _ _ _ hr
  have keep₅ {r : ℕ} (hr : ∀ j ∈ late, r ≠ dreg j) : s₅ r = s₄ r :=
    batch_preserve _ _ _ hr
  have work₁ (v : Fin n) : s₁ (vreg v) = some (endpoint darts k v) := by
    rw [keep₁ (fun w _ => by dsimp [vreg, creg]; omega)]
    exact initial_some.mpr ⟨rfl, endpoint_leaf v⟩
  have copy₁ (v : Fin n) (hv : v ∈ c) : s₁ (creg v) = some (endpoint darts k v) :=
    batch_written _ _ ci _ ((hsel v).mpr hv)
  have copy₄ (v : Fin n) (hv : v ∈ c) : s₄ (creg v) = some (endpoint darts k v) := by
    rw [keep₄ (fun w _ => by dsimp [vreg, creg]; omega),
      keep₃ (fun j _ => by dsimp [dreg, creg]; omega),
      keep₂ (fun w _ => by dsimp [vreg, creg]; omega)]
    exact copy₁ v hv
  have visited₂ (v : Fin n) (hv : v ∈ c) : s₂ (vreg v) = some (visit darts k v) :=
    batch_written _ _ vi _ ((hsel v).mpr hv)
  have unvisited₂ (v : Fin n) (hv : v ∉ c) : s₂ (vreg v) = some (endpoint darts k v) := by
    rw [keep₂ (r := vreg v) (fun w hw he => hv ((hsel v).mp ((vi he).symm ▸ hw)))]
    exact work₁ v
  have edge₂ (j : Fin darts.length) : s₂ (dreg j) = some (edgeLeaf darts k j) := by
    rw [keep₂ (fun w _ => by dsimp [dreg, vreg]; omega),
      keep₁ (fun w _ => by dsimp [dreg, creg]; omega)]
    exact initial_some.mpr ⟨rfl, edgeLeaf_isLeaf j⟩
  have common₁ : s₁ 0 = some (zeroLeaf darts k) := by
    rw [keep₁ (fun w _ => by dsimp [creg]; omega)]
    exact initial_some.mpr ⟨rfl, zeroLeaf_isLeaf⟩
  have common₃ : s₃ 0 = some (zeroLeaf darts k) := by
    rw [keep₃ (fun w _ => by dsimp [dreg]; omega), keep₂ (fun w _ => by dsimp [vreg]; omega)]
    exact common₁
  have run₁ := copy_batch (darts := darts) (k := k) selected (hn.filter _)
  have run₂ := visit_batch selected (hn.filter _) s₁ common₁ (fun v _ => work₁ v)
  have run₃ := edge_batch c early (hd.filter _) s₂ (fun j _ => edge₂ j)
    (fun j hj => visited₂ _ ((hear j).mp hj)) (by
      intro j _
      by_cases h : darts[j].2 ∈ c
      · simp only [readEndpoint, h, ite_true]
        change s₂ (creg darts[j].2) = _
        rw [keep₂ (fun w _ => by dsimp [vreg, creg]; omega)]
        exact copy₁ _ h
      · simpa only [readEndpoint, h, ite_false, vreg] using unvisited₂ darts[j].2 h)
  have run₄ := visit_batch remaining (hn.filter _) s₃ common₃ (by
    intro v hv
    change s₃ (vreg v) = _
    rw [keep₃ (fun j _ => by dsimp [vreg, dreg]; omega)]
    exact unvisited₂ v ((hrem v).mp hv))
  have visited₄ (v : Fin n) : s₄ (vreg v) = some (visit darts k v) := by
    by_cases hv : v ∈ c
    · rw [keep₄ (r := vreg v) (fun w hw he => (hrem v).mp ((vi he).symm ▸ hw) hv)]
      rw [keep₃ (fun j _ => by dsimp [vreg, dreg]; omega)]
      exact visited₂ v hv
    · exact batch_written _ _ vi _ ((hrem v).mpr hv)
  have run₅ := edge_batch c late (hd.filter _) s₄ (by
      intro j hj
      change s₄ (dreg j) = _
      rw [keep₄ (fun w _ => by dsimp [vreg, dreg]; omega),
        keep₃ (r := dreg j) (fun d hdj he => (hlate j).mp hj ((hear j).mp ((di he).symm ▸ hdj)))]
      exact edge₂ j)
    (fun j _ => visited₄ darts[j].1) (by
      intro j hj
      have hy := (hcover j).resolve_left ((hlate j).mp hj)
      simpa only [readEndpoint, hy, ite_true, creg] using copy₄ darts[j].2 hy)
  obtain ⟨states, hstart, hend, hsteps⟩ := (run₁.append
    (run₂.append (run₃.append (run₄.append run₅)))).indexed
  refine ⟨_, ?_, states, ?_, ?_, hsteps, ?_⟩
  · have hvertices : selected.length + remaining.length = n := by
      simpa only [selected, remaining, List.length_finRange] using
        filter_partition (fun v : Fin n => decide (v ∈ c)) (List.finRange n)
    have hedges : early.length + late.length = darts.length := by
      simpa only [early, late, List.length_finRange] using
        filter_partition (fun j => decide (darts[j].1 ∈ c)) (List.finRange darts.length)
    have hselected : selected.length = c.card := by
      have h : selected.toFinset = c := Finset.ext fun v => by
        rw [List.mem_toFinset, hsel]
      rw [← h, List.toFinset_card_of_nodup (hn.filter _)]
    simp only [List.length_append, List.length_flatMap, copyProgram, visitProgram, edgeProgram,
      List.length_cons, List.length_nil, Nat.zero_add, sum_map_const, gadget]
    omega
  · intro r v hv
    rw [hstart] at hv
    exact (initial_some.mp hv).2
  · intro v hv
    refine ⟨v.val, ?_, ?_⟩
    · rw [hstart]
      exact initial_some.mpr ⟨rfl, hv⟩
    · intro r hr
      rw [hstart] at hr
      exact (initial_some.mp hr).1
  · intro v hv
    by_cases hl : IsLeaf (gadget darts k) v
    · refine ⟨0, v.val, ?_⟩
      rw [hstart]
      exact initial_some.mpr ⟨rfl, hl⟩
    · rcases root_kind hv hl with ⟨x, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨Fin.last _, vreg x, ?_⟩
        rw [hend]
        change s₅ (vreg x) = _
        rw [keep₅ (fun j _ => by dsimp [vreg, dreg]; omega)]
        exact visited₄ x
      · refine ⟨Fin.last _, dreg j, ?_⟩
        rw [hend]
        change s₅ (dreg j) = _
        by_cases hj : darts[j].1 ∈ c
        · rw [keep₅ (r := dreg j) (fun d hdj he => (hlate j).mp ((di he).symm ▸ hdj) hj),
            keep₄ (fun w _ => by dsimp [vreg, dreg]; omega)]
          exact batch_written _ _ di _ ((hear j).mpr hj)
        · exact batch_written _ _ di _ ((hlate j).mpr hj)

/-- The arcs go from checks to preparations, then visits, then leaves. -/
private def level (v : ℕ) : ℕ :=
  if v % 5 = 0 ∧ v ≠ 0 then 3 else if v % 5 = 4 then 2 else if v % 5 = 2 then 1 else 0

private theorem gadget_decreases {v w : Fin (gadget darts k).1}
    (h : (Graph (gadget darts k)).Adj v w) : level w.val < level v.val := by
  obtain ⟨b, hb⟩ := h
  have hm := mem_gadget.mp hb
  have h1 (x : ℕ) : level (5 * x + 1) = 0 := by
    have hm' : (5 * x + 1) % 5 = 1 := by omega
    simp [level, hm']
  have h2 (x : ℕ) : level (5 * x + 2) = 1 := by
    have hm' : (5 * x + 2) % 5 = 2 := by omega
    simp [level, hm']
  have h3 (x : ℕ) : level (5 * x + 3) = 0 := by
    have hm' : (5 * x + 3) % 5 = 3 := by omega
    simp [level, hm']
  have h4 (x : ℕ) : level (5 * x + 4) = 2 := by
    have hm' : (5 * x + 4) % 5 = 4 := by omega
    simp [level, hm']
  have h5 (x : ℕ) : level (5 * x + 5) = 3 := by
    have hm' : (5 * x + 5) % 5 = 0 := by omega
    simp [level, hm']
  have h0 : level 0 = 0 := rfl
  rcases hm with ⟨x, hv, ⟨hw, _⟩ | ⟨hw, _⟩⟩ |
    ⟨j, ⟨hv, ⟨hw, _⟩ | ⟨hw, _⟩⟩ | ⟨hv, ⟨hw, _⟩ | ⟨hw, _⟩⟩⟩
  · rw [hw, hv, h1, h2]
    decide
  · rw [hw, hv, h0, h2]
    decide
  · rw [hw, hv, h3, h4]
    decide
  · rw [hw, hv, h2, h4]
    decide
  · rw [hw, hv, h4, h5]
    decide
  · rw [hw, hv, h1, h5]
    decide

private theorem gadget_functional {v w w' : ℕ} {b : Bool}
    (h : (v, w, b) ∈ (gadget darts k).2.1)
    (h' : (v, w', b) ∈ (gadget darts k).2.1) : w = w' := by
  have h₁ := mem_gadget.mp h
  have h₂ := mem_gadget.mp h'
  rcases h₁ with ⟨x, hx, ⟨hw, hb⟩ | ⟨hw, hb⟩⟩ |
    ⟨j, ⟨hj, ⟨hw, hb⟩ | ⟨hw, hb⟩⟩ | ⟨hj, ⟨hw, hb⟩ | ⟨hw, hb⟩⟩⟩ <;>
    rcases h₂ with ⟨y, hy, ⟨hw', hb'⟩ | ⟨hw', hb'⟩⟩ |
      ⟨d, ⟨hd, ⟨hw', hb'⟩ | ⟨hw', hb'⟩⟩ | ⟨hd, ⟨hw', hb'⟩ | ⟨hw', hb'⟩⟩⟩ <;>
    first | omega | (rw [hb] at hb'; contradiction) |
      (have h := Fin.ext (show j.val = d.val by omega); subst d; omega)

private theorem gadget_wellFormed (hpos : 0 < (gadget darts k).2.2) :
    WellFormed (gadget darts k) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, hpos⟩
  · simp only [gadget, List.map_append, List.map_flatMap, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun v _ => by simp, (List.nodup_finRange n).imp ?_⟩
      intro v w hv p hp hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      apply hv
      apply Fin.ext
      rcases hp with rfl | rfl <;> rcases hq with hq | hq <;>
        have he := congrArg Prod.fst hq <;> dsimp at he <;> omega
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => ?_, (List.nodup_finRange darts.length).imp ?_⟩
      · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq]
        split_ands <;> first | trivial | omega
      · intro j d hj p hp hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
        apply hj
        apply Fin.ext
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with hq | hq | hq | hq <;>
          have he := congrArg Prod.fst hq <;> dsimp at he <;> omega
    · intro p hp q hq heq
      subst q
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hp
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hj
      rcases hv with rfl | rfl <;> rcases hj with hj | hj | hj | hj <;>
        have he := congrArg Prod.fst hj <;> dsimp at he <;> omega
  · rintro ⟨v, w, b⟩ h
    change v < 5 * (n + darts.length) + 1 ∧ w < 5 * (n + darts.length) + 1
    rcases mem_gadget.mp h with ⟨x, hv, ⟨hw, _⟩ | ⟨hw, _⟩⟩ |
      ⟨j, ⟨hv, ⟨hw, _⟩ | ⟨hw, _⟩⟩ | ⟨hv, ⟨hw, _⟩ | ⟨hw, _⟩⟩⟩
    · have := x.isLt
      omega
    · have := x.isLt
      omega
    · have := j.isLt
      omega
    · have := j.isLt
      have := darts[j].1.isLt
      omega
    · have := j.isLt
      omega
    · have := j.isLt
      have := darts[j].2.isLt
      omega
  · intro v h
    have hlt : ∀ {x y : Fin (gadget darts k).1},
        Relation.TransGen (Graph (gadget darts k)).Adj x y → level y.val < level x.val := by
      intro x y hxy
      induction hxy with
      | single he => exact gadget_decreases he
      | tail _ he ih => exact (gadget_decreases he).trans ih
    exact (Nat.lt_irrefl _) (hlt h)
  · intro v
    let A := {u : Fin (gadget darts k).1 | (v.val, u.val, true) ∈ (gadget darts k).2.1}
    let B := {u : Fin (gadget darts k).1 | (v.val, u.val, false) ∈ (gadget darts k).2.1}
    have hA : A.Subsingleton := fun _ h₁ _ h₂ => Fin.ext (gadget_functional h₁ h₂)
    have hB : B.Subsingleton := fun _ h₁ _ h₂ => Fin.ext (gadget_functional h₁ h₂)
    have hEq : {u | (Graph (gadget darts k)).Adj v u} = A ∪ B := by
      ext w
      change (∃ b, (v.val, w.val, b) ∈ (gadget darts k).2.1) ↔ w ∈ A ∨ w ∈ B
      exact ⟨fun ⟨b, h⟩ => match b, h with | false, h => Or.inr h | true, h => Or.inl h,
        fun h => h.elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)⟩
    rw [hEq]
    have hbound : (A ∪ B).ncard ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    exact hbound.trans (Nat.add_le_add (Set.ncard_le_one_iff_subsingleton.mpr hA)
      (Set.ncard_le_one_iff_subsingleton.mpr hB))
  · rintro ⟨v, w, b⟩ h ⟨v', w', b'⟩ h' he hne hb
    change v = v' at he
    change b = b' at hb
    subst v'
    subst b'
    exact hne (gadget_functional h h')

/-- The pair at a position of the graph encoding, with its endpoint bounds. -/
private def pairAt (n : ℕ) (j : Fin (pairs n).length) : Fin n × Fin n :=
  let h := mem_pairs.mp (List.getElem_mem j.isLt : (pairs n)[j.val] ∈ pairs n)
  (⟨(pairs n)[j.val].1, h.1.trans h.2⟩, ⟨(pairs n)[j.val].2, h.2⟩)

/-- Each set bit contributes the two orientations of its edge. -/
private def dartsOf (n : ℕ) (bs : List Bool) : List (Fin n × Fin n) :=
  (List.finRange (pairs n).length).flatMap fun j =>
    if bs[j.val]?.getD false then [pairAt n j, (pairAt n j).swap] else []

private theorem pairAt_lt (j : Fin (pairs n).length) : (pairAt n j).1 < (pairAt n j).2 :=
  (mem_pairs.mp (List.getElem_mem j.isLt : (pairs n)[j.val] ∈ pairs n)).1

private theorem dartsOf_mem {bs : List Bool} (hlen : bs.length = (pairs n).length)
    (x y : Fin n) : (x, y) ∈ dartsOf n bs ↔ (toGraph n bs).Adj x y := by
  have at_eq (j : Fin (pairs n).length) :
      adjBits n bs (pairAt n j).1.val (pairAt n j).2.val = bs[j.val]?.getD false := by
    have hj := pairAt_lt j
    rw [adjBits_eq_getElem hlen hj (pairAt n j).2.isLt]
    have he : ((pairAt n j).1.val, (pairAt n j).2.val) = (pairs n)[j.val] := by
      simp only [pairAt]
    have hjidx : (pairs n).idxOf ((pairAt n j).1.val, (pairAt n j).2.val) = j.val := by
      rw [he, (pairs_nodup n).idxOf_getElem]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, hjidx, List.getElem?_eq_getElem
      (show j.val < bs.length by rw [hlen]; exact j.isLt)]
    rfl
  have from_pos (a b : Fin n) (hlt : a < b) (hab : adjBits n bs a.val b.val = true) :
      ∃ j : Fin (pairs n).length, pairAt n j = (a, b) ∧ bs[j.val]?.getD false = true := by
    let j : Fin (pairs n).length := ⟨(pairs n).idxOf (a.val, b.val),
      List.idxOf_lt_length_of_mem (mem_pairs.mpr ⟨hlt, b.isLt⟩)⟩
    have he : (pairs n)[j.val] = (a.val, b.val) := List.getElem_idxOf j.isLt
    have hp : pairAt n j = (a, b) := by
      apply Prod.ext
      · exact Fin.ext (congrArg Prod.fst he)
      · exact Fin.ext (congrArg Prod.snd he)
    refine ⟨j, hp, ?_⟩
    rwa [← at_eq, hp]
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
    by_cases hb : bs[j.val]?.getD false = true
    · have he : (x, y) = pairAt n j ∨ (x, y) = (pairAt n j).swap := by
        simpa [hb] using hj
      have ha : (toGraph n bs).Adj (pairAt n j).1 (pairAt n j).2 :=
        ⟨ne_of_lt (pairAt_lt j), (at_eq j).trans hb⟩
      rcases he with he | he
      · rw [← he] at ha
        exact ha
      · have hswap : (pairAt n j).swap.swap = (y, x) := congrArg Prod.swap he.symm
        have hp : pairAt n j = (y, x) := by rwa [Prod.swap_swap] at hswap
        rw [hp] at ha
        exact ha.symm
    · simp [hb] at hj
  · intro h
    obtain ⟨hne, hb⟩ := h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨j, hj, hbit⟩ := from_pos x y hlt hb
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by simp [hbit, hj]⟩
    · have hb' : adjBits n bs y.val x.val = true := (adjBits_comm _ _ _ _).trans hb
      obtain ⟨j, hj, hbit⟩ := from_pos y x hlt hb'
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by simp [hbit, hj]⟩

private theorem dartsOf_symm {bs : List Bool} (hlen : bs.length = (pairs n).length)
    (j : Fin (dartsOf n bs).length) :
    ∃ e : Fin (dartsOf n bs).length, (dartsOf n bs)[e.val] =
      ((dartsOf n bs)[j.val].2, (dartsOf n bs)[j.val].1) := by
  have hj : ((dartsOf n bs)[j.val].1, (dartsOf n bs)[j.val].2) ∈ dartsOf n bs := by
    exact List.getElem_mem j.isLt
  have h := (dartsOf_mem hlen _ _).mp hj
  obtain ⟨e, he, hget⟩ := List.getElem_of_mem ((dartsOf_mem hlen _ _).mpr h.symm)
  exact ⟨⟨e, he⟩, hget⟩

private theorem feasible_iff_cover {bs : List Bool} (hlen : bs.length = (pairs n).length)
    (hk : k ≤ n) :
    CodeGenerationWithUnlimitedRegistersFeasible (gadget (dartsOf n bs) k) ↔
      ∃ c : Finset (Fin n), c.card = k ∧ (toGraph n bs).IsVertexCover (c : Set (Fin n)) := by
  constructor
  · intro h
    obtain ⟨c, hc, hcover⟩ := gadget_sound (dartsOf_symm hlen) h
    obtain ⟨d, hcd, hd⟩ := Finset.exists_superset_card_eq (s := c) hc (by simpa using hk)
    refine ⟨d, hd, ?_⟩
    intro x y hxy
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem ((dartsOf_mem hlen x y).mpr hxy)
    have hmem := hcover ⟨j, hj⟩
    change ((dartsOf n bs)[j]'hj).1 ∈ c ∨ ((dartsOf n bs)[j]'hj).2 ∈ c at hmem
    rw [he] at hmem
    rcases hmem with hx | hy
    · exact Or.inl (Finset.mem_coe.mpr (hcd hx))
    · exact Or.inr (Finset.mem_coe.mpr (hcd hy))
  · rintro ⟨c, hc, hcover⟩
    apply gadget_complete c hc.le
    intro j
    apply hcover
    apply (dartsOf_mem hlen _ _).mp
    exact List.getElem_mem j.isLt

/-- Use the graph decoder's size checks and handle the empty graph with a fixed yes-instance. -/
private def reduceCover (x : List Bool) : List Bool :=
  match decodeKG x with
  | none => []
  | some (k, n, bs) =>
    if bs.length ≠ (pairs n).length ∨ n < k then []
    else if n = 0 then bitEncode ((0, [], 1) : CodeGenerationWithUnlimitedRegistersInstance)
    else bitEncode (gadget (dartsOf n bs) k)

private theorem output_iff (a : CodeGenerationWithUnlimitedRegistersInstance) :
    codeGenerationWithUnlimitedRegistersDec (bitEncode a) = true ↔
      WellFormed a ∧ CodeGenerationWithUnlimitedRegistersFeasible a := by
  simp [codeGenerationWithUnlimitedRegistersDec, bitDecode_bitEncode]

private theorem codeGeneration_empty_reject :
    codeGenerationWithUnlimitedRegistersDec [] = false := rfl

private theorem codeGeneration_empty_graph_accept :
    codeGenerationWithUnlimitedRegistersDec
      (bitEncode ((0, [], 1) : CodeGenerationWithUnlimitedRegistersInstance)) = true := by
  rw [output_iff]
  refine ⟨⟨by simp, by simp, fun v => Fin.elim0 v, fun v => Fin.elim0 v, by simp, by decide⟩,
    [], by decide, fun _ _ => none, fun _ v => Fin.elim0 v, fun v => Fin.elim0 v,
    fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩

private theorem reduceCover_correct (x : List Bool) :
    vertexCoverDec x = codeGenerationWithUnlimitedRegistersDec (reduceCover x) := by
  cases he : decodeKG x with
  | none =>
    have hv : vertexCoverDec x = false := kgDec_of_decodeKG_eq_none he
    rw [hv, reduceCover, he, codeGeneration_empty_reject]
  | some d =>
    obtain ⟨k, n, bs⟩ := d
    have hcode := decodeKG_eq_some_iff.mp he
    subst x
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bs.length = (pairs n).length
    · simp only [hb, true_and]
      by_cases hk : k ≤ n
      · have hbad : ¬ (bs.length ≠ (pairs n).length ∨ n < k) :=
          fun h => h.elim (fun h => h hb) (fun h => (Nat.not_lt_of_ge hk) h)
        by_cases hn : n = 0
        · subst n
          have hk' : k = 0 := Nat.eq_zero_of_le_zero hk
          subst k
          have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa [pairs] using hb)
          subst bs
          have hout : reduceCover (encodeKG 0 0 []) =
              bitEncode ((0, [], 1) : CodeGenerationWithUnlimitedRegistersInstance) := rfl
          rw [hout, codeGeneration_empty_graph_accept]
          exact ⟨fun _ => rfl, fun _ => ⟨∅, rfl, fun x => Fin.elim0 x⟩⟩
        · have hout : reduceCover (encodeKG k n bs) = bitEncode (gadget (dartsOf n bs) k) := by
            simp [reduceCover, hbad, hn]
          rw [hout, output_iff]
          rw [and_iff_right (gadget_wellFormed (by change 0 < n + 2 * _ + k; omega))]
          exact (feasible_iff_cover hb hk).symm
      · have hlt : n < k := Nat.lt_of_not_ge hk
        have hout : reduceCover (encodeKG k n bs) = [] := by simp [reduceCover, hlt]
        rw [hout, codeGeneration_empty_reject, Bool.false_eq_true, iff_false]
        rintro ⟨c, hc, _⟩
        exact hk (hc ▸ (show c.card ≤ n by simpa using c.card_le_univ))
    · have hout : reduceCover (encodeKG k n bs) = [] := by simp [reduceCover, hb]
      simp [hout, hb, codeGeneration_empty_reject]

section Emit

open Computability Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open ComplexityTheory Turing Function TM2Program
open ComplexityTheory.IsPolyTime (combine)


private abbrev Bits := List Bool

private def pack (x y : Bits) := delimit x ++ y

private theorem pid : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def un (n : ℕ) := List.replicate n false

private def PN (f : Bits → ℕ) := IsPolyTime fun x => un (f x)

private theorem plen {f : Bits → Bits} (hf : IsPolyTime f) : PN (fun x => (f x).length) := by
  simpa [PN, un, Function.comp_def] using hf.comp (polySize Polynomial.X)

private theorem pc (n : ℕ) : PN (fun _ => n) := polyConst _

private theorem padd {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    PN (fun x => f x + g x) := by
  unfold PN un at *
  simpa only [List.replicate_add] using polyAppend hf hg

private theorem PN.pre {f : Bits → ℕ} {g : Bits → Bits} (hf : PN f) (hg : IsPolyTime g) :
    PN (fun x => f (g x)) := hg.comp hf

private def trim (s : Bits) :=
  if (firstFrame s).isEmpty then s else pack (firstFrame s).tail (afterFrame s).tail

private theorem trim_run (n t : ℕ) (y : Bits) (ht : n ≤ t) :
    (trim^[t] (pack (un n) y) |> afterFrame) = y.drop n := by
  induction t generalizing n y with
  | zero => simp [Nat.eq_zero_of_le_zero ht, pack]
  | succ t ih =>
    cases n with
    | zero =>
      rw [iterate_succ_apply, show trim (pack (un 0) y) = pack (un 0) y by simp [trim, pack, un]]
      exact ih 0 y (by omega)
    | succ n =>
      rw [iterate_succ_apply, show trim (pack (un (n+1)) y) = pack (un n) y.tail by
        simp [trim, pack, un, List.replicate_succ], ih n y.tail (by omega)]
      exact List.drop_tail

private theorem pdrop {f : Bits → ℕ} {g : Bits → Bits} (hf : PN f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (g x).drop (f x)) := by
  have h : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) pid
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := h.iterate 3 (fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [pack, length_bitEncode_bits, List.length_append, length_delimit, List.length_tail]
    omega)
  convert ((polyPack hf hg).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run (f x) _ (g x) (by
    simp only [length_bitEncode_bits, List.length_append, length_delimit, un,
      List.length_replicate]
    omega)).symm

private theorem psub {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    PN (fun x => f x - g x) := by
  simpa [PN, un] using plen (pdrop hg hf)

private def work (x : Bits) (i : ℕ) (fuel acc : Bits) :=
  pack x (pack (un i) (pack fuel acc))

private def step (F : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let a := afterFrame s
  let b := afterFrame a
  let i := firstFrame a
  let y := F (firstFrame s) i.tail.length
  if i.isEmpty then s else
    if decide (y.length ≤ (firstFrame b).length) then
      pack (firstFrame s) (pack i.tail (pack ((firstFrame b).drop y.length) (y ++ afterFrame b)))
    else s

private theorem pstep {F : Bits → ℕ → Bits}
    (h : ∀ {x : Bits → Bits} {i : Bits → ℕ}, IsPolyTime x → PN i →
      IsPolyTime (fun s => F (x s) (i s))) : IsPolyTime (step F) := by
  have hi := polyAfterFrame.comp polyFirstFrame
  have hb := polyAfterFrame.comp polyAfterFrame
  have hy := h polyFirstFrame (plen (hi.comp polyTail))
  have hf := hb.comp polyFirstFrame
  exact polyIte (hi.comp polyIsEmpty) pid
    (polyIte ((polyPair hf hy).comp polyLengthLe)
      (polyPack polyFirstFrame (polyPack (hi.comp polyTail)
        (polyPack (pdrop (plen hy) hf) (polyAppend hy (hb.comp polyAfterFrame))))) pid)

private theorem step_bound (F : Bits → ℕ → Bits) (s : Bits) :
    (bitEncode (step F s)).length ≤ (bitEncode s).length + 9 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  simp only [step, length_bitEncode_bits, decide_eq_true_eq]
  split_ifs with h₁ h₂ <;> try simp only [pack, List.length_append, length_delimit,
    List.length_tail, List.length_drop] at h₂ ⊢
  all_goals omega

private theorem work_run (F : Bits → ℕ → Bits) (x : Bits) (M : ℕ) (t i : ℕ)
    (fuel acc : Bits) (ht : i ≤ t) (hf : i * M ≤ fuel.length)
    (h : ∀ j < i, (F x j).length ≤ M) :
    afterFrame (afterFrame (afterFrame ((step F)^[t] (work x i fuel acc)))) =
      (List.range i).flatMap (F x) ++ acc := by
  induction t generalizing i fuel acc with
  | zero => simp [Nat.eq_zero_of_le_zero ht, work, pack]
  | succ t ih =>
    rw [iterate_succ_apply]
    cases i with
    | zero =>
      rw [show step F (work x 0 fuel acc) = work x 0 fuel acc by simp [step, work, pack, un]]
      exact ih 0 fuel acc (by omega) hf h
    | succ i =>
      have hy := h i (by omega)
      rw [Nat.succ_mul] at hf
      have hl : (F x i).length ≤ fuel.length := by omega
      rw [show step F (work x (i+1) fuel acc) =
        work x i (fuel.drop (F x i).length) (F x i ++ acc) by
          simp [step, work, pack, un, List.replicate_succ, hl]]
      rw [ih i _ _ (by omega) (by rw [List.length_drop]; omega) (fun j hj => h j (by omega))]
      simp [List.range_succ]

private theorem pflat {n : Bits → ℕ} {F : Bits → ℕ → Bits} (hn : PN n)
    (h : ∀ {x : Bits → Bits} {i : Bits → ℕ}, IsPolyTime x → PN i →
      IsPolyTime (fun s => F (x s) (i s))) :
    IsPolyTime (fun x => (List.range (n x)).flatMap (F x)) := by
  obtain ⟨p, hp⟩ := (h polyFirstFrame (plen polyAfterFrame)).length_bound
  let q := Polynomial.X * p
  let start (x : Bits) := pack x (un (n x))
  have hs : IsPolyTime start := polyPack pid hn
  have ha : IsPolyTime (fun x => work x (n x) (un (q.eval (start x).length)) []) :=
    polyPack pid (polyPack hn (polyPack (hs.comp (polySize q)) (polyConst [])))
  have hi := (pstep h).iterate 9 (step_bound F)
  convert (((ha.comp hi).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
    using 2 with x
  have he : (start x).length = 2 * x.length + 1 + n x := by
    simp [start, pack, length_delimit, un]
  symm
  apply Eq.trans (work_run F x (p.eval (start x).length) _ _ _ _ ?_ ?_ ?_)
  · simp
  · simp only [length_bitEncode_bits, work, pack, List.length_append, length_delimit, un,
      List.length_replicate]
    omega
  · rw [un, List.length_replicate]
    simp only [q, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro j hj
    have hj' := hp (pack x (un j))
    simp only [pack, firstFrame_delimit, afterFrame_delimit, un, List.length_replicate] at hj'
    exact hj'.trans (TM2Composition.eval_mono _ (by
      simp only [List.length_append, length_delimit, List.length_replicate]
      omega))

private theorem number : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  let c := PolynomialEncoding.UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private theorem PN.bin {f : Bits → ℕ} (hf : PN f) : IsPolyTime (fun x => bitEncode (f x)) := by
  simpa [Function.comp_def, un] using IsPolyTime.comp (show IsPolyTime _ from
    (show IsPolyTime (fun x => un (f x)) from hf)) number

private theorem plt {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    IsPolyTime (fun x => decide (f x < g x)) := by
  simpa [BinaryNatEncoding.bitEncode_nat] using polyNatLt hf.bin hg.bin

private theorem peq {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    IsPolyTime (fun x => decide (f x = g x)) := by
  simpa [BinaryNatEncoding.bitEncode_nat] using polyNatEq hf.bin hg.bin

private theorem pif {f g : Bits → ℕ} {b : Bits → Bool} (hb : IsPolyTime b)
    (hf : PN f) (hg : PN g) : PN (fun x => if b x then f x else g x) := by
  unfold PN at *
  convert polyIte hb hf hg using 2 with x
  dsimp only
  split <;> rfl

private theorem emit_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Bits) :
    (l.filter p).flatMap f = l.flatMap (fun a => if p a then f a else []) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

private theorem ppairs {n : Bits → ℕ} {F : Bits → ℕ × ℕ → Bits} (hn : PN n)
    (h : ∀ {x : Bits → Bits} {i j : Bits → ℕ}, IsPolyTime x → PN i → PN j →
      IsPolyTime (fun s => F (x s) (i s, j s))) :
    IsPolyTime (fun s => (pairs (n s)).flatMap (F s)) := by
  have row (s : Bits) (i : ℕ) :
      ((((List.range (n s)).reverse.filter (i < ·)).map (i, ·)).flatMap (F s)) =
        (List.range (n s)).flatMap fun j =>
          if decide (i < n s - 1 - j) then F s (i, n s - 1 - j) else [] := by
    rw [List.flatMap_map, emit_filter]
    simp only [List.range_eq_range', List.reverse_range', List.flatMap_map,
      Nat.zero_add]
  simp only [pairs, List.flatMap_assoc, row]
  apply pflat hn
  intro x i hx hi
  apply pflat (hn.pre hx)
  intro y j hy hj
  have ht := psub (psub ((hn.pre hx).pre hy) (pc 1)) hj
  exact polyIte (plt (hi.pre hy) ht) (h (hy.comp hx) (hi.pre hy) ht) (polyConst [])

private theorem countPairs {n : Bits → ℕ} (hn : PN n) :
    PN (fun x => (pairs (n x)).length) := by
  have h := ppairs (F := fun _ _ => [false]) hn (fun _ _ _ => polyConst _)
  simpa using plen h

private def pairEnd (n i : ℕ) (right : Bool) :=
  let e := (pairs n).getD i (0, 0)
  if right then e.2 else e.1

private theorem ppairEnd {n i : Bits → ℕ} (hn : PN n) (hi : PN i) (r : Bool) :
    PN (fun x => pairEnd (n x) (i x) r) := by
  let f (e : ℕ × ℕ) := un (if r then e.2 else e.1)
  have h := ppairs (F := fun _ e => delimit (f e)) hn (by
    intro x a b _ ha hb
    cases r
    · exact IsPolyTime.comp (show IsPolyTime (fun s => un (a s)) from ha) polyDelimit
    · exact IsPolyTime.comp (show IsPolyTime (fun s => un (b s)) from hb) polyDelimit)
  unfold PN
  convert polyFrameAt hi.bin h using 2 with x
  have he : (pairs (n x)).flatMap (fun e => delimit (f e)) =
      (((pairs (n x)).map f).map delimit).flatten := by
    rw [List.map_map, List.flatMap_def]
    rfl
  rw [he, frameAt, undelimitBlocks_flatten_delimit, BinaryNatEncoding.bitEncode_nat,
    decode_encodeNat]
  change f ((pairs (n x)).getD (i x) (0, 0)) = ((pairs (n x)).map f).getD (i x) []
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (pairs (n x))[i x]? <;> simp [f, un]

private def readStep (active b : Bool) : Bool × Bits :=
  (active && b, if active && b then [false] else [])

private def readCount (s : Bits) := (scan readStep (fun _ => []) true s).length

private def rest (s : Bits) := s.drop (readCount s + 1)

private theorem read_spec (n : ℕ) (s : Bits) :
    readCount (List.replicate n true ++ false :: s) = n := by
  have h (y : Bits) : scan readStep (fun _ => []) false y = [] := by
    induction y with
    | nil => rfl
    | cons b y ih => exact ih
  unfold readCount
  induction n with
  | zero => exact congrArg List.length (h s)
  | succ n ih => simpa [List.replicate_succ, scan, readStep] using ih

private theorem rest_spec (n : ℕ) (s : Bits) :
    rest (List.replicate n true ++ false :: s) = s := by
  rw [rest, read_spec, ← List.drop_drop,
    show (List.replicate n true ++ false :: s).drop n = false :: s by
      simp]
  rfl


private theorem scan_off (y : Bits) : scan readStep (fun _ => []) false y = [] := by
  induction y with
  | nil => rfl
  | cons b y ih => exact ih

private theorem readCount_true (s : Bits) : readCount (true :: s) = readCount s + 1 := by
  simp [readCount, scan, readStep]

private theorem readCount_false (s : Bits) : readCount (false :: s) = 0 := by
  simp [readCount, scan, readStep, scan_off]

private theorem rest_true (s : Bits) : rest (true :: s) = rest s := by
  simp [rest, readCount_true]

private theorem rest_false (s : Bits) : rest (false :: s) = s := by
  simp [rest, readCount_false]

private theorem decomp (s : Bits) (h : s.length = readCount s + 1 + (rest s).length) :
    s = List.replicate (readCount s) true ++ false :: rest s := by
  induction s with
  | nil => simp [readCount, scan, rest] at h
  | cons b s ih =>
    cases b
    · simp [readCount_false, rest_false]
    · rw [readCount_true, rest_true] at h ⊢
      simp only [List.length_cons] at h
      rw [List.replicate_succ, List.cons_append, ← ih (by omega)]

private def valid (s : Bits) : Bool :=
  decide (readCount s ≤ readCount (rest s)) &&
    decide ((rest (rest s)).length = (pairs (readCount (rest s))).length) &&
    decide (s.length = readCount s + readCount (rest s) + 2 + (rest (rest s)).length)

private theorem ple {f g : Bits → ℕ} (hf : PN f) (hg : PN g) :
    IsPolyTime (fun x => decide (f x ≤ g x)) := by
  convert polyNotB (plt hg hf) using 2 with x
  by_cases h : f x ≤ g x
  · simp [h, Nat.not_lt.2 h]
  · simp [h, Nat.lt_of_not_le h]

private theorem valid_spec {s : Bits} (h : valid s = true) :
    s = encodeKG (readCount s) (readCount (rest s)) (rest (rest s)) ∧
      readCount s ≤ readCount (rest s) ∧
      (rest (rest s)).length = (pairs (readCount (rest s))).length := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have l1 : (rest s).length = s.length - (readCount s + 1) := by
    rw [rest, List.length_drop]
  have l2 : (rest (rest s)).length = (rest s).length - (readCount (rest s) + 1) := by
    rw [rest, List.length_drop]
  refine ⟨?_, h1, h2⟩
  rw [encodeKG, ← decomp (rest s) (by omega), ← decomp s (by omega)]

private theorem valid_encodeKG (k n : ℕ) (bits : Bits) :
    valid (encodeKG k n bits) = true ↔ k ≤ n ∧ bits.length = (pairs n).length := by
  have h1 : readCount (encodeKG k n bits) = k := read_spec _ _
  have h2 : rest (encodeKG k n bits) = List.replicate n true ++ false :: bits := rest_spec _ _
  have hl : (encodeKG k n bits).length = k + n + 2 + bits.length := by
    simp [encodeKG]
    omega
  simp [valid, h1, h2, read_spec, rest_spec, hl]

private theorem pmul (c : ℕ) {f : Bits → ℕ} (hf : PN f) : PN (fun x => c * f x) := by
  induction c with
  | zero => simpa using pc 0
  | succ c ih => simpa only [Nat.succ_mul] using padd ih hf

private theorem plin (c d : ℕ) {f : Bits → ℕ} (hf : PN f) : PN (fun x => c * f x + d) :=
  padd (pmul c hf) (pc d)

/-- The bit of the pair at a position, read with a default. -/
private def bitAt (bs : List Bool) (t : ℕ) : Bool := (bs.drop t).headD false

/-- The two orientations of the pair at a position, when its bit is set. -/
private def dartBlock (n : ℕ) (bs : List Bool) (t : ℕ) : List (ℕ × ℕ) :=
  if bitAt bs t then
    [(pairEnd n t false, pairEnd n t true), (pairEnd n t true, pairEnd n t false)]
  else []

/-- The directed edges of the graph as pairs of numbers. -/
private def natDarts (n : ℕ) (bs : List Bool) : List (ℕ × ℕ) :=
  (List.range (pairs n).length).flatMap (dartBlock n bs)

/-- The two arcs of the visit operation of a vertex. -/
private def vertexArcs (v : ℕ) : List (ℕ × ℕ × Bool) :=
  [(5 * v + 2, 5 * v + 1, true), (5 * v + 2, 0, false)]

/-- The four arcs of the two operations of a directed edge. -/
private def dartArcs (j : ℕ) (d : ℕ × ℕ) : List (ℕ × ℕ × Bool) :=
  [(5 * j + 4, 5 * j + 3, true), (5 * j + 4, 5 * d.1 + 2, false),
    (5 * j + 5, 5 * j + 4, true), (5 * j + 5, 5 * d.2 + 1, false)]

/-- The gadget written over numbers. -/
private def natGadget (n k : ℕ) (bs : List Bool) :
    CodeGenerationWithUnlimitedRegistersInstance :=
  (5 * (n + (natDarts n bs).length) + 1,
    (List.range n).flatMap vertexArcs ++
      ((natDarts n bs).zipIdx).flatMap (fun x => dartArcs x.2 x.1),
    n + 2 * (natDarts n bs).length + k)

private theorem natDarts_eq (n : ℕ) (bs : List Bool) :
    (dartsOf n bs).map (fun d => ((d.1 : ℕ), (d.2 : ℕ))) = natDarts n bs := by
  rw [dartsOf, natDarts, List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext j
  have hb : bitAt bs j.val = bs[j.val]?.getD false := by
    simp [bitAt, List.headD_eq_head?_getD]
  have h1 : pairEnd n j.val false = ((pairAt n j).1 : ℕ) := by
    simp [pairEnd, pairAt, List.getD_eq_getElem?_getD]
  have h2 : pairEnd n j.val true = ((pairAt n j).2 : ℕ) := by
    simp [pairEnd, pairAt, List.getD_eq_getElem?_getD]
  unfold dartBlock
  rw [hb, h1, h2]
  generalize bs[j.val]?.getD false = c
  cases c <;> rfl

private theorem flatMap_finRange_zipIdx {α β γ : Type} (L : List α) (f : α → β)
    (G : ℕ → β → List γ) (k : ℕ) :
    (List.finRange L.length).flatMap (fun j => G (k + j.val) (f L[j])) =
      ((L.map f).zipIdx k).flatMap (fun x => G x.2 x.1) := by
  have h : (L.map f).zipIdx k = (List.finRange L.length).map (fun j => (f L[j], k + j.val)) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getElem_zipIdx]
  rw [h, List.flatMap_map]

private theorem zipIdx_flatMap_range {β γ : Type} (g : ℕ → List β) (H : β × ℕ → List γ) :
    ∀ m k : ℕ, (((List.range m).flatMap g).zipIdx k).flatMap H =
      (List.range m).flatMap (fun t =>
        ((g t).zipIdx (k + ((List.range t).flatMap g).length)).flatMap H)
  | 0, _ => rfl
  | m + 1, k => by
    simp only [List.range_succ, List.flatMap_append, List.zipIdx_append,
      zipIdx_flatMap_range g H m k, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem natGadget_eq (n k : ℕ) (bs : List Bool) :
    natGadget n k bs = gadget (dartsOf n bs) k := by
  have hl : (natDarts n bs).length = (dartsOf n bs).length := by
    rw [← natDarts_eq, List.length_map]
  unfold natGadget gadget
  rw [hl]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only
  congr 1
  · rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    rfl
  · rw [← natDarts_eq, ← flatMap_finRange_zipIdx (dartsOf n bs)
      (fun d => ((d.1 : ℕ), (d.2 : ℕ))) dartArcs 0]
    simp only [dartArcs, Nat.zero_add]

/-- The position of the first directed edge of a pair in the edge list. -/
private def pos (n : ℕ) (bs : List Bool) (t : ℕ) : ℕ :=
  ((List.range t).flatMap (dartBlock n bs)).length

private theorem pos_eq (n : ℕ) (bs : List Bool) (t : ℕ) :
    pos n bs t =
      ((List.range t).flatMap fun i => if bitAt bs i then [false, false] else []).length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold pos at ih ⊢
    simp only [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, dartBlock]
    cases bitAt bs t <;> rfl

/-- The code of one arc. -/
private def code (e : ℕ × ℕ × Bool) : List Bool := delimit (bitEncode e)

private theorem bitEncode_arcs (l : List (ℕ × ℕ × Bool)) : bitEncode l = l.flatMap code := by
  change ((l.map bitEncode).map delimit).flatten = _
  rw [List.map_map, List.flatMap_def]
  rfl

/-- The codes of the arcs of the directed edges of a pair. -/
private def blockCode (n : ℕ) (bs : List Bool) (t : ℕ) : List Bool :=
  if bitAt bs t then
    (dartArcs (pos n bs t) (pairEnd n t false, pairEnd n t true) ++
      dartArcs (pos n bs t + 1) (pairEnd n t true, pairEnd n t false)).flatMap code
  else []

private theorem arcs_code (n k : ℕ) (bs : List Bool) :
    bitEncode (natGadget n k bs).2.1 =
      (List.range n).flatMap (fun v => (vertexArcs v).flatMap code) ++
        (List.range (pairs n).length).flatMap (blockCode n bs) := by
  rw [bitEncode_arcs]
  simp only [natGadget, List.flatMap_append, List.flatMap_assoc]
  congr 1
  rw [natDarts, zipIdx_flatMap_range]
  congr 1
  funext t
  unfold blockCode dartBlock
  split <;> simp [pos, List.zipIdx_cons, List.flatMap_append, dartBlock]

private theorem pcode {a b : Bits → ℕ} (ha : PN a) (hb : PN b) (c : Bool) :
    IsPolyTime (fun s => code (a s, b s, c)) :=
  (polyPack ha.bin (polyPack hb.bin (polyConst [c]))).comp polyDelimit

private theorem pvertex {v : Bits → ℕ} (hv : PN v) :
    IsPolyTime (fun s => (vertexArcs (v s)).flatMap code) := by
  simp only [vertexArcs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyAppend (pcode (plin 5 2 hv) (plin 5 1 hv) true) (pcode (plin 5 2 hv) (pc 0) false)

private theorem pdarts {j a b : Bits → ℕ} (hj : PN j) (ha : PN a) (hb : PN b) :
    IsPolyTime (fun s => (dartArcs (j s) (a s, b s)).flatMap code) := by
  simp only [dartArcs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyAppend (pcode (plin 5 4 hj) (plin 5 3 hj) true)
    (polyAppend (pcode (plin 5 4 hj) (plin 5 2 ha) false)
      (polyAppend (pcode (plin 5 5 hj) (plin 5 4 hj) true)
        (pcode (plin 5 5 hj) (plin 5 1 hb) false)))

private theorem pbit {bs : Bits → Bits} {t : Bits → ℕ} (hb : IsPolyTime bs) (ht : PN t) :
    IsPolyTime (fun s => bitAt (bs s) (t s)) :=
  polyHead (pdrop ht hb)

private theorem ppos {n t : Bits → ℕ} {bs : Bits → Bits} (hb : IsPolyTime bs) (ht : PN t) :
    PN (fun s => pos (n s) (bs s) (t s)) := by
  simp only [pos_eq]
  exact plen (pflat (F := fun s i => if bitAt (bs s) i then [false, false] else []) ht
    (fun hx hi => polyIte (pbit (hx.comp hb) hi) (polyConst _) (polyConst _)))

private theorem pblock {n t : Bits → ℕ} {bs : Bits → Bits} (hn : PN n) (hb : IsPolyTime bs)
    (ht : PN t) : IsPolyTime (fun s => blockCode (n s) (bs s) (t s)) := by
  have hp : PN (fun s => pos (n s) (bs s) (t s)) := ppos hb ht
  have ha := ppairEnd hn ht false
  have hc := ppairEnd hn ht true
  have h1 := pdarts hp ha hc
  have h2 := pdarts (padd hp (pc 1)) hc ha
  unfold blockCode
  simp only [List.flatMap_append]
  exact polyIte (pbit hb ht) (polyAppend h1 h2) (polyConst [])

private theorem pgad {n k : Bits → ℕ} {bs : Bits → Bits} (hn : PN n) (hk : PN k)
    (hb : IsPolyTime bs) : IsPolyTime (fun s => bitEncode (natGadget (n s) (k s) (bs s))) := by
  have hD : PN (fun s => (natDarts (n s) (bs s)).length) := ppos (n := n) hb (countPairs hn)
  have he : (fun s => bitEncode (natGadget (n s) (k s) (bs s))) = fun s =>
      delimit (bitEncode (5 * (n s + (natDarts (n s) (bs s)).length) + 1)) ++
        (delimit ((List.range (n s)).flatMap (fun v => (vertexArcs v).flatMap code) ++
          (List.range (pairs (n s)).length).flatMap (blockCode (n s) (bs s))) ++
        bitEncode (n s + 2 * (natDarts (n s) (bs s)).length + k s)) := by
    funext s
    change delimit (bitEncode (natGadget (n s) (k s) (bs s)).1) ++
      (delimit (bitEncode (natGadget (n s) (k s) (bs s)).2.1) ++
        bitEncode (natGadget (n s) (k s) (bs s)).2.2) = _
    rw [arcs_code]
    rfl
  rw [he]
  exact polyPack (plin 5 1 (padd hn hD)).bin
    (polyPack (polyAppend (pflat hn fun _ hi => pvertex hi)
      (pflat (countPairs hn) fun hx hi => pblock (hn.pre hx) (hx.comp hb) hi))
      (padd (padd hn (pmul 2 hD)) hk).bin)

/-- The reduction written with streaming parsers and emitters. -/
private def fastCover (s : List Bool) : List Bool :=
  if valid s then
    if decide (readCount (rest s) = 0) then
      bitEncode ((0, [], 1) : CodeGenerationWithUnlimitedRegistersInstance)
    else bitEncode (natGadget (readCount (rest s)) (readCount s) (rest (rest s)))
  else []

private theorem pfast : IsPolyTime fastCover := by
  have hr : PN readCount := plen (polyScan _ _ _)
  have ht : IsPolyTime rest := pdrop (padd hr (pc 1)) pid
  have hn : PN (fun s => readCount (rest s)) := hr.pre ht
  have hb : IsPolyTime (fun s => rest (rest s)) := ht.comp ht
  have hl : PN (fun s => s.length) := plen pid
  have hv : IsPolyTime valid := combine Bool.and (combine Bool.and (ple hr hn)
      (peq (plen hb) (countPairs hn)))
    (peq hl (padd (padd (padd hr hn) (pc 2)) (plen hb)))
  exact polyIte hv (polyIte (peq hn (pc 0)) (polyConst _) (pgad hn hr hb)) (polyConst [])

private theorem fastCover_eq (x : List Bool) : fastCover x = reduceCover x := by
  unfold fastCover reduceCover
  cases he : decodeKG x with
  | none =>
    have hv : valid x = false := by
      cases h : valid x
      · rfl
      · have hs := (valid_spec h).1
        rw [hs, decodeKG_encodeKG] at he
        simp at he
    simp [hv]
  | some d =>
    obtain ⟨k, n, bs⟩ := d
    have hx := decodeKG_eq_some_iff.mp he
    subst hx
    have h1 : readCount (encodeKG k n bs) = k := read_spec _ _
    have h2 : rest (encodeKG k n bs) = List.replicate n true ++ false :: bs := rest_spec _ _
    have hv := valid_encodeKG k n bs
    simp only [h1, h2, read_spec, rest_spec]
    by_cases hg : k ≤ n ∧ bs.length = (pairs n).length
    · have hbad : ¬ (bs.length ≠ (pairs n).length ∨ n < k) := by omega
      simp only [hv.mpr hg, hbad, ↓reduceIte]
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn, natGadget_eq]
    · have hbad : bs.length ≠ (pairs n).length ∨ n < k := by omega
      have hf : valid (encodeKG k n bs) = false := by
        cases h : valid (encodeKG k n bs)
        · rfl
        · exact (hg (hv.mp h)).elim
      simp only [hf, hbad, Bool.false_eq_true, ↓reduceIte]

end Emit

end Helpers

/-- **SAT reduces to CODE GENERATION WITH UNLIMITED REGISTERS.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO5]; Aho, Johnson, and Ullman
(1977). -/
public theorem satDec_polyManyOneRed_codeGenerationWithUnlimitedRegisters :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec codeGenerationWithUnlimitedRegistersDec
    := by
  exact (Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans
    Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec).trans
    (Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec.trans
      ⟨fastCover, pfast, fun x => (reduceCover_correct x).trans (by rw [fastCover_eq])⟩)

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegisters
