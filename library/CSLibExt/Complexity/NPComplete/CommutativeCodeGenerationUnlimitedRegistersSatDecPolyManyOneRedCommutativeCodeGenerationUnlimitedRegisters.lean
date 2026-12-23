/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegistersDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to commutative code generation with unlimited registers

The reduction from SAT goes through vertex cover. A vertex gate reads two leaves.
A later operation needs the second leaf again, so a gate must overwrite the first leaf
unless the program makes a copy. For each edge, two checks force the gates at its ends
to run in opposite orders if neither endpoint has a copy. The vertices with copies
therefore form a cover. Conversely, a cover gives a schedule with one copy per member.

Two bounded passes encode the operations for vertices and pairs of vertices. Along with
the size and instruction budget, they give the polynomial-time map on bit strings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegisters

open CodeGenerationWithUnlimitedRegisters (Graph IsLeaf Registers)

private abbrev Inst := CommutativeCodeGenerationUnlimitedRegistersInstance

private structure Network where
  vertices : ℕ
  links : ℕ
  source : Fin links → Fin (vertices + 1)
  target : Fin links → Fin (vertices + 1)
  active : Fin links → Bool

private abbrev V (g : Network) := Fin (g.vertices + 1)
private abbrev E (g : Network) := Fin g.links
private abbrev Size (g : Network) := 8 * (g.vertices + 1 + g.links)
private abbrev Node (g : Network) := Fin (Size g)

private def slot (g : Network) (i : ℕ) (t : Fin 8)
    (hi : i < g.vertices + 1 + g.links) : Node g :=
  ⟨8 * i + t, by have := t.isLt; dsimp [Size]; omega⟩

private theorem slot_eq {g : Network} {i j : ℕ} {t u : Fin 8} {hi hj} :
    slot g i t hi = slot g j u hj ↔ i = j ∧ t = u := by
  rw [Fin.ext_iff, Fin.ext_iff (a := t)]
  change 8 * i + t.val = 8 * j + u.val ↔ _
  have := t.isLt
  have := u.isLt
  omega

private def x (g : Network) (i : V g) : Node g :=
  slot g i 0 (by have := i.isLt; omega)

private def y (g : Network) (i : V g) : Node g :=
  slot g i 1 (by have := i.isLt; omega)

private def gate (g : Network) (i : V g) : Node g :=
  slot g i 2 (by have := i.isLt; omega)

private def finish (g : Network) (i : V g) : Node g :=
  slot g i 3 (by have := i.isLt; omega)

private def token (g : Network) (e : E g) : Node g :=
  slot g e 4 (by have := e.isLt; omega)

private def feed (g : Network) (e : E g) : Node g :=
  slot g e 5 (by have := e.isLt; omega)

private def check (g : Network) (e : E g) : Node g :=
  slot g e 6 (by have := e.isLt; omega)

private def input (g : Network) (e : E g) : Node g :=
  if g.active e then x g (g.target e) else y g (g.target e)

private abbrev Row (g : Network) := Node g × Node g × Node g

private def gateRow (g : Network) (i : V g) : Row g :=
  (gate g i, x g i, y g i)

private def finishRow (g : Network) (i : V g) : Row g :=
  (finish g i, y g i, gate g i)

private def feedRow (g : Network) (e : E g) : Row g :=
  (feed g e, token g e, gate g (g.source e))

private def checkRow (g : Network) (e : E g) : Row g :=
  (check g e, feed g e, input g e)

private def rows (g : Network) : List (Row g) :=
  ((List.finRange (g.vertices + 1)).flatMap fun i => [gateRow g i, finishRow g i]) ++
    ((List.finRange g.links).flatMap fun e => [feedRow g e, checkRow g e])

private def arcs {g : Network} (r : Row g) : List (ℕ × ℕ × Bool) :=
  [(r.1, r.2.1, true), (r.1, r.2.2, false)]

private def baseCost (g : Network) := 2 * (g.vertices + 1) + 2 * g.links

private abbrev instanceOf (g : Network) (k : ℕ) : Inst :=
  (Size g, (rows g).flatMap arcs, baseCost g + k)

private theorem mem_rows {g : Network} {r : Row g} :
    r ∈ rows g ↔ (∃ i, r = gateRow g i) ∨ (∃ i, r = finishRow g i) ∨
      (∃ e, r = feedRow g e) ∨ (∃ e, r = checkRow g e) := by
  simp only [rows, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, exists_or]
  tauto

private theorem mem_arc {g : Network} {k : ℕ} {a b : Node g} {side : Bool} :
    ((a : ℕ), (b : ℕ), side) ∈ (instanceOf g k).2.1 ↔
      ∃ r ∈ rows g, r.1 = a ∧ b = (if side then r.2.1 else r.2.2) := by
  cases side <;> simp [List.mem_flatMap, arcs, Fin.ext_iff, eq_comm]

private theorem row_inj {g : Network} {r s : Row g}
    (hr : r ∈ rows g) (hs : s ∈ rows g) (h : r.1 = s.1) : r = s := by
  rw [mem_rows] at hr hs
  rcases hr with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases hs with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp_all [gateRow, finishRow, feedRow, checkRow, gate, finish, feed, check,
      slot_eq, ← Fin.ext_iff]

private theorem rowOperands {g : Network} {k : ℕ} {r : Row g} (hr : r ∈ rows g)
    {a b : Node g} (ha : ((r.1 : ℕ), (a : ℕ), true) ∈ (instanceOf g k).2.1)
    (hb : ((r.1 : ℕ), (b : ℕ), false) ∈ (instanceOf g k).2.1) :
    a = r.2.1 ∧ b = r.2.2 := by
  obtain ⟨s, hs, he, rfl⟩ := mem_arc.mp ha
  obtain ⟨t, ht, hf, rfl⟩ := mem_arc.mp hb
  obtain rfl := row_inj hs hr he
  obtain rfl := row_inj ht hr hf
  exact ⟨rfl, rfl⟩

private theorem operands_distinct {g : Network} {r : Row g} (hr : r ∈ rows g) :
    r.2.1 ≠ r.2.2 := by
  rw [mem_rows] at hr
  rcases hr with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [gateRow, x, y, slot_eq]
  · simp [finishRow, y, gate, slot_eq]
  · simp [feedRow, token, gate, slot_eq]
  · by_cases h : g.active i <;> simp [checkRow, input, feed, x, y, h, slot_eq]

private theorem rows_length (g : Network) : (rows g).length = baseCost g := by
  have length_pairs {α β : Type} (l : List α) (f h : α → β) :
      (l.flatMap fun a => [f a, h a]).length = 2 * l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  simp [rows, baseCost, length_pairs]

private theorem rows_nodup (g : Network) : (rows g).Nodup := by
  have separate {r s : Row g} (h : r = s) : r.1 = s.1 := congrArg Prod.fst h
  rw [rows, List.nodup_append, List.nodup_flatMap, List.nodup_flatMap]
  refine ⟨⟨?_, (List.nodup_finRange _).imp_of_mem ?_⟩,
    ⟨?_, (List.nodup_finRange _).imp_of_mem ?_⟩, ?_⟩
  · intro i _
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true]
    intro h
    simpa [gateRow, finishRow, gate, finish, slot_eq] using separate h
  · intro i j _ _ hij
    apply List.disjoint_left.mpr
    intro r hr hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with h | h <;>
      have he := separate h <;>
      simp_all [gateRow, finishRow, gate, finish, slot_eq, ← Fin.ext_iff]
  · intro i _
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true]
    intro h
    simpa [feedRow, checkRow, feed, check, slot_eq] using separate h
  · intro i j _ _ hij
    apply List.disjoint_left.mpr
    intro r hr hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with h | h <;>
      have he := separate h <;>
      simp_all [feedRow, checkRow, feed, check, slot_eq, ← Fin.ext_iff]
  · rintro r hr s hs rfl
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hr
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with h | h <;>
      simpa [gateRow, finishRow, feedRow, checkRow, gate, finish, feed, check, slot_eq] using
        separate h

private theorem operand_lt {g : Network} {r : Row g} (hr : r ∈ rows g) :
    r.2.1.val % 8 < r.1.val % 8 ∧ r.2.2.val % 8 < r.1.val % 8 := by
  rw [mem_rows] at hr
  rcases hr with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [gateRow, gate, x, y, slot, Nat.add_mod]
  · simp [finishRow, finish, gate, y, slot, Nat.add_mod]
  · simp [feedRow, feed, gate, token, slot, Nat.add_mod]
  · by_cases h : g.active i <;>
      simp [checkRow, check, input, feed, x, y, slot, Nat.add_mod, h]

private theorem row_arc {g : Network} {k : ℕ} {r : Row g} (hr : r ∈ rows g)
    (b : Bool) :
    (r.1.val, (if b then r.2.1 else r.2.2).val, b) ∈ (instanceOf g k).2.1 :=
  mem_arc.mpr ⟨r, hr, rfl, rfl⟩

private theorem adj_iff {g : Network} {k : ℕ} {a b : Node g} :
    (Graph (instanceOf g k)).Adj a b ↔
      ∃ r ∈ rows g, r.1 = a ∧ (r.2.1 = b ∨ r.2.2 = b) := by
  constructor
  · rintro ⟨side, h⟩
    obtain ⟨r, hr, he, hb⟩ := mem_arc.mp h
    refine ⟨r, hr, he, ?_⟩
    cases side
    · exact Or.inr hb.symm
    · exact Or.inl hb.symm
  · rintro ⟨r, hr, rfl, h | h⟩ <;> subst b
    · exact ⟨true, row_arc hr true⟩
    · exact ⟨false, row_arc hr false⟩

private theorem leaf_iff {g : Network} {k : ℕ} {a : Node g} :
    IsLeaf (instanceOf g k) a ↔ ∀ r ∈ rows g, r.1 ≠ a := by
  constructor
  · intro h r hr he
    exact h r.2.1 (adj_iff.mpr ⟨r, hr, he, Or.inl rfl⟩)
  · intro h b hb
    obtain ⟨r, hr, he, -⟩ := adj_iff.mp hb
    exact h r hr he

private theorem roots {g : Network} {k : ℕ} {a : Node g}
    (ha : ∀ b, ¬ (Graph (instanceOf g k)).Adj b a) :
    IsLeaf (instanceOf g k) a ∨ (∃ i, a = finish g i) ∨ (∃ e, a = check g e) := by
  classical
  by_cases h : IsLeaf (instanceOf g k) a
  · exact Or.inl h
  · right
    rw [leaf_iff] at h
    push Not at h
    obtain ⟨r, hr, he⟩ := h
    subst a
    rw [mem_rows] at hr
    rcases hr with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (ha _ (adj_iff.mpr ⟨_, mem_rows.mpr (Or.inr (Or.inl ⟨i, rfl⟩)),
        rfl, Or.inr rfl⟩)).elim
    · exact Or.inl ⟨i, rfl⟩
    · exact (ha _ (adj_iff.mpr ⟨_, mem_rows.mpr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))),
        rfl, Or.inl rfl⟩)).elim
    · exact Or.inr ⟨i, rfl⟩

private theorem x_leaf (g : Network) (k : ℕ) (i : V g) :
    IsLeaf (instanceOf g k) (x g i) := by
  rw [leaf_iff]
  intro r hr
  rw [mem_rows] at hr
  rcases hr with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [gateRow, finishRow, feedRow, checkRow, gate, finish, feed, check, x, slot_eq]

private theorem y_leaf (g : Network) (k : ℕ) (i : V g) :
    IsLeaf (instanceOf g k) (y g i) := by
  rw [leaf_iff]
  intro r hr
  rw [mem_rows] at hr
  rcases hr with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [gateRow, finishRow, feedRow, checkRow, gate, finish, feed, check, y, slot_eq]

private theorem token_leaf (g : Network) (k : ℕ) (e : E g) :
    IsLeaf (instanceOf g k) (token g e) := by
  rw [leaf_iff]
  intro r hr
  rw [mem_rows] at hr
  rcases hr with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [gateRow, finishRow, feedRow, checkRow, gate, finish, feed, check, token, slot_eq]

private theorem finish_root (g : Network) (k : ℕ) (i : V g) (a : Node g) :
    ¬ (Graph (instanceOf g k)).Adj a (finish g i) := by
  rintro h
  obtain ⟨r, hr, -, h⟩ := adj_iff.mp h
  rw [mem_rows] at hr
  rcases hr with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [gateRow, x, y, finish, slot_eq] at h
  · simp [finishRow, y, gate, finish, slot_eq] at h
  · simp [feedRow, token, gate, finish, slot_eq] at h
  · by_cases ha : g.active j <;> simp [checkRow, input, ha, feed, x, y, finish, slot_eq] at h

private theorem check_root (g : Network) (k : ℕ) (e : E g) (a : Node g) :
    ¬ (Graph (instanceOf g k)).Adj a (check g e) := by
  rintro h
  obtain ⟨r, hr, -, h⟩ := adj_iff.mp h
  rw [mem_rows] at hr
  rcases hr with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [gateRow, x, y, check, slot_eq] at h
  · simp [finishRow, y, gate, check, slot_eq] at h
  · simp [feedRow, token, gate, check, slot_eq] at h
  · by_cases ha : g.active j <;> simp [checkRow, input, ha, feed, x, y, check, slot_eq] at h

private theorem wellFormed (g : Network) (k : ℕ) : WellFormed (instanceOf g k) := by
  change CodeGenerationWithUnlimitedRegisters.WellFormed (instanceOf g k)
  refine ⟨?_, ?_, ?_, ?_, ?_, by dsimp [instanceOf, baseCost]; omega⟩
  · change (((rows g).flatMap arcs).map fun a => (a.1, a.2.1)).Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, (rows_nodup g).imp_of_mem ?_⟩
    · intro r hr
      simpa [arcs, ← Fin.ext_iff] using operands_distinct hr
    · intro r s hr hs hne
      apply List.disjoint_left.mpr
      intro a ha hb
      have fst_eq (u : Row g) (hm : a ∈ (arcs u).map fun t => (t.1, t.2.1)) :
          a.1 = u.1.val := by
        simp only [arcs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hm
        rcases hm with rfl | rfl <;> rfl
      have h₁ := fst_eq r ha
      have h₂ := fst_eq s hb
      exact hne (row_inj hr hs (Fin.ext (h₁.symm.trans h₂)))
  · intro a ha
    change a ∈ (rows g).flatMap arcs at ha
    obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp ha
    simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [⟨r.1.isLt, r.2.1.isLt⟩, ⟨r.1.isLt, r.2.2.isLt⟩]
  · have step {a b : Node g} (h : (Graph (instanceOf g k)).Adj a b) :
        b.val % 8 < a.val % 8 := by
      obtain ⟨r, hr, rfl, he⟩ := adj_iff.mp h
      rcases he with rfl | rfl
      exacts [(operand_lt hr).1, (operand_lt hr).2]
    intro a h
    suffices ∀ {a b : Node g}, Relation.TransGen (Graph (instanceOf g k)).Adj a b →
        b.val % 8 < a.val % 8 from (lt_irrefl _ (this h))
    intro a b h
    induction h with
    | single h => exact step h
    | tail _ h ih => exact (step h).trans ih
  · intro a
    by_cases ha : ∃ r ∈ rows g, r.1 = a
    · obtain ⟨r, hr, he⟩ := ha
      have hs : {b | (Graph (instanceOf g k)).Adj a b} ⊆ ({r.2.1, r.2.2} : Set (Node g)) := by
        intro b hb
        obtain ⟨s, hs, he', hb⟩ := adj_iff.mp hb
        obtain rfl := row_inj hs hr (he'.trans he.symm)
        simpa [eq_comm] using hb
      exact (Set.ncard_le_ncard hs).trans (by simpa using Set.ncard_insert_le r.2.1 {r.2.2})
    · have hs : {b | (Graph (instanceOf g k)).Adj a b} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro b hb
        obtain ⟨r, hr, he, -⟩ := adj_iff.mp hb
        exact ha ⟨r, hr, he⟩
      simp [hs]
  · intro a ha b hb he hne hside
    change a ∈ (rows g).flatMap arcs at ha
    change b ∈ (rows g).flatMap arcs at hb
    obtain ⟨r, hr, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp hb
    simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hne (congrArg (fun r : Row g => r.2.1.val) (row_inj hr hs (Fin.ext he)))
    · cases hside
    · cases hside
    · exact hne (congrArg (fun r : Row g => r.2.2.val) (row_inj hr hs (Fin.ext he)))

private def Held {n : ℕ} (s : Registers n) (v : Fin n) : Prop :=
  ∃ a, s a = some v

-- A computation records the operands and the register it overwrites.
private inductive Update {g : Network} (s t : Registers (Size g)) where
  | copy (a b : ℕ) (eq : t = Function.update s a (s b))
  | compute (a : ℕ) (r : Row g) (mem : r ∈ rows g)
      (overwritten : s a = some r.2.1 ∨ s a = some r.2.2)
      (left : Held s r.2.1) (right : Held s r.2.2)
      (eq : t = Function.update s a (some r.1))

private theorem update_of_step {g : Network} {k : ℕ} {s t : Registers (Size g)}
    {ins : CommInstruction} (h : CommStep (instanceOf g k) s ins t) :
    Nonempty (Update (g := g) s t) := by
  have compute (a : ℕ) (v u w : Node g)
      (ha : (v.val, u.val, true) ∈ (instanceOf g k).2.1)
      (hb : (v.val, w.val, false) ∈ (instanceOf g k).2.1)
      (hread : Held s u ∧ Held s w) (hwrite : s a = some u ∨ s a = some w)
      (hs : t = Function.update s a (some v)) : Nonempty (Update (g := g) s t) := by
    obtain ⟨r, hr, rfl, -⟩ := mem_arc.mp ha
    obtain ⟨rfl, rfl⟩ := rowOperands hr ha hb
    exact ⟨.compute a r hr hwrite hread.1 hread.2 hs⟩
  cases ins with
  | base i =>
    cases i with
    | copy a b => exact ⟨.copy a b h⟩
    | op a b =>
      obtain ⟨v, u, w, hu, hw, ha, hb, hs⟩ := h
      exact compute a v u w ha hb ⟨⟨a, hu⟩, ⟨b, hw⟩⟩ (.inl hu) hs
  | opRev a b =>
    obtain ⟨v, u, w, hu, hw, ha, hb, hs⟩ := h
    exact compute a v u w ha hb ⟨⟨b, hu⟩, ⟨a, hw⟩⟩ (.inr hw) hs

private def produced {g : Network} {s t : Registers (Size g)} :
    Update (g := g) s t → Option (Row g)
  | .copy .. => none
  | .compute _ r .. => some r

private def copied {g : Network} {s t : Registers (Size g)} :
    Update (g := g) s t → Option (Node g)
  | .copy _ b _ => s b
  | .compute .. => none

private theorem produced_mem {g : Network} {s t : Registers (Size g)}
    {f : Update (g := g) s t} {r : Row g} (h : produced f = some r) : r ∈ rows g := by
  cases f with
  | copy => contradiction
  | compute _ _ hm _ _ _ _ => exact Option.some.inj h ▸ hm

private theorem produced_reads {g : Network} {s t : Registers (Size g)}
    {f : Update (g := g) s t} {r : Row g} (h : produced f = some r) :
    Held s r.2.1 ∧ Held s r.2.2 := by
  cases f with
  | copy => contradiction
  | compute _ _ _ _ hl hr _ =>
    cases Option.some.inj h
    exact ⟨hl, hr⟩

private theorem earlier_or_produced {g : Network} {s t : Registers (Size g)}
    (f : Update (g := g) s t) {v : Node g} (h : Held t v) :
    Held s v ∨ ∃ r, produced f = some r ∧ r.1 = v := by
  obtain ⟨c, hc⟩ := h
  cases f with
  | copy a b h =>
    rw [h] at hc
    by_cases he : c = a
    · exact Or.inl ⟨b, by simpa [he] using hc⟩
    · exact Or.inl ⟨c, by simpa [Function.update_of_ne he] using hc⟩
  | compute a r hr _ _ _ h =>
    rw [h] at hc
    by_cases he : c = a
    · exact Or.inr ⟨r, rfl, by simpa [he] using hc⟩
    · exact Or.inl ⟨c, by simpa [Function.update_of_ne he] using hc⟩

private theorem leaf_back {g : Network} {k : ℕ} {s t : Registers (Size g)}
    (f : Update (g := g) s t) {v : Node g} (hv : IsLeaf (instanceOf g k) v)
    (hn : copied f ≠ some v) {a : ℕ} (h : t a = some v) : s a = some v := by
  cases f with
  | copy b c hst =>
    rw [hst] at h
    by_cases he : a = b
    · exact (hn (by simpa [copied, he] using h)).elim
    · simpa [Function.update_of_ne he] using h
  | compute b r hr _ _ _ hst =>
    rw [hst] at h
    by_cases he : a = b
    · exact ((leaf_iff.mp hv) r hr (by simpa [he] using h)).elim
    · simpa [Function.update_of_ne he] using h

private def Exposed {g : Network} (p : ℕ) (s : ℕ → Registers (Size g))
    (ev : ∀ t : Fin p, Update (g := g) (s t) (s (t.val + 1))) (v : V g) : Prop :=
  ∃ t, copied (ev t) = some (x g v) ∨ copied (ev t) = some (y g v)

private theorem origin {g : Network} {k p : ℕ} {s : ℕ → Registers (Size g)}
    (ev : ∀ t : Fin p, Update (g := g) (s t) (s (t.val + 1)))
    (hinit : ∀ a v, s 0 a = some v → IsLeaf (instanceOf g k) v)
    {v : Node g} (hv : ¬ IsLeaf (instanceOf g k) v) (j : ℕ) (hj : j ≤ p)
    (h : Held (s j) v) : ∃ t : Fin p, t.val < j ∧ ∃ r, produced (ev t) = some r ∧ r.1 = v := by
  induction j with
  | zero => obtain ⟨a, ha⟩ := h; exact (hv (hinit a v ha)).elim
  | succ j ih =>
    let t : Fin p := ⟨j, by omega⟩
    rcases earlier_or_produced (ev t) h with h' | ⟨r, hr, he⟩
    · obtain ⟨t', ht', ht⟩ := ih (by omega) h'
      exact ⟨t', by omega, ht⟩
    · exact ⟨t, Nat.lt_succ_self _, r, hr, he⟩

private theorem trace_monotone {g : Network} {k p : ℕ} {s : ℕ → Registers (Size g)}
    (ev : ∀ t : Fin p, Update (g := g) (s t) (s (t.val + 1)))
    {v : Node g} (hv : IsLeaf (instanceOf g k) v)
    (hn : ∀ t, copied (ev t) ≠ some v) {a j : ℕ} (hj : j ≤ p)
    (h : s j a = some v) : ∀ i ≤ j, s i a = some v := by
  induction j with
  | zero => intro i hi; simpa [Nat.eq_zero_of_le_zero hi] using h
  | succ j ih =>
    intro i hi
    by_cases he : i = j + 1
    · simpa [he] using h
    · let j' : Fin p := ⟨j, by omega⟩
      exact ih (by omega) (leaf_back (ev j') hv (hn j') h) i (by omega)

private theorem can_use_after {g : Network} {k p : ℕ} {s : ℕ → Registers (Size g)}
    (ev : ∀ t : Fin p, Update (g := g) (s t) (s (t.val + 1)))
    {v : Node g} (hv : IsLeaf (instanceOf g k) v)
    (hn : ∀ t, copied (ev t) ≠ some v) (hu : ∃! a, s 0 a = some v)
    {j i a : ℕ} (hj : j ≤ p) (hi : i + 1 ≤ j)
    (ha : s i a = some v) (hb : s (i + 1) a ≠ some v) :
    ¬ Held (s j) v := by
  rintro ⟨b, hb'⟩
  obtain ⟨c, -, hc⟩ := hu
  have ha₀ := trace_monotone ev hv hn (by omega) ha 0 (Nat.zero_le i)
  have hb₀ := trace_monotone ev hv hn hj hb' 0 (Nat.zero_le j)
  have he : b = a := (hc b hb₀).trans (hc a ha₀).symm
  exact hb (he ▸ trace_monotone ev hv hn hj hb' (i + 1) hi)

private theorem row_nonleaf {g : Network} {k : ℕ} {r : Row g} (hr : r ∈ rows g) :
    ¬ IsLeaf (instanceOf g k) r.1 :=
  fun h => (leaf_iff.mp h) r hr rfl

private theorem origin_row {g : Network} {k p : ℕ} {s : ℕ → Registers (Size g)}
    (ev : ∀ t : Fin p, Update (g := g) (s t) (s (t.val + 1)))
    (hinit : ∀ a v, s 0 a = some v → IsLeaf (instanceOf g k) v)
    {r : Row g} (hr : r ∈ rows g) (j : ℕ) (hj : j ≤ p) (h : Held (s j) r.1) :
    ∃ t : Fin p, t.val < j ∧ produced (ev t) = some r := by
  obtain ⟨t, ht, r', hp, he⟩ := origin ev hinit (row_nonleaf hr) j hj h
  exact ⟨t, ht, row_inj (produced_mem hp) hr he ▸ hp⟩

private def Covers (g : Network) (c : Finset (V g)) : Prop :=
  ∀ e, g.active e = true → g.source e ∈ c ∨ g.target e ∈ c

private def Symmetric (g : Network) : Prop :=
  ∀ e, g.active e = true → ∃ e', g.active e' = true ∧
    g.source e' = g.target e ∧ g.target e' = g.source e

private theorem copy_vertex_inj {g : Network} {s t : Registers (Size g)}
    (f : Update (g := g) s t) {u v : V g}
    (hu : copied f = some (x g u) ∨ copied f = some (y g u))
    (hv : copied f = some (x g v) ∨ copied f = some (y g v)) : u = v := by
  rcases hu with hu | hu <;> rcases hv with hv | hv <;>
    have h := Option.some.inj (hu.symm.trans hv) <;>
    simp_all [x, y, slot_eq, ← Fin.ext_iff]

-- An uncovered endpoint must read its input leaf before destroying it at its first gate.
-- For the two directions of an edge this would require opposite orderings.
private theorem cover_of_run {g : Network} {k : ℕ} (symm : Symmetric g)
    (hf : CommutativeCodeGenerationUnlimitedRegistersFeasible (instanceOf g k)) :
    ∃ c : Finset (V g), c.card ≤ k ∧ Covers g c := by
  classical
  obtain ⟨p, hlen, states, hinit, hunique, hstep, hroot⟩ := hf
  let s (j : ℕ) : Registers (Size g) :=
    if hj : j ≤ p.length then states ⟨j, by omega⟩ else states 0
  have hs (j : Fin (p.length + 1)) : s j.val = states j := by
    unfold s
    rw [dite_eq_left (by have := j.isLt; omega)]
  have init : ∀ a v, s 0 a = some v → IsLeaf (instanceOf g k) v := by
    rw [← hs 0] at hinit
    exact hinit
  have unique : ∀ v, IsLeaf (instanceOf g k) v → ∃! a, s 0 a = some v := by
    rw [← hs 0] at hunique
    exact hunique
  have existsEv (t : Fin p.length) :
      Nonempty (Update (g := g) (s t.val) (s (t.val + 1))) := by
    change Nonempty (Update (g := g) (s t.castSucc.val) (s t.succ.val))
    rw [hs, hs]
    exact update_of_step (hstep t)
  let ev (t : Fin p.length) := Classical.choice (existsEv t)
  have rootEvent {r : Row g} (hr : r ∈ rows g)
      (hrt : ∀ v, ¬ (Graph (instanceOf g k)).Adj v r.1) :
      ∃ t, produced (ev t) = some r := by
    obtain ⟨j, a, hj⟩ := hroot _ hrt
    obtain ⟨t, -, ht⟩ := origin_row ev init hr j.val (by have := j.isLt; omega)
      ⟨a, by rwa [hs]⟩
    exact ⟨t, ht⟩
  have endGate (v : V g) : ∃ t, produced (ev t) = some (finishRow g v) :=
    rootEvent (mem_rows.mpr (Or.inr (Or.inl ⟨v, rfl⟩))) (finish_root g k v)
  have endLink (e : E g) : ∃ t, produced (ev t) = some (checkRow g e) :=
    rootEvent (mem_rows.mpr (Or.inr (Or.inr (Or.inr ⟨e, rfl⟩)))) (check_root g k e)
  have atGate (v : V g) (j : ℕ) (hj : j ≤ p.length) (h : Held (s j) (gate g v)) :
      ∃ t, t.val < j ∧ produced (ev t) = some (gateRow g v) :=
    origin_row ev init (mem_rows.mpr (Or.inl ⟨v, rfl⟩)) j hj h
  have atFeed (e : E g) (j : ℕ) (hj : j ≤ p.length) (h : Held (s j) (feed g e)) :
      ∃ t, t.val < j ∧ produced (ev t) = some (feedRow g e) :=
    origin_row ev init (mem_rows.mpr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))) j hj h
  have everyGate (v : V g) : ∃ j, ∃ t : Fin p.length,
      t.val = j ∧ produced (ev t) = some (gateRow g v) := by
    obtain ⟨f, hf⟩ := endGate v
    obtain ⟨t, -, ht⟩ := atGate v _ (Nat.le_of_lt f.isLt) (produced_reads hf).2
    exact ⟨t.val, t, rfl, ht⟩
  let first (v : V g) := Nat.find (everyGate v)
  have first_le (v : V g) (t : Fin p.length) (ht : produced (ev t) = some (gateRow g v)) :
      first v ≤ t.val :=
    Nat.find_min' (everyGate v) ⟨t, rfl, ht⟩
  let c := Finset.univ.filter (Exposed p.length s ev)
  have notCopied {v : V g} (hv : v ∉ c) (t : Fin p.length) :
      copied (ev t) ≠ some (x g v) ∧ copied (ev t) ≠ some (y g v) :=
    ⟨fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, Or.inl h⟩),
      fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, Or.inr h⟩)⟩
  have consumeX {v : V g} (hv : v ∉ c) : ∃ a, s (first v) a = some (x g v) ∧
      s (first v + 1) a ≠ some (x g v) := by
    obtain ⟨t, ht, he⟩ := Nat.find_spec (everyGate v)
    have hout (r : Row g) (hr : r = gateRow g v) :
        r.1 ≠ x g v ∧ r.1 ≠ y g v := by
      subst r
      simp [gateRow, gate, x, y, slot_eq]
    have result : ∃ a, s t.val a = some (x g v) ∧ s (t.val + 1) a ≠ some (x g v) := by
      generalize hE : ev t = f at he
      cases f with
      | copy => simp [produced] at he
      | compute a r _ hw _ _ hstate =>
        have hr : r = gateRow g v := Option.some.inj he
        rcases hw with hx | hy
        · refine ⟨a, ?_, ?_⟩
          · simpa [hr, gateRow] using hx
          · rw [hstate, Function.update_self]
            exact fun H => (hout r hr).1 (Option.some.inj H)
        · exfalso
          obtain ⟨f, hf⟩ := endGate v
          have hfRead := (produced_reads hf).1
          obtain ⟨u, hu, hgate⟩ := atGate v _ (Nat.le_of_lt f.isLt) (produced_reads hf).2
          have hlt : t.val + 1 ≤ f.val := by
            rw [ht]
            exact Nat.lt_of_le_of_lt (first_le v u hgate) hu
          refine can_use_after ev (y_leaf g k v) (fun j => (notCopied hv j).2)
            (unique _ (y_leaf g k v)) (Nat.le_of_lt f.isLt) hlt
            (by simpa [hr, gateRow] using hy) ?_ hfRead
          rw [hstate, Function.update_self]
          exact fun H => (hout r hr).2 (Option.some.inj H)
    simpa only [ht] using result
  have precedes (e : E g) (he : g.active e = true) (hc : g.target e ∉ c) :
      first (g.source e) < first (g.target e) := by
    obtain ⟨f, hf⟩ := endLink e
    obtain ⟨t, ht, hfeed⟩ := atFeed e _ (Nat.le_of_lt f.isLt) (produced_reads hf).1
    obtain ⟨u, hu, hgate⟩ := atGate (g.source e) _ (Nat.le_of_lt t.isLt)
      (produced_reads hfeed).2
    have hx : Held (s f.val) (x g (g.target e)) := by
      simpa [checkRow, input, he] using (produced_reads hf).2
    obtain ⟨a, ha, hna⟩ := consumeX hc
    have hf' : f.val ≤ first (g.target e) := by
      by_contra! hlt
      exact can_use_after ev (x_leaf g k _) (fun j => (notCopied hc j).1)
        (unique _ (x_leaf g k _)) (Nat.le_of_lt f.isLt) hlt ha hna hx
    have := first_le (g.source e) u hgate
    omega
  have cover : Covers g c := by
    intro e he
    by_contra! h
    obtain ⟨e', he', hs', ht'⟩ := symm e he
    have h₁ := precedes e he h.2
    have h₂ := precedes e' he' (by rw [ht']; exact h.1)
    rw [hs', ht'] at h₂
    exact (lt_asymm h₁ h₂)
  refine ⟨c, ?_, cover⟩
  let rs := (rows g).toFinset
  have everyRow (r : rs) : ∃ t, produced (ev t) = some r.val := by
    have hr := List.mem_toFinset.mp r.property
    rw [mem_rows] at hr
    rcases hr with h | h | h | h
    · obtain ⟨v, he⟩ := h
      obtain ⟨_, t, -, ht⟩ := everyGate v
      exact ⟨t, he ▸ ht⟩
    · obtain ⟨v, he⟩ := h
      exact he ▸ endGate v
    · obtain ⟨e, he⟩ := h
      obtain ⟨f, hf⟩ := endLink e
      obtain ⟨t, -, ht⟩ := atFeed e _ (Nat.le_of_lt f.isLt) (produced_reads hf).1
      exact ⟨t, he ▸ ht⟩
    · obtain ⟨e, he⟩ := h
      exact he ▸ endLink e
  have everyCopy (v : c) : ∃ t, copied (ev t) = some (x g v.val) ∨
      copied (ev t) = some (y g v.val) := (Finset.mem_filter.mp v.property).2
  choose f hf using everyRow
  choose h hh using everyCopy
  have injective : Function.Injective (Sum.elim f h) := by
    rintro (r | u) (s' | v) he
    · change f r = f s' at he
      have H := hf r
      rw [he, hf] at H
      exact congrArg Sum.inl (Subtype.ext (Option.some.inj H.symm))
    · change f r = h v at he
      have hp := hf r
      have hc := hh v
      rw [← he] at hc
      generalize ev (f r) = a at hp hc
      cases a <;> simp [produced, copied] at hp hc
    · change h u = f s' at he
      have hp := hf s'
      have hc := hh u
      rw [he] at hc
      generalize ev (f s') = a at hp hc
      cases a <;> simp [produced, copied] at hp hc
    · change h u = h v at he
      have H := hh u
      rw [he] at H
      exact congrArg Sum.inr (Subtype.ext (copy_vertex_inj _ H (hh v)))
  have card := Fintype.card_le_of_injective _ injective
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at card
  rw [show rs.card = baseCost g by
    simpa [rs, rows_length] using List.toFinset_card_of_nodup (rows_nodup g)] at card
  change p.length ≤ baseCost g + k at hlen
  omega

private inductive Steps (i : Inst) : ℕ → Registers i.1 → Registers i.1 → Prop
  | empty (s) : Steps i 0 s s
  | cons {n s t u} (c : CommInstruction) (h : CommStep i s c t)
      (rest : Steps i n t u) : Steps i (n + 1) s u

private theorem Steps.concat {i : Inst} {n m : ℕ} {s t u : Registers i.1}
    (h : Steps i n s t) (h' : Steps i m t u) : Steps i (m + n) s u := by
  induction h with
  | empty => exact h'
  | cons c hc _ ih => exact .cons c hc (ih h')

private theorem Steps.trace {i : Inst} {n : ℕ} {s t : Registers i.1} (h : Steps i n s t) :
    ∃ p : List CommInstruction, p.length = n ∧
      ∃ states : Fin (p.length + 1) → Registers i.1,
        states 0 = s ∧ states (Fin.last p.length) = t ∧
        ∀ j : Fin p.length, CommStep i (states j.castSucc) p[j] (states j.succ) := by
  induction h with
  | empty s =>
    exact ⟨[], rfl, fun _ => s, rfl, rfl, fun j => Fin.elim0 j⟩
  | cons c hc _ ih =>
    obtain ⟨p, rfl, f, h0, hend, hstep⟩ := ih
    refine ⟨c :: p, rfl, Fin.cases _ f, rfl, ?_, ?_⟩
    · exact hend
    · refine Fin.cases ?_ (fun j => ?_)
      · rw [← h0] at hc
        exact hc
      · simpa using hstep j

private def Bounded {n : ℕ} (s : Registers n) : Prop :=
  ∃ N : ℕ, ∀ a ≥ N, s a = none

private theorem Bounded.write {n : ℕ} {s : Registers n} (h : Bounded s)
    (a : ℕ) (v : Option (Fin n)) : Bounded (Function.update s a v) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + a + 1, fun b hb => ?_⟩
  rw [Function.update_of_ne (by omega)]
  exact hN b (by omega)

private theorem held_update {n : ℕ} {s : Registers n} {v : Fin n} {a : ℕ} {o : Option (Fin n)}
    (h : Held s v) (ha : s a ≠ some v) : Held (Function.update s a o) v := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, ?_⟩
  rw [Function.update_of_ne (show b ≠ a from fun e => ha (e ▸ hb))]
  exact hb

private def Routine (i : Inst) (need spent out : Set (Fin i.1)) (cost : ℕ) : Prop :=
  ∀ s : Registers i.1, Bounded s → (∀ v ∈ need, Held s v) →
    ∃ t, Steps i cost s t ∧ Bounded t ∧
      (∀ v, Held s v → v ∉ spent → Held t v) ∧ (∀ v ∈ out, Held t v)

private theorem run_row {g : Network} {k : ℕ} {r : Row g} (hr : r ∈ rows g) (pay : Bool) :
    Routine (instanceOf g k) {r.2.1, r.2.2} (if pay then ∅ else {r.2.1}) {r.1}
      (if pay then 2 else 1) := by
  intro s hfinite hneed
  obtain ⟨a, ha⟩ := hneed r.2.1 (by simp)
  obtain ⟨b, hb⟩ := hneed r.2.2 (by simp)
  have hl := row_arc (k := k) hr true
  have hw := row_arc (k := k) hr false
  cases pay
  · refine ⟨Function.update s a (some r.1),
      .cons (.base (.op a b)) ⟨_, _, _, ha, hb, hl, hw, rfl⟩ (.empty _),
      hfinite.write _ _, ?_, ?_⟩
    · intro v hv hne
      exact held_update hv (by simpa [ha, eq_comm] using hne)
    · intro v hv
      exact ⟨a, by simpa using hv.symm⟩
  · obtain ⟨N, hN⟩ := hfinite
    have hn := hN N le_rfl
    have hne : b ≠ N := fun he => by simp [he, hn] at hb
    let z := Function.update s N (s a)
    let t := Function.update z N (some r.1)
    have hz : CommStep (instanceOf g k) z (.base (.op N b)) t :=
      ⟨_, _, _, by simp [z, ha], by simpa [z, Function.update_of_ne hne] using hb, hl, hw, rfl⟩
    refine ⟨t, .cons (.base (.copy N a)) rfl (.cons _ hz (.empty _)),
      (Bounded.write ⟨N, hN⟩ _ _).write _ _, ?_, ?_⟩
    · intro v hv _
      have h : t = Function.update s N (some r.1) := by simp [t, z, Function.update_idem]
      rw [h]
      exact held_update hv (by simp [hn])
    · intro v hv
      refine ⟨N, ?_⟩
      simpa [t] using hv.symm

private theorem run_link {g : Network} {k : ℕ} (e : E g) :
    Routine (instanceOf g k) {token g e, gate g (g.source e), input g e}
      {token g e, feed g e} {check g e} 2 := by
  intro s hfinite hneed
  have h₁ := run_row (k := k) (r := feedRow g e)
    (mem_rows.mpr (Or.inr (Or.inr (Or.inl ⟨e, rfl⟩)))) false
  have h₂ := run_row (k := k) (r := checkRow g e)
    (mem_rows.mpr (Or.inr (Or.inr (Or.inr ⟨e, rfl⟩)))) false
  obtain ⟨t, ht, htB, hkeep, hfeed⟩ := h₁ s hfinite (by
    intro v hv
    apply hneed v
    simp only [feedRow, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto)
  obtain ⟨u, hu, huB, hkeep', hout⟩ := h₂ t htB (by
    intro v hv
    simp only [checkRow, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hfeed _ rfl
    · apply hkeep _ (hneed _ (by simp))
      by_cases he : g.active e <;> simp [feedRow, input, he, token, x, y, slot_eq])
  refine ⟨u, ht.concat hu, huB, ?_, hout⟩
  intro v hv hn
  have hne : v ≠ token g e ∧ v ≠ feed g e := by simpa using hn
  exact hkeep' _ (hkeep _ hv hne.1) hne.2

private def gather {α β : Type} (l : List α) (f : α → Set β) : Set β :=
  {v | ∃ a ∈ l, v ∈ f a}

private theorem batch {i : Inst} {α : Type} {req spent out : α → Set (Fin i.1)}
    {cost : ℕ} (l : List α) (hn : l.Nodup)
    (hrun : ∀ a, Routine i (req a) (spent a) (out a) cost)
    (hcompat : ∀ a b, a ≠ b → Disjoint (spent a) (req b ∪ out b)) :
    Routine i (gather l req) (gather l spent) (gather l out) (cost * l.length) := by
  intro s hs hneed
  induction l generalizing s with
  | nil =>
    exact ⟨s, .empty _, hs, fun _ h _ => h, by simp [gather]⟩
  | cons a l ih =>
    have hl := List.nodup_cons.mp hn
    obtain ⟨t, ht, htB, keep, done⟩ := hrun a s hs
      (fun v hv => hneed v ⟨a, List.mem_cons_self, hv⟩)
    obtain ⟨u, hu, huB, keep', done'⟩ := ih hl.2 t htB (by
      rintro v ⟨b, hb, hv⟩
      have hne : a ≠ b := fun e => hl.1 (e.symm ▸ hb)
      exact keep v (hneed v ⟨b, List.mem_cons_of_mem _ hb, hv⟩)
        (fun h => (Set.disjoint_left.mp (hcompat a b hne)) h (Or.inl hv)))
    have hcost : cost * (a :: l).length = cost * l.length + cost := by simp [Nat.mul_succ]
    refine ⟨u, hcost ▸ ht.concat hu, huB, ?_, ?_⟩
    · intro v hv hno
      exact keep' v (keep v hv fun h => hno ⟨a, List.mem_cons_self, h⟩)
        (fun ⟨b, hb, hv⟩ => hno ⟨b, List.mem_cons_of_mem _ hb, hv⟩)
    · rintro v ⟨b, hb, hv⟩
      rcases List.mem_cons.mp hb with eq | hb
      · subst b
        apply keep' v (done v hv)
        rintro ⟨b, hb, h⟩
        exact Set.disjoint_left.mp (hcompat b a (fun e => hl.1 (e ▸ hb))) h (Or.inr hv)
      · exact done' v ⟨b, hb, hv⟩

private theorem gateBatch {g : Network} {k : ℕ} {vs : List (V g)} (hn : vs.Nodup)
    (pay : Bool) :
    Routine (instanceOf g k) (gather vs (fun v => {x g v, y g v}))
      (gather vs (fun v => if pay then ∅ else {x g v})) (gather vs (fun v => {gate g v}))
      ((if pay then 2 else 1) * vs.length) := by
  apply batch vs hn
  · intro v
    exact run_row (mem_rows.mpr (Or.inl ⟨v, rfl⟩)) pay
  · intro a b hab
    cases pay
    · simpa [Set.disjoint_singleton_left, x, y, gate, slot_eq, ← Fin.ext_iff] using hab
    · simp

private theorem finishBatch {g : Network} {k : ℕ} :
    Routine (instanceOf g k) (gather (List.finRange _) (fun v => {y g v, gate g v}))
      (gather (List.finRange _) (fun v => {y g v}))
      (gather (List.finRange _) (fun v => {finish g v})) (g.vertices + 1) := by
  have run (v : V g) : Routine (instanceOf g k) {y g v, gate g v} {y g v} {finish g v} 1 :=
    run_row (mem_rows.mpr (Or.inr (Or.inl ⟨v, rfl⟩))) false
  have compat (a b : V g) (hab : a ≠ b) :
      Disjoint ({y g a} : Set (Node g)) ({y g b, gate g b} ∪ {finish g b}) := by
    simpa [Set.disjoint_singleton_left, y, gate, finish, slot_eq, ← Fin.ext_iff] using hab
  simpa only [Nat.one_mul, List.length_finRange] using
    batch (List.finRange (g.vertices + 1)) (List.nodup_finRange _) run compat

private theorem linkBatch {g : Network} {k : ℕ} {es : List (E g)} (hn : es.Nodup) :
    Routine (instanceOf g k) (gather es (fun e => {token g e, gate g (g.source e), input g e}))
      (gather es (fun e => {token g e, feed g e})) (gather es (fun e => {check g e}))
      (2 * es.length) := by
  apply batch es hn run_link
  intro a b hab
  apply Set.disjoint_left.mpr
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · by_cases hb : g.active b <;>
      simp [input, hb, token, gate, x, y, check, slot_eq, ← Fin.ext_iff, hab]
  · rw [Set.mem_singleton_iff] at hz
    subst z
    by_cases hb : g.active b <;>
      simp [input, hb, token, gate, x, y, feed, check, slot_eq]

-- Compute the covered gates first. This makes all their link checks available before
-- the remaining gates consume their input leaves.
private theorem run_of_cover {g : Network} {k : ℕ} {c : Finset (V g)}
    (hcard : c.card ≤ k) (hc : Covers g c) :
    CommutativeCodeGenerationUnlimitedRegistersFeasible (instanceOf g k) := by
  classical
  let vs := (List.finRange (g.vertices + 1)).filter fun v => decide (v ∈ c)
  let ws := (List.finRange (g.vertices + 1)).filter fun v => decide (v ∉ c)
  let es := (List.finRange g.links).filter fun e => decide (g.source e ∈ c)
  let fs := (List.finRange g.links).filter fun e => decide (g.source e ∉ c)
  have hvs (v : V g) : v ∈ vs ↔ v ∈ c := by simp [vs]
  have hws (v : V g) : v ∈ ws ↔ v ∉ c := by simp [ws]
  have hes (e : E g) : e ∈ es ↔ g.source e ∈ c := by simp [es]
  have hfs (e : E g) : e ∈ fs ↔ g.source e ∉ c := by simp [fs]
  have ndV : vs.Nodup := (List.nodup_finRange _).filter _
  have ndW : ws.Nodup := (List.nodup_finRange _).filter _
  have ndE : es.Nodup := (List.nodup_finRange _).filter _
  have ndF : fs.Nodup := (List.nodup_finRange _).filter _
  let start (a : ℕ) : Option (Node g) :=
    if ha : a < Size g then
      if IsLeaf (instanceOf g k) ⟨a, ha⟩ then some ⟨a, ha⟩ else none
    else none
  have hstart : Bounded start := ⟨Size g, fun a ha => dite_eq_right (Nat.not_lt_of_ge ha)⟩
  have startAt (v : Node g) (hv : IsLeaf (instanceOf g k) v) : start v.val = some v := by
    simp [start, v.isLt, hv]
  have startLeaf (v : Node g) (hv : IsLeaf (instanceOf g k) v) : Held start v :=
    ⟨v.val, startAt v hv⟩
  have startVal (a : ℕ) (v : Node g) (h : start a = some v) :
      a = v.val ∧ IsLeaf (instanceOf g k) v := by
    unfold start at h
    split at h
    · split at h
      · cases Option.some.inj h; exact ⟨rfl, by assumption⟩
      · contradiction
    · contradiction
  obtain ⟨s₁, h₁, hb₁, keep₁, out₁⟩ := gateBatch (k := k) ndV true start hstart (by
    rintro v ⟨a, -, hv⟩
    rcases (by simpa using hv : v = x g a ∨ v = y g a) with rfl | rfl
    · exact startLeaf _ (x_leaf g k _)
    · exact startLeaf _ (y_leaf g k _))
  have fromStart (v : Node g) (hv : IsLeaf (instanceOf g k) v) : Held s₁ v :=
    keep₁ v (startLeaf v hv) (by simp [gather])
  obtain ⟨s₂, h₂, hb₂, keep₂, out₂⟩ := linkBatch (k := k) ndE s₁ hb₁ (by
    rintro v ⟨e, he, hv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact fromStart _ (token_leaf g k e)
    · exact out₁ _ ⟨g.source e, (hvs _).mpr ((hes e).mp he), rfl⟩
    · by_cases h : g.active e <;> simp [input, h, fromStart, x_leaf, y_leaf])
  have keepX₂ (v : V g) : Held s₂ (x g v) := by
    apply keep₂ _ (fromStart _ (x_leaf g k v))
    rintro ⟨e, _, he⟩
    simp [x, token, feed, slot_eq] at he
  have keepY₂ (v : V g) : Held s₂ (y g v) := by
    apply keep₂ _ (fromStart _ (y_leaf g k v))
    rintro ⟨e, _, he⟩
    simp [y, token, feed, slot_eq] at he
  obtain ⟨s₃, h₃, hb₃, keep₃, out₃⟩ := gateBatch (k := k) ndW false s₂ hb₂ (by
    rintro v ⟨a, -, hv⟩
    rcases (by simpa using hv : v = x g a ∨ v = y g a) with rfl | rfl
    · exact keepX₂ a
    · exact keepY₂ a)
  have keepY₃ (v : V g) : Held s₃ (y g v) := by
    apply keep₃ _ (keepY₂ v)
    rintro ⟨a, -, ha⟩
    simp [x, y, slot_eq] at ha
  have keepGate₃ (v : V g) : Held s₃ (gate g v) := by
    by_cases hv : v ∈ c
    · apply keep₃ _ (keep₂ _ (out₁ _ ⟨v, (hvs v).mpr hv, rfl⟩) ?_)
      · rintro ⟨a, -, ha⟩
        simp [gate, x, slot_eq] at ha
      · rintro ⟨e, -, he⟩
        simp [gate, token, feed, slot_eq] at he
    · exact out₃ _ ⟨v, (hws v).mpr hv, rfl⟩
  obtain ⟨s₄, h₄, hb₄, keep₄, out₄⟩ := linkBatch (k := k) ndF s₃ hb₃ (by
    rintro v ⟨e, he, hv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · apply keep₃ _ (keep₂ _ (fromStart _ (token_leaf g k e)) ?_)
      · rintro ⟨a, -, ha⟩
        simp [token, x, slot_eq] at ha
      · rintro ⟨f, hf, h⟩
        have hef : e = f := by simpa [token, feed, slot_eq, ← Fin.ext_iff] using h
        exact (hfs e).mp he (hef ▸ (hes f).mp hf)
    · exact keepGate₃ _
    · by_cases ha : g.active e = true
      · have ht := (hc e ha).resolve_left ((hfs e).mp he)
        simp only [input, ha, ite_true]
        apply keep₃ _ (keepX₂ _)
        rintro ⟨a, hamem, h⟩
        have hea : g.target e = a := by simpa [x, slot_eq, ← Fin.ext_iff] using h
        exact (hws a).mp hamem (hea ▸ ht)
      · simpa [input, ha] using keepY₃ (g.target e))
  obtain ⟨s₅, h₅, _, keep₅, out₅⟩ := finishBatch (k := k) s₄ hb₄ (by
    rintro v ⟨a, -, hv⟩
    rcases (by simpa using hv : v = y g a ∨ v = gate g a) with rfl | rfl
    · apply keep₄ _ (keepY₃ a)
      rintro ⟨e, -, he⟩
      simp [y, token, feed, slot_eq] at he
    · apply keep₄ _ (keepGate₃ a)
      rintro ⟨e, -, he⟩
      simp [gate, token, feed, slot_eq] at he)
  have allChecks (e : E g) : Held s₅ (check g e) := by
    apply keep₅
    · by_cases hm : g.source e ∈ c
      · apply keep₄ _ (keep₃ _ (out₂ _ ⟨e, (hes e).mpr hm, rfl⟩) ?_)
        · rintro ⟨f, -, hf⟩
          simp [check, token, feed, slot_eq] at hf
        · rintro ⟨a, -, ha⟩
          simp [check, x, slot_eq] at ha
      · exact out₄ _ ⟨e, (hfs e).mpr hm, rfl⟩
    · rintro ⟨v, -, hv⟩
      simp [check, y, slot_eq] at hv
  obtain ⟨p, hlen, trace, hzero, hlast, hstep⟩ :=
    Steps.trace ((((h₁.concat h₂).concat h₃).concat h₄).concat h₅)
  have hvlen : vs.length = c.card := by
    rw [← List.toFinset_card_of_nodup ndV]
    congr 1
    ext v
    simp [hvs]
  have hpartV : vs.length + ws.length = g.vertices + 1 := by
    simpa [vs, ws, List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP (fun v : V g => decide (v ∈ c))
        (l := List.finRange (g.vertices + 1))).symm
  have hpartE : es.length + fs.length = g.links := by
    simpa [es, fs, List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP (fun e : E g => decide (g.source e ∈ c))
        (l := List.finRange g.links)).symm
  refine ⟨p, ?_, trace, ?_, ?_, hstep, ?_⟩
  · simp only [Bool.false_eq_true, ite_true, ite_false, Nat.one_mul] at hlen
    change p.length ≤ baseCost g + k
    unfold baseCost
    omega
  · rw [hzero]
    exact fun a v h => (startVal a v h).2
  · rw [hzero]
    exact fun v hv => ⟨v.val, startAt v hv, fun a h => (startVal a v h).1⟩
  · intro v hv
    rcases roots hv with hl | ⟨a, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨0, v.val, hzero ▸ startAt v hl⟩
    · obtain ⟨a, ha⟩ := out₅ _ ⟨a, List.mem_finRange _, rfl⟩
      exact ⟨Fin.last _, a, hlast ▸ ha⟩
    · obtain ⟨a, ha⟩ := allChecks e
      exact ⟨Fin.last _, a, hlast ▸ ha⟩

open Cslib.Complexity.Karp
open BitstringEncoding

private def pairAt (n : ℕ) (e : Fin (2 * (pairs n).length)) : Fin n × Fin n :=
  let q := (pairs n)[e.val / 2]'(by have := e.isLt; omega)
  have hq : q.1 < q.2 ∧ q.2 < n := mem_pairs.mp (List.getElem_mem _)
  (⟨q.1, hq.1.trans hq.2⟩, ⟨q.2, hq.2⟩)

private abbrev graphNetwork (n : ℕ) (bits : List Bool) : Network where
  vertices := n
  links := 2 * (pairs n).length
  source e := if e.val % 2 = 0 then (pairAt n e).1.castSucc else (pairAt n e).2.castSucc
  target e := if e.val % 2 = 0 then (pairAt n e).2.castSucc else (pairAt n e).1.castSucc
  active e := bits[e.val / 2]?.getD false

private theorem pairAt_eq {n : ℕ} (j : Fin (pairs n).length) (b : Fin 2) :
    pairAt n ⟨2 * j.val + b.val, by have := j.isLt; have := b.isLt; omega⟩ =
      (⟨(pairs n)[j.val].1, by
        have h := mem_pairs.mp (List.getElem_mem j.isLt)
        exact h.1.trans h.2⟩,
        ⟨(pairs n)[j.val].2, (mem_pairs.mp (List.getElem_mem j.isLt)).2⟩) := by
  have h : (2 * j.val + b.val) / 2 = j.val := by have := b.isLt; omega
  simp [pairAt, h]

private theorem network_symmetric (n : ℕ) (bits : List Bool) :
    Symmetric (graphNetwork n bits) := by
  intro e he
  have he' : e.val < 2 * (pairs n).length := e.isLt
  let j : Fin (pairs n).length := ⟨e.val / 2, by omega⟩
  let b : Fin 2 := ⟨e.val % 2, by omega⟩
  let b' : Fin 2 := ⟨1 - b.val, by omega⟩
  let r : Fin (2 * (pairs n).length) := ⟨2 * j.val + b.val, by
    have := j.isLt; have := b.isLt; omega⟩
  let r' : Fin (2 * (pairs n).length) := ⟨2 * j.val + b'.val, by
    have := j.isLt; have := b'.isLt; omega⟩
  have hr : e = r := Fin.ext (by dsimp [r, j, b]; omega)
  rw [hr] at he ⊢
  have h₁ : r.val / 2 = j.val := by dsimp [r]; have := b.isLt; omega
  have h₂ : r'.val / 2 = j.val := by dsimp [r']; have := b'.isLt; omega
  have h₃ : r.val % 2 = b.val := by dsimp [r]; have := b.isLt; omega
  have h₄ : r'.val % 2 = b'.val := by dsimp [r']; have := b'.isLt; omega
  have h₅ : b.val = 0 ∨ b.val = 1 := by have := b.isLt; omega
  refine ⟨r', ?_, ?_, ?_⟩
  · simpa only [graphNetwork, h₁, h₂] using he
  all_goals
    change (if _ then _ else _) = (if _ then _ else _)
    have same : pairAt n r' = pairAt n r := (pairAt_eq j b').trans (pairAt_eq j b).symm
    rw [h₃, h₄, same]
    rcases h₅ with h | h <;> simp [b', h]

private theorem graphNetwork_edge {n : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) (e : E (graphNetwork n bits))
    (he : (graphNetwork n bits).active e = true) :
    ∃ u v : Fin n, (graphNetwork n bits).source e = u.castSucc ∧
      (graphNetwork n bits).target e = v.castSucc ∧ (toGraph n bits).Adj u v := by
  let u := (pairAt n e).1
  let v := (pairAt n e).2
  have hj : e.val / 2 < (pairs n).length := by
    have h : e.val < 2 * (pairs n).length := e.isLt
    omega
  have hp : (pairs n)[e.val / 2] = (u.val, v.val) := rfl
  have huv : u.val < v.val := (mem_pairs.mp (hp ▸ List.getElem_mem hj)).1
  have hidx : (pairs n).idxOf (u.val, v.val) = e.val / 2 := by
    rw [← hp]
    exact (pairs_nodup n).idxOf_getElem _ hj
  have hbit : bits[e.val / 2] = true := by
    simpa [graphNetwork, List.getElem?_eq_getElem, hlen, hj] using he
  have hadj : (toGraph n bits).Adj u v := by
    refine ⟨fun h => (Nat.ne_of_lt huv) (congrArg Fin.val h), ?_⟩
    rw [adjBits_eq_getElem hlen huv v.isLt]
    simp only [hidx, hbit]
  by_cases h : e.val % 2 = 0
  · exact ⟨u, v, by simp [graphNetwork, h, u], by simp [graphNetwork, h, v], hadj⟩
  · exact ⟨v, u, by simp [graphNetwork, h, v], by simp [graphNetwork, h, u], hadj.symm⟩

private theorem edge_graphNetwork {n : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) (u v : Fin n)
    (hadj : (toGraph n bits).Adj u v) :
    ∃ e : E (graphNetwork n bits), (graphNetwork n bits).active e = true ∧
      (graphNetwork n bits).source e = u.castSucc ∧
        (graphNetwork n bits).target e = v.castSucc := by
  have main (a b : Fin n) (hab : a.val < b.val) (h : (toGraph n bits).Adj a b)
      (d : Fin 2) :
      ∃ e : E (graphNetwork n bits), (graphNetwork n bits).active e = true ∧
        (graphNetwork n bits).source e = (if d.val = 0 then a.castSucc else b.castSucc) ∧
        (graphNetwork n bits).target e = (if d.val = 0 then b.castSucc else a.castSucc) := by
    let j : Fin (pairs n).length :=
      ⟨(pairs n).idxOf (a.val, b.val), List.idxOf_lt_length_of_mem (mem_pairs.mpr ⟨hab, b.isLt⟩)⟩
    let e : E (graphNetwork n bits) := ⟨2 * j.val + d.val, by
      change 2 * j.val + d.val < 2 * (pairs n).length
      have := j.isLt; have := d.isLt; omega⟩
    have hdiv : e.val / 2 = j.val := by dsimp [e]; have := d.isLt; omega
    have hmod : e.val % 2 = d.val := by dsimp [e]; have := d.isLt; omega
    have hpair : (pairs n)[j.val] = (a.val, b.val) := List.getElem_idxOf j.isLt
    have hbits : bits[j.val] = true := by
      simpa only [adjBits_eq_getElem hlen hab b.isLt, j] using h.2
    have hp : (pairAt n e).1 = a ∧ (pairAt n e).2 = b := by
      have hh := pairAt_eq j d
      change pairAt n e = _ at hh
      constructor <;> apply Fin.ext <;> simp only [hh, hpair]
    refine ⟨e, ?_, ?_, ?_⟩
    · simpa [graphNetwork, hdiv, List.getElem?_eq_getElem, hlen, j.isLt] using hbits
    · change (if e.val % 2 = 0 then (pairAt n e).1.castSucc else (pairAt n e).2.castSucc) = _
      rw [hmod, hp.1, hp.2]
    · change (if e.val % 2 = 0 then (pairAt n e).2.castSucc else (pairAt n e).1.castSucc) = _
      rw [hmod, hp.1, hp.2]
  have hne : u.val ≠ v.val := fun h => hadj.1 (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · simpa using main u v h hadj 0
  · simpa using main v u h hadj.symm 1

private theorem instanceOf_correct {n k : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) (hk : k ≤ n) :
    commutativeCodeGenerationUnlimitedRegistersDec (bitEncode (instanceOf (graphNetwork n bits) k))
      = true ↔ vertexCoverDec (encodeKG k n bits) = true := by
  rw [commutativeCodeGenerationUnlimitedRegistersDec, bitDecode_bitEncode, vertexCoverDec,
    kgDec_encodeKG_eq_true]
  simp only [decide_eq_true_eq, hlen, true_and, wellFormed]
  constructor
  · intro hf
    obtain ⟨c, hcard, hc⟩ := cover_of_run (network_symmetric n bits) hf
    classical
    let s := Finset.univ.filter (fun v : Fin n => v.castSucc ∈ c)
    have hs : s.card ≤ k :=
      (Finset.card_le_card_of_injOn (fun v : Fin n => v.castSucc)
        (fun _ hv => (Finset.mem_filter.mp hv).2) Fin.castSuccEmb.injective.injOn).trans hcard
    obtain ⟨t, hsub, -, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
      (by simpa using hk)
    refine ⟨t, ht, fun u v he => ?_⟩
    obtain ⟨e, ha, hu, hv⟩ := edge_graphNetwork hlen u v he
    rcases hc e ha with hc' | hc'
    · exact Or.inl (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hc'⟩))
    · exact Or.inr (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv ▸ hc'⟩))
  · rintro ⟨s, hs, hc⟩
    refine run_of_cover (c := s.map Fin.castSuccEmb) (by rw [Finset.card_map, hs]) ?_
    intro e he
    obtain ⟨u, v, hu, hv, hadj⟩ := graphNetwork_edge hlen e he
    rw [hu, hv]
    exact (hc hadj).imp (fun h => Finset.mem_map.mpr ⟨u, h, rfl⟩)
      (fun h => Finset.mem_map.mpr ⟨v, h, rfl⟩)

open Computability ComplexityTheory BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe polySize)
open Cslib.Complexity.Karp.EmitSS (encodeNat_length_le)

private def packFields (fields : List Bits) (suffix : Bits) : Bits :=
  fields.foldr (fun w rest => delimit w ++ rest) suffix

private theorem polyFrames (n : ℕ) :
    IsPolyTime (afterFrame^[n]) ∧ IsPolyTime (firstFrame ∘ afterFrame^[n]) := by
  suffices h : IsPolyTime (afterFrame^[n]) from ⟨h, h.comp polyFirstFrame⟩
  induction n with
  | zero => exact ⟨Turing.idComputableInPolyTime bitEncode⟩
  | succ n ih => simpa only [Function.iterate_succ] using polyAfterFrame.comp ih

private def prefixRun : Bits → Bits :=
  scan (fun active b => (active && b, if active && b then [false] else [])) (fun _ => []) true

private def afterRun : Bits → Bits :=
  scan (fun active b => (active && b, if active then [] else [b])) (fun _ => []) true

private theorem prefix_after (n : ℕ) (r : Bits) :
    prefixRun (List.replicate n true ++ false :: r) = List.replicate n false ∧
      afterRun (List.replicate n true ++ false :: r) = r := by
  have pre (r : Bits) :
      scan (fun active b => (active && b, if active && b then [false] else []))
        (fun _ => []) false r = [] := by
    induction r with
    | nil => rfl
    | cons b r ih => exact ih
  have post (r : Bits) :
      scan (fun active b => (active && b, if active then [] else [b]))
        (fun _ => []) false r = r := by
    induction r with
    | nil => rfl
    | cons b r ih => simp [scan, ih]
  induction n with
  | zero => simpa [prefixRun, afterRun, scan] using And.intro (pre r) (post r)
  | succ n ih =>
    simpa [List.replicate_succ, prefixRun, afterRun, scan] using ih

private def hasSeparator : Bits → Bool :=
  fun s => (scan (fun seen b => (seen || !b, [])) (fun seen => [seen]) false s).headD false

private theorem hasSeparator_eq (s : Bits) : hasSeparator s = s.contains false := by
  have run (b : Bool) (l : Bits) :
      scan (fun seen bit => (seen || !bit, [])) (fun seen => [seen]) b l =
        [b || l.contains false] := by
    induction l generalizing b with
    | nil => simp [scan]
    | cons a l ih => cases a <;> simp [scan, ih]
  simp [hasSeparator, run]

private theorem polyPrefixRun : IsPolyTime prefixRun := polyScan _ _ _

private theorem polyAfterRun : IsPolyTime afterRun := polyScan _ _ _

private theorem polyHasSeparator : IsPolyTime hasSeparator := polyHead (polyScan _ _ _)

private def rawLength (w : Bits) : Bits := encodeNat w.length

private theorem polyRawLength : IsPolyTime rawLength := by
  let component := UnaryNat.component false
  refine Cslib.Complexity.Host.isPolyTime_reduction (c := component)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool) rawLength
    (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl ?_
  intro w
  let initial (k : EmitSS.K) : List (EmitSS.Γ k) :=
    Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (w.map fun _ => EmitSS.U) k
  have atA : initial .A = TM2Program.cnt EmitSS.U w.length := by simp [initial, TM2Program.cnt]
  obtain ⟨v, u, hr, ho, _⟩ := UnaryNat.run_raw w.length [] false initial atA
    (by simp [initial]) (by simp [initial]) (by simp [initial]) (by simp [initial])
  refine ⟨v, u, hr.mono (by simp), ?_⟩
  change u EmitSS.K.O = (encodeNat w.length).map id
  rw [List.map_id]
  simpa only [List.append_nil] using ho

private theorem polyAdd {f g : Bits → ℕ}
    (hf : IsPolyTime (fun w => encodeNat (f w))) (hg : IsPolyTime (fun w => encodeNat (g w))) :
    IsPolyTime (fun w => encodeNat (f w + g w)) := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem polyMul {f g : Bits → ℕ}
    (hf : IsPolyTime (fun w => encodeNat (f w))) (hg : IsPolyTime (fun w => encodeNat (g w))) :
    IsPolyTime (fun w => encodeNat (f w * g w)) := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

private theorem polyNumberLength {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun w => encodeNat (f w).length) :=
  hf.comp polyRawLength

-- Use a fixed-size workspace for each pass. The length bound holds even for a malformed
-- workspace, since the step copies only as many bits as fit.
private def padStep (f : Bits → Bits) (s : Bits) : Bits :=
  List.zipWith xor (List.replicate s.length false) (delimit (f (firstFrame s)) ++ s)

private theorem zip_false (n : ℕ) (s : Bits) :
    List.zipWith xor (List.replicate n false) s = s.take n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => cases s <;> simp [List.replicate_succ, ih]

private theorem length_padStep (f : Bits → Bits) (s : Bits) :
    (padStep f s).length = s.length := by
  simp [padStep, zip_false]

private theorem read_padStep {f : Bits → Bits} {s : Bits}
    (h : (delimit (f (firstFrame s))).length ≤ s.length) :
    firstFrame (padStep f s) = f (firstFrame s) := by
  rw [padStep, zip_false, List.take_append, List.take_of_length_le h, firstFrame_delimit]

private noncomputable def padded (p : Polynomial ℕ) (f init : Bits → Bits)
    (x : Bits) : Bits :=
  let s := delimit (init x) ++ List.replicate (p.eval x.length) false
  firstFrame ((padStep f)^[(bitEncode s).length + 1] s)

private theorem polyPadded (p : Polynomial ℕ) {f init : Bits → Bits}
    (hf : IsPolyTime f) (hi : IsPolyTime init) : IsPolyTime (padded p f init) := by
  have hstep : IsPolyTime (padStep f) :=
    (polyPair (by simpa using polySize Polynomial.X)
      (polyAppend ((polyFirstFrame.comp hf).comp polyDelimit) (polyFrames 0).1)).comp
        ZipXor.isPolyTime_zipWith_xor
  have hiter := hstep.iterate 0 (fun s => by simp [length_bitEncode_bits, length_padStep])
  exact ((polyPack hi (polySize p)).comp hiter).comp polyFirstFrame

private theorem padded_correct {p : Polynomial ℕ} {f init : Bits → Bits} {w : Bits}
    (states : ℕ → Bits) (d : ℕ) (hzero : states 0 = init w)
    (hstep : ∀ i < d, f (states i) = states (i + 1))
    (hstop : f (states d) = states d) (hsize : ∀ i ≤ d, (delimit (states i)).length ≤
      p.eval w.length) (hcount : d ≤ p.eval w.length) :
    padded p f init w = states d := by
  let s := delimit (init w) ++ List.replicate (p.eval w.length) false
  have hs : p.eval w.length ≤ s.length := by simp [s]
  have plen (i : ℕ) : ((padStep f)^[i] s).length = s.length := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', length_padStep, ih]
  have read (i : ℕ) (hi : i ≤ d) :
      firstFrame ((padStep f)^[i] s) = states i := by
    induction i with
    | zero => simp [s, hzero]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hread := ih (Nat.le_of_succ_le hi)
      rw [read_padStep (by rw [hread, hstep i (by omega), plen]; exact (hsize _ hi).trans hs),
        hread, hstep i (by omega)]
  have fixedRead (i : ℕ) :
      firstFrame ((padStep f)^[d + i] s) = states d := by
    induction i with
    | zero => exact read d le_rfl
    | succ i ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply']
      rw [read_padStep (by rw [ih, hstop, plen]; exact (hsize _ le_rfl).trans hs), ih, hstop]
  have hn : d ≤ (bitEncode s).length + 1 := by
    rw [length_bitEncode_bits]
    omega
  unfold padded
  change firstFrame ((padStep f)^[(bitEncode s).length + 1] s) = _
  rw [← Nat.add_sub_of_le hn]
  exact fixedRead _

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private def vertexArcs (i : ℕ) : List (ℕ × ℕ × Bool) :=
  [(8 * i + 2, 8 * i, true), (8 * i + 2, 8 * i + 1, false),
    (8 * i + 3, 8 * i + 1, true), (8 * i + 3, 8 * i + 2, false)]

private def linkArcs (e i j : ℕ) (b : Bool) : List (ℕ × ℕ × Bool) :=
  [(8 * e + 5, 8 * e + 4, true), (8 * e + 5, 8 * i + 2, false),
    (8 * e + 6, 8 * e + 5, true), (8 * e + 6, 8 * j + (if b then 0 else 1), false)]

private def bothArcs (e i j : ℕ) (b : Bool) : List (ℕ × ℕ × Bool) :=
  linkArcs e i j b ++ linkArcs (e + 1) j i b

private theorem encodeArc (a b : ℕ) (c : Bool) :
    bitEncode ((a, b, c) : ℕ × ℕ × Bool) = packFields [encodeNat a, encodeNat b] [c] := by
  change delimit (encodeNat a) ++ (delimit (encodeNat b) ++ [c]) = _
  simp [packFields]

private theorem polyBitConst (b : Bool) : IsPolyTime (fun _ : Bits => b) :=
  polyHead (polyConst [b])

private theorem polyArc {a b : Bits → ℕ} {c : Bits → Bool}
    (ha : IsPolyTime (fun s => encodeNat (a s))) (hb : IsPolyTime (fun s => encodeNat (b s)))
    (hc : IsPolyTime c) :
    IsPolyTime (fun s => delimit (bitEncode ((a s, b s, c s) : ℕ × ℕ × Bool))) := by
  simp only [encodeArc]
  have h := polyPack ha (polyPack hb (hc.comp isPolyTime_singleton))
  exact h.comp polyDelimit

private theorem polyLabel {a : Bits → ℕ} (ha : IsPolyTime (fun s => encodeNat (a s))) (d : ℕ) :
    IsPolyTime (fun s => encodeNat (8 * a s + d)) :=
  polyAdd (polyMul (polyConst (encodeNat 8)) ha) (polyConst (encodeNat d))

private theorem polyVertexArcs {i : Bits → ℕ} (hi : IsPolyTime (fun s => encodeNat (i s))) :
    IsPolyTime (fun s => bitEncode (vertexArcs (i s))) := by
  simp only [vertexArcs, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyAppend (polyArc (polyLabel hi 2) (by simpa using polyLabel hi 0) (polyBitConst true))
    (polyAppend (polyArc (polyLabel hi 2) (polyLabel hi 1) (polyBitConst false))
      (polyAppend (polyArc (polyLabel hi 3) (polyLabel hi 1) (polyBitConst true))
        (polyArc (polyLabel hi 3) (polyLabel hi 2) (polyBitConst false))))

private theorem polyLinkArcs {e i j : Bits → ℕ} {b : Bits → Bool}
    (he : IsPolyTime (fun s => encodeNat (e s))) (hi : IsPolyTime (fun s => encodeNat (i s)))
    (hj : IsPolyTime (fun s => encodeNat (j s))) (hb : IsPolyTime b) :
    IsPolyTime (fun s => bitEncode (linkArcs (e s) (i s) (j s) (b s))) := by
  have target : IsPolyTime (fun s => encodeNat (8 * j s + (if b s then 0 else 1))) := by
    have h := polyIte hb (polyLabel hj 0) (polyLabel hj 1)
    convert h using 2 with s
    cases b s <;> rfl
  simp only [linkArcs, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyAppend (polyArc (polyLabel he 5) (polyLabel he 4) (polyBitConst true))
    (polyAppend (polyArc (polyLabel he 5) (polyLabel hi 2) (polyBitConst false))
      (polyAppend (polyArc (polyLabel he 6) (polyLabel he 5) (polyBitConst true))
        (polyArc (polyLabel he 6) target (polyBitConst false))))

private theorem encodeAppend {α : Type} [BitstringEncoding α] (as bs : List α) :
    bitEncode (as ++ bs) = bitEncode as ++ bitEncode bs := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem polyBothArcs {e i j : Bits → ℕ} {b : Bits → Bool}
    (he : IsPolyTime (fun s => encodeNat (e s))) (hi : IsPolyTime (fun s => encodeNat (i s)))
    (hj : IsPolyTime (fun s => encodeNat (j s))) (hb : IsPolyTime b) :
    IsPolyTime (fun s => bitEncode (bothArcs (e s) (i s) (j s) (b s))) := by
  simp only [bothArcs, encodeAppend]
  exact polyAppend (polyLinkArcs he hi hj hb)
    (polyLinkArcs (polyAdd he (polyConst (encodeNat 1))) hj hi hb)

local notation "zeros" => (fun n : ℕ => List.replicate n false)

private def vertexTape (i rem : Bits) (acc : Bits) : Bits := packFields [i, rem] acc

-- The first two frames hold a vertex index and the number of vertices left.
-- The continuation receives the suffix after those frames.
private def advanceTape (step : Bits → Bits → Bits → Bits) (s : Bits) : Bits :=
  let rest := afterFrame s
  let remaining := firstFrame rest
  if remaining.isEmpty then s else step (firstFrame s) remaining (afterFrame rest)

private def emitVertex (index remaining acc : Bits) : Bits :=
  vertexTape (false :: index) remaining.tail (acc ++ bitEncode (vertexArcs index.length))

private theorem polyVertexTick : IsPolyTime (advanceTape emitVertex) := by
  have hn := (polyFrames 1).2
  have ho := (polyFrames 2).1
  have hs : IsPolyTime (fun s => false :: firstFrame s) :=
    polyAppend (polyConst [false]) polyFirstFrame
  have htail := hn.comp polyTail
  have hnew := polyAppend ho (polyVertexArcs (polyNumberLength polyFirstFrame))
  exact polyIte (hn.comp polyIsEmpty) (polyFrames 0).1 (polyPack hs (polyPack htail hnew))

private theorem vertexTick_next (i r : ℕ) (out : Bits) :
    advanceTape emitVertex (vertexTape (zeros i) (zeros (r + 1)) out) =
      vertexTape (zeros (i + 1)) (zeros r) (out ++ bitEncode (vertexArcs i)) := by
  simp [advanceTape, emitVertex, vertexTape, packFields, List.replicate_succ]

private theorem vertexTick_done (i : ℕ) (out : Bits) :
    advanceTape emitVertex (vertexTape (zeros i) [] out) = vertexTape (zeros i) [] out := by
  simp [advanceTape, vertexTape, packFields]

private def linkTape (i rem col e bits acc : Bits) : Bits := packFields [i, rem, col, e, bits] acc

private def emitLink (index remaining cursor : Bits) : Bits :=
  let col := firstFrame cursor
  let linkFrame := afterFrame cursor
  let bitFrame := afterFrame linkFrame
  let link := firstFrame linkFrame
  let bits := firstFrame bitFrame
  let acc := afterFrame bitFrame
  if col.isEmpty then
    linkTape (false :: index) remaining.tail remaining.tail.tail link bits acc
  else
    let j := index.length + col.length
    let emitted := bitEncode (bothArcs link.length index.length j (bits.headD false))
    linkTape index remaining col.tail (false :: false :: link) bits.tail (acc ++ emitted)

private theorem polyLinkTick : IsPolyTime (advanceTape emitLink) := by
  have i := (polyFrames 0).2
  have rem := (polyFrames 1).2
  have col := (polyFrames 2).2
  have e := (polyFrames 3).2
  have bits := (polyFrames 4).2
  have acc := (polyFrames 5).1
  have row := polyAppend (polyConst [false]) i
  have q := polyAppend (polyConst [false, false]) e
  have cont := polyBothArcs (polyNumberLength e) (polyNumberLength i)
    (polyAdd (polyNumberLength i) (polyNumberLength col)) (polyHead bits)
  have restart := polyPack row (polyPack (rem.comp polyTail)
    (polyPack ((rem.comp polyTail).comp polyTail) (polyPack e (polyPack bits acc))))
  have emit := polyPack i (polyPack rem (polyPack (col.comp polyTail)
    (polyPack q (polyPack (bits.comp polyTail) (polyAppend acc cont)))))
  exact polyIte (rem.comp polyIsEmpty) (polyFrames 0).1
    (polyIte (col.comp polyIsEmpty) restart emit)

private theorem linkTick_emit (i r c e : ℕ) (b : Bool) (bits out : Bits) :
    advanceTape emitLink
        (linkTape (zeros i) (zeros (r + 1)) (zeros (c + 1)) (zeros e) (b :: bits) out) =
      linkTape (zeros i) (zeros (r + 1)) (zeros c) (zeros (e + 2)) bits
        (out ++ bitEncode (bothArcs e i (i + (c + 1)) b)) := by
  simp [advanceTape, emitLink, linkTape, packFields, List.replicate_succ]

private theorem linkTick_row (i r e : ℕ) (bits out : Bits) :
    advanceTape emitLink (linkTape (zeros i) (zeros (r + 1)) [] (zeros e) bits out) =
      linkTape (zeros (i + 1)) (zeros r) (zeros (r - 1)) (zeros e) bits out := by
  have h : (zeros r).tail = zeros (r - 1) := by cases r <;> rfl
  simp [advanceTape, emitLink, linkTape, packFields, List.replicate_succ, h]

private theorem linkTick_done (i e : ℕ) (bits out : Bits) :
    advanceTape emitLink (linkTape (zeros i) [] [] (zeros e) bits out) =
      linkTape (zeros i) [] [] (zeros e) bits out := by
  simp [advanceTape, linkTape, packFields]

private inductive Emission (f : Bits → Bits) (B : ℕ) : ℕ → Bits → Bits → Prop
  | zero {s} (h : (delimit s).length ≤ B) : Emission f B 0 s s
  | next {m s t} (h : (delimit s).length ≤ B) (r : Emission f B m (f s) t) :
      Emission f B (m + 1) s t

private theorem Emission.append {f : Bits → Bits} {B a b : ℕ} {s t u : Bits}
    (h : Emission f B a s t) (h' : Emission f B b t u) : Emission f B (b + a) s u := by
  induction h with
  | zero => exact h'
  | next hs _ ih => exact .next hs (ih h')

private theorem Emission.iter {f : Bits → Bits} {B d : ℕ} {s t : Bits}
    (h : Emission f B d s t) : f^[d] s = t ∧
      ∀ i ≤ d, (delimit (f^[i] s)).length ≤ B := by
  induction h with
  | zero h => simpa using h
  | next h _ ih =>
    refine ⟨by simpa only [Function.iterate_succ_apply] using ih.1, ?_⟩
    intro i hi
    cases i with
    | zero => exact h
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih.2 i (by omega)

private theorem padded_emission {p : Polynomial ℕ} {f init : Bits → Bits} {w z : Bits} {d : ℕ}
    (h : Emission f (p.eval w.length) d (init w) z) (hfix : f z = z)
    (hd : d ≤ p.eval w.length) : padded p f init w = z := by
  obtain ⟨he, hb⟩ := h.iter
  rw [← he]
  refine padded_correct (p := p) (init := init) (w := w) (f := f)
    (fun i => f^[i] (init w)) d rfl ?_ ?_ hb hd
  · intro i _
    rw [Function.iterate_succ_apply']
  · rwa [he]

private noncomputable def buffer : Polynomial ℕ :=
  Polynomial.C 8192 * (Polynomial.X + 1) ^ 2

private def allowance (L : ℕ) : ℕ := 2048 * (L + 1)

private theorem buffer_eval (L : ℕ) : buffer.eval L = 8192 * (L + 1) ^ 2 := by
  simp [buffer]

private theorem arc_length_le (a b : ℕ) (c : Bool) :
    (delimit (bitEncode ((a, b, c) : ℕ × ℕ × Bool))).length ≤ 4 * (a + b) + 7 := by
  have ha := encodeNat_length_le a
  have hb := encodeNat_length_le b
  change (delimit (delimit (encodeNat a) ++ (delimit (encodeNat b) ++ [c]))).length ≤ _
  simp only [length_delimit, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem vertexArcs_length (L i : ℕ) (h : i ≤ L) :
    (bitEncode (vertexArcs i)).length ≤ allowance L := by
  simp only [vertexArcs, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append]
  have h₁ := arc_length_le (8 * i + 2) (8 * i) true
  have h₂ := arc_length_le (8 * i + 2) (8 * i + 1) false
  have h₃ := arc_length_le (8 * i + 3) (8 * i + 1) true
  have h₄ := arc_length_le (8 * i + 3) (8 * i + 2) false
  unfold allowance
  omega

private theorem linkArcs_length (L e i j : ℕ) (b : Bool)
    (he : e ≤ 2 * L + 1) (hi : i ≤ L) (hj : j ≤ L) :
    (bitEncode (linkArcs e i j b)).length ≤ 1024 * (L + 1) := by
  cases b <;>
    simp only [linkArcs, Bool.false_eq_true, ite_false, ite_true, bitEncode_eq_flatMap,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] <;>
    have h₁ := arc_length_le (8 * e + 5) (8 * e + 4) true <;>
    have h₂ := arc_length_le (8 * e + 5) (8 * i + 2) false <;>
    have h₃ := arc_length_le (8 * e + 6) (8 * e + 5) true <;>
    first
    | have h₄ := arc_length_le (8 * e + 6) (8 * j + 1) false
      omega
    | have h₄ := arc_length_le (8 * e + 6) (8 * j + 0) false
      omega

private theorem bothArcs_length (L q i j : ℕ) (b : Bool)
    (he : q ≤ L) (hi : i ≤ L) (hj : j ≤ L) :
    (bitEncode (bothArcs (2 * q) i j b)).length ≤ allowance L := by
  have h₁ := linkArcs_length L (2 * q) i j b (by omega) hi hj
  have h₂ := linkArcs_length L (2 * q + 1) j i b (by omega) hj hi
  simpa only [bothArcs, encodeAppend, List.length_append, allowance, ← Nat.add_mul] using
    Nat.add_le_add h₁ h₂

private theorem vertexTape_length {L i r : ℕ} {acc : Bits}
    (hr : i + r ≤ L) (ha : acc.length ≤ allowance L * L) :
    (delimit (vertexTape (zeros i) (zeros r) acc)).length ≤ buffer.eval L := by
  simp [vertexTape, packFields, length_delimit, List.length_replicate, buffer_eval, allowance] at *
  nlinarith

private theorem linkTape_length {L i r c q : ℕ} {bits acc : Bits}
    (hr : i + r ≤ L) (hc : c ≤ r) (hq : q ≤ L) (hb : bits.length ≤ L)
    (ha : acc.length ≤ allowance L * L) :
    (delimit (linkTape (zeros i) (zeros r) (zeros c) (zeros (2 * q)) bits acc)).length
      ≤ buffer.eval L := by
  simp [linkTape, packFields, length_delimit, List.length_replicate, buffer_eval, allowance] at *
  nlinarith

private def vertexOutput (i r : ℕ) : List (ℕ × ℕ × Bool) := (List.range' i r).flatMap vertexArcs

private theorem vertex_emission (L i r : ℕ) (acc : Bits) (hv : i + r ≤ L)
    (ha : acc.length ≤ allowance L * i) :
    Emission (advanceTape emitVertex) (buffer.eval L) r (vertexTape (zeros i) (zeros r) acc)
      (vertexTape (zeros (i + r)) [] (acc ++ bitEncode (vertexOutput i r))) := by
  induction r generalizing i acc with
  | zero =>
    have hlen := vertexTape_length hv (ha.trans (Nat.mul_le_mul_left _ (by omega)))
    simpa [vertexOutput, bitEncode_eq_flatMap] using
      Emission.zero (f := advanceTape emitVertex) hlen
  | succ r ih =>
    apply Emission.next (vertexTape_length hv (ha.trans (Nat.mul_le_mul_left _ (by omega))))
    rw [vertexTick_next]
    have hb := vertexArcs_length L i (by omega)
    have hout : (acc ++ bitEncode (vertexArcs i)).length ≤ allowance L * (i + 1) := by
      rw [List.length_append, Nat.mul_succ]
      exact Nat.add_le_add ha hb
    simpa [vertexOutput, List.range'_succ, encodeAppend, List.append_assoc, Nat.add_right_comm,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (i + 1) _ (by omega) hout

private def shiftedPairs (i n : ℕ) : List (ℕ × ℕ) :=
  (pairs n).map fun p => (i + p.1, i + p.2)

private def rowPairs (i c : ℕ) : List (ℕ × ℕ) :=
  (List.range c).reverse.map fun j => (i, i + (j + 1))

private theorem rowPairs_succ (i c : ℕ) :
    rowPairs i (c + 1) = (i, i + (c + 1)) :: rowPairs i c := by
  simp [rowPairs, List.range_succ, List.reverse_append]

private theorem shiftedPairs_succ (i n : ℕ) :
    shiftedPairs i (n + 1) = rowPairs i n ++ shiftedPairs (i + 1) n := by
  simp [shiftedPairs, KGVerify.pairs_succ, rowPairs, List.map_map, Function.comp_def,
    Nat.add_comm, Nat.add_left_comm]

private def linkOutput (q : ℕ) (ps : List (ℕ × ℕ)) (bits : Bits) : List (ℕ × ℕ × Bool) :=
  ((ps.zip bits).zipIdx q).flatMap fun ((p, b), j) => bothArcs (2 * j) p.1 p.2 b

private theorem linkOutput_cons (q i j : ℕ) (ps : List (ℕ × ℕ)) (b : Bool) (bs : Bits) :
    linkOutput q ((i, j) :: ps) (b :: bs) =
      bothArcs (2 * q) i j b ++ linkOutput (q + 1) ps bs := by
  simp [linkOutput, List.zipIdx_cons]

private theorem linkOutput_append (q : ℕ) (ps rs : List (ℕ × ℕ)) (xs ys : Bits)
    (h : ps.length = xs.length) :
    linkOutput q (ps ++ rs) (xs ++ ys) =
      linkOutput q ps xs ++ linkOutput (q + ps.length) rs ys := by
  simp [linkOutput, List.zip_append h, List.zipIdx_append, h]

private theorem link_row_emission (L i r c q : ℕ) (bits out : Bits)
    (hr : i + (r + 1) ≤ L) (hc : c ≤ r) (hb : c ≤ bits.length)
    (hq : q + bits.length ≤ L) (ha : out.length ≤ allowance L * q) :
    Emission (advanceTape emitLink) (buffer.eval L) c
      (linkTape (zeros i) (zeros (r + 1)) (zeros c) (zeros (2 * q)) bits out)
      (linkTape (zeros i) (zeros (r + 1)) [] (zeros (2 * (q + c))) (bits.drop c)
        (out ++ bitEncode (linkOutput q (rowPairs i c) (bits.take c)))) ∧
    (out ++ bitEncode (linkOutput q (rowPairs i c) (bits.take c))).length ≤
      allowance L * (q + c) := by
  induction c generalizing q bits out with
  | zero =>
    simp only [rowPairs, List.range_zero, List.reverse_nil, List.map_nil, List.take_zero,
      linkOutput, List.zip_nil_left, List.zipIdx_nil, List.flatMap_nil, List.drop_zero,
      Nat.add_zero, show bitEncode ([] : List (ℕ × ℕ × Bool)) = [] from rfl, List.append_nil]
    refine ⟨?_, ha⟩
    simpa [List.replicate_zero] using
      Emission.zero (f := advanceTape emitLink) (linkTape_length (c := 0) (q := q) (bits := bits) hr
        (by omega) (by omega)
        (by omega) (ha.trans (Nat.mul_le_mul_left _ (by omega))))
  | succ c ih =>
    cases bits with
    | nil => simp at hb
    | cons b bits =>
      simp only [List.length_cons] at hb hq
      have hnew : (out ++ bitEncode (bothArcs (2 * q) i (i + (c + 1)) b)).length ≤
          allowance L * (q + 1) := by
        rw [List.length_append, Nat.mul_succ]
        exact Nat.add_le_add ha (bothArcs_length L q i _ b (by omega) (by omega) (by omega))
      obtain ⟨run, hbound⟩ := ih (q + 1) bits _ (by omega) (by omega) (by omega) hnew
      have hsize := linkTape_length (c := c + 1) (q := q) hr (by omega) (by omega)
        (show (b :: bits).length ≤ L by simp; omega)
        (ha.trans (Nat.mul_le_mul_left _ (by omega)))
      constructor
      · apply Emission.next hsize
        rw [linkTick_emit, show 2 * q + 2 = 2 * (q + 1) by omega]
        simpa [rowPairs_succ, linkOutput_cons, encodeAppend, List.append_assoc,
          show q + 1 + c = q + (c + 1) by omega] using run
      · simpa [rowPairs_succ, linkOutput_cons, encodeAppend, List.append_assoc,
          show q + 1 + c = q + (c + 1) by omega] using hbound

private theorem link_emission (L i r q : ℕ) (bits out : Bits)
    (hr : i + r ≤ L) (hb : bits.length = (pairs r).length)
    (hq : q + bits.length ≤ L) (ha : out.length ≤ allowance L * q) :
    Emission (advanceTape emitLink) (buffer.eval L) (r + (pairs r).length)
      (linkTape (zeros i) (zeros r) (zeros (r - 1)) (zeros (2 * q)) bits out)
      (linkTape (zeros (i + r)) [] [] (zeros (2 * (q + (pairs r).length))) []
        (out ++ bitEncode (linkOutput q (shiftedPairs i r) bits))) := by
  induction r generalizing i q bits out with
  | zero =>
    have hnil : bits = [] := List.eq_nil_of_length_eq_zero (by simpa [pairs] using hb)
    subst bits
    simpa [pairs, shiftedPairs, linkOutput, List.replicate_zero, bitEncode_eq_flatMap] using
      Emission.zero (f := advanceTape emitLink) (linkTape_length (c := 0) (q := q) (bits := []) hr
        (by omega) (by omega) (by simp) (ha.trans (Nat.mul_le_mul_left _ (by omega))))
  | succ r ih =>
    rw [length_pairs_succ] at hb ⊢
    let out' := out ++ bitEncode (linkOutput q (rowPairs i r) (bits.take r))
    obtain ⟨row, hout'⟩ := link_row_emission L i r r q bits out hr le_rfl (by omega) hq ha
    have hd : (bits.drop r).length = (pairs r).length := by simp [hb]
    have hq' : q + r + (bits.drop r).length ≤ L := by omega
    let state := linkTape (zeros i) (zeros (r + 1)) [] (zeros (2 * (q + r))) (bits.drop r) out'
    have hstate : (delimit state).length ≤ buffer.eval L := by
      simpa [state] using linkTape_length (c := 0) (q := q + r) hr (by omega) (by omega)
        (show (bits.drop r).length ≤ L by omega)
        (hout'.trans (Nat.mul_le_mul_left _ (by omega)))
    have next := ih (i + 1) (q + r) (bits.drop r) out' (by omega) hd hq' hout'
    have step := Emission.next (f := advanceTape emitLink) (m := r + (pairs r).length) hstate
      (t := linkTape (zeros (i + 1 + r)) [] [] (zeros (2 * (q + r + (pairs r).length))) []
        (out' ++ bitEncode (linkOutput (q + r) (shiftedPairs (i + 1) r) (bits.drop r))))
      (by unfold state; rw [linkTick_row]; exact next)
    have happ :
        linkOutput q (shiftedPairs i (r + 1)) bits =
        linkOutput q (rowPairs i r) (bits.take r) ++
          linkOutput (q + r) (shiftedPairs (i + 1) r) (bits.drop r) := by
      rw [shiftedPairs_succ]
      have htake : (rowPairs i r).length = (bits.take r).length := by simp [rowPairs, hb]
      have hx := linkOutput_append q (rowPairs i r) (shiftedPairs (i + 1) r) _ (bits.drop r) htake
      rw [List.take_append_drop, show (rowPairs i r).length = r by simp [rowPairs]] at hx
      exact hx
    simpa [happ, encodeAppend, List.append_assoc, out', state, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using row.append step

private theorem range_double (n : ℕ) :
    List.range (2 * n) = (List.range n).flatMap (fun j => [2 * j, 2 * j + 1]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_rhs => rw [List.range_succ, List.flatMap_append, ← ih]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ]
    simp [List.append_assoc]

private theorem network_arcs {n : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) :
    (instanceOf (graphNetwork n bits) 0).2.1 =
      vertexOutput 0 (n + 1) ++ linkOutput 0 (pairs n) bits := by
  let g := graphNetwork n bits
  let rowAt (j : ℕ) := (pairs n)[j]?.getD (0, 0)
  let bitAt (j : ℕ) := bits[j]?.getD false
  let emit (j : ℕ) := linkArcs j
    (if j % 2 = 0 then (rowAt (j / 2)).1 else (rowAt (j / 2)).2)
    (if j % 2 = 0 then (rowAt (j / 2)).2 else (rowAt (j / 2)).1) (bitAt (j / 2))
  have hv (i : V g) : arcs (gateRow g i) ++ arcs (finishRow g i) = vertexArcs i.val := rfl
  have he (j : E g) : arcs (feedRow g j) ++ arcs (checkRow g j) = emit j.val := by
    have hj : j.val / 2 < (pairs n).length := by
      have h : j.val < 2 * (pairs n).length := j.isLt
      omega
    have hpair : rowAt (j.val / 2) = (pairs n)[j.val / 2] := by
      simp [rowAt, List.getElem?_eq_getElem hj]
    simp only [arcs, feedRow, checkRow, feed, token, check, input, gate, x, y, slot, emit]
    cases h : bits[j.val / 2]?.getD false <;> by_cases hp : j.val % 2 = 0 <;>
      simp [g, graphNetwork, pairAt, hp, hpair, bitAt, h, linkArcs]
  have enumerate :
      ((pairs n).zip bits).zipIdx =
        (List.range (pairs n).length).map (fun j => ((rowAt j, bitAt j), j)) := by
    apply List.ext_getElem (by simp [hb])
    intro j hj h'
    have hj' : j < (pairs n).length := by simpa [hb] using hj
    have hjb : j < bits.length := by simpa [hb] using hj'
    simp [List.getElem_zipIdx, List.getElem_zip, List.getElem?_eq_getElem hj',
      List.getElem?_eq_getElem hjb, rowAt, bitAt]
  change (rows g).flatMap arcs = _
  simp only [rows, List.flatMap_append, List.flatMap_assoc, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, hv, he]
  conv_lhs =>
    arg 1
    rw [← List.flatMap_map, List.map_coe_finRange_eq_range]
  conv_lhs =>
    arg 2
    rw [← List.flatMap_map, List.map_coe_finRange_eq_range]
  change (List.range (n + 1)).flatMap vertexArcs ++
      (List.range (2 * (pairs n).length)).flatMap emit = _
  apply congrArg₂ List.append
  · simp [vertexOutput, List.range_eq_range']
  · rw [range_double, List.flatMap_assoc, linkOutput, enumerate, List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    have h₀ : (2 * j) / 2 = j := by omega
    have h₁ : (2 * j + 1) / 2 = j := by omega
    have h₂ : (2 * j) % 2 = 0 := by omega
    simp [emit, bothArcs, h₀, h₁, h₂]

private def rawK (s : Bits) : Bits := prefixRun s

private def rawN (s : Bits) : Bits := prefixRun (afterRun s)

private def rawBits (s : Bits) : Bits := afterRun (afterRun s)

private theorem rawKG (k n : ℕ) (bs : Bits) :
    rawK (encodeKG k n bs) = zeros k ∧ rawN (encodeKG k n bs) = zeros n ∧
      rawBits (encodeKG k n bs) = bs := by
  simp [rawK, rawN, rawBits, encodeKG, (prefix_after k _).1, (prefix_after k _).2,
    (prefix_after n _).1, (prefix_after n _).2]

private theorem readUnary_raw (s : Bits) :
    Cslib.CookLevin.readUnaryLength s =
      if hasSeparator s then some ((prefixRun s).length, afterRun s) else none := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b
    · have hpre : prefixRun (false :: s) = [] := (prefix_after 0 s).1
      have hpost : afterRun (false :: s) = s := (prefix_after 0 s).2
      simp [Cslib.CookLevin.readUnaryLength, hasSeparator_eq, hpre, hpost]
    · simp only [Cslib.CookLevin.readUnaryLength, ih]
      have hsep : hasSeparator (true :: s) = hasSeparator s := by simp [hasSeparator_eq]
      rw [hsep]
      cases h : hasSeparator s <;> simp [prefixRun, afterRun, scan]

private def countsFit (k n entries : Bits) : Bool :=
  decide (k.length ≤ n.length) && decide (2 * entries.length = n.length * n.tail.length)

private def valid (s : Bits) : Bool :=
  hasSeparator s && hasSeparator (afterRun s) && countsFit (rawK s) (rawN s) (rawBits s)

private theorem polyChecked {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime (fun s => if valid s then emit s else []) := by
  have hn : IsPolyTime rawN := polyAfterRun.comp polyPrefixRun
  have header := IsPolyTime.combine Bool.and polyHasSeparator (polyAfterRun.comp polyHasSeparator)
  have hk := (polyPair hn polyPrefixRun).comp polyLengthLe
  have lhs := polyMul (polyConst (encodeNat 2)) (polyNumberLength (polyAfterRun.comp polyAfterRun))
  have rhs := polyMul (polyNumberLength hn) (polyNumberLength (hn.comp polyTail))
  have count := polyNatEq lhs rhs
  simp only [decode_encodeNat] at count
  exact polyIte (IsPolyTime.combine Bool.and header (IsPolyTime.combine Bool.and hk count))
    he (polyConst [])

private theorem valid_of_none {s : Bits} (hs : decodeKG s = none) : valid s = false := by
  unfold decodeKG at hs
  rw [readUnary_raw] at hs
  by_cases h₁ : hasSeparator s = true
  · by_cases h₂ : hasSeparator (afterRun s) = true
    · simp [h₁, readUnary_raw, h₂] at hs
    · simp [valid, h₂, h₁]
  · simp [valid, h₁]

private theorem valid_encoded (k n : ℕ) (bs : Bits) :
    valid (encodeKG k n bs) = true ↔ k ≤ n ∧ bs.length = (pairs n).length := by
  obtain ⟨hk, hn, hb⟩ := rawKG k n bs
  have h₁ : hasSeparator (encodeKG k n bs) = true := by
    simp [hasSeparator_eq, encodeKG]
  have h₂ : hasSeparator (afterRun (encodeKG k n bs)) = true := by
    simp [hasSeparator_eq, encodeKG, (prefix_after k _).2]
  have ht : (zeros n).tail.length = n - 1 := by cases n <;> simp [List.replicate_zero]
  simp only [valid, countsFit, h₁, h₂, hk, hn, hb, List.length_replicate, ht, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq, ← two_mul_length_pairs]
  omega

private def vertexInit (s : Bits) : Bits := vertexTape [] (false :: rawN s) []

private def linkInit (s : Bits) : Bits :=
  linkTape [] (rawN s) (rawN s).tail [] (rawBits s) []

private noncomputable def vertexBytes : Bits → Bits :=
  afterFrame^[2] ∘ padded buffer (advanceTape emitVertex) vertexInit

private noncomputable def linkBytes : Bits → Bits :=
  afterFrame^[5] ∘ padded buffer (advanceTape emitLink) linkInit

private theorem polyVertexBytes : IsPolyTime vertexBytes := by
  have hn := polyAfterRun.comp polyPrefixRun
  have hm := polyAppend (polyConst [false]) hn
  have hi : IsPolyTime vertexInit := polyPack (polyConst []) (polyPack hm (polyConst []))
  unfold vertexBytes
  exact (polyPadded buffer polyVertexTick hi).comp (polyFrames 2).1

private theorem polyLinkBytes : IsPolyTime linkBytes := by
  have hn := polyAfterRun.comp polyPrefixRun
  have hb := polyAfterRun.comp polyAfterRun
  have hi : IsPolyTime linkInit :=
    polyPack (polyConst []) (polyPack hn (polyPack (hn.comp polyTail)
      (polyPack (polyConst []) (polyPack hb (polyConst [])))))
  unfold linkBytes
  exact (polyPadded buffer polyLinkTick hi).comp (polyFrames 5).1

private theorem vertexBytes_encode (k n : ℕ) (bits : Bits) :
    vertexBytes (encodeKG k n bits) = bitEncode (vertexOutput 0 (n + 1)) := by
  let w := encodeKG k n bits
  have hw : n + 1 ≤ w.length := by simp [w, encodeKG]; omega
  have hcount : n + 1 ≤ buffer.eval w.length := by rw [buffer_eval]; nlinarith
  have init : vertexInit w = vertexTape (zeros 0) (zeros (n + 1)) [] := by
    simp only [vertexInit, w, (rawKG k n bits).2.1, List.replicate_succ]
    rfl
  have hr := vertex_emission w.length 0 (n + 1) [] (by simpa using hw) (by simp)
  have he : padded buffer (advanceTape emitVertex) vertexInit w =
      vertexTape (zeros (n + 1)) [] (bitEncode (vertexOutput 0 (n + 1))) := by
    apply padded_emission (d := n + 1) ?_ (vertexTick_done _ _) hcount
    simpa [init] using hr
  simp [vertexBytes, ← show w = encodeKG k n bits from rfl, he, vertexTape, packFields]

private theorem linkBytes_encode (k n : ℕ) (bits : Bits) (hb : bits.length = (pairs n).length) :
    linkBytes (encodeKG k n bits) = bitEncode (linkOutput 0 (pairs n) bits) := by
  let w := encodeKG k n bits
  have hw : n + (pairs n).length ≤ w.length := by simp [w, encodeKG, hb]; omega
  have hcount : n + (pairs n).length ≤ buffer.eval w.length := by rw [buffer_eval]; nlinarith
  have ht : (zeros n).tail = zeros (n - 1) := by cases n <;> rfl
  have init : linkInit w =
      linkTape (zeros 0) (zeros n) (zeros (n - 1)) (zeros (2 * 0)) bits [] := by
    simp only [linkInit, w, (rawKG k n bits).2.1, (rawKG k n bits).2.2, ht]
    rfl
  have hr := link_emission w.length 0 n 0 bits [] (by omega) hb (by omega) (by simp)
  have he : padded buffer (advanceTape emitLink) linkInit w = linkTape (zeros n) [] []
      (zeros (2 * (pairs n).length)) [] (bitEncode (linkOutput 0 (pairs n) bits)) := by
    apply padded_emission (d := n + (pairs n).length) ?_ (linkTick_done _ _ _ _) hcount
    simpa [init, shiftedPairs] using hr
  simp [linkBytes, ← show w = encodeKG k n bits from rfl, he, linkTape, packFields]

private def sizeHeader (s : Bits) : ℕ := 8 * ((rawN s).length + 1 + 2 * (rawBits s).length)

private def budgetHeader (s : Bits) : ℕ :=
  2 * ((rawN s).length + 1) + 2 * (2 * (rawBits s).length) + (rawK s).length

private noncomputable def codeFields (s : Bits) : Bits :=
  packFields [encodeNat (sizeHeader s), vertexBytes s ++ linkBytes s] (encodeNat (budgetHeader s))

private noncomputable def reduce (s : Bits) := if valid s then codeFields s else []

private theorem polyCodeFields : IsPolyTime codeFields := by
  let two := polyConst (encodeNat 2)
  have hn := polyNumberLength (polyAfterRun.comp polyPrefixRun)
  have vertices := polyAdd hn (polyConst (encodeNat 1))
  have links := polyMul two (polyNumberLength (polyAfterRun.comp polyAfterRun))
  have size := polyMul (polyConst (encodeNat 8)) (polyAdd vertices links)
  have base := polyAdd (polyMul two vertices) (polyMul two links)
  have budget := polyAdd base (polyNumberLength polyPrefixRun)
  exact polyPack size (polyPack (polyAppend polyVertexBytes polyLinkBytes) budget)

private theorem reduce_encode {k n : ℕ} {bits : Bits}
    (hk : k ≤ n) (hb : bits.length = (pairs n).length) :
    reduce (encodeKG k n bits) = bitEncode (instanceOf (graphNetwork n bits) k) := by
  rw [reduce, ite_eq_left ((valid_encoded k n bits).mpr ⟨hk, hb⟩)]
  obtain ⟨hK, hN, hB⟩ := rawKG k n bits
  unfold codeFields
  rw [vertexBytes_encode, linkBytes_encode _ _ _ hb, ← encodeAppend,
    ← network_arcs hb]
  simp only [sizeHeader, budgetHeader, hK, hN, hB, List.length_replicate, hb]
  rfl

private theorem reduce_correct (s : Bits) :
    vertexCoverDec s = commutativeCodeGenerationUnlimitedRegistersDec (reduce s) := by
  cases hs : decodeKG s with
  | none =>
    rw [vertexCoverDec, kgDec_of_decodeKG_eq_none hs, reduce, valid_of_none hs]
    rfl
  | some triple =>
    obtain ⟨k, n, bits⟩ := triple
    rw [decodeKG_eq_some_iff] at hs
    subst s
    by_cases h : k ≤ n ∧ bits.length = (pairs n).length
    · rw [reduce_encode h.1 h.2]
      exact Bool.eq_iff_iff.mpr (instanceOf_correct h.2 h.1).symm
    · have invalid : valid (encodeKG k n bits) = false := by
        simpa [Bool.eq_false_iff, valid_encoded] using h
      rw [reduce, invalid]
      change vertexCoverDec (encodeKG k n bits) = false
      rw [Bool.eq_false_iff, vertexCoverDec, ne_eq, kgDec_encodeKG_eq_true]
      rintro ⟨hlen, c, hc, -⟩
      apply h
      exact ⟨by
        rw [← hc]
        simpa using Finset.card_le_univ c, hlen⟩

/-- **SAT reduces to COMMUTATIVE CODE GENERATION WITH UNLIMITED REGISTERS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO5]; Aho, Johnson, and Ullman
(1977b). -/
public theorem satDec_polyManyOneRed_commutativeCodeGenerationUnlimitedRegisters :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec commutativeCodeGenerationUnlimitedRegistersDec
    := by
  exact ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans
    ⟨reduce, polyChecked polyCodeFields, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CommutativeCodeGenerationUnlimitedRegisters
