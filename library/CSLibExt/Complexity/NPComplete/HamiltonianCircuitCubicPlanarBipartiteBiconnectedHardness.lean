/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnectedDefs
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Switches for Hamiltonian circuits on cubic planar bipartite graphs

A switch comprises two polygons facing away from a central strip. Four links across the strip
force opposite choices of alternating matchings. The outer contacts on each side are paired
like balanced parentheses. A required link is realized by a cube with one edge removed.

One choice exposes the same bit at a sequence of upper contacts and its complement at a
sequence of lower contacts. On each side, the contacts of a constraint must be properly nested
with those of the other constraints. Keep one bit of residual demand for each open constraint.
The two stacks let the construction count one hit per row while retaining the column bits.

The proof starts with the reduction to exact hitting set. `program_correct` verifies the two
stacks, and `graph_correct` characterizes a spanning cycle by a successful run. To detect
separate cycles, color each selected edge's endpoints alike: a single cycle permits only
constant colorings. `outputIso` identifies the encoded graph, and `reduction_of_drawings`
proves the reduction given planarity. For `layout_planar`, put the contacts on two parabolas.
Nested pairs then bound disjoint strips for the straight-line drawings of the connectors.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnected

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open ExactHittingSet (ExactHittingSetInstance ExactHittingSetFeasible exactHittingSetDec)

private abbrev Port := Bool × Bool
private abbrev Switch := List Port × List Port
private abbrev Program := List Switch
private abbrev Stacks := List Bool × List Bool

-- A false bit opens an arc, a true bit closes one. Two arcs meet at each contact.
private abbrev push : Port := (false, false)
private abbrev pop : Port := (true, true)
private abbrev spend : Port := (true, false)
private abbrev pin : Port := (false, true)

private def visit (b : Bool) : Port → List Bool → Option (List Bool)
  | (false, false), s => some ((!b) :: s)
  | (false, true), s => if b then some s else none
  | (true, _), [] => none
  | (true, true), c :: s => if b == c then some s else none
  | (true, false), c :: s => if b && !c then none else some ((c && !b) :: s)

private def side (b : Bool) : List Port → List Bool → Option (List Bool)
  | [], s => some s
  | a :: p, s => (visit b a s).bind (side b p)

private def turn (q : Switch) (b : Bool) (s : Stacks) : Option Stacks := do
  let u ← side b q.1 s.1
  let l ← side (!b) q.2 s.2
  return (u, l)

private def run : Program → Stacks → List Stacks
  | [], s => [s]
  | q :: p, s => [false, true].flatMap fun b => (turn q b s).toList.flatMap (run p)

private theorem run_append (p r : Program) (s : Stacks) :
    run (p ++ r) s = (run p s).flatMap (run r) := by
  induction p generalizing s with
  | nil => simp [run]
  | cons a p ih =>
    simp only [List.cons_append, run, List.flatMap_assoc, funext ih]

-- Sweep one column. Transport the column bit to the lower stack, leaving the running
-- count on the upper one. When the column is in the row, reject a second hit.
private def countGate : Program :=
  [([], [push, push]), ([pop, push], [pop]), ([spend], [push]), ([pop, pop], []),
    ([push], [pop, spend]), ([pop, push], [])]

private def copyGate : Program :=
  [([spend, push], []), ([pop], [push, push]), ([pop, spend], [push]), ([], [pop, spend]),
    ([], [spend, push]), ([pop, push], [pop]), ([push], [pop, spend]), ([pop, spend], [])]

private def gate (use : Bool) : Program := if use then countGate else copyGate

set_option maxHeartbeats 600000 in
-- Evaluate both possible choices at each switch in the two fixed gates.
private theorem run_gate (use c b : Bool) (u l : List Bool) :
    run (gate use) (c :: b :: u, l) =
      if c && (use && b) then [] else [((c || (use && b)) :: u, b :: l)] := by
  cases use <;> cases c <;> cases b <;>
    simp [gate, copyGate, countGate, run, turn, side, visit]

private def sweep (xs a : List ℕ) : Program := xs.flatMap fun x => gate (decide (x ∈ a))

private def hits (xs a : List ℕ) (f : ℕ → Bool) : ℕ :=
  (xs.filter fun x => decide (x ∈ a) && f x).length

private theorem run_sweep (xs a : List ℕ) (f : ℕ → Bool) (c : Bool) (l : List Bool) :
    run (sweep xs a) (c :: xs.map f, l) =
      if c.toNat + hits xs a f ≤ 1 then
        [([decide (c.toNat + hits xs a f = 1)], (xs.map f).reverse ++ l)]
      else [] := by
  induction xs generalizing c l with
  | nil => cases c <;> rfl
  | cons x xs ih =>
    rw [show sweep (x :: xs) a = gate (decide (x ∈ a)) ++ sweep xs a from rfl,
      List.map_cons, run_append, run_gate, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    unfold hits at ih ⊢
    cases c <;> by_cases hx : x ∈ a <;> cases hf : f x <;>
      simp [hx, hf, ih, Nat.add_comm]

private def restore (xs : List ℕ) : Program := xs.map fun _ => ([push], [pop])

private theorem run_restore (xs : List ℕ) (u l : List Bool) (h : l.length = xs.length) :
    run (restore xs) (u, l) = [(l.reverse ++ u, [])] := by
  induction xs generalizing u l with
  | nil => simp at h; subst l; rfl
  | cons x xs ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, ← ih _ l h]
      cases b <;> simp [restore, run, turn, side, visit, pop, push]

private def row (xs a : List ℕ) : Program :=
  ([pin, push], []) :: (sweep xs a ++ ([pop, pin], []) :: restore xs)

private theorem run_row (xs a : List ℕ) (f : ℕ → Bool) :
    run (row xs a) (xs.map f, []) = if hits xs a f = 1 then [(xs.map f, [])] else [] := by
  have beginRow (p : Program) (u : List Bool) :
      run (([pin, push], []) :: p) (u, []) = run p (false :: u, []) := by
    simp [run, turn, side, visit]
  have endRow (b : Bool) (l : List Bool) :
      run (([pop, pin], []) :: restore xs) ([b], l) =
        if b then run (restore xs) ([], l) else [] := by
    cases b <;> simp [run, turn, side, visit]
  rw [row, beginRow, run_append, run_sweep]
  simp only [Bool.toNat_false, Nat.zero_add, List.append_nil]
  split
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, endRow,
      run_restore xs [] (xs.map f).reverse (by simp), List.reverse_reverse, decide_eq_true_eq]
  · rename_i h
    simp [show hits xs a f ≠ 1 by omega]

private def rows (xs : List ℕ) (as : List (List ℕ)) : Program := as.flatMap (row xs)

private theorem run_rows (xs : List ℕ) (as : List (List ℕ)) (f : ℕ → Bool) (z : Stacks) :
    z ∈ run (rows xs as) (xs.map f, []) ↔
      (∀ a ∈ as, hits xs a f = 1) ∧ z = (xs.map f, []) := by
  induction as with
  | nil => simp [rows, run]
  | cons a as ih =>
    rw [show rows xs (a :: as) = row xs a ++ rows xs as from rfl, run_append, run_row]
    split <;> simp_all

private def guess (xs : List ℕ) : Program := xs.map fun _ => ([push], [])
private def discard (xs : List ℕ) : Program := xs.map fun _ => ([pop], [])

private theorem run_guess (xs : List ℕ) (u l : List Bool) :
    (u, l) ∈ run (guess xs) ([], []) ↔ u.length = xs.length ∧ l = [] := by
  induction xs using List.reverseRecOn generalizing u l with
  | nil => simp [guess, run]
  | append_singleton xs x ih =>
    rw [show guess (xs ++ [x]) = guess xs ++ [([push], [])] by simp [guess], run_append]
    cases u <;> simp [List.mem_flatMap, Prod.exists, ih, run, turn, side, visit]
    grind

private theorem run_discard (xs : List ℕ) (u : List Bool) (h : u.length = xs.length) :
    run (discard xs) (u, []) = [([], [])] := by
  induction xs generalizing u with
  | nil => simp at h; subst u; rfl
  | cons x xs ih =>
    cases u with
    | nil => simp at h
    | cons b u =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [← ih u h]
      cases b <;> simp [discard, run, turn, side, visit, pop]

private def program (xs : List ℕ) (as : List (List ℕ)) : Program :=
  ([], []) :: (guess xs ++ (rows xs as ++ discard xs))

private theorem map_bits {xs : List ℕ} (hn : xs.Nodup) (u : List Bool)
    (h : u.length = xs.length) : ∃ f : ℕ → Bool, xs.map f = u := by
  induction xs generalizing u with
  | nil => exact ⟨fun _ => false, (List.length_eq_zero_iff.mp h).symm⟩
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    cases u with
    | nil => simp at h
    | cons b u =>
      obtain ⟨f, rfl⟩ := ih hn u (by simpa using h)
      refine ⟨fun y => if y = x then b else f y, ?_⟩
      simp only [List.map_cons, ↓reduceIte, List.cons.injEq, true_and]
      exact List.map_congr_left fun y hy => ite_eq_right (by rintro rfl; contradiction)

private theorem program_iff {xs : List ℕ} (hn : xs.Nodup) (as : List (List ℕ)) :
    ([], []) ∈ run (program xs as) ([], []) ↔ ∃ f : ℕ → Bool, ∀ a ∈ as, hits xs a f = 1 := by
  have idle (p : Program) (s z : Stacks) : z ∈ run (([], []) :: p) s ↔ z ∈ run p s := by
    simp [run, turn, side]
  rw [program, idle, run_append, List.mem_flatMap]
  constructor
  · rintro ⟨⟨u, l⟩, hu, hz⟩
    obtain ⟨hl, rfl⟩ := (run_guess _ _ _).mp hu
    obtain ⟨f, rfl⟩ := map_bits hn u hl
    rw [run_append, List.mem_flatMap] at hz
    obtain ⟨w, hw, -⟩ := hz
    exact ⟨f, ((run_rows _ _ _ _).mp hw).1⟩
  · rintro ⟨f, hf⟩
    refine ⟨(xs.map f, []), (run_guess _ _ _).mpr ⟨List.length_map f, rfl⟩, ?_⟩
    rw [run_append, List.mem_flatMap]
    refine ⟨_, (run_rows _ _ f _).mpr ⟨hf, rfl⟩, ?_⟩
    rw [run_discard xs (xs.map f) (List.length_map f)]
    simp

private def columns (as : List (List ℕ)) := as.flatten.dedup

private theorem hits_eq {as : List (List ℕ)} (a : List ℕ) (ha : a ∈ as) (hn : a.Nodup)
    (f : ℕ → Bool) : hits (columns as) a f = (a.filter f).length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _) (hn.filter _)).mpr
  intro x
  simp only [List.mem_filter, List.mem_dedup, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨List.mem_flatten.mpr ⟨a, ha, h.1⟩, h⟩⟩

private theorem program_correct (i : ExactHittingSetInstance) (hi : ExactHittingSet.WellFormed i) :
    ([], []) ∈ run (program (columns i.2) i.2) ([], []) ↔ ExactHittingSetFeasible i := by
  rw [program_iff (xs := columns i.2) (List.nodup_dedup _)]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(Finset.range i.1).filter fun x => f x, fun x hx =>
      Finset.mem_range.mp (Finset.mem_filter.mp hx).1, fun a ha => ?_⟩
    rw [← hf a ha, hits_eq _ ha (hi _ ha).1]
    congr 1
    apply List.filter_congr
    intro x hx
    simp [(hi a ha).2 x hx]
  · rintro ⟨w, -, hw⟩
    refine ⟨fun x => decide (x ∈ w), fun a ha => ?_⟩
    rw [hits_eq _ ha (hi _ ha).1]
    exact hw _ ha

/-! ### Producing the two stacks in polynomial time -/

open Cslib.Complexity.PolynomialEncoding.PolyRaw

private theorem rawFilter {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun x => (l x).filter (p x) := by
  refine (listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (hp.ite snd.singleton nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b t ih => cases hb : p a b <;> simp [hb, ih]

private theorem rawAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun x => (l x).all (p x) := by
  refine (((rawFilter (p := fun a b => !(p a b)) hl
    (boolOp (fun b _ => !b) hp hp)).comp length).pair (const 0) |>.comp natEq).congr fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.eq_nil_iff_forall_not_mem]

private theorem rawMem : PolyRaw fun q : ℕ × List ℕ => decide (q.1 ∈ q.2) := by
  have hn := rawAll (l := fun q : ℕ × List ℕ => q.2) (p := fun q i => decide (q.1 = i) == false)
    snd (boolOp (· == ·) (((fst.comp fst).pair snd).comp natEq) (const false))
  refine (boolOp (fun b _ => !b) hn hn).congr fun q => ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_false]

private theorem rawReverse {α : Type} [BitstringEncoding α] : PolyRaw (List.reverse (α := α)) := by
  have h := foldl (f := fun q : List α × α => q.2 :: q.1) (snd.cons fst) Polynomial.X (by
    intro c l
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    suffices ∀ t : List α, (bitEncode (l.foldl (fun a b => b :: a) t)).length ≤
        (bitEncode t).length + (bitEncode l).length by
      exact (this c).trans (by omega)
    induction l with
    | nil => simp
    | cons a l ih =>
      intro t
      rw [List.foldl_cons]
      have := ih (a :: t)
      simp only [encode_cons, List.length_append] at this ⊢
      omega)
  refine ((pair (const ([] : List α)) PolyRaw.id).comp h).congr fun l => ?_
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih => simp [List.foldl_append, ih]

private theorem rawDedup : PolyRaw (List.dedup (α := ℕ)) := by
  let add := fun q : List ℕ × ℕ => if q.2 ∈ q.1 then q.1 else q.2 :: q.1
  have ha : PolyRaw add := by
    simpa [add] using (PolyRaw.ite ((snd.pair fst).comp rawMem) fst (snd.cons fst))
  have h := foldl ha Polynomial.X (by
    intro c l
    rw [Polynomial.eval_X, encode_pair, List.length_append, length_delimit]
    suffices ∀ t : List ℕ, (bitEncode (l.foldl (fun a b => add (a, b)) t)).length ≤
        (bitEncode t).length + (bitEncode l).length by have := this c; omega
    induction l with
    | nil => simp
    | cons a l ih =>
      intro t
      rw [List.foldl_cons]
      have := ih (add (t, a))
      by_cases ht : a ∈ t <;> simp only [add, ht, ↓reduceIte, encode_cons,
        List.length_append] at this ⊢ <;> omega)
  refine ((pair (const ([] : List ℕ)) rawReverse).comp h).congr fun l => ?_
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    simp [add, List.dedup_cons]

private theorem rawProgram : PolyRaw fun as : List (List ℕ) => program (columns as) as := by
  have hc : PolyRaw columns := flatten.comp rawDedup
  have hs : PolyRaw (fun q : List ℕ × List ℕ => sweep q.1 q.2) := by
    refine listFlatMap (h := fun q : List ℕ × List ℕ => q.1)
      (f := fun q x => gate (decide (x ∈ q.2))) fst ?_
    exact ((snd.pair (fst.comp snd)).comp rawMem).ite (const countGate) (const copyGate)
  have hr : PolyRaw (fun q : List ℕ × List ℕ => row q.1 q.2) := by
    exact cons (const ([pin, push], ([] : List Port)))
      (hs.append (cons (const ([pop, pin], ([] : List Port)))
        (listMap (h := fun q : List ℕ × List ℕ => q.1)
          (f := fun _ _ => ([push], [pop])) fst (const _))))
  have hrs : PolyRaw (fun as => rows (columns as) as) :=
    listFlatMap (f := fun as a => row (columns as) a) PolyRaw.id
      (((fst.comp hc).pair snd).comp hr)
  exact cons (const (([], []) : Switch))
    (append (listMap (f := fun _ _ => (([push], []) : Switch)) hc (const _))
      (hrs.append (listMap (f := fun _ _ => (([pop], []) : Switch)) hc (const _))))

private def valid (i : ExactHittingSetInstance) := i.2.all fun a =>
  decide (a.dedup.length = a.length) && a.all (fun x => decide (x < i.1))

private theorem valid_iff (i : ExactHittingSetInstance) :
    valid i ↔ ExactHittingSet.WellFormed i := by
  simp [valid, List.all_eq_true, ← List.nodup_iff_length_dedup_eq, ExactHittingSet.WellFormed]

private theorem rawValid : PolyRaw valid := by
  unfold valid
  refine rawAll snd (boolOp (· && ·) ?_ ?_)
  · exact (((snd.comp rawDedup).comp length).pair (snd.comp length)).comp natEq
  · exact rawAll (l := fun q : ExactHittingSetInstance × List ℕ => q.2)
      (p := fun q x => decide (x < q.1.1)) snd
      ((snd.pair (fst.comp (fst.comp fst))).comp natLt)

private def compile (i : ExactHittingSetInstance) : Program :=
  if valid i then program (columns i.2) i.2 else [([pin], [pin])]

-- A coloring, constant on selected edges, has a pair of colors at every unfinished test.
-- For an unspent test these colors agree. Once spent, the second is the current rail color,
-- and the first takes the place of that rail for the older tests.
private abbrev Boundary := Bool × List (Bool × Bool)

private def glue : List Bool → Boundary → Prop
  | [], (r, t) => r = false ∧ t = []
  | _ :: _, (_, []) => False
  | d :: ds, (r, (x, y) :: l) =>
    if d then x = y ∧ glue ds (r, l) else y = r ∧ glue ds (x, l)

private def dark (p : Boundary) : Prop := p.1 = false ∧ ∀ a ∈ p.2, a = (false, false)

private def shade (n : ℕ) : Boundary := (false, List.replicate n (false, false))

private theorem glue_shade (ds : List Bool) : glue ds (shade ds.length) := by
  induction ds with
  | nil => simp [glue, shade]
  | cons d ds ih =>
    cases d <;> simpa [shade, List.replicate_succ, glue] using ih

private def arc : Port → Port → List Port → List Port → Prop
  | (false, false), xy, s, t => t = xy :: s
  | (false, true), (x, y), s, t => t = s ∧ x = y
  | (true, true), (x, y), s, t => s = (y, x) :: t
  | (true, false), (x, y), s, t => ∃ z l, s = (z, x) :: l ∧ t = (z, y) :: l

private def touch (b : Bool) (p : Port) (s t : Boundary) (x y : Bool) : Prop :=
  arc p (x, y) s.2 t.2 ∧ (if b then s.1 = x ∧ t.1 = y else s.1 = t.1 ∧ x = y)

private def depth : Port → ℕ → Option ℕ
  | (false, false), n => some (n + 1)
  | (false, true), n => some n
  | (true, _), 0 => none
  | (true, true), n + 1 => some n
  | (true, false), n + 1 => some (n + 1)

private theorem touch_valid (p : Port) (b : Bool) (ds es : List Bool)
    (h : visit b p ds = some es) :
    (∀ s t x y, glue ds s → touch b p s t x y →
      glue es t ∧ (dark t → dark s ∧ x = false ∧ y = false)) ∧
    (∀ t, glue es t → ∃ s x y, glue ds s ∧ touch b p s t x y) := by
  obtain ⟨i, j⟩ := p
  cases i <;> cases j <;> cases b
  · simp only [visit, Option.some.injEq] at h
    subst es
    constructor
    · rintro ⟨r, s⟩ ⟨q, t⟩ x y hs ht
      simp only [touch, arc, Bool.false_eq_true, ↓reduceIte] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      simp [glue, hs, dark]
      grind
    · rintro ⟨r, _ | ⟨⟨x, y⟩, s⟩⟩ h <;> simp only [glue, Bool.not_false, ↓reduceIte] at h
      exact ⟨(r, s), x, y, h.2, by simp [touch, arc, h.1]⟩
  · simp only [visit, Option.some.injEq] at h
    subst es
    constructor
    · rintro ⟨r, s⟩ ⟨q, t⟩ x y hs ht
      simp only [touch, arc, ↓reduceIte] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      simp [glue, hs, dark]
      grind
    · rintro ⟨r, _ | ⟨⟨x, y⟩, s⟩⟩ h <;> simp only [glue, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨(x, s), x, y, h.2, by simp [touch, arc, h.1]⟩
  · contradiction
  · simp only [visit, ↓reduceIte, Option.some.injEq] at h
    subst es
    constructor
    · rintro ⟨r, s⟩ ⟨q, t⟩ x y hs ht
      simp only [touch, arc, ↓reduceIte] at ht
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := ht
      simp [hs, dark]
      grind
    · rintro ⟨r, t⟩ h
      exact ⟨(r, t), r, r, h, by simp [touch, arc]⟩
  all_goals
    obtain _ | ⟨d, ds⟩ := ds
    · contradiction
    cases d <;> simp only [visit, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_self,
      Bool.false_eq_true, Bool.and_false, BEq.rfl, beq_true, beq_false, ↓reduceIte, reduceCtorEq,
      Option.some.injEq] at h <;> subst es
  all_goals
    constructor
    · rintro ⟨r, s⟩ ⟨q, t⟩ x y hs ht
      simp only [touch, arc, Bool.false_eq_true, ↓reduceIte] at ht
      obtain ⟨hh, rfl, rfl⟩ := ht
      rcases hh with ⟨z, l, rfl, rfl⟩
      simp [glue, dark] at hs ⊢
      grind
  · rintro ⟨r, _ | ⟨⟨x, y⟩, s⟩⟩ h <;> simp only [glue, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨(r, (x, y) :: s), y, y, by simp [glue, h], by simp [touch, arc]⟩
  · rintro ⟨r, _ | ⟨⟨x, y⟩, s⟩⟩ h <;> simp only [glue, ↓reduceIte] at h
    exact ⟨(r, (x, y) :: s), y, y, by simp [glue, h], by simp [touch, arc]⟩
  · rintro ⟨r, _ | ⟨⟨x, y⟩, s⟩⟩ h <;> simp only [glue, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨(x, (x, x) :: s), x, y, by simp [glue, h], by simp [touch, arc, h.1]⟩
  · rintro ⟨r, t⟩ h
    exact ⟨(r, (r, r) :: t), r, r, by simp [glue, h], by simp [touch, arc]⟩
  · rintro ⟨r, t⟩ h
    exact ⟨(r, (r, r) :: t), r, r, by simp [glue, h], by simp [touch, arc]⟩

private theorem touch_invalid (p : Port) (b : Bool) (ds : List Bool) (m : ℕ)
    (h : visit b p ds = none) (ht : depth p ds.length = some m) :
    ∃ s x y, glue ds s ∧ touch b p s (shade m) x y ∧ ¬ (dark s ∧ x = false ∧ y = false) := by
  obtain ⟨i, j⟩ := p
  cases i <;> cases j <;> cases b
  all_goals try contradiction
  · simp only [depth, Option.some.injEq] at ht
    subst m
    exact ⟨shade ds.length, true, true, glue_shade _, by simp [touch, arc], by simp⟩
  all_goals
    obtain _ | ⟨d, ds⟩ := ds
    · contradiction
    cases d <;> simp [visit] at h
  all_goals simp only [depth, List.length_cons, Option.some.injEq] at ht
  all_goals subst m
  · refine ⟨(true, (false, true) :: (shade ds.length).2), true, false, ?_, ?_, by simp⟩
    · simpa [glue, shade] using glue_shade ds
    · simp [touch, arc, shade, List.replicate_succ]
  · refine ⟨(false, (true, true) :: (shade ds.length).2), true, true, ?_, ?_, by simp⟩
    · simpa [glue, shade] using glue_shade ds
    · simp [touch, arc, shade]
  · refine ⟨(true, (false, true) :: (shade ds.length).2), true, false, ?_, ?_, by simp⟩
    · simpa [glue, shade] using glue_shade ds
    · simp [touch, arc, shade]

private theorem depth_visit (b : Bool) (p : Port) (ds es : List Bool)
    (h : visit b p ds = some es) : depth p ds.length = some es.length := by
  obtain ⟨i, j⟩ := p
  cases i <;> cases j <;> cases b <;> rcases ds with _ | ⟨_ | _, ds⟩
  all_goals simp [visit] at h
  all_goals simp [← h, depth]

private abbrev Events := List (Port × Bool)

private def demands : Events → List Bool → Option (List Bool)
  | [], d => some d
  | (p, b) :: a, d => (visit b p d).bind (demands a)

private def depths : Events → ℕ → Option ℕ
  | [], n => some n
  | (p, _) :: a, n => (depth p n).bind (depths a)

private inductive Trace : Events → Boundary → List Port → Boundary → Prop where
  | nil (s : Boundary) : Trace [] s [] s
  | cons {p b s t x y a l r} : touch b p s t x y → Trace a t l r →
      Trace ((p, b) :: a) s ((x, y) :: l) r

private theorem trace_valid {a : Events} {ds es : List Bool} (h : demands a ds = some es)
    {s t : Boundary} {l : List Port} (hs : glue ds s) (hl : Trace a s l t) :
    glue es t ∧ (dark t → dark s ∧ ∀ p ∈ l, p = (false, false)) := by
  induction hl generalizing ds with
  | nil =>
    obtain rfl := Option.some.inj h
    exact ⟨hs, fun hx => ⟨hx, by simp⟩⟩
  | @cons p b s t x y a l r ht hr ih =>
    rw [demands, Option.bind_eq_some_iff] at h
    obtain ⟨cs, hc, ha⟩ := h
    obtain ⟨hg, hz⟩ := (touch_valid p b ds cs hc).1 s t x y hs ht
    obtain ⟨he, hd⟩ := ih ha hg
    refine ⟨he, fun h => ?_⟩
    obtain ⟨ht, hl⟩ := hd h
    obtain ⟨hs, rfl, rfl⟩ := hz ht
    exact ⟨hs, by simpa using hl⟩

private theorem shade_trace {a : Events} {n m : ℕ} (h : depths a n = some m) :
    ∃ l, Trace a (shade n) l (shade m) := by
  induction a generalizing n with
  | nil => obtain rfl := Option.some.inj h; exact ⟨_, .nil _⟩
  | cons ev a ih =>
    obtain ⟨⟨i, j⟩, b⟩ := ev
    rw [depths, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, ha⟩ := h
    obtain ⟨l, hl⟩ := ih ha
    refine ⟨_, .cons (x := false) (y := false) ?_ hl⟩
    cases i <;> cases j <;> cases n <;> simp [depth] at hk <;> subst k <;>
      simp [shade, touch, arc, List.replicate_succ]

private theorem trace_invalid {a : Events} {ds : List Bool} {m : ℕ}
    (h : demands a ds = none) (hd : depths a ds.length = some m) :
    ∃ s l, glue ds s ∧ Trace a s l (shade m) ∧ ¬ (dark s ∧ ∀ p ∈ l, p = (false, false)) := by
  induction a generalizing ds with
  | nil => contradiction
  | cons ev a ih =>
    obtain ⟨p, b⟩ := ev
    rw [depths, Option.bind_eq_some_iff] at hd
    obtain ⟨k, hk, ha⟩ := hd
    rw [demands] at h
    cases hc : visit b p ds with
    | none =>
      obtain ⟨s, x, y, hg, ht, hn⟩ := touch_invalid p b ds k hc hk
      obtain ⟨l, hl⟩ := shade_trace ha
      refine ⟨s, _, hg, .cons ht hl, fun ⟨hz, he⟩ => hn ⟨hz, ?_⟩⟩
      exact Prod.mk.inj (he _ List.mem_cons_self)
    | some cs =>
      rw [hc, Option.bind_some] at h
      rw [depth_visit _ _ _ _ hc] at hk
      obtain rfl := Option.some.inj hk
      obtain ⟨t, l, hg, hl, hn⟩ := ih h ha
      obtain ⟨s, x, y, hs, ht⟩ := (touch_valid p b ds cs hc).2 t hg
      refine ⟨s, _, hs, .cons ht hl, fun ⟨hz, he⟩ => hn ⟨?_, fun z h => he z (.tail _ h)⟩⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he _ List.mem_cons_self)
      obtain ⟨r, s⟩ := s
      obtain ⟨q, t⟩ := t
      obtain ⟨i, j⟩ := p
      cases i <;> cases j <;> cases b <;> simp [dark, touch, arc] at ht hz ⊢ <;> grind

private theorem depths_of_demands {a : Events} {ds es : List Bool}
    (h : demands a ds = some es) : depths a ds.length = some es.length := by
  induction a generalizing ds with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons ev a ih =>
    obtain ⟨p, b⟩ := ev
    rw [demands, Option.bind_eq_some_iff] at h
    obtain ⟨cs, hc, ha⟩ := h
    rw [depths, depth_visit _ _ _ _ hc]
    exact ih ha

-- Fix the left rail color to zero. A successful page propagates it to the other end
-- and has no isolated loop. A failed page admits a loop colored one, with both ends zero.
private def Rigid (a : Events) : Prop :=
  ∀ l r, Trace a (false, []) l (r, []) → r = false ∧ ∀ p ∈ l, p = (false, false)

private theorem rigid_of_accept {a : Events} (h : demands a [] = some []) : Rigid a := by
  intro l r hl
  obtain ⟨hg, hz⟩ := trace_valid h (glue_shade []) hl
  obtain rfl := hg.1
  exact ⟨rfl, (hz (by simp [dark])).2⟩

private theorem isolated_of_reject {a : Events} (hd : depths a 0 = some 0)
    (h : demands a [] ≠ some []) :
    ∃ l, Trace a (false, []) l (false, []) ∧ ¬ ∀ p ∈ l, p = (false, false) := by
  have hf : demands a [] = none := by
    cases hc : demands a [] with
    | none => rfl
    | some es =>
      have he := depths_of_demands hc
      rw [List.length_nil, hd] at he
      rw [List.length_eq_zero_iff.mp (Option.some.inj he.symm)] at hc
      contradiction
  obtain ⟨⟨r, t⟩, l, hg, ht, hn⟩ := trace_invalid hf hd
  simp only [glue] at hg
  obtain ⟨rfl, rfl⟩ := hg
  exact ⟨l, ht, fun hp => hn ⟨by simp [dark], hp⟩⟩

private def events (q : List Port) (b : Bool) : Events := q.map (·, b)

private theorem demands_cons (q : List Port) (b : Bool) (a : Events) (d : List Bool) :
    demands (events q b ++ a) d = (side b q d).bind (demands a) := by
  induction q generalizing d with
  | nil => rfl
  | cons p q ih =>
    rw [show events (p :: q) b = (p, b) :: events q b from rfl, List.cons_append, demands,
      side, Option.bind_assoc]
    exact congrArg _ (funext (ih ·))

private def page (p : Program) (bs : List Bool) (lower : Bool) : Events :=
  (p.zip bs).flatMap fun e =>
    if lower then events e.1.2 (!e.2) else events e.1.1 e.2

private theorem run_iff (p : Program) (s t : Stacks) :
    t ∈ run p s ↔ ∃ bs : List Bool, bs.length = p.length ∧
      demands (page p bs false) s.1 = some t.1 ∧ demands (page p bs true) s.2 = some t.2 := by
  induction p generalizing s with
  | nil => simp [run, page, demands, Prod.ext_iff, eq_comm]
  | cons q p ih =>
    constructor
    · rw [run, List.mem_flatMap]
      rintro ⟨b, -, ht⟩
      obtain ⟨z, hz, hr⟩ := List.mem_flatMap.mp ht
      obtain ⟨bs, hl, hu, hd⟩ := (ih _).mp hr
      refine ⟨b :: bs, by simp [hl], ?_⟩
      cases hu' : side b q.1 s.1 <;> cases hd' : side (!b) q.2 s.2 <;>
        simp only [turn, hu', hd', Option.pure_def, Option.bind_eq_bind,
          Option.bind_none, Option.bind_fun_none, Option.toList_none, List.not_mem_nil,
          Option.bind_some, Option.toList_some, List.mem_cons, or_false] at hz
      subst z
      simp only [page, List.zip_cons_cons, List.flatMap_cons, Bool.false_eq_true, ↓reduceIte,
        demands_cons, hu', hd', Option.bind_some]
      exact ⟨hu, hd⟩
    · rintro ⟨_ | ⟨b, bs⟩, hl, hu, hd⟩
      · simp at hl
      simp only [page, List.zip_cons_cons, List.flatMap_cons, Bool.false_eq_true, ↓reduceIte,
        demands_cons, Option.bind_eq_some_iff] at hu hd
      obtain ⟨u, hu', hu⟩ := hu
      obtain ⟨d, hd', hd⟩ := hd
      rw [run, List.mem_flatMap]
      refine ⟨b, by cases b <;> simp, List.mem_flatMap.mpr ⟨(u, d), ?_, ?_⟩⟩
      · simp [turn, hu', hd']
      · exact (ih _).mpr ⟨bs, by simpa using hl, hu, hd⟩

open SimpleGraph

section GraphLemmas

variable {V : Type} {G : SimpleGraph V}

private theorem along {f : V → Bool} (h : ∀ x y, G.Adj x y → f x = f y)
    {x y : V} (hr : G.Reachable x y) : f x = f y := by
  rw [reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | tail _ he ih => exact ih.trans (h _ _ he)

private theorem connected_of_colors [Nonempty V]
    (h : ∀ f : V → Bool, (∀ x y, G.Adj x y → f x = f y) → ∀ x y, f x = f y) :
    G.Connected := by
  classical
  refine { preconnected := fun x y => ?_, nonempty := inferInstance }
  have hc := h (fun z => decide (G.Reachable x z)) (fun a b hab => by
    simp only [decide_eq_decide]
    exact ⟨(·.trans hab.reachable), (·.trans hab.symm.reachable)⟩) x y
  simpa using hc

variable [Fintype V] [DecidableEq V]

private theorem hamiltonian_two (h : G.IsHamiltonian) (hn : 3 ≤ Fintype.card V) :
    G.IsVertexConnected 2 := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [isVertexConnected_two_iff]
  refine ⟨hn, h.connected, fun v => ?_⟩
  obtain ⟨c, hc⟩ := h.exists_isHamiltonianCycle v
  have hn' : ¬ c.tail.Nil := by
    intro he
    have := he.length_eq_zero
    have := hc.three_le_length
    have := Walk.length_tail_add_one hc.not_nil
    omega
  let s := (↑({v} : Finset V) : Set V)ᶜ
  have hs : ∀ x, x ∈ c.tail.dropLast.support ↔ x ∈ s := by
    intro x
    have hpath := hc.isHamiltonian_tail.isPath.support_nodup
    have hm := hc.isHamiltonian_tail.mem_support x
    rw [← c.tail.support_dropLast_concat hn'] at hpath hm
    simp only [List.mem_append, List.mem_singleton] at hm
    have hex := (List.nodup_append.mp hpath).2.2
    simp only [s, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton]
    exact ⟨fun hx he => hex _ hx _ (List.mem_singleton_self v) he, hm.resolve_right⟩
  let p := c.tail.dropLast.induce s (fun x hx => (hs x).mp hx)
  have hp (x : s) : x ∈ p.support := by
    simp only [p, Walk.support_induce, List.mem_attachWith]
    exact (hs _).mpr x.property
  exact { preconnected := fun x y => Walk.reachable_of_mem_support (hp x) (hp y)
          nonempty := ⟨⟨_, (hs _).mp (Walk.start_mem_support _)⟩⟩ }

private theorem two_factor (h : G.IsHamiltonian) (hn : 3 ≤ Fintype.card V) :
    ∃ C : SimpleGraph V, C ≤ G ∧ C.IsVertexConnected 2 ∧
      ∀ v, (C.neighborSet v).ncard = 2 := by
  obtain ⟨n, hc⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hc
  obtain ⟨f⟩ := (isHamiltonian_iff_cycleGraph_isContained hn).mp h
  rw [hc] at f
  let e : Fin (n + 3) ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨f.injective, by simp [hc]⟩)
  let C := (cycleGraph (n + 3)).map e.toEmbedding
  refine ⟨C, ?_, hamiltonian_two ?_ hn, ?_⟩
  · intro x y ha
    obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj e.toEmbedding _ _ _).mp ha
    exact f.toHom.map_adj hab
  · apply (isHamiltonian_iff_cycleGraph_isContained hn).mpr
    rw [hc]
    exact ⟨(SimpleGraph.Iso.map e (cycleGraph (n + 3))).toEmbedding.toCopy⟩
  · intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    change ((cycleGraph (n + 3)).map e.toEmbedding |>.neighborSet (e.toEmbedding x)).ncard = 2
    rw [neighborSet_map, Set.ncard_image_of_injective _ e.toEmbedding.injective, ncard_neighborSet]
    exact cycleGraph_degree_three_le

private theorem hamiltonian_of_two [DecidableRel G.Adj] (h : G.Connected)
    (hd : G.IsRegularOfDegree 2) : G.IsHamiltonian := by
  obtain ⟨x⟩ := h.nonempty
  have he : G.IsCycles := fun y _ => (G.ncard_neighborSet y).trans (hd y)
  have hn : (G.neighborSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    rw [G.ncard_neighborSet, hd]; decide)
  obtain ⟨p, hp, hv⟩ := he.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk x) (by simp) hn
  refine fun _ => ⟨x, p, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    ⟨hp, fun v => ?_⟩⟩
  rw [← p.mem_verts_toSubgraph, hv, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact h _ _

end GraphLemmas

/-! ### Replacing a required edge with a cube minus an edge -/

private structure Wiring (V : Type) where
  left : V → V
  right : V → V
  link : V → V
  backL : Function.Involutive left
  backR : Function.Involutive right
  backF : Function.Involutive link
  diff : ∀ v, left v ≠ right v
  color : V → Bool
  flipL : ∀ v, color (left v) ≠ color v
  flipR : ∀ v, color (right v) ≠ color v
  flipF : ∀ v, color (link v) ≠ color v

namespace Wiring

variable {V : Type} (w : Wiring V)

private theorem neL (x : V) : w.left x ≠ x := fun h => w.flipL x (congrArg w.color h)
private theorem neR (x : V) : w.right x ≠ x := fun h => w.flipR x (congrArg w.color h)
private theorem neF (x : V) : w.link x ≠ x := fun h => w.flipF x (congrArg w.color h)

private abbrev Point (U : Type) := U × Fin 5

private def even (f : V → V) (x : Point V) : Point V :=
  match x.2 with
  | 0 => (f x.1, 0)
  | 1 => (x.1, 2)
  | 2 => (x.1, 1)
  | 3 => (x.1, 4)
  | 4 => (x.1, 3)

private def odd (f : V → V) (x : Point V) : Point V :=
  match x.2 with
  | 0 => (f x.1, 0)
  | 1 => (x.1, 4)
  | 2 => (x.1, 3)
  | 3 => (x.1, 2)
  | 4 => (x.1, 1)

private def edge (x : Point V) : Point V :=
  match x.2 with
  | 0 => (x.1, 1)
  | 1 => (x.1, 0)
  | i => (w.link x.1, i)

private def path (x : Point V) : Point V :=
  match x.2 with
  | 0 => (x.1, 1)
  | 1 => (x.1, 0)
  | 2 => (x.1, 3)
  | 3 => (x.1, 2)
  | 4 => (w.link x.1, 4)

private theorem even_back {f : V → V} (h : Function.Involutive f) :
    Function.Involutive (even f) := by
  rintro ⟨x, i⟩
  fin_cases i <;> simp [even, h x]

private theorem odd_back {f : V → V} (h : Function.Involutive f) : Function.Involutive (odd f) := by
  rintro ⟨x, i⟩
  fin_cases i <;> simp [odd, h x]

private theorem edge_back : Function.Involutive w.edge := by
  rintro ⟨x, i⟩
  fin_cases i <;> simp [edge, w.backF x]

private theorem path_back : Function.Involutive w.path := by
  rintro ⟨x, i⟩
  fin_cases i <;> simp [path, w.backF x]

private def graph : SimpleGraph (Point V) where
  Adj x y := even w.left x = y ∨ odd w.right x = y ∨ w.edge x = y
  symm := by
    constructor
    rintro x y (rfl|rfl|rfl)
    · exact Or.inl (even_back w.backL _)
    · exact Or.inr (Or.inl (odd_back w.backR _))
    · exact Or.inr (Or.inr (w.edge_back _))
  loopless := by
    constructor
    rintro ⟨x, i⟩
    fin_cases i <;> simp [even, odd, edge, w.neL, w.neR, w.neF]

private def alternating (i : Fin 5) : Bool := match i with
  | 1 | 3 => true
  | _ => false

private theorem bipartite : w.graph.IsBipartite := by
  let c := fun x : Point V => w.color x.1 ^^ alternating x.2
  have hf : ∀ x y, w.graph.Adj x y → c x ≠ c y := by
    rintro ⟨x, i⟩ y (rfl|rfl|rfl) <;> fin_cases i <;>
      simp [even, odd, edge, c, alternating, (w.flipL x).symm, (w.flipR x).symm, (w.flipF x).symm]
  refine isBipartite_iff_exists_isBipartiteWith.mpr ⟨{x | c x}, {x | c x = false},
    Set.disjoint_left.mpr (by simp), ?_⟩
  intro x y h
  have := hf x y h
  simp only [Set.mem_ofPred_eq]
  grind

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem cubic [DecidableRel w.graph.Adj] : w.graph.IsRegularOfDegree 3 := by
  classical
  intro x
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_three]
  refine ⟨even w.left x, odd w.right x, w.edge x, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, i⟩ := x; fin_cases i <;> simp [even, odd, w.diff]
  · obtain ⟨x, i⟩ := x; fin_cases i <;> simp [even, edge]
  · obtain ⟨x, i⟩ := x; fin_cases i <;> simp [odd, edge]
  · ext y
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)

private def Chosen (f : V → V) : Prop := ∀ x, f x = w.left x ∨ f x = w.right x

private def Single (f : V → V) : Prop := ∀ c : V → Bool,
  (∀ x, c x = c (w.link x)) → (∀ x, c x = c (f x)) → ∀ x y, c x = c y

end Wiring

namespace Wiring

variable {V : Type} (w : Wiring V) (f : V → V)

private def tour (hc : w.Chosen f) (hi : Function.Involutive f) : SimpleGraph (Point V) where
  Adj x y := even f x = y ∨ w.path x = y
  symm := by
    constructor
    rintro x y (rfl|rfl)
    · exact Or.inl (even_back hi _)
    · exact Or.inr (w.path_back _)
  loopless := by
    constructor
    rintro ⟨x, i⟩
    have hf : f x ≠ x := by rcases hc x with h|h <;> simp [h, w.neL, w.neR]
    fin_cases i <;> simp [even, path, hf, w.neF]

private theorem tour_le (hc : w.Chosen f) (hi : Function.Involutive f) :
    w.tour f hc hi ≤ w.graph := by
  rintro ⟨x, i⟩ y (rfl|rfl)
  · fin_cases i
    · rcases hc x with h|h <;> simp [graph, even, odd, h]
    all_goals exact Or.inl rfl
  · fin_cases i <;> first | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inl rfl)

private theorem tour_connected [Nonempty V] (hc : w.Chosen f) (hi : Function.Involutive f)
    (hs : w.Single f) : (w.tour f hc hi).Connected := by
  apply connected_of_colors
  intro c h
  have eq0 (x : V) (i : Fin 5) : c (x, i) = c (x, 0) := by
    have h1 : c (x, 0) = c (x, 1) := h _ _ (Or.inr rfl)
    have h2 : c (x, 1) = c (x, 2) := h _ _ (Or.inl rfl)
    have h3 : c (x, 2) = c (x, 3) := h _ _ (Or.inr rfl)
    have h4 : c (x, 3) = c (x, 4) := h _ _ (Or.inl rfl)
    fin_cases i <;> grind
  have links (x : V) : c (x, 0) = c (w.link x, 0) :=
    (eq0 x 4).symm.trans ((h (x, 4) (w.link x, 4) (Or.inr rfl)).trans (eq0 _ 4))
  have poly (x : V) : c (x, 0) = c (f x, 0) := h _ _ (Or.inl rfl)
  rintro ⟨x, i⟩ ⟨y, j⟩
  exact (eq0 x i).trans ((hs (fun z => c (z, 0)) links poly x y).trans (eq0 y j).symm)

variable [Fintype V] [DecidableEq V]

private theorem expand [Nonempty V] (hc : w.Chosen f) (hi : Function.Involutive f)
    (hs : w.Single f) : w.graph.IsHamiltonian := by
  classical
  apply IsHamiltonian.mono (w.tour_le f hc hi)
  apply hamiltonian_of_two (w.tour_connected f hc hi hs)
  intro u
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_two]
  refine ⟨even f u, w.path u, ?_, ?_⟩
  · obtain ⟨x, i⟩ := u; fin_cases i <;> simp [even, path]
  · ext v
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact or_congr eq_comm eq_comm

-- Removing one end of a connector must leave a path from inside the cube to the other
-- end. The remaining terminal edge is the only edge through which that path can leave.
omit [DecidableEq V] in
private theorem forced {C : SimpleGraph (Point V)} (hle : C ≤ w.graph)
    (hc : C.IsVertexConnected 2) (x : V) : C.Adj (x, 0) (x, 1) := by
  classical
  let s := (↑({(w.link x, (0 : Fin 5))} : Finset (Point V)) : Set (Point V))ᶜ
  let a : s := ⟨(x, 0), by simp [s, (w.neF x).symm]⟩
  let b : s := ⟨(x, 1), by simp [s]⟩
  let inside := fun p : Point V => p.2 ≠ 0 ∧ (p.1 = x ∨ p.1 = w.link x)
  have hr : (C.induce s).Reachable b a := hc.connected_compl_singleton (by decide) _ b a
  by_contra hn
  have closed (u v : s) (h : (C.induce s).Adj u v) (hu : inside u) : inside v := by
    obtain ⟨⟨u, i⟩, hu'⟩ := u
    obtain ⟨⟨v, j⟩, hv'⟩ := v
    have he : C.Adj (u, i) (v, j) := h
    have hg := hle he
    simp only [inside] at hu ⊢
    simp only [s, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton] at hv'
    obtain ⟨hnz, hu⟩ := hu
    have hm : u = x ∨ u = w.link x := hu
    have hh := he.symm
    rcases hm with hx|hx <;> subst u
    all_goals fin_cases i <;> simp [graph, even, odd, edge, w.backF x] at hg hnz <;> grind
  have hba := along (G := C.induce s) (f := fun u => decide (inside u))
    (fun u v h => by simp only [decide_eq_decide]; exact ⟨closed _ _ h, closed _ _ h.symm⟩) hr
  simp [inside, a, b] at hba

end Wiring

namespace Wiring
variable {V : Type} [Fintype V] [DecidableEq V] (w : Wiring V)

private theorem contract (h : w.graph.IsHamiltonian) (hn : 3 ≤ Fintype.card (Point V)) :
    ∃ f, w.Chosen f ∧ Function.Involutive f ∧ w.Single f := by
  classical
  obtain ⟨C, hle, hc, hd⟩ := two_factor h hn
  have pair (x : V) : ∃ y, (y = w.left x ∨ y = w.right x) ∧
      ∀ z, C.Adj (x, 0) (z, 0) ↔ y = z := by
    have hf := w.forced hle hc x
    have hc' : (C.neighborFinset (x, 0)).card = 2 := by
      rw [card_neighborFinset_eq_degree, ← ncard_neighborSet, hd]
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hc'
    have hn' (p : Point V) : C.Adj (x, 0) p ↔ p = a ∨ p = b := by
      rw [← mem_neighborFinset, he, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨p, hp, hN⟩ : ∃ p : Point V, p ≠ (x, 1) ∧ ∀ q,
        C.Adj (x, 0) q ↔ q = (x, 1) ∨ q = p := by
      rcases (hn' _).mp hf with ha | hb
      · subst a; exact ⟨b, hab.symm, hn'⟩
      · subst b; exact ⟨a, hab, fun q => (hn' q).trans or_comm⟩
    have hg := hle ((hN p).mpr (Or.inr rfl))
    change (w.left x, (0 : Fin 5)) = p ∨ (w.right x, (0 : Fin 5)) = p ∨ (x, (1 : Fin 5)) = p at hg
    rcases hg with rfl | rfl | h
    · exact ⟨w.left x, .inl rfl, fun z => by rw [hN]; simp [eq_comm]⟩
    · exact ⟨w.right x, .inr rfl, fun z => by rw [hN]; simp [eq_comm]⟩
    · exact (hp h.symm).elim
  choose f hf he using pair
  have hxy (x : V) : C.Adj (x, 0) (f x, 0) := (he x _).mpr rfl
  refine ⟨f, hf, fun x => (he (f x) _).mp (hxy x).symm, ?_⟩
  intro c hf' hm x y
  refine along (f := fun p : Point V => c p.1) ?_ ((hc.connected (by decide)) (x, 0) (y, 0))
  rintro ⟨u, i⟩ ⟨v, j⟩ huv
  have hg := hle huv
  by_cases hi : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := hi
    rw [← (he _ _).mp huv]
    exact hm u
  · have he' : u = v ∨ w.link u = v := by
      fin_cases i <;> simp [graph, even, odd, edge] at hg <;> grind
    rcases he' with rfl|rfl
    · rfl
    · exact hf' _

end Wiring

/-! ### Nested links on one side of the strip -/

private abbrev Links (α : Type) := List (α × α)
private abbrev Contacts (α : Type) := List (Port × α × α)

private def ends {α : Type} (s : Links α) : List α := s.flatMap fun e => [e.1, e.2]

private def thread {α : Type} (s : Links α × Links α) (q : Port × α × α) :
    Links α × Links α :=
  match q.1, s.1 with
  | (false, false), t => (q.2 :: t, s.2)
  | (false, true), t => (t, q.2 :: s.2)
  | (true, true), (a, b) :: t => (t, (b, q.2.1) :: (a, q.2.2) :: s.2)
  | (true, false), (a, b) :: t => ((a, q.2.2) :: t, (b, q.2.1) :: s.2)
  | (true, _), [] => ([], [])

private def lengthCheck {α : Type} : Contacts α → ℕ → Option ℕ
  | [], n => some n
  | q :: qs, n => (depth q.1 n).bind (lengthCheck qs)

private def paired {α : Type} (qs : Contacts α) := (qs.foldl thread ([], [])).2

section Routing

variable {α : Type}

private theorem thread_ends (qs : Contacts α) (s e : Links α) (m : ℕ)
    (h : lengthCheck qs s.length = some m) :
    let out := qs.foldl thread (s, e)
    out.1.length = m ∧ (ends out.1 ++ ends out.2).Perm
      (ends s ++ ends e ++ ends (qs.map Prod.snd)) := by
  induction qs generalizing s e with
  | nil => simp [lengthCheck] at h; simp [h, ends]
  | cons q qs ih =>
    obtain ⟨⟨i, j⟩, x, y⟩ := q
    rw [lengthCheck, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, hq⟩ := h
    have step : let u := thread (s, e) ((i, j), x, y)
        u.1.length = k ∧ (ends u.1 ++ ends u.2).Perm (ends s ++ ends e ++ [x, y]) := by
      classical
      cases i <;> cases j <;> rcases s with _ | ⟨⟨a, b⟩, t⟩ <;>
        simp only [depth, List.length_nil, zero_add, Option.some.injEq, List.length_cons,
          reduceCtorEq] at hk <;> subst k <;>
        refine ⟨rfl, List.perm_iff_count.mpr fun z => ?_⟩ <;>
        simp only [thread, ends, List.flatMap_cons, List.flatMap_nil, List.cons_append,
          List.nil_append, List.count_append, List.count_cons, List.count_nil] <;> omega
    let u := thread (s, e) ((i, j), x, y)
    obtain ⟨hl, hp⟩ := ih u.1 u.2 (by rw [show u.1.length = k from step.1]; exact hq)
    refine ⟨hl, hp.trans ?_⟩
    simpa only [ends, List.append_assoc, List.map_cons, List.flatMap_cons,
      List.cons_append, List.nil_append] using step.2.append_right (ends (qs.map Prod.snd))

private theorem paired_ends {qs : Contacts α} (h : lengthCheck qs 0 = some 0) :
    (ends (paired qs)).Perm (ends (qs.map Prod.snd)) := by
  obtain ⟨hn, hp⟩ := thread_ends qs [] [] 0 h
  rw [List.length_eq_zero_iff.mp hn] at hp
  exact hp

private def Linked (w : Links α) (x y : α) := (x, y) ∈ w ∨ (y, x) ∈ w

private theorem mate_exists {w : Links α} (hn : (ends w).Nodup) {x : α} (hx : x ∈ ends w) :
    ∃! y, Linked w x y := by
  induction w with
  | nil => simp [ends] at hx
  | cons e w ih =>
    obtain ⟨a, b⟩ := e
    change (a :: b :: ends w).Nodup at hn
    change x ∈ a :: b :: ends w at hx
    simp only [List.mem_cons, List.nodup_cons, not_or] at hx hn
    obtain ⟨⟨hab, ha⟩, hb, hw⟩ := hn
    have mem (y : α) (h : Linked w x y) : x ∈ ends w := by
      rcases h with h|h
      · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
      · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
    rcases hx with rfl|rfl|hx
    · refine ⟨b, .inl (.head _), fun y hy => ?_⟩
      specialize mem y
      simp only [Linked, List.mem_cons, Prod.mk.injEq] at hy mem
      grind
    · refine ⟨a, .inr (.head _), fun y hy => ?_⟩
      specialize mem y
      simp only [Linked, List.mem_cons, Prod.mk.injEq] at hy mem
      grind
    · obtain ⟨y, hy, hu⟩ := ih hw hx
      refine ⟨y, ?_, fun z hz => hu z ?_⟩ <;> simp_all only [Linked, List.mem_cons,
        Prod.mk.injEq] <;> grind

end Routing

section Routing

variable {α : Type}

private def EqualOn (f : α → Bool) (s : Links α) := ∀ e ∈ s, f e.1 = f e.2

private def applyColors (f : α → Bool) (s : Links α) := s.map (fun q => (f q.1, f q.2))

private theorem thread_arc (q : Port × α × α) (f : α → Bool) (s e : Links α)
    (k : ℕ) (h : depth q.1 s.length = some k) :
    let out := thread (s, e) q
    out.1.length = k ∧
    ∀ t, arc q.1 (f q.2.1, f q.2.2) (applyColors f s) t ∧ EqualOn f e ↔
      t = applyColors f out.1 ∧ EqualOn f out.2 := by
  obtain ⟨⟨i, j⟩, x, y⟩ := q
  cases i <;> cases j <;> rcases s with _ | ⟨⟨a, b⟩, t⟩ <;> simp [depth] at h <;> subst k <;>
    simp only [thread, arc, applyColors, EqualOn, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil, List.forall_mem_cons, List.cons.injEq, Prod.mk.injEq, true_and] <;> grind

private def Rail : Events → Bool → List Port → Bool → Prop
  | [], r, l, u => l = [] ∧ r = u
  | (_, b) :: a, r, (x, y) :: l, u =>
    ∃ q, (if b then r = x ∧ q = y else r = q ∧ x = y) ∧ Rail a q l u
  | _ :: _, _, [], _ => False

private theorem route_trace (qs : Contacts α) (a : Events) (f : α → Bool)
    (r u : Bool) (s e : Links α) (h : lengthCheck qs s.length = some 0)
    (he : qs.map Prod.fst = a.map Prod.fst) :
    Trace a (r, applyColors f s) (applyColors f (qs.map Prod.snd)) (u, []) ∧ EqualOn f e ↔
      Rail a r (applyColors f (qs.map Prod.snd)) u ∧ EqualOn f (qs.foldl thread (s, e)).2 := by
  induction qs generalizing a r s e with
  | nil =>
    simp only [lengthCheck, Option.some.injEq, List.length_eq_zero_iff] at h
    subst s
    simp only [List.map_nil, List.nil_eq, List.map_eq_nil_iff] at he
    subst a
    constructor
    · rintro ⟨ht, he⟩
      cases ht
      exact ⟨⟨rfl, rfl⟩, he⟩
    · rintro ⟨⟨_, rfl⟩, he⟩
      exact ⟨.nil _, he⟩
  | cons q qs ih =>
    obtain ⟨p, x, y⟩ := q
    rcases a with _ | ⟨⟨p', b⟩, a⟩
    · simp at he
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    rw [lengthCheck, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, hq⟩ := h
    let out := thread (s, e) (p, x, y)
    obtain ⟨hl, ha⟩ := thread_arc (p, x, y) f s e k hk
    have ih' (v : Bool) := ih a v out.1 out.2 (by rw [show out.1.length = k from hl]; exact hq) he
    change Trace ((p, b) :: a) (r, applyColors f s) ((f x, f y) :: applyColors f (qs.map Prod.snd))
      (u, []) ∧ _ ↔ Rail ((p, b) :: a) r ((f x, f y) :: applyColors f (qs.map Prod.snd)) u ∧ _
    rw [Rail]
    constructor
    · rintro ⟨ht, hf⟩
      cases ht with
      | @cons _ _ _ t _ _ _ _ _ h1 h2 =>
        obtain ⟨v, l⟩ := t
        obtain ⟨rfl, h3⟩ := (ha l).mp ⟨h1.1, hf⟩
        obtain ⟨h4, h5⟩ := (ih' v).mp ⟨h2, h3⟩
        exact ⟨⟨v, h1.2, h4⟩, h5⟩
    · rintro ⟨⟨v, hv, hr⟩, hf⟩
      obtain ⟨h1, h2⟩ := (ih' v).mpr ⟨hr, hf⟩
      obtain ⟨h3, h4⟩ := (ha _).mpr ⟨rfl, h2⟩
      exact ⟨.cons ⟨h3, hv⟩ h1, h4⟩

private theorem thread_color (f : α → Bool) (qs : Contacts α) (c : Bool)
    (hp : ∀ q ∈ qs, f q.2.1 = c ∧ f q.2.2 = !c)
    (s e : Links α) (hs : ∀ q ∈ s, f q.1 = c ∧ f q.2 = !c)
    (he : ∀ q ∈ e, f q.1 ≠ f q.2) :
    ∀ q ∈ (qs.foldl thread (s, e)).2, f q.1 ≠ f q.2 := by
  induction qs generalizing s e with
  | nil => exact he
  | cons q qs ih =>
    obtain ⟨⟨i, j⟩, x, y⟩ := q
    have hq := hp _ List.mem_cons_self
    have hk := ih (fun u hu => hp u (.tail _ hu))
    cases i <;> cases j <;> rcases s with _ | ⟨⟨a, b⟩, t⟩ <;>
      simp only [List.foldl_cons, thread] <;> apply hk
    all_goals simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true]
      at hs ⊢
    all_goals grind

end Routing

/-! ### Vertices and alternating polygon edges -/

private abbrev Label := ℕ × Bool × ℕ

private def lanes (q : Switch) (d : Bool) := if d then q.2 else q.1
private def ports (p : Program) (i : ℕ) (d : Bool) := lanes (p[i]?.getD ([], [])) d
private def lastTag (p : Program) (i : ℕ) (d : Bool) := 5 + 2 * (ports p i d).length

private def Fits (p : Program) (x : Label) : Prop :=
  x.1 < p.length ∧ x.2.2 ≤ lastTag p x.1 x.2.1

-- Around the polygon, tag 0 is the right end of a rail, tags 1 to 4 are the rungs,
-- tag 5 is the left end, and the remaining tags occur in pairs along the outside.
private def off (j : ℕ) := if j % 2 = 0 then j + 1 else j - 1
private def onTag (n j : ℕ) :=
  if j = 0 then n else if j = n then 0 else if j % 2 = 0 then j - 1 else j + 1

private def panel (p : Program) (b : Bool) (x : Label) : Label :=
  (x.1, x.2.1, if b then onTag (lastTag p x.1 x.2.1) x.2.2 else off x.2.2)

private def tint (x : Label) : Bool := x.2.1 ^^ decide (x.2.2 % 2 = 0)

private theorem panel_spec {p : Program} (b : Bool) (x : Label) (hx : Fits p x) :
    Fits p (panel p b x) ∧ panel p b (panel p b x) = x ∧
      tint (panel p b x) ≠ tint x ∧ panel p false x ≠ panel p true x := by
  obtain ⟨i, d, j⟩ := x
  cases b <;> cases d <;> simp only [Fits, lastTag, panel, Bool.false_eq_true,
    ↓reduceIte, off, Prod.mk.injEq, true_and, tint, Bool.false_bne, ne_eq,
    decide_eq_decide, onTag, Bool.true_bne, Bool.not_eq_eq_eq_not, Bool.not_not,
    ite_eq_left_iff] at hx ⊢ <;>
    split_ifs <;> first | contradiction | omega

private def baseLink (n : ℕ) (x : Label) : Label :=
  let i := x.1
  let d := x.2.1
  if x.2.2 = 0 then if i + 1 < n then (i + 1, d, 5) else (i, !d, 0)
  else if x.2.2 = 5 then if i = 0 then (0, !d, 5) else (i - 1, d, 0)
  else (i, !d, x.2.2)

private theorem base_spec {p : Program} (x : Label) (hx : Fits p x) (hk : x.2.2 ≤ 5) :
    Fits p (baseLink p.length x) ∧ (baseLink p.length x).2.2 ≤ 5 ∧
      baseLink p.length (baseLink p.length x) = x ∧ tint (baseLink p.length x) ≠ tint x := by
  obtain ⟨i, d, j⟩ := x
  change j ≤ 5 at hk
  have hi : i < p.length := hx.1
  by_cases hz : j = 0
  · subst j
    by_cases h : i + 1 < p.length
    · simp [baseLink, Fits, lastTag, tint, h]
    · simp [baseLink, Fits, lastTag, tint, h, hi]
  by_cases hf : j = 5
  · subst j
    by_cases h : i = 0
    · subst i; simp [baseLink, Fits, lastTag, tint, hi]
    · have ht : i - 1 + 1 = i := by omega
      simp [baseLink, Fits, lastTag, tint, h, ht, hi]
      omega
  simp [baseLink, Fits, lastTag, tint, hz, hf, hi, hk]
  omega

private def sockets (i : ℕ) (d : Bool) (as : List Port) : Contacts Label :=
  as.zipIdx.map fun q => (q.1, (i, d, 6 + 2 * q.2), (i, d, 7 + 2 * q.2))

private def sideSockets (p : Program) (d : Bool) : Contacts Label :=
  p.zipIdx.flatMap fun q => sockets q.2 d (lanes q.1 d)

private def InPage (p : Program) (d : Bool) (x : Label) :=
  Fits p x ∧ x.2.1 = d ∧ 6 ≤ x.2.2

private def terminals (p : Program) (d : Bool) := ends ((sideSockets p d).map Prod.snd)

private theorem mem_sockets {i : ℕ} {d : Bool} {as : List Port} {q : Port × Label × Label} :
    q ∈ sockets i d as ↔ ∃ k, as[k]? = some q.1 ∧ q.2.1 = (i, d, 6 + 2 * k) ∧
      q.2.2 = (i, d, 7 + 2 * k) := by
  rcases q with ⟨u, x, y⟩
  simp only [sockets, List.mem_map, List.mem_zipIdx_iff_getElem?, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v, k⟩, hv, rfl, rfl, rfl⟩
    exact ⟨k, hv, rfl, rfl⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    exact ⟨(u, k), hk, rfl, rfl, rfl⟩

private theorem mem_labels {p : Program} {d : Bool} {q : Port × Label × Label} :
    q ∈ sideSockets p d ↔ ∃ i k, i < p.length ∧ (ports p i d)[k]? = some q.1 ∧
      q.2.1 = (i, d, 6 + 2 * k) ∧ q.2.2 = (i, d, 7 + 2 * k) := by
  simp only [sideSockets, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, mem_sockets]
  constructor
  · rintro ⟨⟨a, i⟩, ha, k, hk, hx, hy⟩
    have hi := List.getElem?_eq_some_iff.mp ha
    exact ⟨i, k, hi.choose, by simpa [ports, ha] using hk, hx, hy⟩
  · rintro ⟨i, k, hi, hk, hx, hy⟩
    exact ⟨(p[i], i), List.getElem?_eq_getElem hi, k, by simpa [ports, hi] using hk, hx, hy⟩

private theorem mem_terminals {p : Program} {d : Bool} {x : Label} :
    x ∈ terminals p d ↔ InPage p d x := by
  simp only [terminals, ends, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨e, ⟨q, hq, rfl⟩, hx⟩
    obtain ⟨i, k, hi, hk, hy, hz⟩ := mem_labels.mp hq
    have hlt := (List.getElem?_eq_some_iff.mp hk).choose
    rcases hx with rfl|rfl <;> simp [InPage, Fits, lastTag, hy, hz, hi] <;> omega
  · obtain ⟨i, d', j⟩ := x
    rintro ⟨⟨hi, hj⟩, hd, hk⟩
    change d' = d at hd
    subst d'
    let k := (j - 6) / 2
    change j ≤ 5 + 2 * (ports p i d).length at hj
    change 6 ≤ j at hk
    have ht : k < (ports p i d).length := by unfold k; omega
    refine ⟨_, ⟨((ports p i d)[k], (i, d, 6 + 2 * k), (i, d, 7 + 2 * k)),
      mem_labels.mpr ⟨i, k, hi, List.getElem?_eq_getElem ht, rfl, rfl⟩, rfl⟩, ?_⟩
    simp [k]; omega

private def earlier (x y : Label) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.2 < y.2.2)

private theorem byIndex {α : Type} (l : List α) : l.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_zipIdx, Nat.zero_add]
  exact hij

private theorem ordered (p : Program) (d : Bool) : (terminals p d).Pairwise earlier := by
  simp only [terminals, ends, sideSockets, List.flatMap_map, List.flatMap_assoc, sockets]
  refine List.pairwise_flatMap.mpr ⟨fun a _ => ?_, (byIndex p).imp ?_⟩
  · refine List.pairwise_flatMap.mpr ⟨fun b _ => ?_, (byIndex _).imp ?_⟩
    · simp [earlier]
    · intro x y h r hr s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hs
      rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> right <;> exact ⟨rfl, by dsimp; omega⟩
  · intro x y h r hr s hs
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr hs
    obtain ⟨u, _, rfl|rfl⟩ := hr <;> obtain ⟨v, _, rfl|rfl⟩ := hs <;> exact Or.inl h

private theorem linked_mem {α : Type} {w : Links α} {x y : α} (h : Linked w x y) : y ∈ ends w := by
  rcases h with h|h <;> exact List.mem_flatMap.mpr ⟨_, h, by simp⟩

private def Balanced (p : Program) := ∀ d, lengthCheck (sideSockets p d) 0 = some 0

private def join (p : Program) (x y : Label) : Prop :=
  if x.2.2 ≤ 5 then baseLink p.length x = y
  else Linked (paired (sideSockets p x.2.1)) x y

private theorem join_spec {p : Program} (h : Balanced p) (x : Label) (hx : Fits p x) :
    ∃! y, join p x y := by
  unfold join
  split
  · exact ⟨_, rfl, fun _ e => e.symm⟩
  · rename_i hj
    have hp := paired_ends (h x.2.1)
    have hn : (terminals p x.2.1).Nodup :=
      (ordered _ _).imp fun a => by unfold earlier at a; rintro rfl; omega
    exact mate_exists (hp.nodup_iff.mpr hn) (hp.mem_iff.mpr
      (mem_terminals.mpr ⟨hx, rfl, by omega⟩))

private theorem join_symm {p : Program} (h : Balanced p) {x y : Label} (hx : Fits p x)
    (hj : join p x y) : Fits p y ∧ join p y x ∧ tint y ≠ tint x := by
  unfold join at hj ⊢
  split at hj
  · rename_i hk
    subst y
    obtain ⟨hy, hy', he, ht⟩ := base_spec x hx hk
    exact ⟨hy, by rw [ite_eq_left hy']; exact he, ht⟩
  · have hy : InPage p x.2.1 y := mem_terminals.mp
      ((paired_ends (h _)).mem_iff.mp (linked_mem hj))
    have hc : ∀ q ∈ paired (sideSockets p x.2.1), tint q.1 ≠ tint q.2 := by
      apply thread_color tint _ (!x.2.1) _ _ _ (by simp) (by simp)
      intro q hq
      obtain ⟨i, k, _, _, h₁, h₂⟩ := mem_labels.mp hq
      simp [h₁, h₂, tint, Nat.add_mod]
    refine ⟨hy.1, ?_, ?_⟩
    · rw [ite_eq_right (by have := hy.2.2; omega), hy.2.1]
      exact Or.symm hj
    · rcases hj with hj|hj
      · exact (hc _ hj).symm
      · exact hc _ hj

private abbrev Peg (p : Program) := {x // Fits p x}

private noncomputable def mate {p : Program} (h : Balanced p) (x : Peg p) : Peg p :=
  let e := (join_spec h x x.property).exists
  ⟨e.choose, (join_symm h x.property e.choose_spec).1⟩

private theorem mate_spec {p : Program} (h : Balanced p) (x : Peg p) :
    join p x (mate h x) := (join_spec h x x.property).exists.choose_spec

private theorem mate_iff {p : Program} (h : Balanced p) (x : Peg p) (y : Label) :
    join p x y ↔ (mate h x).val = y :=
  ⟨fun hy => (join_spec h x x.property).unique (mate_spec h x) hy,
    fun e => e ▸ mate_spec h x⟩

private def move {p : Program} (b : Bool) (x : Peg p) : Peg p :=
  ⟨panel p b x, (panel_spec b x x.property).1⟩

private noncomputable def layout {p : Program} (h : Balanced p) : Wiring (Peg p) where
  left := move false
  right := move true
  link := mate h
  color := fun x => tint x
  backL x := Subtype.ext (panel_spec false x x.property).2.1
  backR x := Subtype.ext (panel_spec true x x.property).2.1
  backF x := Subtype.ext ((mate_iff h (mate h x) x).mp
    (join_symm h x.property (mate_spec h x)).2.1)
  diff x e := (panel_spec false x x.property).2.2.2 (congrArg Subtype.val e)
  flipL x := (panel_spec false x x.property).2.2.1
  flipR x := (panel_spec true x x.property).2.2.1
  flipF x := (join_symm h x.property (mate_spec h x)).2.2

private def select {p : Program} (b : ℕ → Bool → Bool) (x : Peg p) : Peg p :=
  move (b x.val.1 x.val.2.1) x

private theorem select_back {p : Program} (b : ℕ → Bool → Bool) :
    Function.Involutive (select (p := p) b) :=
  fun x => Subtype.ext (panel_spec (b x.val.1 x.val.2.1) x x.property).2.1

private theorem select_chosen {p : Program} (h : Balanced p) (b : ℕ → Bool → Bool) :
    (layout h).Chosen (select b) := by
  intro x
  unfold select
  cases b x.val.1 x.val.2.1
  · exact .inl rfl
  · exact .inr rfl

private theorem uniform {p : Program} (h : Balanced p) {f : Peg p → Peg p}
    (hf : (layout h).Chosen f) (hi : Function.Involutive f) :
    ∃ b : ℕ → Bool → Bool, f = select b := by
  classical
  let b (x : Peg p) := decide (f x = move true x)
  have sel (x : Peg p) : f x = move (b x) x := by
    have hx : f x = move false x ∨ f x = move true x := hf x
    unfold b
    by_cases e : f x = move true x
    · simp [e]
    · simpa [e] using hx.resolve_right e
  have same (x : Peg p) (v : Bool) : b (move v x) = b x := by
    have hv (z : Peg p) : move v (move v z) = z := Subtype.ext (panel_spec v z z.property).2.1
    have aux (z : Peg p) (hz : b z = v) : b (move v z) = v := by
      have ef : f (move v z) = z := by rw [← hz, ← sel, hi z]
      have he := (sel (move v z)).symm.trans (ef.trans (hv z).symm)
      have neq (u : Peg p) (i j : Bool) (e : move i u = move j u) : i = j := by
        cases i <;> cases j
        · rfl
        · exact ((layout h).diff _ e).elim
        · exact ((layout h).diff _ e.symm).elim
        · rfl
      exact neq _ _ _ he
    by_cases e : b x = v
    · exact (aux x e).trans e.symm
    · have hn : b (move v x) ≠ v := fun hh => e (by simpa [hv] using aux _ hh)
      grind
  let g (i : ℕ) (d : Bool) := if hi : i < p.length then
    b ⟨(i, d, 0), hi, Nat.zero_le _⟩ else false
  refine ⟨g, funext fun x => (sel x).trans ?_⟩
  obtain ⟨⟨i, d, j⟩, hj⟩ := x
  change i < p.length ∧ j ≤ lastTag p i d at hj
  suffices he : b ⟨(i, d, j), hj⟩ = g i d by rw [he]; rfl
  induction j with
  | zero => simp [g, hj.1]
  | succ j ih =>
    have h' : Fits p (i, d, j) := ⟨hj.1, by dsimp; omega⟩
    let x : Peg p := ⟨(i, d, j), h'⟩
    let v := decide (j % 2 = 1)
    have hstep : move v x = ⟨(i, d, j + 1), hj⟩ := by
      apply Subtype.ext
      simp [move, panel, v, x, onTag, off]
      split_ifs <;> omega
    exact (congrArg b hstep.symm).trans ((same x v).trans (ih h'))

-- If both polygons make the same choice, two neighboring rungs form a proper component.
private theorem opposite {p : Program} (h : Balanced p) (b : ℕ → Bool → Bool)
    (hs : (layout h).Single (select b)) (i : ℕ) (hi : i < p.length) : b i true = !(b i false) := by
  classical
  by_contra hn
  have hb (d : Bool) : b i d = b i false := by
    cases d
    · rfl
    · cases ht : b i true <;> cases hf : b i false <;> simp_all
  let k := if b i false then 1 else 2
  let marked (x : Peg p) := x.val.1 = i ∧ (x.val.2.2 = k ∨ x.val.2.2 = k + 1)
  have small : 1 ≤ k ∧ k ≤ 2 := by unfold k; split <;> omega
  have link (x : Peg p) (hx : marked x) : marked ((layout h).link x) := by
    obtain ⟨⟨j, d, r⟩, hr⟩ := x
    change j = i ∧ (r = k ∨ r = k + 1) at hx
    let x : Peg p := ⟨(j, d, r), hr⟩
    have hlink : (mate h x).val = baseLink p.length x :=
      (mate_iff h x _).mp (by simp [join, x, show r ≤ 5 by omega])
    change (mate h x).val.1 = i ∧ ((mate h x).val.2.2 = k ∨ (mate h x).val.2.2 = k + 1)
    rw [hlink]
    simpa [x, baseLink, show r ≠ 0 by omega, show r ≠ 5 by omega] using hx
  have step (x : Peg p) (hx : marked x) : marked (select b x) := by
    obtain ⟨⟨j, d, r⟩, hr⟩ := x
    change j = i ∧ (r = k ∨ r = k + 1) at hx
    obtain ⟨rfl, hh⟩ := hx
    dsimp [marked, select, move, panel]
    rw [hb d]
    unfold k at hh ⊢
    cases hm : b j false <;> simp only [hm, Bool.false_eq_true, ↓reduceIte,
      Nat.reduceAdd] at hh <;> rcases hh with rfl|rfl <;>
      simp [off, onTag, lastTag] <;> omega
  have agree (g : Peg p → Peg p) (hg : Function.Involutive g)
      (hm : ∀ x, marked x → marked (g x)) (x : Peg p) : decide (marked x) = decide (marked (g x)) :=
    decide_eq_decide.mpr ⟨hm _, fun t => by simpa [hg x] using hm _ t⟩
  let x : Peg p := ⟨(i, false, k), hi, by simp [lastTag]; omega⟩
  let y : Peg p := ⟨(i, false, 0), hi, by simp⟩
  have e := hs (fun z => decide (marked z)) (agree _ (layout h).backF link)
    (agree _ (select_back b) step) x y
  have hm : marked x := ⟨rfl, .inl rfl⟩
  have hy : ¬marked y := by simp [marked, y]; omega
  simp [hm, hy] at e

private theorem page_ops (p : Program) (bs : List Bool) (hl : bs.length = p.length) (d : Bool) :
    (sideSockets p d).map Prod.fst = (page p bs d).map Prod.fst := by
  have sockets_ops (i) (as : List Port) : (sockets i d as).map Prod.fst = as := by
    simp only [sockets, List.map_map]
    exact List.zipIdx_map_fst 0 as
  suffices hh : ∀ n : ℕ,
      ((p.zipIdx n).flatMap fun q => sockets q.2 d (lanes q.1 d)).map Prod.fst =
        (page p bs d).map Prod.fst from hh 0
  induction p generalizing bs with
  | nil => simp [page]
  | cons q p ih =>
    rcases bs with _ | ⟨b, bs⟩
    · simp at hl
    intro n
    have hh := ih bs (by simpa using hl) (n + 1)
    rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, sockets_ops, hh]
    cases d <;> simp [page, lanes, events, Function.comp_def]

private theorem depth_ops {α : Type} (q : Contacts α) (a : Events)
    (he : q.map Prod.fst = a.map Prod.fst) (n : ℕ) : lengthCheck q n = depths a n := by
  induction q generalizing a n with
  | nil => simp at he; subst a; rfl
  | cons u q ih =>
    rcases a with _ | ⟨⟨v, b⟩, a⟩
    · simp at he
    simp only [List.map_cons, List.cons.injEq] at he
    rw [lengthCheck, depths, he.1, show lengthCheck q = depths a from funext (ih _ he.2)]

private theorem balanced_of_run {p : Program} (hp : ([], []) ∈ run p ([], [])) : Balanced p := by
  obtain ⟨bs, hl, hu, hd⟩ := (run_iff p _ _).mp hp
  intro d
  rw [depth_ops _ _ (page_ops p bs hl d)]
  cases d
  · exact depths_of_demands hu
  · exact depths_of_demands hd

private def blockColors (p : Program) (f : Label → Bool) (d : Bool) : List Port :=
  applyColors f ((sideSockets p d).map Prod.snd)

private theorem trace_iff {p : Program} (h : Balanced p) (bs : List Bool)
    (hl : bs.length = p.length) (d : Bool) (f : Label → Bool) (r u : Bool) :
    Trace (page p bs d) (r, []) (blockColors p f d) (u, []) ↔
      Rail (page p bs d) r (blockColors p f d) u ∧ EqualOn f (paired (sideSockets p d)) := by
  have ht := route_trace _ _ f r u [] [] (h d) (page_ops p bs hl d)
  exact (and_iff_left (show EqualOn f [] by simp [EqualOn])).symm.trans ht

private theorem assign_colors {α : Type} (qs : Links α) (l : List Port)
    (hn : (ends qs).Nodup) (hl : l.length = qs.length) : ∃ f : α → Bool, applyColors f qs = l := by
  classical
  induction qs generalizing l with
  | nil => exact ⟨fun _ => false, (List.length_eq_zero_iff.mp hl).symm⟩
  | cons q qs ih =>
    obtain ⟨x, y⟩ := q
    rcases l with _ | ⟨⟨a, b⟩, l⟩
    · simp at hl
    change (x :: y :: ends qs).Nodup at hn
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨hne, hx⟩, hy, hn⟩ := hn
    obtain ⟨g, rfl⟩ := ih l hn (by simpa using hl)
    let f := fun z => if z = x then a else if z = y then b else g z
    refine ⟨f, ?_⟩
    have hh (z : α) (hz : z ∈ ends qs) : f z = g z := by
      have h1 : z ≠ x := by rintro rfl; contradiction
      have h2 : z ≠ y := by rintro rfl; contradiction
      simp [f, h1, h2]
    have hm : applyColors f qs = applyColors g qs := List.map_congr_left fun q hq =>
      Prod.ext (hh _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩))
        (hh _ (List.mem_flatMap.mpr ⟨q, hq, by simp⟩))
    change (f x, f y) :: applyColors f qs = _
    rw [hm]
    simp [f, Ne.symm hne]

private theorem rail_append (a b : Events) (r t : Bool) (l k : List Port)
    (hl : l.length = a.length) :
    Rail (a ++ b) r (l ++ k) t ↔ ∃ s, Rail a r l s ∧ Rail b s k t := by
  induction a generalizing l r with
  | nil => simp at hl; subst l; simp [Rail]
  | cons e a ih =>
    rcases l with _ | ⟨⟨x, y⟩, l⟩
    · simp at hl
    simp only [List.length_cons, Nat.succ.injEq] at hl
    simp only [List.cons_append, Rail, ih _ l hl]
    grind

private def block (i : ℕ) (d : Bool) (f : Label → Bool) (q : Switch) (b r t : Bool) :=
  Rail (events (lanes q d) (b ^^ d)) r (applyColors f ((sockets i d (lanes q d)).map Prod.snd)) t

private def sequence (p : Program) (bs : List Bool) (d : Bool) (f : Label → Bool)
    (i : ℕ) (r t : Bool) : Prop :=
  ∃ c : ℕ → Bool, c i = r ∧ c (i + p.length) = t ∧
    ∀ j (hj : j < p.length), block (i + j) d f p[j] (bs[j]?.getD false) (c (i + j)) (c (i + j + 1))

private theorem rail_blocks (p : Program) (bs : List Bool) (d : Bool) (f : Label → Bool)
    (hl : bs.length = p.length) (r t : Bool) (n : ℕ) :
    Rail (page p bs d) r (applyColors f
      (((p.zipIdx n).flatMap fun q => sockets q.2 d (lanes q.1 d)).map Prod.snd)) t ↔
        sequence p bs d f n r t := by
  induction p generalizing n r bs with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at hl
    subst bs
    simp only [sequence, page, List.zip_nil_left, List.flatMap_nil, List.zipIdx_nil,
      List.map_nil, applyColors, Rail, List.length_nil, Nat.add_zero]
    exact ⟨fun h => ⟨fun _ => r, rfl, h.2, by simp⟩,
      fun ⟨c, hc, ht, _⟩ => ⟨trivial, hc.symm.trans ht⟩⟩
  | cons q p ih =>
    rcases bs with _ | ⟨b, bs⟩
    · simp at hl
    simp only [List.length_cons, Nat.succ.injEq] at hl
    have he : page (q :: p) (b :: bs) d = events (lanes q d) (b ^^ d) ++ page p bs d := by
      cases d <;> simp [page, lanes]
    rw [he, List.zipIdx_cons, List.flatMap_cons, List.map_append]
    have happ (x y : Links Label) : applyColors f (x ++ y) = applyColors f x ++ applyColors f y :=
      List.map_append
    rw [happ, rail_append _ _ _ _ _ _ (by simp [applyColors, sockets, events])]
    simp only [ih _ hl]
    change (∃ s, block n d f q b r s ∧ sequence p bs d f (n + 1) s t) ↔ _
    constructor
    · rintro ⟨s, hb, c, hc, ht, ha⟩
      let v (j : ℕ) := if j = n then r else c j
      refine ⟨v, by simp [v], ?_, ?_⟩
      · simpa [v, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ht
      · rintro (_|j) hj
        · simpa [v, hc] using hb
        · have h := ha j (by simpa using hj)
          simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
          have e : n + (j + 1) = n + 1 + j := by omega
          simpa [v, e, show n + 1 + j ≠ n by omega, show n + 1 + j + 1 ≠ n by omega] using h
    · rintro ⟨c, hc, ht, ha⟩
      refine ⟨c (n + 1), ?_, c, rfl, ?_, ?_⟩
      · have h := ha 0 (by simp)
        change block (n + 0) d f q (some b |>.getD false) (c (n + 0)) (c (n + 0 + 1)) at h
        simpa [hc] using h
      · rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at ht
        exact ht
      · intro j hj
        have hj' := ha (j + 1) (by simpa using hj)
        simpa only [List.getElem_cons_succ, List.getElem?_cons_succ,
          show n + (j + 1) = n + 1 + j by omega] using hj'

private def strand (f : ℕ → Bool) (b : Bool) (n : ℕ) (r t : Bool) : Prop :=
  if b then
    (if n = 0 then r = t else r = f 6 ∧ f (5 + 2 * n) = t) ∧
      ∀ k, k + 1 < n → f (7 + 2 * k) = f (8 + 2 * k)
  else r = t ∧ ∀ k, k < n → f (6 + 2 * k) = f (7 + 2 * k)

private theorem rail_strand (i : ℕ) (d : Bool) (g : Label → Bool) (b r t : Bool) (a : List Port) :
    Rail (events a b) r (applyColors g ((sockets i d a).map Prod.snd)) t ↔
      strand (fun j => g (i, d, j)) b a.length r t := by
  let f (j : ℕ) := g (i, d, j)
  suffices he : ∀ n : ℕ, ∀ u : Bool,
      Rail (events a b) u ((a.zipIdx n).map (fun q => (f (6 + 2 * q.2), f (7 + 2 * q.2)))) t ↔
        strand (fun j => f (j + 2 * n)) b a.length u t by
    simpa [applyColors, sockets, Function.comp_def, f] using he 0 r
  induction a with
  | nil => intro n u; cases b <;> simp [events, Rail, strand]
  | cons p a ih =>
    intro n u
    rw [show events (p :: a) b = (p, b) :: events a b from rfl, List.zipIdx_cons,
      List.map_cons, Rail]
    simp only [ih, strand, List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
    have e (x k : ℕ) : x + 2 * k + 2 * (n + 1) = x + 2 * (k + 1) + 2 * n := by omega
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, e]
      constructor
      · rintro ⟨v, ⟨rfl, hxy⟩, rfl, he⟩
        refine ⟨rfl, ?_⟩
        rintro (_|k) hk
        · exact hxy
        · exact he k (by omega)
      · rintro ⟨rfl, h⟩
        exact ⟨_, ⟨rfl, h 0 (by omega)⟩, rfl, fun k hk => h (k + 1) (by omega)⟩
    · simp only [↓reduceIte, e]
      by_cases h : a.length = 0
      · simp [h]
      simp only [h, ↓reduceIte, show 6 + 2 * (n + 1) = 8 + 2 * n by omega]
      constructor
      · rintro ⟨v, ⟨hu, rfl⟩, ⟨hv, ht⟩, he⟩
        refine ⟨⟨hu, ht⟩, ?_⟩
        rintro (_|k) hk
        · exact hv
        · exact he k (by omega)
      · rintro ⟨⟨hu, ht⟩, he⟩
        exact ⟨_, ⟨hu, rfl⟩, ⟨he 0 (by omega), ht⟩, fun k hk => he (k + 1) (by omega)⟩

-- The four rungs connect the endpoints on the inactive side; its contacts are bypassed.
private def planeEquations (b : Bool) (f : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ j, j ≤ 5 + 2 * n → f j = f (if b then onTag (5 + 2 * n) j else off j)

private theorem flat_plane (f : ℕ → Bool) (n : ℕ) :
    planeEquations false f n ↔ f 0 = f 1 ∧ f 2 = f 3 ∧ f 4 = f 5 ∧
      ∀ k, k < n → f (6 + 2 * k) = f (7 + 2 * k) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega), h 2 (by omega), h 4 (by omega), fun k hk => ?_⟩
    have he := h (6 + 2 * k) (by omega)
    simpa [off, Nat.add_mod, show 6 + 2 * k + 1 = 7 + 2 * k by omega] using he
  · rintro ⟨h0, h2, h4, h⟩ j hj
    simp only [Bool.false_eq_true, ↓reduceIte, off]
    by_cases hs : j < 6
    · interval_cases j <;> simp [h0, h2, h4]
    let k := (j - 6) / 2
    have he := h k (by unfold k; omega)
    split
    · rw [show j + 1 = 7 + 2 * k by unfold k; omega, show j = 6 + 2 * k by unfold k; omega]
      exact he
    · rw [show j - 1 = 6 + 2 * k by unfold k; omega, show j = 7 + 2 * k by unfold k; omega]
      exact he.symm

private theorem tapping_plane (f : ℕ → Bool) (n : ℕ) :
    planeEquations true f n ↔ f 1 = f 2 ∧ f 3 = f 4 ∧ strand f true n (f 5) (f 0) := by
  simp only [strand, ↓reduceIte]
  constructor
  · intro h
    have hsucc (j : ℕ) (hj : j < 5 + 2 * n) (ho : j % 2 = 1) : f j = f (j + 1) := by
      simpa [onTag, show j ≠ 0 by omega, show j ≠ 5 + 2 * n by omega, ho] using h j hj.le
    refine ⟨hsucc 1 (by omega) rfl, hsucc 3 (by omega) rfl, ?_, fun k hk => ?_⟩
    · have h0 : f 0 = f (5 + 2 * n) := h 0 (by omega)
      split
      · subst n; exact h0.symm
      · exact ⟨hsucc 5 (by omega) rfl, h0.symm⟩
    · rw [show 8 + 2 * k = 7 + 2 * k + 1 by omega]
      exact hsucc _ (by omega) (by omega)
  · rintro ⟨h1, h3, h5, h⟩ j hj
    have hh : f 0 = f (5 + 2 * n) := by split at h5 <;> grind
    have hsucc (k : ℕ) (hk : k < 5 + 2 * n) (ho : k % 2 = 1) : f k = f (k + 1) := by
      by_cases hs : k < 6
      · interval_cases k <;> try contradiction
        · exact h1
        · exact h3
        · split at h5
          · omega
          · exact h5.1
      have he := h ((k - 7) / 2) (by omega)
      rwa [show 7 + 2 * ((k - 7) / 2) = k by omega,
        show 8 + 2 * ((k - 7) / 2) = k + 1 by omega] at he
    simp only [↓reduceIte, onTag]
    split_ifs with hzero hlast hpar
    · subst j; exact hh
    · rw [hlast]; exact hh.symm
    · exact (hsucc (j - 1) (by omega) (by omega) |>.trans
        (by rw [Nat.sub_add_cancel (by omega)])).symm
    · exact hsucc j (by omega) (by omega)

private theorem rung_iff (f g : ℕ → Bool) (m n : ℕ) (h : ∀ j, 1 ≤ j → j ≤ 4 → f j = g j) :
    planeEquations true f m ∧ planeEquations false g n ↔
      strand f true m (f 5) (f 0) ∧ strand g false n (g 5) (g 0) ∧
        ∀ j, 1 ≤ j → j ≤ 4 → f j = g 5 := by
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  rw [tapping_plane, flat_plane, show strand g false n (g 5) (g 0) = _ from strand.eq_def ..]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨⟨ha, hb, hf⟩, hc, hd, he, hg⟩
    exact ⟨hf, ⟨by grind, hg⟩, fun j hj hk => by interval_cases j <;> grind⟩
  · rintro ⟨hf, ⟨hg, hg'⟩, hr⟩
    have hr1 := hr 1 (by decide) (by decide)
    have hr2 := hr 2 (by decide) (by decide)
    have hr3 := hr 3 (by decide) (by decide)
    have hr4 := hr 4 (by decide) (by decide)
    exact ⟨⟨by grind, by grind, hf⟩, by grind, by grind, by grind, hg'⟩

private def Tied (p : Program) (b : ℕ → Bool) (f : Label → Bool) :=
  (∀ x y, Fits p x → join p x y → f x = f y) ∧
  (∀ x, Fits p x → f x = f (panel p (b x.1 ^^ x.2.1) x))

private def Shared (p : Program) (f : Label → Bool) :=
  ∀ d, EqualOn f (paired (sideSockets p d))

private def LineUp (p : Program) (f : Label → Bool) (z : Bool → ℕ → Bool) :=
  ∀ i, i < p.length → ∀ d, f (i, d, 5) = z d i ∧ f (i, d, 0) = z d (i + 1)

private def Carries (p : Program) (b : ℕ → Bool) (f : Label → Bool) (z : Bool → ℕ → Bool) :=
  ∀ i, i < p.length → ∀ d, strand (fun j => f (i, d, j)) (b i ^^ d) (ports p i d).length
    (z d i) (z d (i + 1))

private theorem peg_small (p : Program) {i : ℕ} (hi : i < p.length) (d : Bool) (j : ℕ)
    (h : j ≤ 5) : Fits p (i, d, j) := ⟨hi, h.trans (Nat.le_add_right _ _)⟩

private theorem tied_shared {p : Program} (h : Balanced p) {b : ℕ → Bool} {f : Label → Bool}
    (ht : Tied p b f) : Shared p f := by
  intro d e he
  have he' : InPage p d e.1 := mem_terminals.mp ((paired_ends (h d)).mem_iff.mp
    (List.mem_flatMap.mpr ⟨e, he, by simp⟩))
  apply ht.1 _ _ he'.1
  rw [join, ite_eq_right (by have := he'.2.2; omega), he'.2.1]
  exact Or.inl he

private theorem plane_iff {p : Program} {b : ℕ → Bool} {f : Label → Bool}
    {z : Bool → ℕ → Bool} (hl : LineUp p f z)
    (hr : ∀ i, i < p.length → ∀ j, 1 ≤ j → j ≤ 4 → f (i, false, j) = f (i, true, j)) :
    (∀ x : Label, Fits p x → f x = f (panel p (b x.1 ^^ x.2.1) x)) ↔
      Carries p b f z ∧ ∀ i, i < p.length → ∀ d j, 1 ≤ j → j ≤ 4 → f (i, d, j) = z (b i) i := by
  have aux (i : ℕ) (hi : i < p.length) :
      (∀ d, planeEquations (b i ^^ d) (fun j => f (i, d, j)) (ports p i d).length) ↔
      (∀ d, strand (fun j => f (i, d, j)) (b i ^^ d) (ports p i d).length (z d i) (z d (i + 1))) ∧
      ∀ d j, 1 ≤ j → j ≤ 4 → f (i, d, j) = z (b i) i := by
    simp only [Bool.forall_bool, ← (hl i hi _).1, ← (hl i hi _).2]
    cases hi' : b i
    · have hh := rung_iff (fun j => f (i, true, j)) (fun j => f (i, false, j))
        (ports p i true).length (ports p i false).length (fun j a c => (hr i hi j a c).symm)
      simp only [Bool.false_xor]
      rw [and_comm, hh]
      have hk := hr i hi
      grind
    · have hh := rung_iff (fun j => f (i, false, j)) (fun j => f (i, true, j))
        (ports p i false).length (ports p i true).length (hr i hi)
      simp only [Bool.true_xor, Bool.not_false, Bool.not_true]
      rw [hh]
      have hk := hr i hi
      grind
  constructor
  · intro hs
    have hh (i) (hi : i < p.length) := (aux i hi).mp (fun d j hj => hs (i, d, j) ⟨hi, hj⟩)
    exact ⟨fun i hi => (hh i hi).1, fun i hi => (hh i hi).2⟩
  · rintro ⟨hs, hg⟩ ⟨i, d, j⟩ ⟨hi, hj⟩
    exact (aux i hi).mpr ⟨hs i hi, hg i hi⟩ d j hj

private def tape (bs : List Bool) (i : ℕ) := bs[i]?.getD false

private theorem rail_iff {p : Program} {bs : List Bool} (hl : bs.length = p.length)
    (d : Bool) (f : Label → Bool) (r t : Bool) :
    Rail (page p bs d) r (blockColors p f d) t ↔
      ∃ z : ℕ → Bool, z 0 = r ∧ z p.length = t ∧ ∀ i, i < p.length →
        strand (fun j => f (i, d, j)) (tape bs i ^^ d) (ports p i d).length (z i) (z (i + 1)) := by
  refine (rail_blocks p bs d f hl r t 0).trans ?_
  simp only [sequence, Nat.zero_add, block, rail_strand, tape]
  exact exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun hi => by simp [ports, hi]

private theorem strand_dark (f : ℕ → Bool) (n : ℕ) (b r : Bool)
    (h : strand f b n false r) (hz : ∀ j, 6 ≤ j → j ≤ 5 + 2 * n → f j = false) : r = false := by
  cases b
  · exact h.1.symm
  · have hh := h.1
    split at hh
    · exact hh.symm
    · exact hh.2.symm.trans (hz _ (by omega) le_rfl)

private theorem link_boundary {p : Program} {f : Label → Bool} {b : ℕ → Bool}
    (ht : Tied p b f) (i : ℕ) (hi : i < p.length) (d : Bool) (j : ℕ) (hj : j ≤ 5) :
    f (i, d, j) = f (baseLink p.length (i, d, j)) :=
  ht.1 _ _ (peg_small p hi d j hj) (by simp [join, hj])

private theorem close_of_accept {p : Program} (h : Balanced p) {bs : List Bool}
    (hl : bs.length = p.length) (ha : ∀ d, demands (page p bs d) [] = some [])
    {f : Label → Bool} (ht : Tied p (tape bs) f) (h0 : f (0, false, 5) = false) :
    ∀ x, Fits p x → f x = false := by
  let z := fun d i => if i = 0 then false else f (i - 1, d, 0)
  have hL : LineUp p f z := by
    intro i hi d
    refine ⟨?_, by simp [z]⟩
    by_cases hi' : i = 0
    · subst i
      have he := link_boundary ht 0 hi false 5 (by decide)
      cases d
      · exact h0
      · exact he.symm.trans h0
    · simpa [z, baseLink, hi'] using link_boundary ht i hi d 5 (by decide)
  have hr (i) (hi : i < p.length) (j) (hj : 1 ≤ j) (hk : j ≤ 4) :
      f (i, false, j) = f (i, true, j) := by
    simpa [baseLink, show j ≠ 0 by omega, show j ≠ 5 by omega] using
      link_boundary ht i hi false j (by omega)
  obtain ⟨hs, hg⟩ := (plane_iff (b := tape bs) hL hr).mp ht.2
  have hz (d) : ∀ x, InPage p d x → f x = false := by
    have htrace := (trace_iff h bs hl d f false (z d p.length)).mpr
      ⟨(rail_iff hl d f _ _).mpr ⟨z d, by simp [z], rfl, fun i hi => hs i hi d⟩,
        tied_shared h ht d⟩
    have hzero := (rigid_of_accept (ha d) _ _ htrace).2
    intro x hx
    obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp (mem_terminals.mpr hx)
    have he := hzero _ (List.mem_map_of_mem (f := fun q => (f q.1, f q.2)) hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl
    · exact (Prod.mk.inj he).1
    · exact (Prod.mk.inj he).2
  have hstream (d) (i : ℕ) (hi : i ≤ p.length) : z d i = false := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have hsi := hs i hi d
      rw [ih (by omega)] at hsi
      exact strand_dark _ _ _ _ hsi (fun j hj hk => hz d (i, d, j) ⟨⟨hi, hk⟩, rfl, hj⟩)
  rintro ⟨i, d, j⟩ ⟨hi, hj⟩
  change i < p.length at hi
  by_cases h6 : 6 ≤ j
  · exact hz d _ ⟨⟨hi, hj⟩, rfl, h6⟩
  by_cases h5 : j = 5
  · subst j; exact (hL i hi d).1.trans (hstream _ i hi.le)
  by_cases h1 : j = 0
  · subst j; exact (hL i hi d).2.trans (hstream _ _ hi)
  exact (hg i hi d j (by omega) (by omega)).trans (hstream _ i hi.le)

private theorem trace_length {a : Events} {s t : Boundary} {l : List Port} (h : Trace a s l t) :
    l.length = a.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private def Paint (p : Program) (bs : List Bool) (d : Bool) (f : Label → Bool) (z : ℕ → Bool) :=
  z 0 = false ∧ z p.length = false ∧ EqualOn f (paired (sideSockets p d)) ∧
    ∀ i, i < p.length → strand (fun j => f (i, d, j)) (tape bs i ^^ d) (ports p i d).length
      (z i) (z (i + 1))

private theorem paint_of_reject {p : Program} (h : Balanced p) {bs : List Bool}
    (hl : bs.length = p.length) (d : Bool) (ha : demands (page p bs d) [] ≠ some []) :
    ∃ f z, Paint p bs d f z ∧ ∃ x, InPage p d x ∧ f x ≠ false := by
  have hq := page_ops p bs hl d
  have hd := (depth_ops _ _ hq 0).symm.trans (h d)
  obtain ⟨l, ht, hn⟩ := isolated_of_reject hd ha
  have hl' : l.length = ((sideSockets p d).map Prod.snd).length := by
    have he := congrArg List.length hq
    simpa using (trace_length ht).trans (by simpa using he.symm : (page p bs d).length =
      (sideSockets p d).length)
  have hn' : (terminals p d).Nodup := (ordered _ _).imp fun a => by
    unfold earlier at a; rintro rfl; omega
  obtain ⟨f, rfl⟩ := assign_colors _ _ hn' hl'
  obtain ⟨hr, hf⟩ := (trace_iff h bs hl d f false false).mp ht
  obtain ⟨z, h0, h1, hz⟩ := (rail_iff hl d f _ _).mp hr
  refine ⟨f, z, ⟨h0, h1, hf, hz⟩, ?_⟩
  by_contra! hc
  apply hn
  intro u hu
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
  exact Prod.ext (hc _ (mem_terminals.mp (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)))
    (hc _ (mem_terminals.mp (List.mem_flatMap.mpr ⟨q, hq, by simp⟩)))

private theorem blank_paint (p : Program) (bs : List Bool) (d : Bool) :
    Paint p bs d (fun _ => false) (fun _ => false) := by
  refine ⟨rfl, rfl, fun _ _ => rfl, fun i hi => ?_⟩
  simp [strand]

private def splice (b : ℕ → Bool) (g : Bool → Label → Bool) (z : Bool → ℕ → Bool)
    (x : Label) : Bool :=
  if x.2.2 = 0 then z x.2.1 (x.1 + 1)
  else if x.2.2 = 5 then z x.2.1 x.1
  else if x.2.2 ≤ 4 then z (b x.1) x.1 else g x.2.1 x

private theorem splice_slot (b : ℕ → Bool) (g : Bool → Label → Bool) (z : Bool → ℕ → Bool)
    (x : Label) (hx : 6 ≤ x.2.2) : splice b g z x = g x.2.1 x := by
  simp [splice, show x.2.2 ≠ 0 by omega, show x.2.2 ≠ 5 by omega, show ¬x.2.2 ≤ 4 by omega]

private theorem splice_tied {p : Program} (h : Balanced p) (bs : List Bool)
    (g : Bool → Label → Bool) (z : Bool → ℕ → Bool) (hp : ∀ d, Paint p bs d (g d) (z d)) :
    Tied p (tape bs) (splice (tape bs) g z) := by
  let f := splice (tape bs) g z
  have hl : LineUp p f z := fun i _ d => by simp [f, splice]
  have hr (i) (_ : i < p.length) (d : Bool) (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ 4) :
      f (i, d, j) = z (tape bs i) i := by
    simp [f, splice, show j ≠ 0 by omega, show j ≠ 5 by omega, hk]
  constructor
  · rintro ⟨i, d, j⟩ y hx hj
    change i < p.length ∧ j ≤ lastTag p i d at hx
    unfold join at hj
    split at hj
    · rename_i hk
      change j ≤ 5 at hk
      subst y
      by_cases h0 : j = 0
      · subst j
        by_cases hi : i + 1 < p.length
        · simp [splice, baseLink, hi]
        · simp [splice, baseLink, show i + 1 = p.length by omega, (hp d).2.1, (hp (!d)).2.1]
      by_cases h5 : j = 5
      · subst j
        by_cases hi : i = 0
        · simp [splice, baseLink, hi, (hp d).1, (hp (!d)).1]
        · simp [splice, baseLink, hi, show i - 1 + 1 = i by omega]
      · simp [baseLink, h0, h5, splice, show j ≤ 4 by omega]
    · rename_i hk
      have hy : InPage p d y := mem_terminals.mp ((paired_ends (h d)).mem_iff.mp (linked_mem hj))
      rw [splice_slot _ _ _ y hy.2.2, hy.2.1, splice_slot _ _ _ _ (Nat.lt_of_not_ge hk)]
      rcases hj with hj|hj
      · exact (hp d).2.2.1 _ hj
      · exact ((hp d).2.2.1 _ hj).symm
  · apply (plane_iff hl (fun i hi j hj hk =>
      (hr i hi false j hj hk).trans (hr i hi true j hj hk).symm)).mpr
    refine ⟨?_, hr⟩
    intro i hi d
    have hh := (hp d).2.2.2 i hi
    have he (j : ℕ) (hj : 6 ≤ j) : f (i, d, j) = g d (i, d, j) := splice_slot _ _ _ _ hj
    by_cases hb : (tape bs i ^^ d) = true
    · by_cases hn : (ports p i d).length = 0
      · simp only [strand, hb, ↓reduceIte, hn, not_lt_zero, IsEmpty.forall_iff,
        implies_true, and_true] at hh ⊢; exact hh
      simp only [strand, hb, hn, ↓reduceIte] at hh ⊢
      exact ⟨⟨by rw [he _ (by omega)]; exact hh.1.1, by rw [he _ (by omega)]; exact hh.1.2⟩,
        fun k hk => by rw [he _ (by omega), he _ (by omega)]; exact hh.2 k hk⟩
    · simp only [strand, hb] at hh ⊢
      exact ⟨hh.1, fun k hk => by rw [he _ (by omega), he _ (by omega)]; exact hh.2 k hk⟩

private theorem single_of_run {p : Program} (h : Balanced p) (hp : 0 < p.length)
    (ha : ([], []) ∈ run p ([], [])) :
    ∃ f, (layout h).Chosen f ∧ Function.Involutive f ∧ (layout h).Single f := by
  classical
  obtain ⟨bs, hl, ht, hb⟩ := (run_iff _ _ _).mp ha
  let b := fun i d => tape bs i ^^ d
  refine ⟨select b, select_chosen h b, select_back b, ?_⟩
  intro c h1 h2
  let start : Peg p := ⟨(0, false, 5), peg_small p hp _ _ le_rfl⟩
  let f := fun x => if hx : Fits p x then decide (c ⟨x, hx⟩ ≠ c start) else false
  have he (x : Peg p) : f x = decide (c x ≠ c start) := by simp [f, x.property]
  have hs : Tied p (tape bs) f := by
    constructor
    · intro x y hx hj
      let u : Peg p := ⟨x, hx⟩
      rw [← (mate_iff h u y).mp hj]
      exact (he u).trans ((by rw [h1 u]; rfl : decide (c u ≠ c start) =
        decide (c (mate h u) ≠ c start)).trans (he _).symm)
    · intro x hx
      let u : Peg p := ⟨x, hx⟩
      exact (he u).trans ((by rw [h2 u] : decide (c u ≠ c start) =
        decide (c (select b u) ≠ c start)).trans (he _).symm)
  have hzero : f (0, false, 5) = false := (he start).trans (by simp)
  have hall (u : Peg p) : c u = c start := by
    have hu := close_of_accept h hl (fun d => by cases d <;> assumption) hs hzero u u.property
    rw [he] at hu
    simpa using hu
  exact fun x y => (hall x).trans (hall y).symm

private theorem run_of_single {p : Program} (h : Balanced p) (hp : 0 < p.length)
    {f : Peg p → Peg p} (hc : (layout h).Chosen f) (hi : Function.Involutive f)
    (hs : (layout h).Single f) : ([], []) ∈ run p ([], []) := by
  classical
  obtain ⟨b, rfl⟩ := uniform h hc hi
  let bs := (List.range p.length).map fun i => b i false
  have hl : bs.length = p.length := by simp [bs]
  have hb (i) (hi : i < p.length) (d : Bool) : b i d = (tape bs i ^^ d) := by
    cases d
    · simp [tape, bs, hi]
    · simp [tape, bs, hi, opposite h b hs i hi]
  have accept (d : Bool) : demands (page p bs d) [] = some [] := by
    by_contra hn
    obtain ⟨u, v, hp', x, hx, hx'⟩ := paint_of_reject h hl d hn
    let g := fun a => if a = d then u else fun _ => false
    let z := fun a => if a = d then v else fun _ => false
    have he (a) : Paint p bs a (g a) (z a) := by
      unfold g z
      split
      · subst a; exact hp'
      · exact blank_paint _ _ _
    let c := splice (tape bs) g z
    have ht : Tied p (tape bs) c := splice_tied h bs g z he
    have hm (y : Peg p) : c y = c (select b y) := by
      change c y = c (panel p (b y.val.1 y.val.2.1) y)
      rw [hb _ y.property.1]
      exact ht.2 _ y.property
    let start : Peg p := ⟨(0, d, 5), peg_small p hp _ _ le_rfl⟩
    have hcl := hs (fun y => c y) (fun y => ht.1 _ _ y.property (mate_spec h y)) hm
      ⟨x, hx.1⟩ start
    have hstart : c start = false := (he d).1
    change c x = c start at hcl
    rw [hstart] at hcl
    apply hx'
    simpa [c, splice_slot _ _ _ x hx.2.2, hx.2.1, g] using hcl
  exact (run_iff _ _ _).mpr ⟨bs, hl, accept false, accept true⟩

private theorem graph_correct {p : Program} (h : Balanced p) (hp : 0 < p.length)
    [Fintype (Peg p)] [DecidableEq (Peg p)] :
    (layout h).graph.IsHamiltonian ↔ ([], []) ∈ run p ([], []) := by
  have : Nonempty (Peg p) := ⟨⟨(0, false, 5), peg_small p hp _ _ le_rfl⟩⟩
  constructor
  · intro hh
    have hn : 3 ≤ Fintype.card (Wiring.Point (Peg p)) := by
      change 3 ≤ Fintype.card (Peg p × Fin 5)
      rw [Fintype.card_prod, Fintype.card_fin]
      have := Fintype.card_pos (α := Peg p)
      omega
    obtain ⟨f, hf, hi, hs⟩ := (layout h).contract hh hn
    exact run_of_single h hp hf hi hs
  · intro ha
    obtain ⟨f, hf, hi, hs⟩ := single_of_run h hp ha
    exact (layout h).expand f hf hi hs

/-! ### Encoding a switch graph -/

-- Each new contact contributes one pair. Underflow discards at least that pair, and an
-- unmatched opening leaves a pair off the output. Thus equality detects balance.
private theorem count_pairs {α : Type} (q : Contacts α) (s e : Links α) :
    let n := (q.foldl thread (s, e)).2.length
    n ≤ s.length + e.length + q.length ∧
      (n = s.length + e.length + q.length → lengthCheck q s.length = some 0) := by
  induction q generalizing s e with
  | nil => simp [lengthCheck]
  | cons u q ih =>
    obtain ⟨⟨i, j⟩, x, y⟩ := u
    obtain ⟨hl, hh⟩ := ih (thread (s, e) ((i, j), x, y)).1 (thread (s, e) ((i, j), x, y)).2
    cases i <;> cases j <;> rcases s with _ | ⟨⟨a, b⟩, t⟩ <;>
      simp only [List.foldl_cons, thread, List.length_cons, List.length_nil, lengthCheck,
        depth, Option.bind_some, Option.bind_none] at hl hh ⊢
    all_goals refine ⟨by omega, fun h => ?_⟩
    all_goals first | exact hh (by omega) | exfalso; omega

private theorem balance_check {α : Type} (q : Contacts α) :
    (paired q).length = q.length ↔ lengthCheck q 0 = some 0 := by
  constructor
  · simpa [paired] using (count_pairs q [] []).2
  · intro h
    have he := (paired_ends h).length_eq
    have ends_length (l : Links α) : (ends l).length = l.length * 2 := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        change (a.1 :: a.2 :: ends l).length = _
        simp [ih]; omega
    rw [ends_length, ends_length, List.length_map] at he
    omega

private def safe (p : Program) : Bool := [false, true].all fun d =>
  decide ((paired (sideSockets p d)).length = (sideSockets p d).length)

private theorem safe_iff (p : Program) : safe p ↔ Balanced p := by
  simp [safe, Balanced, balance_check]

private abbrev Node := Label × ℕ
private abbrev Edge := ℕ × ℕ

private def labels (p : Program) : List Label :=
  p.zipIdx.flatMap fun q => [false, true].flatMap fun d =>
    (List.range (6 + 2 * (lanes q.1 d).length)).map fun j => (q.2, d, j)

private theorem mem_all_labels (p : Program) (x : Label) : x ∈ labels p ↔ Fits p x := by
  obtain ⟨i, d, j⟩ := x
  simp only [labels, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨u, k⟩, hk, d', _, j', hj, he⟩
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    have h := List.getElem?_eq_some_iff.mp hk
    dsimp at hj
    exact ⟨h.choose, by simp [lastTag, ports, hk]; omega⟩
  · rintro ⟨hi, hj⟩
    change i < p.length at hi
    simp [lastTag, ports, hi] at hj
    exact ⟨(p[i], i), List.getElem?_eq_getElem hi, d, by cases d <;> simp, j, by dsimp; omega, rfl⟩

private theorem all_labels_nodup (p : Program) : (labels p).Nodup := by
  unfold labels
  refine List.nodup_flatMap.mpr ⟨fun q _ => ?_, (byIndex p).imp ?_⟩
  · apply List.nodup_flatMap.mpr
    constructor
    · exact fun d _ => List.Nodup.map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
        List.nodup_range
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      Function.onFun, forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
      and_self, and_true]
      rintro z hz hz'
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      simp at hz'
  · intro a b h z hz hz'
    simp only [List.mem_flatMap, List.mem_map] at hz hz'
    obtain ⟨d, _, i, _, rfl⟩ := hz
    obtain ⟨e, _, j, _, he⟩ := hz'
    exact h.ne (Prod.mk.inj he).1.symm

private def nodes (p : Program) : List Node := labels p ×ˢ List.range 5

private def decodeNode (p : Program) (i : Fin (nodes p).length) : Wiring.Point (Peg p) :=
  let x := (nodes p).get i
  have hm : x ∈ nodes p := List.get_mem _ _
  have h := List.mem_product.mp hm
  (⟨x.1, (mem_all_labels p x.1).mp h.1⟩, ⟨x.2, List.mem_range.mp h.2⟩)

private def asNode {p : Program} (x : Wiring.Point (Peg p)) : Node := (x.1.val, x.2.val)

private theorem asNode_inj {p : Program} : Function.Injective (asNode (p := p)) := fun _ _ h =>
  Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)

private noncomputable def numbering (p : Program) : Fin (nodes p).length ≃ Wiring.Point (Peg p) :=
  Equiv.ofBijective (decodeNode p) (by
    constructor
    · intro x y h
      exact List.nodup_iff_injective_get.mp ((all_labels_nodup p).product List.nodup_range)
        (congrArg asNode h)
    · intro x
      have hm : asNode x ∈ nodes p := List.mem_product.mpr
        ⟨(mem_all_labels p _).mpr x.1.property, List.mem_range.mpr x.2.isLt⟩
      obtain ⟨i, h⟩ := List.mem_iff_get.mp hm
      exact ⟨i, asNode_inj h⟩)

open HamiltonianCycleUndirected (Graph HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible)

private def linkTest (p : Program) (x y : Label) : Bool :=
  if x.2.2 < 6 then decide (baseLink p.length x = y)
  else decide ((x, y) ∈ paired (sideSockets p x.2.1)) ||
    decide ((y, x) ∈ paired (sideSockets p x.2.1))

private theorem linkTest_iff (p : Program) (x y : Label) : linkTest p x y ↔ join p x y := by
  simp [linkTest, join, Linked, Nat.lt_succ_iff]

private def adjacent (p : Program) (x y : Node) : Bool :=
  if x.2 == 0 && y.2 == 0 then
    decide (panel p false x.1 = y.1) || decide (panel p true x.1 = y.1)
  else if x.2 == y.2 then linkTest p x.1 y.1 && decide (1 < x.2)
  else decide (x.1 = y.1) && (decide (x.2 + 1 = y.2) || decide (y.2 + 1 = x.2) ||
    (x.2 == 1 && y.2 == 4) || (y.2 == 1 && x.2 == 4))

private theorem adj_iff {p : Program} (h : Balanced p) (x y : Wiring.Point (Peg p)) :
    adjacent p (asNode x) (asNode y) ↔ (layout h).graph.Adj x y := by
  obtain ⟨x, i⟩ := x
  obtain ⟨y, j⟩ := y
  have hlink : linkTest p x y ↔ (layout h).link x = y :=
    (linkTest_iff _ _ _).trans ((mate_iff h x _).trans Subtype.val_inj)
  have hL : panel p false x = y.val ↔ (layout h).left x = y :=
    ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  have hR : panel p true x = y.val ↔ (layout h).right x = y :=
    ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  fin_cases i <;> fin_cases j <;>
    simp [adjacent, asNode, Wiring.graph, Wiring.even, Wiring.odd, Wiring.edge, hlink, hL, hR,
      Subtype.val_inj]

private def lookup (p : Program) (i : ℕ) := ((nodes p)[i]?).getD ((0, false, 0), 0)

private def output (p : Program) : HamiltonianCycleUndirectedInstance :=
  let l := List.range (nodes p).length
  ((nodes p).length, (l ×ˢ l).filter fun q =>
    decide (q.1 < q.2) && adjacent p (lookup p q.1) (lookup p q.2))

private theorem mem_output (p : Program) (i j : ℕ) : (i, j) ∈ (output p).2 ↔
    i < (nodes p).length ∧ j < (nodes p).length ∧ i < j ∧ adjacent p (lookup p i) (lookup p j) := by
  simp [output, and_assoc]

private theorem output_valid {p : Program} (hp : 0 < p.length) :
    HamiltonianCycleUndirected.WellFormed (output p) := by
  have hm : ((0, false, 0), 0) ∈ nodes p := List.mem_product.mpr
    ⟨(mem_all_labels p _).mpr (peg_small p hp false 0 (by decide)), List.mem_range.mpr (by decide)⟩
  refine ⟨List.length_pos_of_mem hm,
    List.Nodup.filter _ (List.nodup_range.product List.nodup_range), ?_⟩
  rintro ⟨i, j⟩ hij
  obtain ⟨hi, hj, hlt, _⟩ := (mem_output p _ _).mp hij
  exact ⟨hi, hj, hlt.ne, fun e => hlt.not_gt ((mem_output p _ _).mp e).2.2.1⟩

private noncomputable def outputIso {p : Program} (h : Balanced p) :
    Graph (output p) ≃g (layout h).graph where
  toEquiv := numbering p
  map_rel_iff' := by
    intro x y
    change (layout h).graph.Adj (numbering p x) (numbering p y) ↔ (Graph (output p)).Adj x y
    have he (i j : Fin (nodes p).length) : (i.val, j.val) ∈ (output p).2 ↔
        i < j ∧ (layout h).graph.Adj (numbering p i) (numbering p j) := by
      rw [mem_output, and_iff_right i.isLt, and_iff_right j.isLt, ← adj_iff h]
      simp only [lookup, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt,
        Option.getD_some]
      rfl
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
    change _ ↔ x ≠ y ∧ ((x.val, y.val) ∈ (output p).2 ∨ (y.val, x.val) ∈ (output p).2)
    rw [he x y, he y x]
    constructor
    · intro hxy
      have hne : x ≠ y := fun e => hxy.ne (congrArg (numbering p) e)
      exact ⟨hne, hne.lt_or_gt.imp (fun h' => ⟨h', hxy⟩) (fun h' => ⟨h', hxy.symm⟩)⟩
    · rintro ⟨_, hxy|hyx⟩
      · exact hxy.2
      · exact hyx.2.symm

section Raw

open Cslib.Complexity.PolynomialEncoding.FrameLoop

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawFirst (d : β) : PolyRaw fun l : List β => l.headD d := by
  refine ⟨fun s => if s.isEmpty then bitEncode d else firstFrame s,
    polyIte polyIsEmpty (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _)
      polyFirstFrame, ?_⟩
  intro l
  cases l with
  | nil => rfl
  | cons x l =>
    have hn : delimit (bitEncode x) ≠ [] := fun h => by
      have := congrArg List.length h
      simp at this
    simp [encode_cons, hn]

private theorem rawTail : PolyRaw fun l : List β => l.tail := by
  refine ⟨afterFrame, polyAfterFrame, ?_⟩
  intro l
  cases l with
  | nil => rfl
  | cons x l => simp [encode_cons]

private theorem rawAt (d : β) : PolyRaw fun p : List β × ℕ => p.1[p.2]?.getD d :=
  (dropTakeOne.comp (rawFirst d)).congr fun p => by
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop]

private theorem rawProduct {l : α → List β} {r : α → List γ} (hl : PolyRaw l) (hr : PolyRaw r) :
    PolyRaw fun a => l a ×ˢ r a := by
  exact listFlatMap (f := fun a b => (r a).map fun c => (b, c)) hl
    (listMap (f := fun q c => (q.2, c)) (fst.comp hr) ((fst.comp snd).pair snd))

private theorem rawLabelEq {a b : α → Label} (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw fun s => decide (a s = b s) := by
  have h1 := ((ha.comp fst).pair (hb.comp fst)).comp natEq
  have h2 := boolOp (· == ·) (ha.comp snd_fst) (hb.comp snd_fst)
  have h3 := ((ha.comp snd_snd).pair (hb.comp snd_snd)).comp natEq
  refine (boolOp (· && ·) h1 (boolOp (· && ·) h2 h3)).congr fun s => ?_
  apply Bool.eq_iff_iff.mpr
  simp [Prod.ext_iff]

private theorem rawWire {a b : α → Label} {e : α → Links Label} (ha : PolyRaw a)
    (hb : PolyRaw b) (he : PolyRaw e) : PolyRaw fun u => decide ((a u, b u) ∈ e u) := by
  have ht := rawAll (p := fun u q => !(decide (a u = q.1) && decide (b u = q.2))) he
    (boolOp (fun l r => !(l && r)) (rawLabelEq (fst.comp ha) snd_fst)
      (rawLabelEq (fst.comp hb) snd_snd))
  refine (boolOp (fun l _ => !l) ht ht).congr fun u => ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_false]

private theorem rawLanes {q : α → Switch} {d : α → Bool} (hq : PolyRaw q) (hd : PolyRaw d) :
    PolyRaw fun s => lanes (q s) (d s) := hd.ite (hq.comp snd) (hq.comp fst)

private theorem rawSockets {i : α → ℕ} {d : α → Bool} {l : α → List Port}
    (hi : PolyRaw i) (hd : PolyRaw d) (hl : PolyRaw l) :
    PolyRaw fun a => sockets (i a) (d a) (l a) := by
  have mk (n : ℕ) : PolyRaw fun q : α × Port × ℕ => (i q.1, d q.1, n + 2 * q.2.2) :=
    (fst.comp hi).pair ((fst.comp hd).pair ((const n).natAdd ((const 2).natMul snd_snd)))
  exact listMapIdx (f := fun a q => (q.1, (i a, d a, 6 + 2 * q.2), (i a, d a, 7 + 2 * q.2))) hl
    (snd_fst.pair ((mk 6).pair (mk 7)))

private theorem rawPage {p : α → Program} {d : α → Bool} (hp : PolyRaw p) (hd : PolyRaw d) :
    PolyRaw fun s => sideSockets (p s) (d s) :=
  listFlatMapIdx (f := fun s q => sockets q.2 (d s) (lanes q.1 (d s))) hp
    (rawSockets snd_snd (fst.comp hd) (rawLanes snd_fst (fst.comp hd)))

private theorem rawLabels : PolyRaw labels := by
  have indices : PolyRaw fun q : (Switch × ℕ) × Bool =>
      List.range (6 + 2 * (lanes q.1.1 q.2).length) := by
    let l := fun q : (Switch × ℕ) × Bool => lanes q.1.1 q.2
    have hr : PolyRaw l := rawLanes (fst.comp fst) snd
    refine ((append (const (List.replicate 6 push)) (hr.append hr)).comp rangeLength).congr
      fun q => ?_
    simp [l, two_mul]
    congr 1
    omega
  have hs : PolyRaw fun q : Switch × ℕ => [false, true].flatMap fun d =>
      (List.range (6 + 2 * (lanes q.1 d).length)).map fun j => (q.2, d, j) := by
    refine listFlatMap (f := fun (q : Switch × ℕ) (d : Bool) =>
      (List.range (6 + 2 * (lanes q.1 d).length)).map fun j => (q.2, d, j)) (const [false, true]) ?_
    exact listMap (f := fun q j => (q.1.2, q.2, j)) indices
      ((fst.comp (fst.comp snd)).pair ((fst.comp snd).pair snd))
  exact listFlatMapIdx (h := fun p : Program => p) (f := fun _ q => [false, true].flatMap fun d =>
    (List.range (6 + 2 * (lanes q.1 d).length)).map fun j => (q.2, d, j)) PolyRaw.id (snd.comp hs)

end Raw

private abbrev Buffer := Links Label × Links Label
private abbrev Feed := Buffer × Port × Label × Label

private theorem rawThread : PolyRaw fun p : Feed => thread p.1 p.2 := by
  let d : Label := (0, false, 0)
  let take := fun p : Feed => p.1.1.headD (d, d)
  have hr : PolyRaw fun p : Feed => p.1.1 := fst.comp fst
  have he : PolyRaw fun p : Feed => p.1.2 := fst.comp snd
  have hh : PolyRaw take := hr.comp (rawFirst _)
  have ht := hr.comp rawTail
  have hp : PolyRaw fun p : Feed => p.2.2 := snd_snd
  have hx := (hh.comp snd).pair (hp.comp fst)
  have hy := (hh.comp fst).pair (hp.comp snd)
  have popper := ht.pair (hx.cons (hy.cons he))
  have spending := (hy.cons ht).pair (hx.cons he)
  have closing :=
    ((snd_fst (β := Buffer) (γ := Port) (δ := Label × Label)).comp snd).ite popper spending
  have empty := (hr.comp length).pair (const 0) |>.comp natEq
  have opening := ((snd_fst (β := Buffer) (γ := Port) (δ := Label × Label)).comp snd).ite
    (hr.pair (hp.cons he)) ((hp.cons hr).pair he)
  refine (((snd_fst (β := Buffer) (γ := Port) (δ := Label × Label)).comp fst).ite
    (empty.ite (const (([], []) : Buffer)) closing) opening).congr ?_
  rintro ⟨⟨s, e⟩, ⟨i, j⟩, x, y⟩
  cases i <;> cases j <;> rcases s with _|⟨⟨a, b⟩, t⟩ <;> simp [thread, take]

private theorem thread_bound (s : Buffer) (q : Port × Label × Label) :
    (bitEncode (thread s q)).length ≤ (bitEncode s).length + 4 * (bitEncode q).length := by
  obtain ⟨⟨i, j⟩, x, y⟩ := q
  rcases s with ⟨_|⟨⟨a, b⟩, t⟩, e⟩ <;> cases i <;> cases j <;>
    simp only [thread, encode_pair, encode_cons, encode_nil, List.length_append,
      List.length_nil, length_delimit] <;> omega

private theorem rawPaired : PolyRaw (paired (α := Label)) := by
  have h := foldl rawThread (Polynomial.C 4 * Polynomial.X) (by
    intro s qs
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, encode_pair s qs,
      List.length_append, length_delimit]
    suffices ∀ c : Buffer, (bitEncode (qs.foldl thread c)).length ≤
        (bitEncode c).length + 4 * (bitEncode qs).length by
      apply Nat.le_trans (this s)
      omega
    induction qs with
    | nil => simp
    | cons q qs ih =>
      intro c
      rw [List.foldl_cons, encode_cons, List.length_append, length_delimit]
      have := thread_bound c q
      exact (ih _).trans (by omega))
  exact ((pair (const (([], []) : Buffer)) PolyRaw.id).comp h).comp snd

private theorem rawSafe : PolyRaw safe := by
  have h : PolyRaw fun q : Program × Bool => sideSockets q.1 q.2 := rawPage fst snd
  exact rawAll (l := fun _ : Program => [false, true])
    (p := fun p d => decide ((paired (sideSockets p d)).length = (sideSockets p d).length))
    (const _) ((((h.comp rawPaired).comp length).pair (h.comp length)).comp natEq)

section PolyOutput

variable {α : Type} [BitstringEncoding α]

private theorem rawIfEq {β : Type} [BitstringEncoding β] {f g : α → ℕ} {u v : α → β}
    (hf : PolyRaw f) (hg : PolyRaw g) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun s => if f s = g s then u s else v s := by
  simpa using ((hf.pair hg).comp natEq).ite hu hv

private theorem rawEven {j : α → ℕ} (hj : PolyRaw j) : PolyRaw fun s => j s % 2 := by
  refine (hj.natSub ((const 2).natMul (hj.natDiv (const 2)))).congr fun s => ?_
  omega

private theorem rawPanel {p : α → Program} {x : α → Label} (hp : PolyRaw p) (hx : PolyRaw x)
    (b : Bool) : PolyRaw fun s => panel (p s) b (x s) := by
  have hi := hx.comp fst
  have hd := hx.comp snd_fst
  have hj := hx.comp snd_snd
  have hs := rawLanes ((hp.pair hi).comp (rawAt ([], []))) hd
  have hm := (const 5).natAdd ((const 2).natMul (hs.comp length))
  have hc := rawIfEq (rawEven hj) (const 0) (hj.natAdd (const 1)) (hj.natSub (const 1))
  have ht := rawIfEq hj (const 0) hm (rawIfEq hj hm (const 0)
    (rawIfEq (rawEven hj) (const 0) (hj.natSub (const 1)) (hj.natAdd (const 1))))
  exact hi.pair (hd.pair ((const b).ite ht hc))

private theorem rawBase {p : α → Program} {x : α → Label} (hp : PolyRaw p) (hx : PolyRaw x) :
    PolyRaw fun s => baseLink (p s).length (x s) := by
  have hi := hx.comp fst
  have hd := hx.comp snd_fst
  have hj := hx.comp snd_snd
  have hn := boolOp (fun b _ => !b) hd hd
  have hu := hi.natAdd (const 1)
  have ht := (hu.pair (hp.comp length)).comp natLt
  have he := ht.ite (hu.pair (hd.pair (const 5))) (hi.pair (hn.pair (const 0)))
  have hr := rawIfEq hi (const 0) ((const 0).pair (hn.pair (const 5)))
    ((hi.natSub (const 1)).pair (hd.pair (const 0)))
  refine (rawIfEq hj (const 0) he (rawIfEq hj (const 5) hr (hi.pair (hn.pair hj)))).congr ?_
  intro s
  simp [baseLink]

private theorem rawLink {p : α → Program} {x y : α → Label} (hp : PolyRaw p) (hx : PolyRaw x)
    (hy : PolyRaw y) : PolyRaw fun s => linkTest (p s) (x s) (y s) := by
  have h := (rawPage hp (hx.comp snd_fst)).comp rawPaired
  have ht := (((hx.comp snd_snd).pair (const 6)).comp natLt).ite
    (rawLabelEq (rawBase hp hx) hy) (boolOp (· || ·) (rawWire hx hy h) (rawWire hy hx h))
  simpa [linkTest] using ht

private theorem rawAdjacent {p : α → Program} {x y : α → Node} (hp : PolyRaw p)
    (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw fun s => adjacent (p s) (x s) (y s) := by
  have hi := hx.comp snd
  have hj := hy.comp snd
  have ha := hx.comp fst
  have hb := hy.comp fst
  have heq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun s => f s == g s := ((hf.pair hg).comp natEq).congr fun s => by
        apply Bool.eq_iff_iff.mpr
        simp
  exact (boolOp (· && ·) (heq hi (const 0)) (heq hj (const 0))).ite
    (boolOp (· || ·) (rawLabelEq (rawPanel hp ha false) hb) (rawLabelEq (rawPanel hp ha true) hb))
    ((heq hi hj).ite (boolOp (· && ·) (rawLink hp ha hb) (((const 1).pair hi).comp natLt))
      (boolOp (· && ·) (rawLabelEq ha hb) (boolOp (· || ·) (boolOp (· || ·)
        (boolOp (· || ·) (((hi.natAdd (const 1)).pair hj).comp natEq)
          (((hj.natAdd (const 1)).pair hi).comp natEq))
        (boolOp (· && ·) (heq hi (const 1)) (heq hj (const 4))))
        (boolOp (· && ·) (heq hj (const 1)) (heq hi (const 4))))))

set_option maxHeartbeats 800000 in
-- Compose the adjacency test with two lookups in the list of encoded vertices.
private theorem rawOutput : PolyRaw output := by
  have hn : PolyRaw nodes := rawProduct rawLabels (const (List.range 5))
  have hl := hn.comp rangeLength
  have get {i : Program × Edge → ℕ} (hi : PolyRaw i) :
      PolyRaw fun q : Program × Edge => lookup q.1 (i q) :=
    ((fst.comp hn).pair hi).comp (rawAt ((0, false, 0), 0))
  refine (hn.comp length).pair (rawFilter (p := fun p q =>
    decide (q.1 < q.2) && adjacent p (lookup p q.1) (lookup p q.2)) (rawProduct hl hl) ?_)
  exact boolOp (· && ·) (snd.comp natLt) (rawAdjacent fst (get snd_fst) (get snd_snd))

end PolyOutput

private theorem move_tour {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    {G : SimpleGraph V} {H : SimpleGraph U} (e : G ≃g H) (hc : G.IsHamiltonian) :
    H.IsHamiltonian := by
  intro hn
  obtain ⟨x, c, hc⟩ := hc (by rw [Fintype.card_congr e.toEquiv]; exact hn)
  exact ⟨e x, c.map e.toHom, hc.map e.toEquiv.bijective⟩

private theorem move_plane {V U : Type} {G : SimpleGraph V} {H : SimpleGraph U} (e : G ≃g H)
    (hp : H.IsPlanar) : G.IsPlanar := by
  rcases hp with hn|⟨f, hf, ha, hs⟩
  · exact Or.inl fun h => hn (h.map e)
  refine Or.inr ⟨f ∘ e, hf.comp e.injective, fun _ _ h => ha (e.toHom.map_adj h), ?_⟩
  intro x y z w h k ne
  apply hs (e.toHom.map_adj h) (e.toHom.map_adj k)
  intro he
  apply ne
  have he' := congrArg (Set.image e.symm) he
  simpa using he'

private def coded (p : Program) : HamiltonianCycleUndirectedInstance :=
  if safe p then output p else (0, [])

private theorem good_output (p : Program) (hp : 0 < p.length)
    (hpl : ∀ h : Balanced p, (layout h).graph.IsPlanar) :
    WellFormed (coded p) ∧ HamiltonianCycleUndirectedFeasible (coded p) ↔
      ([], []) ∈ run p ([], []) := by
  classical
  unfold coded
  split
  case isFalse h =>
    have hh : ([], []) ∉ run p ([], []) := fun hr => h ((safe_iff p).mpr (balanced_of_run hr))
    simp [HamiltonianCycleUndirectedFeasible, hh]
  rename_i h
  have hb := (safe_iff p).mp h
  let _ : Fintype (Peg p) := Fintype.ofSurjective (fun i => (numbering p i).1) fun x => by
    obtain ⟨j, hj⟩ := (numbering p).surjective (x, 0)
    exact ⟨j, congrArg Prod.fst hj⟩
  have hcard : 3 ≤ (output p).1 := by
    have : Nonempty (Peg p) := ⟨⟨(0, false, 5), peg_small p hp _ _ le_rfl⟩⟩
    have he := Fintype.card_congr (numbering p)
    change Fintype.card (Fin (nodes p).length) = Fintype.card (Peg p × Fin 5) at he
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at he
    have := Fintype.card_pos (α := Peg p)
    change 3 ≤ (nodes p).length
    omega
  rw [← graph_correct hb hp]
  let e := outputIso hb
  constructor
  · exact fun h => move_tour e h.2.2
  · intro hh
    have hc := move_tour e.symm hh
    have hdeg : (Graph (output p)).IsRegularOfDegree 3 := by
      intro v
      rw [← e.degree_eq v]
      exact (layout hb).cubic _
    have hconn := hamiltonian_two hc (by simpa using hcard)
    exact ⟨⟨⟨output_valid hp, hconn, hdeg, move_plane e (hpl hb)⟩,
      Colorable.of_hom e.toHom (layout hb).bipartite⟩, hcard, hc⟩

private theorem reduction_of_drawings (hd : ∀ (p : Program) (h : Balanced p),
    (layout h).graph.IsPlanar) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec := by
  classical
  apply Cslib.Complexity.PolyManyOneRed.trans ExactHittingSet.satDec_polyManyOneRed_exactHittingSet
  have hc : PolyRaw compile := rawValid.ite (snd.comp rawProgram) (const _)
  have hg : PolyRaw coded := rawSafe.ite rawOutput (const (0, []))
  have hp := decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)))
    (hc.comp hg) (0, [])
  refine ⟨_, hp.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, ?_⟩
  intro x
  simp only [exactHittingSetDec, hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec,
    Function.comp_apply, bitDecode_bitEncode]
  cases he : bitDecode (α := ExactHittingSetInstance) x with
  | none => simp [HamiltonianCycleUndirectedFeasible]
  | some i =>
    have hi : 0 < (compile i).length := by unfold compile; split <;> simp [program]
    rw [Option.elim_some, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
      good_output (compile i) hi (hd _)]
    by_cases hw : ExactHittingSet.WellFormed i
    · simp [compile, valid_iff, hw, program_correct i hw]
    · simp [compile, valid_iff, hw, run, turn, side, visit]

/-! ### Coordinates in the connector -/

private abbrev XY := ℝ × ℝ

private def tween (a b : XY) (t : ℝ) : XY :=
  (a.1 + t * (b.1-a.1), a.2 + t * (b.2-a.2))

private theorem tween_zero (a b : XY) : tween a b 0 = a := by simp [tween]
private theorem tween_one (a b : XY) : tween a b 1 = b := by simp [tween]

private theorem tween_rev (a b : XY) (t : ℝ) : tween a b t = tween b a (1-t) := by
  ext <;> simp [tween] <;> ring

private theorem tween_mem {a b r : XY} : r ∈ Segment a b ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = tween a b t := by
  simp only [Segment, Set.mem_ofPred_eq, tween, Prod.ext_iff]

private def det (a b p : XY) := (b.1-a.1) * (p.2-a.2) - (b.2-a.2) * (p.1-a.1)

private theorem det_on (a b : XY) (t : ℝ) : det a b (tween a b t) = 0 := by
  simp [det, tween]; ring

private theorem det_linear (a b x y : XY) (t : ℝ) :
    det a b (tween x y t) = (1-t) * det a b x + t * det a b y := by
  simp [det, tween]; ring

private theorem apart (a b x y : XY) (t u : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : (0 < det a b x ∧ 0 < det a b y) ∨ (det a b x < 0 ∧ det a b y < 0) ∨
      (0 ≤ det x y a ∧ 0 ≤ det x y b ∧ (0 < det x y a ∨ 0 < det x y b)) ∨
      (det x y a ≤ 0 ∧ det x y b ≤ 0 ∧ (det x y a < 0 ∨ det x y b < 0))) :
    tween a b t ≠ tween x y u := by
  intro he
  have he1 := det_on a b t
  have he2 := det_on x y u
  rw [he, det_linear] at he1
  rw [← he, det_linear] at he2
  rcases h with ⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2, h3|h3⟩|⟨h1, h2, h3|h3⟩
  · have hlo := lt_min h1 h2
    have := mul_le_mul_of_nonneg_left (min_le_left (det a b x) (det a b y)) (sub_nonneg.mpr hu')
    have := mul_le_mul_of_nonneg_left (min_le_right (det a b x) (det a b y)) hu
    linarith
  · have hhi := max_lt h1 h2
    have := mul_le_mul_of_nonneg_left (le_max_left (det a b x) (det a b y)) (sub_nonneg.mpr hu')
    have := mul_le_mul_of_nonneg_left (le_max_right (det a b x) (det a b y)) hu
    linarith
  · linarith [mul_pos (sub_pos.mpr ht') h3, mul_nonneg ht.le h2]
  · linarith [mul_nonneg (sub_nonneg.mpr ht'.le) h1, mul_pos ht h3]
  · linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht') h3, mul_nonpos_of_nonneg_of_nonpos ht.le h2]
  · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht'.le) h1,
      mul_neg_of_pos_of_neg ht h3]

private abbrev Pin := Bool × Fin 5

private def pinCoord : Pin → ℤ × ℤ
  | (false, 0) => (0, 0)
  | (false, 1) => (1, 1)
  | (false, 2) => (1, 4)
  | (false, 3) => (3, 3)
  | (false, 4) => (3, 2)
  | (true, 0) => (10, 0)
  | (true, 1) => (9, 1)
  | (true, 2) => (9, 4)
  | (true, 3) => (7, 3)
  | (true, 4) => (7, 2)

private def coord (q : Pin) : XY := ((pinCoord q).1, (pinCoord q).2)

private def cubeEdge (u v : Pin) : Bool :=
  if u.1 == v.1 then
    u.2.val + 1 == v.2.val || v.2.val + 1 == u.2.val ||
      (u.2 == 1 && v.2 == 4) || (u.2 == 4 && v.2 == 1)
  else u.2 == v.2 && 2 ≤ u.2.val

private def signedArea (a b p : Pin) : ℤ :=
  ((pinCoord b).1 - (pinCoord a).1) * ((pinCoord p).2 - (pinCoord a).2) -
    ((pinCoord b).2 - (pinCoord a).2) * ((pinCoord p).1 - (pinCoord a).1)

private theorem det_coord (a b p : Pin) : det (coord a) (coord b) (coord p) = signedArea a b p := by
  simp [det, coord, signedArea]

private def testLine (a b x y : Pin) : Bool :=
  let r := signedArea a b x
  let s := signedArea a b y
  let t := signedArea x y a
  let u := signedArea x y b
  decide ((0 < r ∧ 0 < s) ∨ (r < 0 ∧ s < 0) ∨
    (0 ≤ t ∧ 0 ≤ u ∧ (0 < t ∨ 0 < u)) ∨ (t ≤ 0 ∧ u ≤ 0 ∧ (t < 0 ∨ u < 0)))

private def pins : List Pin := [false, true].flatMap fun d =>
  (List.finRange 5).map fun i => (d, i)

private theorem mem_pins (a : Pin) : a ∈ pins := by
  exact List.mem_flatMap.mpr ⟨a.1, by cases a.1 <;> simp,
    List.mem_map.mpr ⟨a.2, by simp, rfl⟩⟩

set_option maxHeartbeats 1500000 in
-- Check the determinant signs for all pairs of edges of the connector.
private theorem cube_test :
    pins.all (fun a => pins.all fun b => !cubeEdge a b || pins.all fun x => pins.all fun y =>
      !cubeEdge x y || (a == x && b == y) || (a == y && b == x) || testLine a b x y) = true := by
  decide +kernel

private theorem cube_apart {a b x y : Pin} (he : cubeEdge a b) (hf : cubeEdge x y)
    (hne : ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) (t u : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : tween (coord a) (coord b) t ≠ tween (coord x) (coord y) u := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp cube_test a (mem_pins a)) b (mem_pins b)
  simp only [he, Bool.not_true, Bool.false_or] at h
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h x (mem_pins x)) y (mem_pins y)
  simp only [hf, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, hne, false_or, testLine, decide_eq_true_eq] at h'
  refine apart _ _ _ _ _ _ ht ht' hu hu' ?_
  simp only [det_coord]
  exact_mod_cast h'

private theorem coord_injective : Function.Injective coord := by
  have h : ∀ a b : Pin, pinCoord a = pinCoord b → a = b := by decide +kernel
  intro a b he
  apply h
  simp only [coord, Prod.mk.injEq, Int.cast_inj] at he
  exact Prod.ext he.1 he.2

private theorem coord_bounds (x : Pin) :
    0 ≤ (coord x).1 ∧ (coord x).1 ≤ 10 ∧ 0 ≤ (coord x).2 ∧ (coord x).2 ≤ 4 ∧
    ((coord x).2 = 0 → x.2 = 0) ∧ ((coord x).1 = 0 → x = (false, 0)) ∧
    ((coord x).1 = 10 → x = (true, 0)) := by
  obtain ⟨d, i⟩ := x
  cases d <;> fin_cases i <;> norm_num [coord, pinCoord]

private def Inner (p : XY) := (0 < p.1 ∧ p.1 < 10) ∧ 0 < p.2 ∧ p.2 ≤ 4

private theorem inner_pin (x : Pin) (hx : x.2 ≠ 0) : Inner (coord x) := by
  obtain ⟨a, b, c, d, e, f, g⟩ := coord_bounds x
  exact ⟨⟨a.lt_of_ne (fun hh => hx (congrArg Prod.snd (f hh.symm))),
    b.lt_of_ne (fun hh => hx (congrArg Prod.snd (g hh)))⟩,
    c.lt_of_ne (fun hh => hx (e hh.symm)), d⟩

private theorem inner_tween {x y : Pin} (he : cubeEdge x y) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Inner (tween (coord x) (coord y) t) := by
  have aux (a b : Pin) (s : ℝ) (ha : a.2 ≠ 0) (hs : 0 < s) (hs' : s < 1) :
      Inner (tween (coord a) (coord b) s) := by
    obtain ⟨⟨ha, hb⟩, hc, hd⟩ := inner_pin a ha
    obtain ⟨he, hf, hg, hh, _⟩ := coord_bounds b
    simp only [Inner, tween]
    exact ⟨⟨by nlinarith, by nlinarith [mul_pos (sub_pos.mpr hs') (sub_pos.mpr hb)]⟩,
      by nlinarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hs'.le) (sub_nonneg.mpr hd)]⟩
  by_cases hx : x.2 = 0
  · have hy : y.2 ≠ 0 := by intro hy; simp [cubeEdge, hx, hy] at he
    rw [tween_rev]
    exact aux _ _ _ hy (by linarith) (by linarith)
  · exact aux _ _ _ hx ht ht'

-- A point in the interior of an edge cannot be a vertex or a point of a distinct edge.
private def Meets {V : Type} (f : V → XY) (u v : V) (p : XY) :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = tween (f u) (f v) t

private theorem meets_comm {V : Type} {f : V → XY} {u v : V} {p : XY}
    (h : Meets f u v p) : Meets f v u p := by
  obtain ⟨t, ha, hb, rfl⟩ := h
  exact ⟨1-t, by linarith, by linarith, tween_rev _ _ _⟩

private def Same {V : Type} (a b c d : V) := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private theorem pin_meet {a b x y : Pin} {p : XY} (he : cubeEdge a b) (hf : cubeEdge x y)
    (ha : Meets coord a b p) (hx : Meets coord x y p) : Same a b x y := by
  obtain ⟨t, h1, h2, rfl⟩ := ha
  obtain ⟨u, h3, h4, hu⟩ := hx
  by_contra hn
  exact cube_apart he hf hn t u h1 h2 h3.le h4.le hu

private theorem pin_vertex {a b : Pin} (x : Pin) (he : cubeEdge a b) :
    ¬ Meets coord a b (coord x) := by
  rintro ⟨t, ht, ht', h⟩
  by_cases hx : x.2 = 0
  · have hi := inner_tween he t ht ht'
    rw [← h] at hi
    rcases x with ⟨_|_, i⟩ <;> change i = 0 at hx <;> subst i <;>
      norm_num [Inner, coord, pinCoord] at hi
  have hex : ∀ x a b : Pin, x.2 ≠ 0 →
      ∃ y : Pin, cubeEdge x y ∧ ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
    decide +kernel
  obtain ⟨y, hf, hs⟩ := hex x a b hx
  exact cube_apart he hf hs t 0 ht ht' le_rfl (by norm_num) (h.symm.trans (tween_zero _ _).symm)

private theorem planar_of_interior {V : Type} (G : SimpleGraph V) (f : V → XY)
    (hinj : Function.Injective f) (hv : ∀ {a b}, G.Adj a b → ∀ x, ¬ Meets f a b (f x))
    (he : ∀ {a b c d p}, G.Adj a b → G.Adj c d → Meets f a b p → Meets f c d p → Same a b c d) :
    G.IsPlanar := by
  refine Or.inr ⟨f, hinj, fun _ _ h => hinj.ne h.ne, ?_⟩
  intro a b c d ha hb hn p hp
  have split {u v : V} (h : p ∈ Segment (f u) (f v)) :
      p = f u ∨ p = f v ∨ Meets f u v p := by
    obtain ⟨t, h1, h2, rfl⟩ := tween_mem.mp h
    rcases h1.eq_or_lt with h1|h1
    · rw [← h1, tween_zero]; exact .inl rfl
    rcases h2.eq_or_lt with h2|h2
    · rw [h2, tween_one]; exact .inr (.inl rfl)
    exact .inr (.inr ⟨t, h1, h2, rfl⟩)
  rcases split hp.1 with h1|h1|h1
  · rcases split hp.2 with h2|h2|h2
    · exact ⟨Or.inl h1, Or.inl h2⟩
    · exact ⟨Or.inl h1, Or.inr h2⟩
    · exact (hv hb a (h1 ▸ h2)).elim
  · rcases split hp.2 with h2|h2|h2
    · exact ⟨Or.inr h1, Or.inl h2⟩
    · exact ⟨Or.inr h1, Or.inr h2⟩
    · exact (hv hb b (h1 ▸ h2)).elim
  rcases split hp.2 with h2|h2|h2
  · exact (hv ha c (h2 ▸ h1)).elim
  · exact (hv ha d (h2 ▸ h1)).elim
  rcases he ha hb h1 h2 with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact (hn rfl).elim
  · exact (hn (Set.pair_comm _ _)).elim

private def Tube (chart : XY → XY) (z : XY) := ∃ u, Inner u ∧ chart u = z

private def reflectPin (a : Pin) : Pin := (!a.1, a.2)

namespace Wiring

variable {V : Type} (w : Wiring V)

private def Rim (x y : V) := w.left x = y ∨ w.right x = y

-- Open edges on the rim of each polygon and disjoint open strips for the required links.
private structure Plan where
  pos : V → XY
  chart : V → XY → XY
  inj : Function.Injective pos
  chart_inj : ∀ x, Function.Injective (chart x)
  affine : ∀ x a b t, chart x (tween a b t) = tween (chart x a) (chart x b) t
  origin : ∀ x, chart x (coord (false, 0)) = pos x
  mirror : ∀ x i, chart (w.link x) (coord (false, i)) = chart x (coord (true, i))
  avoid : ∀ x y, ¬ Tube (chart x) (pos y)
  separate : ∀ {x y q}, Tube (chart x) q → Tube (chart y) q → x = y ∨ w.link x = y
  rim_avoid : ∀ {x y}, w.Rim x y → ∀ z, ¬ Meets pos x y (pos z)
  rim_tube : ∀ {x y z q}, w.Rim x y → Meets pos x y q → ¬ Tube (chart z) q
  rim_disjoint : ∀ {x y z t q}, w.Rim x y → w.Rim z t → Meets pos x y q → Meets pos z t q →
    Same x y z t

private def atPin (x : V) (a : Pin) : Point V := (if a.1 then w.link x else x, a.2)

private theorem atPin_flip (x : V) (a : Pin) :
    w.atPin (w.link x) a = w.atPin x (reflectPin a) := by
  rcases a with ⟨_|_, i⟩ <;> simp [atPin, reflectPin, w.backF x]

private theorem classify (x y : Point V) (h : w.graph.Adj x y) :
    (∃ i j, w.Rim i j ∧ x = (i, 0) ∧ y = (j, 0)) ∨
    (∃ i a b, cubeEdge a b ∧ x = w.atPin i a ∧ y = w.atPin i b) := by
  obtain ⟨x, i⟩ := x
  rcases h with rfl|rfl|rfl
  · by_cases hi : i = 0
    · subst i; exact .inl ⟨x, w.left x, .inl rfl, rfl, rfl⟩
    refine .inr ⟨x, (false, i), (false, (even w.left (x, i)).2), ?_, rfl, ?_⟩ <;>
      fin_cases i <;> first | contradiction | rfl
  · by_cases hi : i = 0
    · subst i; exact .inl ⟨x, w.right x, .inr rfl, rfl, rfl⟩
    refine .inr ⟨x, (false, i), (false, (odd w.right (x, i)).2), ?_, rfl, ?_⟩ <;>
      fin_cases i <;> first | contradiction | rfl
  · refine .inr ⟨x, (false, i), (decide (1 < i.val), (w.edge (x, i)).2), ?_, rfl, ?_⟩ <;>
      fin_cases i <;> rfl

namespace Plan

variable {w} (s : w.Plan)

private def drawing (x : Point V) := s.chart x.1 (coord (false, x.2))

private theorem base (x : V) : s.drawing (x, 0) = s.pos x := s.origin x

private theorem draw (x : V) (a : Pin) : s.drawing (w.atPin x a) = s.chart x (coord a) := by
  rcases a with ⟨_|_, i⟩
  · rfl
  · exact s.mirror x i

private theorem draw_inj : Function.Injective s.drawing := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  by_cases hi : i = 0
  · subst i
    rw [s.base] at h
    by_cases hj : j = 0
    · subst j; rw [s.base] at h; rw [s.inj h]
    exact (s.avoid y x ⟨coord (false, j), inner_pin _ hj, h.symm⟩).elim
  have ht : Tube (s.chart x) (s.drawing (x, i)) := ⟨_, inner_pin (false, i) hi, rfl⟩
  by_cases hj : j = 0
  · subst j; rw [s.base] at h; exact (s.avoid x y (h ▸ ht)).elim
  have hu : Tube (s.chart y) (s.drawing (x, i)) := ⟨_, inner_pin (false, j) hj, h.symm⟩
  rcases s.separate ht hu with rfl|rfl
  · have he := coord_injective (s.chart_inj x h)
    exact Prod.ext rfl (Prod.mk.inj he).2
  · change s.chart x (coord (false, i)) = s.chart (w.link x) (coord (false, j)) at h
    rw [s.mirror] at h
    exact Bool.false_ne_true (Prod.mk.inj (coord_injective (s.chart_inj x h))).1 |>.elim

private theorem within (x : V) (a b : Pin) (he : cubeEdge a b) (p : XY)
    (h : Meets s.drawing (w.atPin x a) (w.atPin x b) p) :
    ∃ q, Inner q ∧ s.chart x q = p ∧ Meets coord a b q := by
  obtain ⟨t, ht, ht', rfl⟩ := h
  exact ⟨_, inner_tween he t ht ht', by rw [s.draw, s.draw, s.affine], t, ht, ht', rfl⟩

private theorem point_not_edge {a b : Point V} (he : w.graph.Adj a b) (z : Point V) :
    ¬ Meets s.drawing a b (s.drawing z) := by
  rcases w.classify _ _ he with ⟨x, y, h, rfl, rfl⟩|⟨x, u, v, h, rfl, rfl⟩
  · intro hm
    have hh : Meets s.pos x y (s.drawing z) := by simpa [Meets, s.base] using hm
    rcases z with ⟨z, i⟩
    by_cases hi : i = 0
    · subst i; rw [s.base] at hh; exact s.rim_avoid h z hh
    exact s.rim_tube (z := z) h hh ⟨_, inner_pin (false, i) hi, rfl⟩
  · intro hm
    obtain ⟨p, hp, hq, ht⟩ := s.within _ _ _ h _ hm
    rcases z with ⟨z, i⟩
    by_cases hi : i = 0
    · subst i; rw [s.base] at hq; exact s.avoid x z ⟨p, hp, hq⟩
    rcases s.separate (x := x) (y := z) (q := s.drawing (z, i)) ⟨p, hp, hq⟩
      ⟨_, inner_pin (false, i) hi, rfl⟩ with rfl|rfl
    · exact pin_vertex (false, i) h (s.chart_inj x hq ▸ ht)
    · change s.chart x p = s.chart (w.link x) (coord (false, i)) at hq
      rw [s.mirror] at hq
      exact pin_vertex (true, i) h (s.chart_inj x hq ▸ ht)

end Plan
end Wiring

namespace Wiring.Plan
variable {V : Type} {w : Wiring V} (s : w.Plan)

private theorem local_edges (i : V) (a b x y : Pin) (p : XY)
    (he : cubeEdge a b) (hf : cubeEdge x y)
    (h1 : Meets s.drawing (w.atPin i a) (w.atPin i b) p)
    (h2 : Meets s.drawing (w.atPin i x) (w.atPin i y) p) :
    Same (w.atPin i a) (w.atPin i b) (w.atPin i x) (w.atPin i y) := by
  obtain ⟨q, _, hq, ha⟩ := s.within _ _ _ he _ h1
  obtain ⟨r, _, hr, hb⟩ := s.within _ _ _ hf _ h2
  have := s.chart_inj i (hq.trans hr.symm)
  subst r
  rcases pin_meet he hf ha hb with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

include s in
private theorem planar : w.graph.IsPlanar := by
  apply planar_of_interior w.graph s.drawing s.draw_inj s.point_not_edge
  intro a b c d p he hf h1 h2
  rcases w.classify a b he with ⟨u, v, h, rfl, rfl⟩|⟨i, x, y, h, rfl, rfl⟩
  · have hm : Meets s.pos u v p := by simpa [Meets, s.base] using h1
    rcases w.classify c d hf with ⟨z, t, k, rfl, rfl⟩|⟨j, r, t, k, rfl, rfl⟩
    · have hn : Meets s.pos z t p := by simpa [Meets, s.base] using h2
      rcases s.rim_disjoint h k hm hn with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
    · obtain ⟨q, hq, hp, _⟩ := s.within _ _ _ k _ h2
      exact (s.rim_tube (z := j) h hm ⟨q, hq, hp⟩).elim
  · obtain ⟨q, hq, hp, _⟩ := s.within _ _ _ h _ h1
    rcases w.classify c d hf with ⟨z, t, k, rfl, rfl⟩|⟨j, r, t, k, rfl, rfl⟩
    · have hn : Meets s.pos z t p := by simpa [Meets, s.base] using h2
      exact (s.rim_tube (z := i) k hn ⟨q, hq, hp⟩).elim
    · obtain ⟨v, hv, hu, _⟩ := s.within _ _ _ k _ h2
      rcases s.separate (x := i) (y := j) (q := p) ⟨q, hq, hp⟩ ⟨v, hv, hu⟩ with hj|hj
      · subst j; exact s.local_edges i _ _ _ _ _ h k h1 h2
      · subst j
        rw [atPin_flip, atPin_flip] at h2 ⊢
        have hk : cubeEdge (reflectPin r) (reflectPin t) := by
          rcases r with ⟨_|_, i⟩ <;> rcases t with ⟨_|_, j⟩ <;> exact k
        exact s.local_edges i _ _ _ _ _ h hk h1 h2

end Wiring.Plan

/-! ### Noninterleaving of the chords on a page -/

private def Nested (a b c d : ℕ) : Prop :=
  a = c ∧ b = d ∨ b < c ∨ d < a ∨ (a < c ∧ d < b) ∨ (c < a ∧ b < d)

section Nested
variable {α : Type} (x : α → ℕ)

-- The first stack entry is the innermost unfinished pair. Its left endpoint has
-- remained on the stack from the time it was read, even when its right endpoint changed.
private def Stacked (s : Links α) :=
  (∀ e ∈ s, x e.1 < x e.2) ∧ s.Pairwise (fun a b => x b.2 < x a.1)

private def Behind (s e : Links α) := ∀ a ∈ s, ∀ b ∈ e,
  (x b.2 < x a.1 ∨ x a.1 < x b.1) ∧ (x b.2 < x a.2 ∨ x a.2 < x b.1)

private def Proper (e : Links α) :=
  (∀ a ∈ e, x a.1 < x a.2) ∧ ∀ a ∈ e, ∀ b ∈ e, Nested (x a.1) (x a.2) (x b.1) (x b.2)

private def Above (s : Links α) (n : ℕ) := ∀ a ∈ s, x a.1 < n ∧ x a.2 < n

private theorem nested_comm {a b c d : ℕ} (h : Nested a b c d) : Nested c d a b := by
  unfold Nested at *; omega

private theorem proper_prepend {e : Links α} {a b : α} (h : Proper x e) (hab : x a < x b)
    (h0 : ∀ q ∈ e, x q.2 < x a ∨ x a < x q.1) (h1 : Above x e (x b)) :
    Proper x ((a, b) :: e) := by
  have hh (z) (hz : z ∈ e) : Nested (x a) (x b) (x z.1) (x z.2) := by
    have := h0 z hz
    have := h1 z hz
    unfold Nested; omega
  refine ⟨List.forall_mem_cons.mpr ⟨hab, h.1⟩, ?_⟩
  intro q hq r hr
  rcases List.mem_cons.mp hq with rfl|hq <;> rcases List.mem_cons.mp hr with rfl|hr
  · exact .inl ⟨rfl, rfl⟩
  · exact hh _ hr
  · exact nested_comm (hh _ hq)
  · exact h.2 _ hq _ hr

private theorem above_mono {s : Links α} {m n : ℕ} (h : Above x s m) (hmn : m ≤ n) :
    Above x s n := fun a ha => ⟨(h a ha).1.trans_le hmn, (h a ha).2.trans_le hmn⟩

private theorem behind_new {s e : Links α} {u v : α} (h : Behind x s e)
    (hu : Above x s (x u)) : Behind x s ((u, v) :: e) := by
  intro q hq
  exact List.forall_mem_cons.mpr ⟨⟨Or.inr (hu q hq).1, Or.inr (hu q hq).2⟩, h q hq⟩

private theorem properly_routed (qs : Contacts α) (s e : Links α)
    (ho : (ends (qs.map Prod.snd)).Pairwise (fun a b => x a < x b))
    (hs : Stacked x s) (he : Proper x e) (hb : Behind x s e)
    (hf : ∀ u ∈ ends (qs.map Prod.snd), Above x s (x u) ∧ Above x e (x u)) :
    Proper x (qs.foldl thread (s, e)).2 := by
  induction qs generalizing s e with
  | nil => exact he
  | cons q qs ih =>
    obtain ⟨⟨i, j⟩, u, v⟩ := q
    change (u :: v :: ends (qs.map Prod.snd)).Pairwise _ at ho
    change ∀ z ∈ u :: v :: ends (qs.map Prod.snd), _ at hf
    simp only [List.pairwise_cons, List.forall_mem_cons] at ho hf
    obtain ⟨⟨huv, hu⟩, hv, ho⟩ := ho
    obtain ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hf⟩ := hf
    have con {a b : α} {l : Links α} {n : ℕ} (h : x a < n) (k : x b < n) (hl : Above x l n) :
        Above x ((a, b) :: l) n := List.forall_mem_cons.mpr ⟨⟨h, k⟩, hl⟩
    cases i
    · cases j
      · refine ih ((u, v) :: s) e ho ?_ he ?_ ?_
        · exact ⟨List.forall_mem_cons.mpr ⟨huv, hs.1⟩,
            List.pairwise_cons.mpr ⟨fun a ha => (hu1 _ ha).2, hs.2⟩⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl|ha
          · exact fun r hr => ⟨.inl (hu2 _ hr).2, .inl (hv2 _ hr).2⟩
          · exact hb _ ha
        · exact fun z hz => ⟨con (hu z hz) (hv z hz) (hf z hz).1, (hf z hz).2⟩
      · exact ih _ _ ho hs (proper_prepend x he huv (fun r hr => .inl (hu2 r hr).2) hv2)
          (behind_new x hb hu1) (fun z hz => ⟨(hf z hz).1, con (hu z hz) (hv z hz) (hf z hz).2⟩)
    · rcases s with _|⟨⟨a, b⟩, s⟩
      · cases j <;> exact ih [] [] ho (by simp [Stacked]) (by simp [Proper]) (by simp [Behind])
          (by simp [Above])
      have hab := hs.1 (a, b) List.mem_cons_self
      have hbu := (hu1 (a, b) List.mem_cons_self).2
      have small : Above x s (x a) := fun q hq =>
        have h := (List.pairwise_cons.mp hs.2).1 q hq
        ⟨(hs.1 q (.tail _ hq)).trans h, h⟩
      have small' := above_mono x small hab.le
      have hs' : Stacked x s := ⟨fun q hq => hs.1 q (.tail _ hq), (List.pairwise_cons.mp hs.2).2⟩
      have hb' : Behind x s e := fun q hq => hb q (.tail _ hq)
      have hu' := proper_prepend x he hbu (fun r hr => (hb _ List.mem_cons_self r hr).2) hu2
      have hk : Behind x s ((b, u) :: e) := behind_new x hb' small'
      have hfa : ∀ z ∈ ends (qs.map Prod.snd), Above x s (x z) ∧ Above x ((b, u) :: e) (x z) :=
        fun z hz => ⟨above_mono x small' (hbu.trans (hu z hz)).le,
          con (hbu.trans (hu z hz)) (hu z hz) (hf z hz).2⟩
      cases j
      · refine ih ((a, v) :: s) ((b, u) :: e) ho ?_ hu' ?_ ?_
        · exact ⟨List.forall_mem_cons.mpr ⟨hab.trans (hbu.trans huv), hs'.1⟩,
            List.pairwise_cons.mpr ⟨fun q hq => (small _ hq).2, hs'.2⟩⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl|hq
          · exact List.forall_mem_cons.mpr ⟨⟨.inr hab, .inl huv⟩,
              fun r hr => ⟨(hb _ List.mem_cons_self r hr).1, .inl (hv2 r hr).2⟩⟩
          · exact hk _ hq
        · exact fun z hz => ⟨con (hab.trans (hbu.trans (hu z hz))) (hv z hz) (hfa z hz).1,
            (hfa z hz).2⟩
      · have hr : Proper x ((a, v) :: (b, u) :: e) :=
          proper_prepend x hu' (hab.trans (hbu.trans huv))
          (List.forall_mem_cons.mpr ⟨.inr hab, fun r hr => (hb _ List.mem_cons_self r hr).1⟩)
          (con (hbu.trans huv) huv hv2)
        have swap (c : α × α) : c ∈ (b, u) :: (a, v) :: e ↔ c ∈ (a, v) :: (b, u) :: e :=
          (List.Perm.swap _ _ _).mem_iff
        have hk' := behind_new x (v := v) hk small
        refine ih s ((b, u) :: (a, v) :: e) ho hs' ⟨fun c hc => hr.1 c ((swap c).mp hc),
          fun c hc d hd => hr.2 c ((swap c).mp hc) d ((swap d).mp hd)⟩
          (fun c hc d hd => hk' c hc d ((swap d).mp hd)) ?_
        exact fun z hz => ⟨(hfa _ hz).1, fun c hc =>
          con (hab.trans (hbu.trans (hu z hz))) (hv z hz) (hfa _ hz).2 c ((swap c).mp hc)⟩

end Nested

/-! ### Disjoint columns for the switch polygons -/

private def Outer (j : ℕ) : Prop := j = 0 ∨ 5 ≤ j
private instance outerDecidable (j : ℕ) : Decidable (Outer j) := by unfold Outer; infer_instance

private def offset (m j : ℕ) :=
  if j ≤ 1 then m - 1 else if j = 2 then m - 2 else if j = 3 then 1 else j - 5

private def axis (m : ℕ) (x : Label) := x.1 * m + offset m x.2.2

private structure Wide (p : Program) (m : ℕ) : Prop where
  small : 6 ≤ m
  enough : ∀ i, i < p.length → ∀ d, lastTag p i d < m

private theorem has_width (p : Program) : ∃ m, Wide p m := by
  let ls := p.map fun q => q.1.length + q.2.length
  refine ⟨6 + 2 * ls.sum, ⟨by omega, ?_⟩⟩
  intro i hi d
  have hm : p[i].1.length + p[i].2.length ∈ ls := List.mem_map_of_mem (List.getElem_mem hi)
  have hb := List.single_le_sum (fun a (_ : a ∈ ls) => Nat.zero_le _) _ hm
  cases d <;> simp [lastTag, ports, lanes, hi] <;> omega

section Horizon
variable {p : Program} {m : ℕ} (hw : Wide p m)

include hw

private theorem axis_bounds (x : Label) (hx : Fits p x) :
    x.1 * m ≤ axis m x ∧ axis m x < x.1 * m + m := by
  have hm := hw.small
  have hh := hw.enough _ hx.1 x.2.1
  have hj := hx.2
  unfold axis offset
  split_ifs <;> omega

private theorem axis_step (x y : Label) (hx : Fits p x) (h : x.1 < y.1) :
    axis m x < axis m y := by
  have hs := Nat.mul_le_mul_right m h
  rw [Nat.succ_mul] at hs
  exact (axis_bounds hw x hx).2.trans_le (hs.trans (Nat.le_add_right _ _))

private theorem axis_index (x y : Label) (hx : Fits p x) (hy : Fits p y)
    (he : axis m x = axis m y) : x.1 = y.1 := by
  rcases lt_trichotomy x.1 y.1 with hl|hl|hl
  · exact ((axis_step hw x y hx hl).ne he).elim
  · exact hl
  · exact ((axis_step hw y x hy hl).ne he.symm).elim

private theorem axis_inj (x y : Label) (hx : Fits p x) (hy : Fits p y)
    (hd : x.2.1 = y.2.1) (ht : Outer x.2.2 ↔ Outer y.2.2)
    (he : axis m x = axis m y) : x = y := by
  have hi := axis_index hw x y hx hy he
  have hm := hw.small
  have h1 := hx.2.trans_lt (hw.enough _ hx.1 _)
  have h2 := hy.2.trans_lt (hw.enough _ hy.1 _)
  refine Prod.ext hi (Prod.ext hd ?_)
  unfold Outer at ht
  unfold axis offset at he
  rw [hi] at he
  split_ifs at he <;> omega

private theorem ordered_axis (d : Bool) :
    (terminals p d).Pairwise (fun x y => axis m x < axis m y) := by
  apply (ordered p d).imp_of_mem
  intro a b ha hb he
  obtain ⟨ha, _, ha'⟩ := mem_terminals.mp ha
  obtain ⟨_, _, hb'⟩ := mem_terminals.mp hb
  rcases he with h|⟨h, hk⟩
  · exact axis_step hw _ _ ha h
  unfold axis offset
  rw [h]
  split_ifs <;> omega

end Horizon

-- Two horizontal edges of a polygon are either on different rows, or join consecutive
-- abscissas in the same row. Its vertical edges join matching abscissas.
private def Level (u v : Label) := u.2.1 = v.2.1 ∧ (Outer u.2.2 ↔ Outer v.2.2)

private def Consecutive (p : Program) (m : ℕ) (x y : Label) :=
  Level x y ∧ axis m x < axis m y ∧
    ∀ z, Fits p z → Level x z → axis m x < axis m z → axis m y ≤ axis m z

private def Upright (m : ℕ) (x y : Label) :=
  x.2.1 = y.2.1 ∧ ¬ Outer x.2.2 ∧ Outer y.2.2 ∧ axis m x = axis m y ∧
    (y.2.2 = 0 ∨ y.2.2 = 5)

section Columns
variable {p : Program} {m : ℕ} (hw : Wide p m)
include hw

private theorem no_middle {x y : Label} (hi : x.1 = y.1) (hy : Fits p y)
    (hd : Level x y) (hle : offset m x.2.2 < offset m y.2.2)
    (h : ∀ j, j ≤ lastTag p x.1 x.2.1 → (Outer x.2.2 ↔ Outer j) →
      offset m x.2.2 < offset m j → offset m y.2.2 ≤ offset m j) : Consecutive p m x y := by
  refine ⟨hd, by unfold axis; rw [hi]; omega, ?_⟩
  intro z hz he hl
  by_cases hc : z.1 = x.1
  · have hm := hz.2
    rw [hc, ← he.1] at hm
    simp only [axis, hc, ← hi] at hl ⊢
    exact Nat.add_le_add_left (h _ hm he.2 (by omega)) _
  rcases lt_or_gt_of_ne hc with ha|ha
  · exact ((axis_step hw _ _ hz ha).not_gt hl).elim
  · exact (axis_step hw y z hy (hi ▸ ha)).le

private theorem rim_step {i j : ℕ} {d : Bool} (hi : i < p.length) (hj : j < lastTag p i d) :
    let x : Label := (i, d, j)
    let y : Label := (i, d, j + 1)
    Consecutive p m x y ∨ Consecutive p m y x ∨ Upright m x y ∨ Upright m y x := by
  have hm := hw.small
  have hh := hw.enough _ hi d
  dsimp
  by_cases h0 : j = 0
  · subst j; right; right; right; simp [Upright, axis, offset, Outer]
  by_cases h4 : j = 4
  · subst j; right; right; left; simp [Upright, axis, offset, Outer]
  by_cases h5 : j < 4
  · right; left
    refine no_middle hw rfl ⟨hi, hj.le⟩ ?_ ?_ ?_
    · simp [Level, Outer]; omega
    · simp only [offset]; split_ifs <;> omega
    · intro k hk hl
      simp only [Outer, offset] at hl ⊢
      split_ifs <;> omega
  · left
    refine no_middle hw rfl ⟨hi, hj⟩ ?_ ?_ ?_
    · simp [Level, Outer]; omega
    · simp only [offset]; split_ifs <;> omega
    · intro k hk hl
      simp only [Outer, offset] at hl ⊢
      split_ifs <;> omega

private theorem rim_wrap {i : ℕ} {d : Bool} (hi : i < p.length) :
    Consecutive p m (i, d, lastTag p i d) (i, d, 0) := by
  have hm := hw.small
  have hh := hw.enough _ hi d
  have hl : 5 ≤ lastTag p i d := Nat.le_add_right _ _
  refine no_middle hw rfl ⟨hi, Nat.zero_le _⟩ ?_ ?_ ?_
  · simp [Level, Outer, hl]
  · simp only [offset]; split_ifs <;> omega
  · intro k hk ht
    simp only [Outer, offset] at hk ht ⊢
    split_ifs <;> omega

end Columns

private def upper (d : Bool) (y : ℝ) : ℝ := if d then -y else y
private def parabola (x : ℝ) := 4 + x * x
private def height (x : ℕ) (o : Prop) [Decidable o] : ℝ := if o then parabola x else 1
private def place {p : Program} (m : ℕ) (x : Peg p) : XY :=
  (axis m x, upper x.val.2.1 (height (axis m x) (Outer x.val.2.2)))

private theorem height_one (x : ℕ) (o : Prop) [Decidable o] : 1 ≤ height x o := by
  unfold height parabola
  split <;> nlinarith [sq_nonneg (x : ℝ)]

private theorem height_eq {x : ℕ} {o t : Prop} [Decidable o] [Decidable t]
    (h : height x o = height x t) : o ↔ t := by
  unfold height parabola at h
  split_ifs at h <;> first | tauto | exfalso; nlinarith [sq_nonneg (x : ℝ)]

private theorem upper_inj {a b : Bool} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : upper a x = upper b y) : a = b ∧ x = y := by
  cases a <;> cases b <;> simp [upper] at h ⊢ <;> linarith

private theorem upper_self (a : Bool) (x : ℝ) : upper a (upper a x) = x := by
  cases a <;> simp [upper]

private theorem upper_linear (a : Bool) (x y t : ℝ) :
    upper a x + t * (upper a y-upper a x) = upper a (x + t * (y-x)) := by
  cases a <;> simp [upper]
  ring

private theorem place_injective {p : Program} {m : ℕ} (hw : Wide p m) :
    Function.Injective (place (p := p) m) := by
  intro a b h
  obtain ⟨hx, hy⟩ := Prod.mk.inj h
  simp only [Nat.cast_inj] at hx
  have hs : ∀ x o [Decidable o], 0 < height x o := fun x o _ => lt_of_lt_of_le zero_lt_one
    (height_one x o)
  obtain ⟨hd, he⟩ := upper_inj (hs _ _) (hs _ _) hy
  rw [hx] at he
  exact Subtype.ext (axis_inj hw _ _ a.property b.property hd (height_eq he) hx)

-- A region on each of the two sheets and a boundary region on the vertical side walls.
private def chord (a b : ℕ) (x : ℝ) := parabola x + (x-a) * (b-x)

private theorem chord_linear (a b : ℕ) (t : ℝ) :
    parabola a + t * (parabola b - parabola a) = chord a b (a + t * (b - (a : ℝ))) := by
  unfold chord parabola
  ring

private theorem chord_large {a b : ℕ} {x : ℝ} (ha : ↑a < x) (hb : x < ↑b) :
    1 < chord a b x := by
  unfold chord parabola
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb), sq_nonneg x]

private theorem chord_mono {a b c d : ℕ} {x : ℝ} (hl : a ≤ c) (hr : d ≤ b)
    (h1 : ↑c < x) (h2 : x < ↑d) : chord c d x ≤ chord a b x := by
  have ha : (a : ℝ) ≤ c := by exact_mod_cast hl
  have hb : (d : ℝ) ≤ b := by exact_mod_cast hr
  exact add_le_add_right (mul_le_mul (sub_le_sub_left ha x) (sub_le_sub_right hb x)
    (sub_nonneg.mpr h2.le) (sub_nonneg.mpr (ha.trans h1.le))) _

private theorem chord_gap {a b c d : ℕ} {x : ℝ} (hl : a < c) (hr : d < b)
    (h1 : ↑c < x) (h2 : x < ↑d) : chord c d x + 1 ≤ chord a b x := by
  have ha : (a : ℝ) + 1 ≤ c := by exact_mod_cast hl
  have hb : (d : ℝ) + 1 ≤ b := by exact_mod_cast hr
  have h := mul_le_mul (show (x-c) + 1 ≤ x-a by linarith)
    (show (d:ℝ)-x + 1 ≤ b-x by linarith) (by linarith) (by linarith)
  unfold chord
  nlinarith

private def spanHeight (a b : ℕ) (x : ℝ) (o : Prop) [Decidable o] :=
  if o then chord a b x else 1

private theorem span_height {a b : ℕ} {x : ℝ} (ha : ↑a < x) (hb : x < ↑b) (o : Prop)
    [Decidable o] : 1 ≤ spanHeight a b x o := by
  unfold spanHeight
  split
  · exact (chord_large ha hb).le
  · exact le_rfl

section Rim
variable {p : Program} {m : ℕ} {h : Balanced p} (hw : Wide p m)

private def Span (m : ℕ) (x y : Peg p) (q : XY) :=
  Consecutive p m x y ∧ (axis m x : ℝ) < q.1 ∧ q.1 < axis m y ∧
    q.2 = upper x.val.2.1 (spanHeight (axis m x) (axis m y) q.1 (Outer x.val.2.2))

private def Wall (m : ℕ) (x y : Peg p) (q : XY) :=
  Upright m x y ∧ q.1 = axis m x ∧ 1 < upper x.val.2.1 q.2 ∧
    upper x.val.2.1 q.2 < parabola q.1

private theorem rim_span {x y : Peg p} {q : XY} (hc : Consecutive p m x y)
    (hq : Meets (place m) x y q) : Span m x y q := by
  obtain ⟨t, h1, h2, rfl⟩ := hq
  obtain ⟨hd, ho⟩ := hc.1
  have hxy : (axis m x : ℝ) < axis m y := by exact_mod_cast hc.2.1
  refine ⟨hc, ?_, ?_, ?_⟩
  · simp only [place, tween]; nlinarith
  · simp only [place, tween]; nlinarith
  · simp only [place, tween, ← hd, upper_linear, height, spanHeight, ← ho]
    split <;> simp [chord_linear]

private theorem rim_wall {x y : Peg p} {q : XY} (hc : Upright m x y)
    (hq : Meets (place m) x y q) : Wall m x y q := by
  obtain ⟨t, h1, h2, rfl⟩ := hq
  have h' := hc
  obtain ⟨hd, ho, ho', hx, _⟩ := h'
  refine ⟨hc, ?_, ?_⟩ <;>
    simp [place, tween, height, ho, ho', hx, ← hd, upper_linear, upper_self]
  have hz : 1 < parabola (axis m y) := by unfold parabola; nlinarith [sq_nonneg (axis m y : ℝ)]
  constructor <;> nlinarith

include hw

private theorem rim_cases {x y : Peg p} {q : XY} (hr : (layout h).Rim x y)
    (hq : Meets (place m) x y q) : Span m x y q ∨ Span m y x q ∨ Wall m x y q ∨ Wall m y x q := by
  suffices hc : Consecutive p m x y ∨ Consecutive p m y x ∨ Upright m x y ∨ Upright m y x by
    exact hc.imp (fun a => rim_span a hq) (fun hs => hs.imp (fun a => rim_span a (meets_comm hq))
      (fun hs => hs.imp (fun a => rim_wall a hq) (fun a => rim_wall a (meets_comm hq))))
  have hv : ∃ b, y.val = panel p b x := by
    rcases hr with hr|hr
    · exact ⟨false, congrArg Subtype.val hr.symm⟩
    · exact ⟨true, congrArg Subtype.val hr.symm⟩
  obtain ⟨b, hv⟩ := hv
  obtain ⟨⟨i, d, j⟩, hi, hj⟩ := x
  simp only [hv, panel]
  change i < p.length at hi
  change j ≤ lastTag p i d at hj
  have ha : 5 ≤ lastTag p i d := Nat.le_add_right _ _
  have hpar : lastTag p i d % 2 = 1 := by unfold lastTag; omega
  have hs : (if b then onTag (lastTag p i d) j else off j) = j + 1 ∧ j < lastTag p i d ∨
      (if b then onTag (lastTag p i d) j else off j) = j - 1 ∧ 0 < j ∨
      j = 0 ∧ (if b then onTag (lastTag p i d) j else off j) = lastTag p i d ∨
      j = lastTag p i d ∧ (if b then onTag (lastTag p i d) j else off j) = 0 := by
    unfold onTag off
    split_ifs <;> omega
  rcases hs with ⟨e, hh⟩|⟨e, hh⟩|⟨e, hh⟩|⟨e, hh⟩
  · rw [e]; exact rim_step hw hi hh
  · rw [e]
    have hs := rim_step hw (j := j - 1) (d := d) hi (by omega)
    dsimp at hs
    rw [Nat.sub_add_cancel hh] at hs
    tauto
  · right; left; rw [hh, e]; exact rim_wrap hw hi
  · left; rw [hh, e]; exact rim_wrap hw hi

end Rim

section RimIntersections
variable {p : Program} {m : ℕ} {x y a b : Peg p} {q : XY} (hw : Wide p m)

private theorem level_symm {x y : Label} (h : Level x y) : Level y x := ⟨h.1.symm, h.2.symm⟩

private theorem level_trans {x y z : Label} (h : Level x y) (k : Level y z) : Level x z :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

private theorem span_excludes (h : Span m x y q) (z : Peg p) (hl : Level x z)
    (hx : q.1 = axis m z) : False := by
  have h1 : axis m x < axis m z := by exact_mod_cast h.2.1.trans_eq hx
  have h2 : axis m z < axis m y := by exact_mod_cast hx.symm.trans_lt h.2.2.1
  exact h2.not_ge (h.1.2.2 _ z.property hl h1)

private theorem span_vertex (h : Span m x y (place m a)) : False := by
  have hl := h.2.1
  have hr := h.2.2.1
  have he : upper a.val.2.1 (height (axis m a) (Outer a.val.2.2)) = _ := h.2.2.2
  have ht := span_height hl hr (Outer x.val.2.2)
  have hp := upper_inj (lt_of_lt_of_le zero_lt_one (height_one _ _))
    (lt_of_lt_of_le zero_lt_one ht) he
  refine span_excludes h a ⟨hp.1.symm, ?_⟩ rfl
  have hh := hp.2
  have hn := chord_large hl hr
  have hu : 1 < parabola (axis m a) := by unfold parabola; nlinarith [sq_nonneg (axis m a : ℝ)]
  by_cases ho : Outer x.val.2.2 <;> by_cases ha : Outer a.val.2.2 <;>
    simp [spanHeight, height, ho, ha] at hh ⊢ <;> linarith

private theorem wall_range (h : Wall m x y q) :
    ∃ r, q.2 = upper x.val.2.1 r ∧ 1 < r ∧ r < parabola q.1 :=
  ⟨upper x.val.2.1 q.2, (upper_self _ _).symm, h.2.2⟩

private theorem wall_vertex (h : Wall m x y (place m a)) : False := by
  obtain ⟨r, he, hr, hp⟩ := wall_range h
  have ht := upper_inj (lt_of_lt_of_le zero_lt_one (height_one _ _)) (by linarith : 0 < r) he
  have hh := ht.2
  change r < parabola (axis m a) at hp
  unfold height at hh
  split at hh <;> linarith

private theorem span_wall (h : Span m x y q) (k : Wall m a b q) : False := by
  obtain ⟨r, he, hr, _⟩ := wall_range k
  have ht := span_height h.2.1 h.2.2.1 (Outer x.val.2.2)
  have hd := (upper_inj (lt_of_lt_of_le zero_lt_one ht) (by linarith : 0 < r)
    (h.2.2.2.symm.trans he)).1
  by_cases ho : Outer x.val.2.2
  · exact span_excludes h b ⟨hd.trans k.1.1, iff_of_true ho k.1.2.2.1⟩
      (k.2.1.trans (congrArg Nat.cast k.1.2.2.2.1))
  · exact span_excludes h a ⟨hd, iff_of_false ho k.1.2.1⟩ k.2.1

include hw

private theorem coincident_spans (h : Span m x y q) (k : Span m a b q) : x = a ∧ y = b := by
  have hx := span_height h.2.1 h.2.2.1 (Outer x.val.2.2)
  have ha := span_height k.2.1 k.2.2.1 (Outer a.val.2.2)
  obtain ⟨hd, he⟩ := upper_inj (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one ha)
    (h.2.2.2.symm.trans k.2.2.2)
  have hl : Level x a := by
    refine ⟨hd, ?_⟩
    have h1 := chord_large h.2.1 h.2.2.1
    have h2 := chord_large k.2.1 k.2.2.1
    by_cases ho : Outer x.val.2.2 <;> by_cases ha : Outer a.val.2.2 <;>
      simp [spanHeight, ho, ha] at he ⊢ <;> linarith
  have aux {i j u v : Peg p} (s : Span m i j q) (t : Span m u v q) (l : Level i u) :
      axis m u ≤ axis m i := by
    by_contra! hlt
    have e := s.1.2.2 _ u.property l hlt
    have he : (axis m u : ℝ) < axis m j := t.2.1.trans s.2.2.1
    exact (show axis m u < axis m j by exact_mod_cast he).not_ge e
  have hu := le_antisymm (aux k h (level_symm hl)) (aux h k hl)
  have he' : x = a := Subtype.ext (axis_inj hw _ _ x.property a.property hl.1 hl.2 hu)
  subst a
  have hl' := level_trans (level_symm h.1.1) k.1.1
  exact ⟨rfl, Subtype.ext (axis_inj hw _ _ y.property b.property hl'.1 hl'.2
    (le_antisymm (h.1.2.2 _ b.property k.1.1 k.1.2.1) (k.1.2.2 _ y.property h.1.1 h.1.2.1)))⟩

private theorem coincident_walls (h : Wall m x y q) (k : Wall m a b q) : x = a ∧ y = b := by
  obtain ⟨r, hr, hr', _⟩ := wall_range h
  obtain ⟨s, hs, hs', _⟩ := wall_range k
  have hd := (upper_inj (by linarith : 0 < r) (by linarith : 0 < s) (hr.symm.trans hs)).1
  have hx : axis m x = axis m a := by exact_mod_cast h.2.1.symm.trans k.2.1
  exact ⟨Subtype.ext (axis_inj hw _ _ x.property a.property hd
    (iff_of_false h.1.2.1 k.1.2.1) hx), Subtype.ext (axis_inj hw _ _ y.property b.property
    (h.1.1.symm.trans (hd.trans k.1.1)) (iff_of_true h.1.2.2.1 k.1.2.2.1)
    (h.1.2.2.2.1.symm.trans (hx.trans k.1.2.2.2.1)))⟩

end RimIntersections

section LinkGeometry
variable {p : Program} {m : ℕ} {h : Balanced p} {x y : Peg p} (hw : Wide p m)

private def limit (p : Program) (m : ℕ) := p.length * m - 1

private def Across (m : ℕ) (x y : Peg p) :=
  x.val.2.1 = y.val.2.1 ∧ Outer x.val.2.2 ∧ Outer y.val.2.2 ∧ axis m x < axis m y ∧
    (axis m x + 1 = axis m y ∨ (x.val, y.val) ∈ paired (sideSockets p x.val.2.1))

private def Vertical (m : ℕ) (x y : Peg p) :=
  x.val.2.1 ≠ y.val.2.1 ∧ axis m x = axis m y ∧ (Outer x.val.2.2 ↔ Outer y.val.2.2) ∧
    (Outer x.val.2.2 → axis m x = 0 ∨ axis m x = limit p m)

include hw

private theorem axis_limit (x : Peg p) : axis m x ≤ limit p m := by
  have hh := Nat.mul_le_mul_right m x.property.1
  rw [Nat.succ_mul] at hh
  have ht := (axis_bounds hw x x.property).2
  unfold limit; omega

private theorem routed (d : Bool) : Proper (axis m) (paired (sideSockets p d)) :=
  properly_routed _ _ [] [] (ordered_axis hw d) (by simp [Stacked]) (by simp [Proper])
    (by simp [Behind]) (by simp [Above])

private theorem link_cases (h : Balanced p) (hx : join p x y) :
    Across m x y ∨ Across m y x ∨ Vertical m x y := by
  have hm := hw.small
  unfold join at hx
  split at hx
  · rename_i hk
    obtain ⟨⟨i, d, j⟩, hi, hj⟩ := x
    change i < p.length at hi
    change j ≤ 5 at hk
    have eq : y.val = baseLink p.length (i, d, j) := hx.symm
    simp only [Across, Vertical, eq, baseLink]
    by_cases h0 : j = 0
    · subst j
      by_cases hn : i + 1 < p.length
      · left
        simp [hn, Outer, axis, offset, Nat.succ_mul]
        omega
      · right; right
        have he : p.length = i + 1 := by omega
        simp [Outer, axis, offset, limit, he, Nat.succ_mul]
        omega
    by_cases h5 : j = 5
    · subst j
      by_cases hn : i = 0
      · right; right; simp [hn, Outer, axis, offset]
      · right; left
        have he : (i - 1) * m + m = i * m := by rw [← Nat.succ_mul, show (i - 1).succ = i by omega]
        simp [hn, Outer, axis, offset]
        omega
    · right; right; simp [h0, h5, Outer, axis]; omega
  · rename_i hk
    have hy : InPage p x.val.2.1 y := mem_terminals.mp
      ((paired_ends (h _)).mem_iff.mp (linked_mem hx))
    have hy' := hy.2.1
    have ho : Outer x.val.2.2 := .inr (by omega)
    have hu : Outer y.val.2.2 := .inr (by have := hy.2.2; omega)
    rcases hx with he|he
    · exact .inl ⟨hy'.symm, ho, hu, (routed hw _).1 _ he, .inr he⟩
    · exact .inr (.inl ⟨hy', hu, ho, (routed hw _).1 _ he, .inr (by rw [hy']; exact he)⟩)

private theorem links_nested {u v : Peg p} (hxy : Across m x y) (huv : Across m u v)
    (hd : x.val.2.1 = u.val.2.1) (hdist : x ≠ u) (hne : y ≠ v) (hxu : x ≠ v) (hyu : y ≠ u) :
    Nested (axis m x) (axis m y) (axis m u) (axis m v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hxy
  obtain ⟨k1, k2, k3, k4, k5⟩ := huv
  have he1 : axis m x ≠ axis m u := fun e => hdist (Subtype.ext
    (axis_inj hw _ _ x.property u.property hd (iff_of_true h2 k2) e))
  have he2 : axis m y ≠ axis m v := fun e => hne (Subtype.ext
    (axis_inj hw _ _ y.property v.property (h1.symm.trans (hd.trans k1)) (iff_of_true h3 k3) e))
  have he3 : axis m x ≠ axis m v := fun e => hxu (Subtype.ext
    (axis_inj hw _ _ x.property v.property (hd.trans k1) (iff_of_true h2 k3) e))
  have he4 : axis m y ≠ axis m u := fun e => hyu (Subtype.ext
    (axis_inj hw _ _ y.property u.property (h1.symm.trans hd) (iff_of_true h3 k2) e))
  rcases h5 with hx|hx <;> rcases k5 with hu|hu
  all_goals try exact (routed hw _).2 _ hx _ (by rw [hd]; exact hu)
  all_goals unfold Nested; omega

end LinkGeometry

-- A connector is drawn by an affine transformation of the fixed template. The two
-- terminal points are on the original link and all other points are strictly to one side.
private noncomputable def strip (x y v u : XY) : XY :=
  (x.1 + u.1 / 10 * (y.1-x.1) + u.2 / 10 * v.1, x.2 + u.1 / 10 * (y.2-x.2) + u.2 / 10 * v.2)

private theorem strip_affine (x y v a b : XY) (t : ℝ) :
    strip x y v (tween a b t) = tween (strip x y v a) (strip x y v b) t := by
  ext <;> simp [strip, tween] <;> ring

private theorem strip_zero (x y v : XY) : strip x y v (coord (false, 0)) = x := by
  simp [coord, pinCoord, strip]

private theorem strip_reverse (x y v : XY) (i : Fin 5) :
    strip y x v (coord (false, i)) = strip x y v (coord (true, i)) := by
  fin_cases i <;> ext <;> norm_num [strip, coord, pinCoord] <;> ring

private theorem strip_injective (x y v : XY)
    (h : (y.1 - x.1) * v.2 ≠ (y.2 - x.2) * v.1) : Function.Injective (strip x y v) := by
  intro a b he
  simp only [strip, Prod.mk.injEq] at he
  have hne := sub_ne_zero.mpr h
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right hne
    linear_combination 10 * v.2 * he.1 - 10 * v.1 * he.2
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_right hne
    linear_combination 10 * (y.1-x.1) * he.2 - 10 * (y.2-x.2) * he.1

private theorem strip_reflect (x y v u : XY) :
    strip x y v u = strip y x v (10-u.1, u.2) := by
  ext <;> simp [strip] <;> ring

private def direction {p : Program} (m : ℕ) (x y : Peg p) : XY :=
  if x.val.2.1 = y.val.2.1 then (0, upper x.val.2.1 1)
  else if (Outer x.val.2.2 ↔ axis m x = 0) then (-1, 0) else (1, 0)

-- On the inner row a rung at either extreme must bend inwards. All other rungs
-- also have disjoint strips, because their abscissas differ by at least one.
private noncomputable def chart {p : Program} (m : ℕ) (x y : Peg p) : XY → XY :=
  strip (place m x) (place m y) (direction m x y)

section Chart
variable {p : Program} {m : ℕ} {x y : Peg p} (hw : Wide p m) (h : Balanced p)

include hw h in
private theorem direction_symm (he : join p x y) : direction m y x = direction m x y := by
  unfold direction
  rcases link_cases hw h he with ha|ha|ha
  · simp [ha.1]
  · simp [ha.1]
  · simp [ha.1, Ne.symm ha.1, ha.2.1, ha.2.2.1]

include hw h in
private theorem chart_reverse (he : join p x y) {q : XY} (ht : Tube (chart m x y) q) :
    Tube (chart m y x) q := by
  obtain ⟨u, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ := ht
  refine ⟨(10-u.1, u.2), ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, h3, h4⟩, ?_⟩
  unfold chart
  rw [direction_symm hw h he, ← strip_reflect]

include hw h in
private theorem chart_injective (he : join p x y) : Function.Injective (chart m x y) := by
  apply strip_injective
  have aux (u v : Peg p) (hu : Across m u v) : (place m u).1 ≠ (place m v).1 := by
    simp only [place]
    exact_mod_cast hu.2.2.2.1.ne
  rcases link_cases hw h he with ha|ha|ha
  · have hn := aux _ _ ha
    simp only [direction, ha.1, ↓reduceIte, upper, mul_ite, mul_neg, mul_one, neg_sub,
      mul_zero, ne_eq]
    split <;> simp only [sub_eq_zero] <;> exact fun h => hn (by linarith)
  · have hn := aux _ _ ha
    simp only [direction, ha.1, ↓reduceIte, upper, mul_ite, mul_neg, mul_one, neg_sub,
      mul_zero, ne_eq]
    split <;> simp only [sub_eq_zero] <;> exact fun h => hn (by linarith)
  · have hne : (place m y).2 ≠ (place m x).2 := by
      intro e
      have hs : ∀ z o [Decidable o], 0 < height z o := fun z o _ =>
        lt_of_lt_of_le zero_lt_one (height_one z o)
      exact ha.1 (upper_inj (hs _ _) (hs _ _) e.symm).1
    unfold direction
    rw [ite_eq_right ha.1]
    split <;>
      simp only [mul_zero, mul_neg, mul_one, neg_sub, ne_eq] <;> exact fun h => hne (by linarith)

end Chart

private def AboveChord {p : Program} (m : ℕ) (x y : Peg p) (q : XY) :=
  Across m x y ∧ (axis m x : ℝ) < q.1 ∧ q.1 < axis m y ∧
    chord (axis m x) (axis m y) q.1 < upper x.val.2.1 q.2 ∧
    upper x.val.2.1 q.2 < chord (axis m x) (axis m y) q.1 + 1

private def Beside {p : Program} (m : ℕ) (x : Peg p) (q : XY) :=
  (axis m x : ℝ) - 1 / 2 < q.1 ∧ q.1 < (axis m x : ℝ) + 1 / 2 ∧
  ((Outer x.val.2.2 ∧ (q.1 < 0 ∨ (limit p m : ℝ) < q.1)) ∨
   (¬Outer x.val.2.2 ∧ 0 < q.1 ∧ q.1 < limit p m ∧ -1 < q.2 ∧ q.2 < 1))

section Strips
variable {p : Program} {m : ℕ} {x y : Peg p} {q : XY} (hw : Wide p m)

private theorem horizontal_tube (ha : Across m x y) (ht : Tube (chart m x y) q) :
    AboveChord m x y q := by
  obtain ⟨u, ⟨⟨hl, hr⟩, hb, hu⟩, rfl⟩ := ht
  have hd := ha.1
  have hx : (axis m x : ℝ) < axis m y := by exact_mod_cast ha.2.2.2.1
  refine ⟨ha, ?_, ?_, ?_⟩ <;>
    simp only [chart, direction, strip, hd, ↓reduceIte, place, height, ha.2.1, ha.2.2.1,
      mul_zero, add_zero, upper_linear, chord_linear]
  · nlinarith
  · nlinarith
  · cases h : y.val.2.1 <;> simp [upper] <;> constructor <;> linarith

include hw in
private theorem vertical_tube (ha : Vertical m x y) (ht : Tube (chart m x y) q) :
    Beside m x q := by
  obtain ⟨u, ⟨⟨hl, hr⟩, hb, hu⟩, rfl⟩ := ht
  have hd := ha.1
  have hx := ha.2.1
  have he := ha.2.2.1
  have hlim : (5 : ℝ) ≤ limit p m := by
    have hp : 0 < p.length := Nat.zero_lt_of_lt x.property.1
    have hh := Nat.mul_le_mul_right m hp
    rw [Nat.one_mul] at hh
    have hm := hw.small
    exact_mod_cast (show 5 ≤ limit p m by unfold limit; omega)
  have hmax : (axis m x : ℝ) ≤ limit p m := by exact_mod_cast axis_limit hw x
  have hraw : (chart m x y u).1 = (axis m x : ℝ) +
      u.2 / 10 * (if (Outer x.val.2.2 ↔ axis m x = 0) then -1 else 1) := by
    simp [chart, strip, place, direction, hd, ← hx, apply_ite Prod.fst]
  unfold Beside
  rw [hraw]
  refine ⟨by split <;> linarith, by split <;> linarith, ?_⟩
  by_cases h : Outer x.val.2.2
  · left
    refine ⟨h, ?_⟩
    rcases ha.2.2.2 h with h0|h0
    · left; simp [h, h0]; linarith
    · right
      have hn : axis m x ≠ 0 := by intro hz; rw [← h0, hz] at hlim; norm_num at hlim
      rw [ite_eq_right (fun e => hn (e.mp h)), h0]
      linarith
  · right
    refine ⟨h, ?_, ?_, ?_⟩
    · by_cases hz : axis m x = 0
      · simp [h, hz]; linarith
      · have : (1:ℝ) ≤ axis m x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        simp [h, hz]; linarith
    · by_cases hz : axis m x = 0 <;> simp [h, hz] <;> linarith
    · have ho := mt he.mpr h
      have hh : y.val.2.1 = !x.val.2.1 := by
        cases h1 : x.val.2.1 <;> cases h2 : y.val.2.1 <;> simp_all
      unfold chart direction
      rw [ite_eq_right hd]
      cases hx : x.val.2.1 <;>
        simp [strip, place, height, h, ho, hh, hx, upper, apply_ite Prod.snd] <;>
        constructor <;> linarith

end Strips

section Exclusion
variable {p : Program} {m : ℕ} {x y a b : Peg p} {q : XY} (hw : Wide p m)

private def InBox (p : Program) (m : ℕ) (q : XY) :=
  0 ≤ q.1 ∧ q.1 ≤ limit p m ∧ ∃ (d : Bool) (r : ℝ), 1 ≤ r ∧ q.2 = upper d r

private theorem not_beside (h : InBox p m q) (k : Beside m x q) : False := by
  obtain ⟨hl, hr, d, r, hb, he⟩ := h
  rcases k.2.2 with ⟨_, h|h⟩|⟨_, _, _, h1, h2⟩
  · exact hl.not_gt h
  · exact hr.not_gt h
  · cases d <;> simp [upper] at he <;> linarith

private theorem above_sign (h : AboveChord m x y q) :
    1 < upper x.val.2.1 q.2 ∧ parabola q.1 < upper x.val.2.1 q.2 := by
  have ht := h.2.2.2.1
  refine ⟨(chord_large h.2.1 h.2.2.1).trans ht, lt_trans ?_ ht⟩
  unfold chord
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h.2.1) (sub_pos.mpr h.2.2.1))

private theorem above_vertex (h : AboveChord m x y (place m a)) : False := by
  obtain ⟨h1, h2⟩ := above_sign h
  obtain ⟨hd, he⟩ := upper_inj (lt_of_lt_of_le zero_lt_one (height_one (axis m a)
    (Outer a.val.2.2))) (zero_lt_one.trans h1) (show (place m a).2 =
      upper x.val.2.1 (upper x.val.2.1 (place m a).2) from (upper_self _ _).symm)
  change parabola (axis m a) < _ at h2
  unfold height at he
  split at he <;> linarith

private theorem above_wall (h : AboveChord m x y q) (k : Wall m a b q) : False := by
  obtain ⟨r, he, h1, h2⟩ := wall_range k
  obtain ⟨ht, hh⟩ := above_sign h
  have hs := (upper_inj (zero_lt_one.trans h1) (zero_lt_one.trans ht)
    (he.symm.trans (upper_self _ _).symm)).2
  exact hh.not_ge (hs.symm.le.trans h2.le)

private theorem above_span (h : AboveChord m x y q) (k : Span m a b q) : False := by
  obtain ⟨ht, _⟩ := above_sign h
  have hr := span_height k.2.1 k.2.2.1 (Outer a.val.2.2)
  obtain ⟨hd, he⟩ := upper_inj (lt_of_lt_of_le zero_lt_one hr) (zero_lt_one.trans ht)
    (k.2.2.2.symm.trans (upper_self _ _).symm)
  have ho : Outer a.val.2.2 := by
    by_contra hn
    simp only [spanHeight, hn, ↓reduceIte] at he
    exact ht.ne he
  rw [spanHeight, ite_eq_left ho] at he
  have hx : axis m x ≤ axis m a := by
    by_contra! hh
    have hu := k.1.2.2 _ x.property ⟨hd, iff_of_true ho h.1.2.1⟩ hh
    have hl : (axis m x : ℝ) < axis m b := h.2.1.trans k.2.2.1
    exact (show axis m x < axis m b by exact_mod_cast hl).not_ge hu
  have hy : axis m b ≤ axis m y := by
    have hl : (axis m a : ℝ) < axis m y := k.2.1.trans h.2.2.1
    exact k.1.2.2 _ y.property ⟨hd.trans h.1.1, iff_of_true ho h.1.2.2.1⟩ (by exact_mod_cast hl)
  exact h.2.2.2.1.not_ge (he.symm.le.trans (chord_mono hx hy k.2.1 k.2.2.1))

include hw

private theorem inBox_place (z : Peg p) : InBox p m (place m z) :=
  ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (axis_limit hw z), _, _, height_one _ _, rfl⟩

private theorem inBox_above (h : AboveChord m x y q) : InBox p m q :=
  ⟨(Nat.cast_nonneg _).trans h.2.1.le, h.2.2.1.le.trans (Nat.cast_le.mpr (axis_limit hw y)),
    _, _, (above_sign h).1.le, (upper_self _ _).symm⟩

private theorem inBox_span (h : Span m x y q) : InBox p m q :=
  ⟨(Nat.cast_nonneg _).trans h.2.1.le, h.2.2.1.le.trans (Nat.cast_le.mpr (axis_limit hw y)),
    _, _, span_height h.2.1 h.2.2.1 _, h.2.2.2⟩

private theorem inBox_wall (h : Wall m x y q) : InBox p m q := by
  obtain ⟨r, he, hr, _⟩ := wall_range h
  exact ⟨by rw [h.2.1]; positivity, by rw [h.2.1]; exact_mod_cast axis_limit hw x,
    _, r, hr.le, he⟩

end Exclusion

section Separation
variable {p : Program} {m : ℕ} {x y a b : Peg p} {q : XY} (hw : Wide p m) (h : Balanced p)

include hw

private theorem nested_separate (hx : AboveChord m x y q) (ha : AboveChord m a b q)
    (h1 : x ≠ a) (h2 : y ≠ b) (h3 : x ≠ b) (h4 : y ≠ a) : False := by
  have hd := (upper_inj (zero_lt_one.trans (above_sign hx).1)
    (zero_lt_one.trans (above_sign ha).1)
    ((upper_self _ _).trans (upper_self _ _).symm)).1
  have hn := links_nested hw hx.1 ha.1 hd h1 h2 h3 h4
  obtain ⟨hu, hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hv, ha1, ha2, ha3, ha4⟩ := ha
  rw [hd] at hx3 hx4
  rcases hn with ⟨e, _⟩|e|e|⟨u, v⟩|⟨u, v⟩
  · exact h1 (Subtype.ext (axis_inj hw _ _ x.property a.property hd
      (iff_of_true hu.2.1 hv.2.1) e))
  · exact (Nat.cast_lt.mpr e : (axis m y : ℝ) < axis m a).not_ge (ha1.trans hx2).le
  · exact (Nat.cast_lt.mpr e : (axis m b : ℝ) < axis m x).not_ge (hx1.trans ha2).le
  · linarith [chord_gap u v ha1 ha2]
  · linarith [chord_gap u v hx1 hx2]

private theorem beside_separate (hx : Beside m x q) (ha : Beside m a q)
    (hy : Vertical m x y) (h1 : x ≠ a) (h2 : y ≠ a) : False := by
  have hq : axis m x = axis m a := by
    have hl := hx.1
    have hr := hx.2.1
    have hl' := ha.1
    have hr' := ha.2.1
    rcases lt_trichotomy (axis m x) (axis m a) with ho|ho|ho
    · have : (axis m x : ℝ) + 1 ≤ axis m a := by exact_mod_cast ho
      linarith
    · exact ho
    · have : (axis m a : ℝ) + 1 ≤ axis m x := by exact_mod_cast ho
      linarith
  have hh : Outer x.val.2.2 ↔ Outer a.val.2.2 := by
    rcases hx.2.2 with ⟨ho, hk⟩|⟨ho, hl, hr, _⟩ <;>
      rcases ha.2.2 with ⟨hu, hj⟩|⟨hu, hl', hr', _⟩
    · exact iff_of_true ho hu
    · cases hk <;> linarith
    · cases hj <;> linarith
    · exact iff_of_false ho hu
  by_cases hd : x.val.2.1 = a.val.2.1
  · exact h1 (Subtype.ext (axis_inj hw _ _ x.property a.property hd hh hq))
  have hy' : y.val.2.1 = a.val.2.1 := by
    have he := hy.1
    cases hx : x.val.2.1 <;> cases ht : y.val.2.1 <;> cases hz : a.val.2.1 <;>
      simp [hx, ht, hz] at hd he ⊢
  exact h2 (Subtype.ext (axis_inj hw _ _ y.property a.property hy'
    (hy.2.2.1.symm.trans hh) (hy.2.1.symm.trans hq)))

include h in
private theorem tube_cases (he : join p x y) (ht : Tube (chart m x y) q) :
    AboveChord m x y q ∨ AboveChord m y x q ∨ (Beside m x q ∧ Vertical m x y) := by
  rcases link_cases hw h he with ha|ha|ha
  · exact Or.inl (horizontal_tube ha ht)
  · exact Or.inr (.inl (horizontal_tube ha (chart_reverse hw h he ht)))
  · exact Or.inr (.inr ⟨vertical_tube hw ha ht, ha⟩)

include h in
private theorem disjoint_charts (hx : Tube (chart m x (mate h x)) q)
    (ha : Tube (chart m a (mate h a)) q) : x = a ∨ mate h x = a := by
  by_contra! hh
  have h1 := hh.1
  have h2 := hh.2
  have hi : Function.Involutive (mate h) := (layout h).backF
  have h3 : x ≠ mate h a := fun e => h2 ((congrArg (mate h) e).trans (hi a))
  have h4 := hi.injective.ne h1
  rcases tube_cases hw h (mate_spec h x) hx with hu|hu|⟨hu, hv⟩ <;>
    rcases tube_cases hw h (mate_spec h a) ha with hr|hr|⟨hr, hs⟩
  · exact nested_separate hw hu hr h1 h4 h3 h2
  · exact nested_separate hw hu hr h3 h2 h1 h4
  · exact not_beside (inBox_above hw hu) hr
  · exact nested_separate hw hu hr h2 h3 h4 h1
  · exact nested_separate hw hu hr h4 h1 h2 h3
  · exact not_beside (inBox_above hw hu) hr
  · exact not_beside (inBox_above hw hr) hu
  · exact not_beside (inBox_above hw hr) hu
  · exact beside_separate hw hu hr hv h1 h2

end Separation

private theorem layout_planar (p : Program) (h : Balanced p) : (layout h).graph.IsPlanar := by
  obtain ⟨m, hw⟩ := has_width p
  refine Wiring.Plan.planar (w := layout h) (s := {
      pos := place m
      chart := fun x => chart m x (mate h x)
      inj := place_injective hw
      chart_inj := fun x => chart_injective hw h (mate_spec h x)
      affine := fun _ => strip_affine _ _ _
      origin := fun _ => strip_zero _ _ _
      mirror := ?_
      avoid := ?_
      separate := fun a b => disjoint_charts hw h a b
      rim_avoid := ?_
      rim_tube := ?_
      rim_disjoint := ?_ })
  · intro x i
    have hi : Function.Involutive (mate h) := (layout h).backF
    change chart m (mate h x) (mate h (mate h x)) _ = chart m x (mate h x) _
    rw [hi x]
    unfold chart
    rw [direction_symm hw h (mate_spec h x), strip_reverse]
  · intro x y ht
    rcases tube_cases hw h (mate_spec h x) ht with ha|ha|⟨ha, _⟩
    · exact above_vertex ha
    · exact above_vertex ha
    · exact not_beside (inBox_place hw y) ha
  · intro x y he z hm
    rcases rim_cases hw he hm with hs|hs|hs|hs
    · exact span_vertex hs
    · exact span_vertex hs
    · exact wall_vertex hs
    · exact wall_vertex hs
  · intro x y z q hr hm ht
    rcases tube_cases hw h (mate_spec h z) ht with ha|ha|⟨ha, _⟩ <;>
      rcases rim_cases hw hr hm with hs|hs|hs|hs
    all_goals first | exact above_span ha hs | exact above_wall ha hs |
      exact not_beside (inBox_span hw hs) ha | exact not_beside (inBox_wall hw hs) ha
  · intro x y z t q h1 h2 hm hn
    rcases rim_cases hw h1 hm with hs|hs|hs|hs <;>
      rcases rim_cases hw h2 hn with hu|hu|hu|hu
    all_goals try exact (span_wall hs hu).elim
    all_goals try exact (span_wall hu hs).elim
    all_goals first | have he := coincident_spans hw hs hu | have he := coincident_walls hw hs hu
    all_goals unfold Same; grind

/-- **SAT reduces to HAMILTONIAN CIRCUIT on 2-connected cubic planar bipartite graphs.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Akiyama, Nishizeki and Saito (1980); Garey and Johnson
(1979), [GT37]. -/
public theorem satDec_polyManyOneRed_hamiltonianCircuitCubicPlanarBipartiteBiconnected :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec :=
  reduction_of_drawings layout_planar

/-! ### Other targets that agree on the outputs -/

/- A decision problem that rejects the empty instance and decides HAMILTONIAN CIRCUIT on the
well-formed cubic planar bipartite instances accepts an output of `coded` exactly when the program
has an accepting run. The case split follows `good_output`; 2-connectivity is not needed. -/
open Classical in
private theorem agree_coded {D : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (hD : ∀ i : HamiltonianCycleUndirectedInstance, HamiltonianCycleUndirected.WellFormed i →
      (Graph i).IsRegularOfDegree 3 → (Graph i).IsPlanar → (Graph i).IsBipartite →
        (D (bitEncode i) = true ↔ HamiltonianCycleUndirectedFeasible i))
    (h0 : D (bitEncode ((0, []) : HamiltonianCycleUndirectedInstance)) = false)
    (p : Program) (hp : 0 < p.length) :
    D (bitEncode (coded p)) = true ↔ ([], []) ∈ run p ([], []) := by
  classical
  unfold coded
  split
  case isFalse h =>
    have hh : ([], []) ∉ run p ([], []) := fun hr => h ((safe_iff p).mpr (balanced_of_run hr))
    simp [h0, hh]
  rename_i h
  have hb := (safe_iff p).mp h
  let _ : Fintype (Peg p) := Fintype.ofSurjective (fun i => (numbering p i).1) fun x => by
    obtain ⟨j, hj⟩ := (numbering p).surjective (x, 0)
    exact ⟨j, congrArg Prod.fst hj⟩
  have hcard : 3 ≤ (output p).1 := by
    have : Nonempty (Peg p) := ⟨⟨(0, false, 5), peg_small p hp _ _ le_rfl⟩⟩
    have he := Fintype.card_congr (numbering p)
    change Fintype.card (Fin (nodes p).length) = Fintype.card (Peg p × Fin 5) at he
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at he
    have := Fintype.card_pos (α := Peg p)
    change 3 ≤ (nodes p).length
    omega
  let e := outputIso hb
  have hdeg : (Graph (output p)).IsRegularOfDegree 3 := by
    intro v
    rw [← e.degree_eq v]
    exact (layout hb).cubic _
  rw [hD (output p) (output_valid hp) hdeg (move_plane e (layout_planar p hb))
    (Colorable.of_hom e.toHom (layout hb).bipartite), ← graph_correct hb hp]
  exact ⟨fun hf => move_tour e hf.2, fun hh => ⟨hcard, move_tour e.symm hh⟩⟩

open Classical in
/-- **SAT reduces to every decision problem that agrees with HAMILTONIAN CIRCUIT on cubic planar
bipartite graphs.** Let `D` be a decision problem on bit strings that rejects the encoding of
the instance `(0, [])` without vertices, and that accepts the encoding of each well-formed
HAMILTONIAN CIRCUIT instance (at least one vertex, simple edge list on `Fin n`) whose graph is
cubic, planar and bipartite exactly when the instance has at least `3` vertices and its graph is
Hamiltonian. Then SAT reduces to `D` in polynomial time.

The proof reuses the map of
`satDec_polyManyOneRed_hamiltonianCircuitCubicPlanarBipartiteBiconnected`: each of its outputs is
`(0, [])` or a well-formed instance with a cubic, planar, bipartite graph. -/
public theorem satDec_polyManyOneRed_of_agree {D : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (hD : ∀ i : HamiltonianCycleUndirectedInstance, HamiltonianCycleUndirected.WellFormed i →
      (Graph i).IsRegularOfDegree 3 → (Graph i).IsPlanar → (Graph i).IsBipartite →
        (D (bitEncode i) = true ↔ HamiltonianCycleUndirectedFeasible i))
    (h0 : D (bitEncode ((0, []) : HamiltonianCycleUndirectedInstance)) = false) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec D := by
  classical
  -- The same map as in `reduction_of_drawings`; only the comparison of the decisions changes.
  apply Cslib.Complexity.PolyManyOneRed.trans ExactHittingSet.satDec_polyManyOneRed_exactHittingSet
  have hc : PolyRaw compile := rawValid.ite (snd.comp rawProgram) (const _)
  have hg : PolyRaw coded := rawSafe.ite rawOutput (const (0, []))
  have hp := decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)))
    (hc.comp hg) (0, [])
  refine ⟨_, hp.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, ?_⟩
  intro x
  simp only [exactHittingSetDec, Function.comp_apply]
  cases he : bitDecode (α := ExactHittingSetInstance) x with
  | none => exact h0.symm
  | some i =>
    have hi : 0 < (compile i).length := by unfold compile; split <;> simp [program]
    simp only [Option.elim_some]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, agree_coded hD h0 (compile i) hi]
    by_cases hw : ExactHittingSet.WellFormed i
    · simp [compile, valid_iff, hw, program_correct i hw]
    · simp [compile, valid_iff, hw, run, turn, side, visit]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnected
