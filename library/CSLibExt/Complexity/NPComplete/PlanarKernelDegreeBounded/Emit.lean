/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Truth
public import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
public import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
public import CSLibExt.Computability.Complexity.Karp.HamPathNormal

/-!
# Encoding monotone formulas by kernel arrays

Rows are clauses and columns are the distinct variables occurring in
the formula, in the order of last occurrence given by `hamVars`. Uniform polarity in each
clause ensures a cell can represent every occurrence of one variable
in that clause. For well-formed formulas, the array admits a kernel
exactly when the formula is satisfiable. Both array construction and
checking source well-formedness use polynomial-time list operations
on the canonical encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

open Kernel
open Cslib.Logic.LegacyPL Cslib.Complexity.PolynomialEncoding MetaMathlibExt
open MonotoneThreeSat (MonotoneThreeSatInstance MonotoneThreeSatFeasible)

namespace Emit

open Cslib.Complexity.Karp (hamVars idxOf_getD_hamVars)

/-- Positive, negative, or absent mode for a variable in a clause,
with positive occurrences taking priority. -/
def code (cl : CNFClause) (v : ℕ) : ℕ :=
  if (v,true) ∈ cl then 1 else if (v,false) ∈ cl then 2 else 0

/-- One row per clause and one column per distinct occurring variable. -/
def array (f : CNF) : Grid.ArrayData :=
  ⟨f.length, (hamVars f).length, fun r c => code (f.getD r []) ((hamVars f).getD c 0)⟩

variable {p : MonotoneThreeSatInstance} {cl : CNFClause} {r : ℕ}

private theorem clause_mem (f : CNF) (hr : r < f.length) : f.getD r [] ∈ f := by
  rw [List.getD_eq_getElem _ _ hr]
  exact List.getElem_mem hr

private theorem width (hp : MonotoneThreeSat.WellFormed p) (r : ℕ)
    (hr : r < (array p.2).rows) : 0 < (array p.2).cols := by
  have hc := clause_mem p.2 hr
  have hl := (hp _ hc).1
  have hi : 0 < (p.2.getD r []).length := by omega
  obtain ⟨⟨x,b⟩, hx⟩ := List.exists_mem_of_length_pos hi
  exact List.length_pos_of_mem (List.mem_dedup.mpr (Cslib.CookLevin.mem_varsOf hx hc))

private theorem code_eq (hp : MonotoneThreeSat.WellFormed p) (hc : cl ∈ p.2)
    (v : ℕ) (x y : Bool) : Tile.east (code cl v) x y = true ↔ y = true ∨ (v,x) ∈ cl := by
  have excl (h : (v,true) ∈ cl) (k : (v,false) ∈ cl) : False := by
    rcases (hp _ hc).2.2 with e | e
    · exact Bool.false_ne_true (e _ k)
    exact Ne.symm Bool.false_ne_true (e _ h)
  by_cases h : (v,true) ∈ cl
  · cases x <;> simp [code, h, Tile.east, show (v,false) ∉ cl from excl h]
  by_cases k : (v,false) ∈ cl <;> cases x <;> simp [code, h, k, Tile.east]

private theorem scan_iff (hp : MonotoneThreeSat.WellFormed p) (hr : r < p.2.length)
    (x : ℕ → Bool) (c : ℕ) : (array p.2).scan x r c = true ↔
    ∃ j < c, ((hamVars p.2).getD j 0, x j) ∈ p.2.getD r [] := by
  induction c with
  | zero => simp [Grid.ArrayData.scan]
  | succ c ih =>
    rw [Grid.ArrayData.scan]
    change Tile.east (code _ _) _ _ = true ↔ _
    rw [code_eq hp (clause_mem p.2 hr), ih]
    constructor
    · rintro (⟨j, hj, he⟩ | he)
      · exact ⟨j, by omega, he⟩
      exact ⟨c, by omega, he⟩
    rintro ⟨j, hj, he⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact .inl ⟨j, h, he⟩
    exact .inr he

/-- For well-formed monotone 3-SAT instances, existence of a kernel in
the array graph is equivalent to satisfiability by a list of the
declared length, including when the formula is empty. -/
theorem array_iff (hp : MonotoneThreeSat.WellFormed p) :
    KernelFeasible (array p.2).graph ↔ MonotoneThreeSatFeasible p := by
  rw [Grid.ArrayData.feasible_iff _ (width hp)]
  constructor
  · rintro ⟨x, hx⟩
    let a := List.ofFn (fun i : Fin p.1 => x ((hamVars p.2).idxOf i.val))
    refine ⟨a, List.length_ofFn, ?_⟩
    intro clause hc
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, he⟩ := (scan_iff hp hr x _).mp (hx r hr)
    rw [List.getD_eq_getElem _ _ hr] at he
    refine ⟨_, he, ?_⟩
    have hi : (hamVars p.2).getD j 0 < a.length := by
      rw [show a.length = p.1 from List.length_ofFn]
      exact (hp _ hc).2.1 _ he
    change a.getD _ false = x j
    rw [List.getD_eq_getElem a false hi]
    simp only [a, List.getElem_ofFn, idxOf_getD_hamVars (show j < (hamVars p.2).length from hj)]
  rintro ⟨a, _, ha⟩
  refine ⟨fun j => a.getD ((hamVars p.2).getD j 0) false, ?_⟩
  intro r hr
  apply (scan_iff hp hr _ _).mpr
  have hc := clause_mem p.2 hr
  obtain ⟨⟨v,b⟩, he, hs⟩ := ha _ hc
  have hi : (hamVars p.2).idxOf v < (hamVars p.2).length :=
    List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr (Cslib.CookLevin.mem_varsOf he hc))
  refine ⟨_, hi, ?_⟩
  change a.getD v false = b at hs
  rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi, hs]
  exact he

section Time

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem choose {P : α → Prop} [∀ x, Decidable (P x)] {f h : α → β}
    (hp : Test P) (hf : PolyRaw f) (hh : PolyRaw h) :
    PolyRaw fun x => if P x then f x else h x := by
  refine ((hp.raw (fun _ => inferInstance)).ite hf hh).congr ?_
  simp

private theorem last_occurrence (l : List ℕ) (n : ℕ) :
    ((l.zipIdx n).flatMap fun e =>
      if ∃ d ∈ l.zipIdx n, e.1 = d.1 ∧ e.2 < d.2 then [] else [e.1]) = l.dedup := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    have h : (∃ d ∈ l.zipIdx (n+1), a = d.1 ∧ n < d.2) ↔ a ∈ l := by
      constructor
      · rintro ⟨⟨x,i⟩, he, rfl, _⟩
        obtain ⟨_, _, eq⟩ := List.mem_zipIdx he
        exact eq.symm ▸ List.getElem_mem _
      intro ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      have hm := List.getElem_mem
        (show i < (l.zipIdx (n+1)).length by simpa using hi)
      rw [List.getElem_zipIdx] at hm
      exact ⟨_, hm, rfl, by dsimp; omega⟩
    have tail : ((l.zipIdx (n+1)).flatMap fun e =>
        if ∃ d ∈ (a,n) :: l.zipIdx (n+1), e.1 = d.1 ∧ e.2 < d.2 then [] else [e.1]) =
        l.dedup := by
      refine Eq.trans ?_ (ih (n+1))
      apply List.flatMap_congr
      rintro ⟨x,i⟩ he
      have hi := (List.mem_zipIdx he).1
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, show ¬i < n by omega,
        and_false, false_or]
    rw [List.zipIdx_cons, List.flatMap_cons, List.dedup_cons, tail]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, lt_self_iff_false,
      and_false, false_or, h]
    split <;> simp

private theorem raw_dedup : PolyRaw (fun l : List ℕ => l.dedup) := by
  let late (p : List ℕ × ℕ × ℕ) : Prop :=
    ∃ d ∈ p.1.zipIdx, p.2.1 = d.1 ∧ p.2.2 < d.2
  have h : Test late := by
    apply Test.some (R := fun (p : List ℕ × ℕ × ℕ) (d : ℕ × ℕ) => p.2.1 = d.1 ∧ p.2.2 < d.2)
      (PolyRaw.fst.comp PolyRaw.zipIdx)
    exact (Test.eq (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))
      (PolyRaw.snd.comp PolyRaw.fst)).conj
      (Test.lt (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)) (PolyRaw.snd.comp PolyRaw.snd))
  classical
  refine (PolyRaw.listFlatMapIdx (f := fun l e => if late (l,e) then [] else [e.1])
    PolyRaw.id (choose (P := late) h PolyRaw.nil (PolyRaw.snd.comp PolyRaw.fst).singleton)).congr ?_
  exact fun l => last_occurrence l 0

/-- The list of distinct labels is polynomial-time computable from
the canonical encoding of the formula. -/
theorem raw_hamVars : PolyRaw hamVars :=
  (PolyRaw.listFlatMap (f := fun (_ : CNF) (cl : CNFClause) => cl.map Prod.fst) PolyRaw.id
    (PolyRaw.listMap (f := fun _ (a : ℕ × Bool) => a.1) PolyRaw.snd
      (PolyRaw.snd.comp PolyRaw.fst))).comp raw_dedup

private theorem raw_code : PolyRaw (fun p : CNFClause × ℕ => code p.1 p.2) := by
  have mem (b : Bool) : Test fun p : CNFClause × ℕ => (p.2,b) ∈ p.1 := by
    have he : Test fun p : (CNFClause × ℕ) × ℕ × Bool => p.2.2 = b :=
      (Test.truth (PolyRaw.boolOp (· == ·) (PolyRaw.snd.comp PolyRaw.snd)
        (PolyRaw.const b))).congr fun _ => by simp
    have hm := Test.some (R := fun (p : CNFClause × ℕ) (a : ℕ × Bool) => p.2 = a.1 ∧ a.2 = b)
      PolyRaw.fst
      ((Test.eq (PolyRaw.fst.comp PolyRaw.snd) (PolyRaw.snd.comp PolyRaw.fst)).conj he)
    exact hm.congr fun p => by simp [eq_comm]
  exact choose (mem true) (PolyRaw.const 1)
    (choose (mem false) (PolyRaw.const 2) (PolyRaw.const 0))

private theorem raw_core : PolyRaw Tile.core := by
  unfold Tile.core Tile.select
  exact choose (Test.eq PolyRaw.id (PolyRaw.const 1)) (PolyRaw.const Tile.arcs1)
    (choose (Test.eq PolyRaw.id (PolyRaw.const 2))
      (PolyRaw.const Tile.arcs2) (PolyRaw.const Tile.arcs0))

private def block (rows cols r c k : ℕ) : List Arc :=
  let g := Grid.ArrayData.mk rows cols (fun _ _ => k)
  g.internal r c ++ g.extra r c

private theorem raw_block {rows cols r c k : α → ℕ} (hn : PolyRaw rows) (hm : PolyRaw cols)
    (hr : PolyRaw r) (hc : PolyRaw c) (hk : PolyRaw k) :
    PolyRaw fun a => block (rows a) (cols a) (r a) (c a) (k a) := by
  let g (a) := Grid.ArrayData.mk (rows a) (cols a) (fun _ _ => k a)
  have base : PolyRaw (fun a => 40 * (cols a * r a + c a)) :=
    PolyRaw.natMul (PolyRaw.const 40) ((hm.natMul hr).natAdd hc)
  have label (i : ℕ) : PolyRaw (fun a => (g a).label (r a) (c a) i) :=
    base.natAdd (PolyRaw.const i)
  have edge (i j : ℕ) := ((label i).pair (label j)).singleton
  have hcore : PolyRaw fun a => (g a).internal (r a) (c a) := by
    apply PolyRaw.listMap (f := fun a (e : Arc) =>
      ((g a).label (r a) (c a) e.1, (g a).label (r a) (c a) e.2)) (hk.comp raw_core)
    exact ((PolyRaw.fst.comp base).natAdd (PolyRaw.snd.comp PolyRaw.fst)).pair
      ((PolyRaw.fst.comp base).natAdd (PolyRaw.snd.comp PolyRaw.snd))
  have r1 := hr.natAdd (PolyRaw.const 1)
  have c1 := hc.natAdd (PolyRaw.const 1)
  have right : PolyRaw (fun a => (g a).label (r a) (c a + 1) 1) :=
    ((PolyRaw.const 40).natMul ((hm.natMul hr).natAdd c1)).natAdd (PolyRaw.const 1)
  have down : PolyRaw (fun a => (g a).label (r a + 1) (c a) 0) :=
    ((PolyRaw.const 40).natMul ((hm.natMul r1).natAdd hc)).natAdd (PolyRaw.const 0)
  exact hcore.append (((choose (Test.eq hr (PolyRaw.const 0))
    ((edge 0 36).append (edge 36 0)) PolyRaw.nil).append
    (choose (Test.eq c1 hm) ((edge 37 38).append ((edge 38 39).append
      ((edge 39 37).append (edge 37 35)))) (right.pair (label 35)).singleton)).append
    (choose (Test.lt r1 hn) (down.pair (label 25)).singleton PolyRaw.nil))

private def entry (z : CNF × CNFClause × ℕ) (q : ℕ × ℕ) : List Arc :=
  block z.1.length (hamVars z.1).length z.2.2 q.2 (code z.2.1 q.1)

private def line (f : CNF) (p : CNFClause × ℕ) : List Arc :=
  (hamVars f).zipIdx.flatMap (entry (f,p))

private def emit (f : CNF) : List Arc :=
  f.zipIdx.flatMap (line f)

private theorem emit_eq (f : CNF) : emit f = (array f).arcs := by
  unfold emit line Grid.ArrayData.arcs
  change _ = (List.range f.length).flatMap fun r =>
    (List.range (hamVars f).length).flatMap fun c => (array f).internal r c ++ (array f).extra r c
  rw [List.range_eq_range' (n := f.length), ← List.zipIdx_map_snd 0 f, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨cl,r⟩ hr
  rw [List.range_eq_range', ← List.zipIdx_map_snd, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨v,c⟩ hc
  obtain ⟨_, hr, e⟩ := List.mem_zipIdx hr
  obtain ⟨_, hc, h⟩ := List.mem_zipIdx hc
  rw [e, h]
  simp only [zero_add] at hr hc
  change block f.length (hamVars f).length r c (code _ _) =
    block f.length (hamVars f).length r c (code (f.getD r []) ((hamVars f).getD c 0))
  rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc]
  rfl

private theorem raw_entry :
    PolyRaw (fun p : (CNF × CNFClause × ℕ) × ℕ × ℕ => entry p.1 p.2) := by
  unfold entry
  exact raw_block (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.length))
    (PolyRaw.fst.comp (PolyRaw.fst.comp (raw_hamVars.comp PolyRaw.length)))
    (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)) (PolyRaw.snd.comp PolyRaw.snd)
    (((PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)).pair
      (PolyRaw.snd.comp PolyRaw.fst)).comp raw_code)

private theorem raw_line : PolyRaw (fun z : CNF × CNFClause × ℕ => line z.1 z.2) :=
  PolyRaw.listFlatMapIdx (f := entry) (PolyRaw.fst.comp raw_hamVars) raw_entry

private theorem raw_emit : PolyRaw emit :=
  PolyRaw.listFlatMapIdx (f := line) PolyRaw.id raw_line

/-- Constructing the entire array graph, including its vertex count, is
polynomial-time on canonical formula encodings. -/
theorem raw_graph : PolyRaw (fun f => (array f).graph) := by
  have h := (PolyRaw.const 40).natMul ((raw_hamVars.comp PolyRaw.length).natMul PolyRaw.length)
  exact h.pair (raw_emit.congr emit_eq)

end Time

/-- Length three, variable bounds, and a common sign within each
clause are polynomial-time testable on encoded instances. -/
theorem valid : Test MonotoneThreeSat.WellFormed := by
  unfold MonotoneThreeSat.WellFormed
  apply Test.all PolyRaw.snd
  apply Test.conj (Test.eq (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3))
  apply Test.conj
  · apply Test.all PolyRaw.snd
    exact Test.lt (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))
  apply Test.disj
  · apply Test.all PolyRaw.snd
    exact Test.truth (PolyRaw.snd.comp PolyRaw.snd)
  apply Test.all PolyRaw.snd
  exact (Test.truth (PolyRaw.snd.comp PolyRaw.snd)).neg.congr fun _ => by simp

open Classical in
/-- Emit the array for a well-formed monotone 3-SAT instance and a
loop for a malformed one. -/
noncomputable def reduce (p : MonotoneThreeSatInstance) : KernelInstance :=
  if MonotoneThreeSat.WellFormed p then (array p.2).graph else (1, [(0,0)])

/-- The instance transformation is polynomial-time on canonical encodings. -/
theorem raw_reduce : PolyRaw reduce := by
  classical
  exact choose valid (PolyRaw.snd.comp raw_graph) (PolyRaw.const (1, [(0,0)]))

/-- Validity and feasibility together are preserved and reflected by
the transformation, including malformed source instances. -/
theorem reduce_iff (p : MonotoneThreeSatInstance) :
    WellFormed (reduce p) ∧ KernelFeasible (reduce p) ↔
      MonotoneThreeSat.WellFormed p ∧ MonotoneThreeSatFeasible p := by
  unfold reduce
  split
  · rename_i h
    simp [Grid.ArrayData.wellFormed, h, array_iff h]
  rename_i h
  simp [h, WellFormed, Kernel.WellFormed]

end Emit

end MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded
