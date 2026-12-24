/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraphDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to partition into cliques on circle graphs

Two guard chords per variable and per clause exhaust the clique budget. A variable's
switch leaves one guard free for wires of its chosen polarity. The three wires of
a clause are pairwise nonadjacent, so at least one must use a variable guard.

The underlying hardness result is Theorem 2.1 of J. M. Keil and L. Stewart,
"Approximating the minimum clique cover and other hard problems in subtree filament graphs",
Discrete Applied Mathematics 154(14) (2006), 1983–1995.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCircleGraph

open MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph (circleGraph)

/-- An instance: the chords, one per vertex, each given by its endpoints `(a, b)`, and the bound
`K`. -/
abbrev PartitionIntoCliquesCircleGraphInstance := List (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: every chord has endpoints `a < b`, all endpoints of all
chords are distinct, and `0 < K ≤ |V|`. -/
def WellFormed (i : PartitionIntoCliquesCircleGraphInstance) : Prop :=
  (∀ c ∈ i.1, c.1 < c.2) ∧ (i.1.flatMap fun c => [c.1, c.2]).Nodup ∧ 0 < i.2 ∧ i.2 ≤ i.1.length

/-- The vertices of the circle graph split into at most `K` cliques: for some `k ≤ K` there is a
block map `c` whose blocks `c⁻¹(j)`, `j : Fin k`, are cliques of the circle graph. -/
def PartitionIntoCliquesCircleGraphFeasible (i : PartitionIntoCliquesCircleGraphInstance) :
    Prop :=
  ∃ k ≤ i.2, ∃ c : Fin i.1.length → Fin k, ∀ j : Fin k, (circleGraph i.1).IsClique {v | c v = j}

open Classical in
/-- PARTITION INTO CLIQUES on circle graphs as a decision problem over bitstrings. -/
noncomputable def partitionIntoCliquesCircleGraphDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PartitionIntoCliquesCircleGraphInstance) x with
  | some i => decide (WellFormed i ∧ PartitionIntoCliquesCircleGraphFeasible i)
  | none => false

section Construction

private abbrev Literal := ℕ × Bool
private abbrev Clause := Literal × Literal × Literal
private abbrev Guard (n m : ℕ) := Fin (n + m) × Fin 2
private abbrev Vertex (n m : ℕ) := Guard n m ⊕ (Fin n ⊕ (Fin m × Fin 3))
private abbrev Pos := ℕ × ℕ

private def literal (C : Clause) (j : ℕ) : Literal :=
  if j = 0 then C.1 else if j = 1 then C.2.1 else C.2.2

private def inRange (n : ℕ) (F : List Clause) : Prop :=
  ∀ c : Fin F.length, ∀ j : Fin 3, (literal F[c.val] j).1 < n

private def satisfiable (F : List Clause) : Prop :=
  ∃ a : ℕ → Bool, ∀ c : Fin F.length, ∃ j : Fin 3, a (literal F[c.val] j).1 = (literal F[c.val] j).2

private def port (b : Bool) : ℕ := if b then 8 else 2

private def width (n m : ℕ) := 40 * n + 3 * m + 5

private def guardPos (n g s e : ℕ) : Pos :=
  (12 * g + if g < n then
    if s = 0 then (if e = 0 then 0 else 4) else (if e = 0 then 6 else 10)
  else
    if s = 0 then (if e = 0 then 0 else 10) else (if e = 0 then 1 else 9), 0)

private def switchPos (v e : ℕ) : Pos := (12 * v + (if e = 0 then 3 else 7), 0)

private def wirePos (n m c j : ℕ) (l : Literal) (e : ℕ) : Pos :=
  let p := 12 * l.1 + port l.2
  if e = 0 then (p, 3 * c + j + 1)
  else (12 * (n + c) + 5, width n m - (3 * p + j + 1))

private def endpoint (n : ℕ) (F : List Clause) (v : Vertex n F.length) (e : Fin 2) : Pos :=
  match v with
  | .inl (g, s) => guardPos n g s e
  | .inr (.inl x) => switchPos x e
  | .inr (.inr (c, j)) => wirePos n F.length c j (literal F[c.val] j) e

private def position (w : ℕ) (p : Pos) : ℕ := w * p.1 + p.2

private def before (p q : Pos) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2

private theorem position_lt {w : ℕ} {p q : Pos} (hp : p.2 < w) (hq : q.2 < w) :
    position w p < position w q ↔ before p q := by
  have step (a b : ℕ) (h : a < b) : w * a + w ≤ w * b := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left w h
  unfold position before
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · have := step _ _ h
    omega
  · simp [h]
  · have := step _ _ h
    omega

private theorem position_inj {w : ℕ} {p q : Pos} (hp : p.2 < w) (hq : q.2 < w)
    (h : position w p = position w q) : p = q := by
  have h₁ := position_lt hp hq
  have h₂ := position_lt hq hp
  rw [h] at h₁ h₂
  simp only [lt_irrefl, false_iff, before] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

private theorem endpoint_minor {n : ℕ} {F : List Clause} (hF : inRange n F)
    (v : Vertex n F.length) (e : Fin 2) : (endpoint n F v e).2 < width n F.length := by
  rcases v with ⟨g, s⟩ | x | ⟨c, j⟩
  · simp [endpoint, guardPos, width]
  · simp [endpoint, switchPos, width]
  · have hc := c.isLt
    have hj := j.isLt
    have hv := hF c j
    fin_cases e <;> simp [endpoint, wirePos, width] <;> omega

private def Cross (n : ℕ) (F : List Clause) (v u : Vertex n F.length) : Prop :=
  (before (endpoint n F v 0) (endpoint n F u 0) ∧
    before (endpoint n F u 0) (endpoint n F v 1) ∧
    before (endpoint n F v 1) (endpoint n F u 1)) ∨
  (before (endpoint n F u 0) (endpoint n F v 0) ∧
    before (endpoint n F v 0) (endpoint n F u 1) ∧
    before (endpoint n F u 1) (endpoint n F v 1))

private theorem cross_comm {n : ℕ} {F : List Clause} {u v : Vertex n F.length} :
    Cross n F u v ↔ Cross n F v u :=
  or_comm

private def varGuard {n m : ℕ} (x : Fin n) (s : Fin 2) : Guard n m :=
  (x.castAdd m, s)

private def clauseGuard {n m : ℕ} (c : Fin m) (s : Fin 2) : Guard n m :=
  (c.natAdd n, s)

private def side (b : Bool) : Fin 2 := if b then 1 else 0

private theorem side_injective : Function.Injective side := by
  intro a b h
  cases a <;> cases b <;> simp_all [side]

private theorem guard_nonadj {n : ℕ} {F : List Clause} (g g' : Guard n F.length) :
    ¬ Cross n F (.inl g) (.inl g') := by
  rcases g with ⟨g, s⟩
  rcases g' with ⟨g', s'⟩
  by_cases hg : (g : ℕ) < n <;> by_cases hg' : (g' : ℕ) < n <;>
    fin_cases s <;> fin_cases s' <;>
    simp [Cross, before, endpoint, guardPos, hg, hg'] <;> omega

private theorem switch_guard {n : ℕ} {F : List Clause} (x : Fin n) (g : Guard n F.length) :
    Cross n F (.inr (.inl x)) (.inl g) ↔ g.1.val = x.val := by
  rcases g with ⟨g, s⟩
  have hx := x.isLt
  by_cases hg : (g : ℕ) < n <;> fin_cases s <;>
    simp [Cross, before, endpoint, guardPos, switchPos, hg] <;> omega

private theorem switch_wire {n : ℕ} {F : List Clause} (hF : inRange n F)
    (x : Fin n) (c : Fin F.length) (j : Fin 3) :
    ¬ Cross n F (.inr (.inl x)) (.inr (.inr (c, j))) := by
  have hx := x.isLt
  have hv := hF c j
  cases h : (literal F[c.val] j).2 <;>
    simp [Cross, before, endpoint, switchPos, wirePos, port, h] <;> omega

private def wireGuard {n : ℕ} {F : List Clause} (hF : inRange n F)
    (c : Fin F.length) (j : Fin 3) : Guard n F.length :=
  varGuard ⟨(literal F[c.val] j).1, hF c j⟩ (side (literal F[c.val] j).2)

private theorem wire_guard {n : ℕ} {F : List Clause} (hF : inRange n F)
    (c : Fin F.length) (j : Fin 3) (g : Guard n F.length) :
    Cross n F (.inr (.inr (c, j))) (.inl g) ↔
      g = wireGuard hF c j ∨ g.1.val = n + c.val := by
  rcases g with ⟨g, s⟩
  have hv := hF c j
  by_cases hg : (g : ℕ) < n <;> fin_cases s <;>
    cases h : (literal F[c.val] j).2 <;>
    simp [Cross, before, endpoint, guardPos, wirePos, wireGuard, varGuard, port, side, h, hg,
      Fin.ext_iff] <;> omega

private theorem same_clause_nonadj {n : ℕ} {F : List Clause} (hF : inRange n F)
    (c : Fin F.length) (i j : Fin 3) :
    ¬ Cross n F (.inr (.inr (c, i))) (.inr (.inr (c, j))) := by
  have hi := i.isLt
  have hj := j.isLt
  have hvi := hF c i
  have hvj := hF c j
  cases h : (literal F[c.val] i).2 <;> cases h' : (literal F[c.val] j).2 <;>
    simp [Cross, before, endpoint, wirePos, port, h, h', width] <;> omega

private theorem same_port_adj {n : ℕ} {F : List Clause} (hF : inRange n F)
    (c d : Fin F.length) (i j : Fin 3) (hcd : c ≠ d)
    (hp : wireGuard hF c i = wireGuard hF d j) :
    Cross n F (.inr (.inr (c, i))) (.inr (.inr (d, j))) := by
  have hvar : (literal F[c.val] i).1 = (literal F[d.val] j).1 :=
    congrArg (fun g : Guard n F.length => g.1.val) hp
  have hside : (literal F[c.val] i).2 = (literal F[d.val] j).2 :=
    side_injective (congrArg Prod.snd hp)
  have hc : c.val ≠ d.val := fun e => hcd (Fin.ext e)
  have hv := hF d j
  have hi := i.isLt
  have hj := j.isLt
  cases h : (literal F[d.val] j).2 <;>
    simp [Cross, before, endpoint, wirePos, hvar, hside, port, h] <;> omega

private theorem endpoint_order {n : ℕ} {F : List Clause} (hF : inRange n F)
    (v : Vertex n F.length) : before (endpoint n F v 0) (endpoint n F v 1) := by
  rcases v with ⟨g, s⟩ | x | ⟨c, j⟩
  · by_cases hg : (g : ℕ) < n <;> fin_cases s <;>
      simp [endpoint, guardPos, before, hg]
  · simp [endpoint, switchPos, before]
  · have hv := hF c j
    cases h : (literal F[c.val] j).2 <;>
      simp [endpoint, wirePos, port, before, h] <;> omega

private theorem endpoint_injective {n : ℕ} {F : List Clause} (hF : inRange n F) :
    Function.Injective (fun a : Vertex n F.length × Fin 2 => endpoint n F a.1 a.2) := by
  rintro ⟨v, e⟩ ⟨u, f⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  clear h
  rcases v with ⟨g, s⟩ | x | ⟨c, i⟩ <;> rcases u with ⟨g', s'⟩ | y | ⟨d, j⟩
  · by_cases hg : (g : ℕ) < n <;> by_cases hg' : (g' : ℕ) < n <;>
      fin_cases s <;> fin_cases s' <;> fin_cases e <;> fin_cases f <;>
      simp [endpoint, guardPos, hg, hg', Fin.ext_iff] at h₁ ⊢ <;> omega
  · by_cases hg : (g : ℕ) < n <;> fin_cases s <;> fin_cases e <;> fin_cases f <;>
      simp [endpoint, guardPos, switchPos, hg] at h₁ <;> omega
  · by_cases hg : (g : ℕ) < n <;> fin_cases s <;> fin_cases e <;> fin_cases f <;>
      cases hb : (literal F[d.val] j).2 <;>
      simp [endpoint, guardPos, wirePos, port, hg, hb] at h₁ <;> omega
  · by_cases hg' : (g' : ℕ) < n <;> fin_cases s' <;> fin_cases e <;> fin_cases f <;>
      simp [endpoint, guardPos, switchPos, hg'] at h₁ <;> omega
  · fin_cases e <;> fin_cases f <;>
      simp [endpoint, switchPos, Fin.ext_iff] at h₁ ⊢ <;> omega
  · fin_cases e <;> fin_cases f <;> cases hb : (literal F[d.val] j).2 <;>
      simp [endpoint, switchPos, wirePos, port, hb] at h₁ <;> omega
  · by_cases hg' : (g' : ℕ) < n <;> fin_cases s' <;> fin_cases e <;> fin_cases f <;>
      cases ha : (literal F[c.val] i).2 <;>
      simp [endpoint, guardPos, wirePos, port, hg', ha] at h₁ <;> omega
  · fin_cases e <;> fin_cases f <;> cases ha : (literal F[c.val] i).2 <;>
      simp [endpoint, switchPos, wirePos, port, ha] at h₁ <;> omega
  · have hi := i.isLt
    have hj := j.isLt
    have hc := hF c i
    have hd := hF d j
    fin_cases e <;> fin_cases f <;>
      cases ha : (literal F[c.val] i).2 <;> cases hb : (literal F[d.val] j).2 <;>
      simp [endpoint, wirePos, port, width, ha, hb, Fin.ext_iff] at h₁ h₂ ⊢ <;> omega

private def vertexIndex (n m : ℕ) : Vertex n m ≃ Fin ((n + m) * 2 + (n + m * 3)) :=
  (finProdFinEquiv.sumCongr
    (((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

private def chord (n : ℕ) (F : List Clause) (v : Vertex n F.length) : ℕ × ℕ :=
  (position (width n F.length) (endpoint n F v 0),
   position (width n F.length) (endpoint n F v 1))

private def chords (n : ℕ) (F : List Clause) :=
  List.ofFn (fun i => chord n F ((vertexIndex n F.length).symm i))

private def instanceOf (n : ℕ) (F : List Clause) : PartitionIntoCliquesCircleGraphInstance :=
  (chords n F, (n + F.length) * 2)

private def chordIndex (n : ℕ) (F : List Clause) : Vertex n F.length ≃ Fin (chords n F).length :=
  (vertexIndex n F.length).trans (finCongr List.length_ofFn.symm)

private theorem get_chord (n : ℕ) (F : List Clause) (v : Vertex n F.length) :
    (chords n F)[chordIndex n F v] = chord n F v := by
  let t := vertexIndex n F.length
  calc
    _ = chord n F (t.symm (t v)) :=
      List.getElem_ofFn (f := fun i => chord n F (t.symm i)) (chordIndex n F v).isLt
    _ = _ := congrArg (chord n F) (t.symm_apply_apply v)

private theorem chord_adj {n : ℕ} {F : List Clause} (hF : inRange n F)
    (v u : Vertex n F.length) :
    (circleGraph (chords n F)).Adj (chordIndex n F v) (chordIndex n F u) ↔ Cross n F v u := by
  simp only [circleGraph, SimpleGraph.fromRel_adj, get_chord, chord,
    position_lt (endpoint_minor hF _ _) (endpoint_minor hF _ _)]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro he
    obtain rfl := (chordIndex n F).injective he
    simp [Cross, before] at h

private theorem ofFn_product {a b : ℕ} {α : Type} (f : Fin a × Fin b → α) :
    List.ofFn (fun i => f (finProdFinEquiv.symm i)) =
      (List.ofFn (fun i => List.ofFn (fun j => f (i, j)))).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  rw [← finProdFinEquiv.symm_apply_apply (i, j)]
  congr 2
  apply Fin.ext
  simp [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]

private theorem wellFormed_instance {n : ℕ} {F : List Clause} (hn : 0 < n) (hF : inRange n F) :
    WellFormed (instanceOf n F) := by
  refine ⟨?_, ?_, by simp [instanceOf]; omega, by simp [instanceOf, chords]⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact (position_lt (endpoint_minor hF _ _) (endpoint_minor hF _ _)).mpr (endpoint_order hF _)
  · let endAt (q : Fin ((n + F.length) * 2 + (n + F.length * 3)) × Fin 2) :=
      position (width n F.length) (endpoint n F ((vertexIndex n F.length).symm q.1) q.2)
    have eq : (chords n F).flatMap (fun p => [p.1, p.2]) =
        List.ofFn (fun i => endAt (finProdFinEquiv.symm i)) := by
      rw [ofFn_product (f := endAt), chords, List.flatMap_def, List.map_ofFn]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext i
      simp [endAt, chord, List.ofFn_succ]
    change ((chords n F).flatMap (fun p => [p.1, p.2])).Nodup
    rw [eq]
    have inj : Function.Injective endAt := by
      rintro ⟨i, e⟩ ⟨j, f⟩ he
      let V := (vertexIndex n F.length).symm
      have ep : (V i, e) = (V j, f) :=
        endpoint_injective hF (position_inj (endpoint_minor hF (V i) e)
          (endpoint_minor hF (V j) f) he)
      obtain ⟨hv, hef⟩ := Prod.mk.inj ep
      exact Prod.ext (V.injective hv) hef
    exact List.nodup_ofFn.mpr (inj.comp finProdFinEquiv.symm.injective)

private def GuardPartition (n : ℕ) (F : List Clause) : Prop :=
  ∃ label : Vertex n F.length → Guard n F.length,
    (∀ g, label (.inl g) = g) ∧
    ∀ ⦃v u⦄, v ≠ u → label v = label u → Cross n F v u

private theorem feasible_iff_guards {n : ℕ} {F : List Clause} (hF : inRange n F) :
    PartitionIntoCliquesCircleGraphFeasible (instanceOf n F) ↔ GuardPartition n F := by
  classical
  simp only [PartitionIntoCliquesCircleGraphFeasible, instanceOf]
  constructor
  · rintro ⟨k, hk, color, clique⟩
    let vcolor := fun v => color (chordIndex n F v)
    have adj {v u : Vertex n F.length} (hne : v ≠ u) (he : vcolor v = vcolor u) :
        Cross n F v u :=
      (chord_adj hF v u).mp (clique (vcolor v) rfl he.symm
        (fun h => hne ((chordIndex n F).injective h)))
    let gcolor : Guard n F.length → Fin k := fun g => vcolor (.inl g)
    have inj : Function.Injective gcolor := by
      intro g g' he
      by_contra hn
      exact guard_nonadj g g' (adj (fun h => hn (Sum.inl.inj h)) he)
    have card : Fintype.card (Guard n F.length) = (n + F.length) * 2 := by simp
    have surj : Function.Surjective gcolor :=
      ((Fintype.bijective_iff_injective_and_card gcolor).mpr
        ⟨inj, le_antisymm (Fintype.card_le_of_injective _ inj) (by simpa [card] using hk)⟩).2
    let eq := Equiv.ofBijective gcolor ⟨inj, surj⟩
    refine ⟨fun v => eq.symm (vcolor v), eq.symm_apply_apply, ?_⟩
    intro v u hne he
    exact adj hne (eq.symm.injective he)
  · rintro ⟨label, -, hlabel⟩
    let gindex : Guard n F.length ≃ Fin ((n + F.length) * 2) := finProdFinEquiv
    refine ⟨_, le_rfl, fun i => gindex (label ((chordIndex n F).symm i)), ?_⟩
    intro j i hi i' hi' hn
    have adj := hlabel (fun h => hn ((chordIndex n F).symm.injective h))
      (gindex.injective (hi.trans hi'.symm))
    simpa using (chord_adj hF _ _).mpr adj

private theorem guard_choice (s : Fin 2) (b : Bool) :
    s ≠ side b ↔ decide (s = 0) = b := by
  revert s b
  decide

private theorem side_not (b : Bool) : side (!b) ≠ side b := by
  cases b <;> decide

private theorem fin_three_slots :
    ∀ i j k : Fin 3, j ≠ i → k ≠ i → (j = i + 1 ↔ k = i + 1) → j = k := by
  decide

private theorem guardPartition_iff {n : ℕ} {F : List Clause} (hF : inRange n F) :
    GuardPartition n F ↔ satisfiable F := by
  classical
  constructor
  · rintro ⟨label, fixed, adj⟩
    have adjGuard (v : Fin n ⊕ (Fin F.length × Fin 3)) :
        Cross n F (.inr v) (.inl (label (.inr v))) :=
      adj (by simp) (fixed _).symm
    have block (x : Fin n) : (label (.inr (.inl x))).1.val = x.val :=
      (switch_guard _ _).mp (adjGuard _)
    let a (x : ℕ) : Bool := if h : x < n then
      decide ((label (.inr (.inl ⟨x, h⟩))).2 = 0) else false
    refine ⟨a, fun c => ?_⟩
    have dest (j : Fin 3) := (wire_guard hF c j _).mp (adjGuard (.inr (c, j)))
    have choose : ∃ j : Fin 3, label (.inr (.inr (c, j))) = wireGuard hF c j := by
      by_contra! h
      have b (j : Fin 3) : (label (.inr (.inr (c, j)))).1.val = n + c.val :=
        (dest j).resolve_left (h j)
      let s (j : Fin 3) := (label (.inr (.inr (c, j)))).2
      obtain ⟨i, j, hij, hs⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by simp)
      have he : label (.inr (.inr (c, i))) = label (.inr (.inr (c, j))) :=
        Prod.ext (Fin.ext ((b i).trans (b j).symm)) hs
      exact same_clause_nonadj hF c i j (adj (by simpa using hij) he)
    obtain ⟨j, hj⟩ := choose
    refine ⟨j, ?_⟩
    let x : Fin n := ⟨(literal F[c.val] j).1, hF c j⟩
    change a x.val = (literal F[c.val] j).2
    simp only [a, x.isLt, dite_eq_left]
    apply (guard_choice _ _).mp
    intro he
    have hg : label (.inr (.inl x)) = wireGuard hF c j :=
      Prod.ext (Fin.ext (block x)) he
    exact switch_wire hF x c j (adj (by simp) (hg.trans hj.symm))
  · rintro ⟨a, ha⟩
    let pick (c : Fin F.length) : Fin 3 := (ha c).choose
    have good (c : Fin F.length) :
        a (literal F[c.val] (pick c)).1 = (literal F[c.val] (pick c)).2 :=
      (ha c).choose_spec
    let slot (c : Fin F.length) (j : Fin 3) : Fin 2 := side (decide (j = pick c + 1))
    let sLabel (x : Fin n) := varGuard (m := F.length) x (side (!a x))
    let wLabel (c : Fin F.length) (j : Fin 3) :=
      if j = pick c then wireGuard hF c j else clauseGuard c (slot c j)
    let label : Vertex n F.length → Guard n F.length
      | .inl g => g
      | .inr (.inl x) => sLabel x
      | .inr (.inr (c, j)) => wLabel c j
    refine ⟨label, fun _ => rfl, ?_⟩
    have hsg (x : Fin n) : Cross n F (.inr (.inl x)) (.inl (sLabel x)) :=
      (switch_guard _ _).mpr rfl
    have hwg (c : Fin F.length) (j : Fin 3) :
        Cross n F (.inr (.inr (c, j))) (.inl (wLabel c j)) := by
      apply (wire_guard hF c j _).mpr
      by_cases h : j = pick c
      · simp [wLabel, h]
      · simp [wLabel, h, clauseGuard]
    have ss (x y : Fin n) (h : sLabel x = sLabel y) : x = y :=
      Fin.ext (congrArg (fun g : Guard n F.length => g.1.val) h)
    have sw (x : Fin n) (c : Fin F.length) (j : Fin 3) : sLabel x ≠ wLabel c j := by
      intro h
      by_cases hj : j = pick c
      · subst j
        simp only [wLabel, ite_eq_left rfl] at h
        have hx : x.val = (literal F[c.val] (pick c)).1 :=
          congrArg (fun g : Guard n F.length => g.1.val) h
        have hs : side (!a x) = side ((literal F[c.val] (pick c)).2) := congrArg Prod.snd h
        rw [hx, good c] at hs
        exact side_not _ hs
      · have he := congrArg (fun g : Guard n F.length => g.1.val) h
        simp [wLabel, hj, sLabel, varGuard, clauseGuard] at he
        have := x.isLt
        omega
    have ww (c d : Fin F.length) (i j : Fin 3) (hne : (c, i) ≠ (d, j))
        (he : wLabel c i = wLabel d j) :
        Cross n F (.inr (.inr (c, i))) (.inr (.inr (d, j))) := by
      by_cases hi : i = pick c <;> by_cases hj : j = pick d
      · simp only [wLabel, ite_eq_left hi, ite_eq_left hj] at he
        have hcd : c ≠ d := by
          rintro rfl
          exact hne (Prod.ext rfl (hi.trans hj.symm))
        exact same_port_adj hF c d i j hcd he
      · have h := congrArg (fun g : Guard n F.length => g.1.val) he
        simp only [wLabel, ite_eq_left hi, ite_eq_right hj] at h
        change (literal F[c.val] i).1 = n + d.val at h
        have := hF c i
        omega
      · have h := congrArg (fun g : Guard n F.length => g.1.val) he
        simp only [wLabel, ite_eq_right hi, ite_eq_left hj] at h
        change n + c.val = (literal F[d.val] j).1 at h
        have := hF d j
        omega
      · simp only [wLabel, ite_eq_right hi, ite_eq_right hj] at he
        have v := congrArg (fun g : Guard n F.length => g.1.val) he
        change n + c.val = n + d.val at v
        have hcd : c = d := Fin.ext (Nat.add_left_cancel v)
        subst d
        have hs : slot c i = slot c j := congrArg Prod.snd he
        have hb := side_injective hs
        have hij := fin_three_slots (pick c) i j hi hj (by simpa using hb)
        exact (hne (Prod.ext rfl hij)).elim
    intro v u hn he
    rcases v with g | x | ⟨c, i⟩ <;> rcases u with g' | y | ⟨d, j⟩
    · exact (hn (congrArg Sum.inl he)).elim
    · apply cross_comm.mpr
      change g = sLabel y at he
      rw [he]
      exact hsg y
    · apply cross_comm.mpr
      change g = wLabel d j at he
      rw [he]
      exact hwg d j
    · change sLabel x = g' at he
      rw [← he]
      exact hsg x
    · exact (hn (by rw [ss x y he])).elim
    · exact (sw x d j he).elim
    · change wLabel c i = g' at he
      rw [← he]
      exact hwg c i
    · exact (sw y c i he.symm).elim
    · exact ww c d i j (fun h => hn (by rw [h])) he

private theorem decision_instance {n : ℕ} {F : List Clause} (hn : 0 < n) (hF : inRange n F) :
    partitionIntoCliquesCircleGraphDec (BitstringEncoding.bitEncode (instanceOf n F)) = true ↔
      satisfiable F := by
  simp only [partitionIntoCliquesCircleGraphDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, wellFormed_instance hn hF, true_and, feasible_iff_guards hF,
    guardPartition_iff hF]

end Construction

section Coloring

open Cslib.Complexity.Karp

private def colorVar (v k : ℕ) : ℕ := 3 * v + k

private def vertexClause (v : ℕ) : Clause :=
  ((colorVar v 0, true), (colorVar v 1, true), (colorVar v 2, true))

private def edgeClause (e : ℕ × ℕ) (k : ℕ) : Clause :=
  ((colorVar e.1 k, false), (colorVar e.2 k, false), (colorVar e.2 k, false))

private def formula (n : ℕ) (es : List (ℕ × ℕ)) : List Clause :=
  (List.range n).map vertexClause ++
    es.flatMap (fun e => [edgeClause e 0, edgeClause e 1, edgeClause e 2])

private theorem vertex_clause_literal (v : ℕ) (j : Fin 3) :
    literal (vertexClause v) j = (colorVar v j, true) := by
  fin_cases j <;> rfl

private theorem edge_clause_literals (e : ℕ × ℕ) (k : ℕ) (j : Fin 3) :
    literal (edgeClause e k) j = (colorVar (if j = 0 then e.1 else e.2) k, false) := by
  fin_cases j <;> rfl

private theorem mem_formula {n : ℕ} {es : List (ℕ × ℕ)} {C : Clause} :
    C ∈ formula n es ↔ (∃ v < n, vertexClause v = C) ∨
      ∃ e ∈ es, ∃ k : Fin 3, edgeClause e k = C := by
  simp only [formula, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  apply or_congr_right
  constructor
  · rintro ⟨e, he, h | h | h⟩
    · exact ⟨e, he, 0, h.symm⟩
    · exact ⟨e, he, 1, h.symm⟩
    · exact ⟨e, he, 2, h.symm⟩
  · rintro ⟨e, he, k, h⟩
    exact ⟨e, he, by fin_cases k <;> simp_all⟩

private theorem formula_inRange {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    inRange (3 * (formula n es).length + 1) (formula n es) := by
  have hn : n ≤ (formula n es).length := by simp [formula]
  intro c j
  have hm := List.getElem_mem (l := formula n es) c.isLt
  have hj := j.isLt
  rcases mem_formula.mp hm with ⟨v, hv, h⟩ | ⟨e, he, k, h⟩
  · rw [← h, vertex_clause_literal]
    simp only [colorVar]
    omega
  · rw [← h, edge_clause_literals]
    have := hb e he
    have := k.isLt
    simp only [colorVar]
    split <;> omega

private theorem satisfiable_formula {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    satisfiable (formula n es) ↔ (edgeGraph n es).Colorable 3 := by
  classical
  rw [colorable_iff_exists_colProper hb]
  have form (a : ℕ → Bool) :
      (∀ c : Fin (formula n es).length, ∃ j : Fin 3,
        a (literal (formula n es)[c.val] j).1 = (literal (formula n es)[c.val] j).2) ↔
      ∀ C ∈ formula n es, ∃ j : Fin 3, a (literal C j).1 = (literal C j).2 := by
    constructor
    · intro h C hc
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hc
      exact hi ▸ h i
    · exact fun h c => h _ (List.getElem_mem c.isLt)
  constructor
  · rintro ⟨a, ha⟩
    have h := (form a).mp ha
    have vh (v : ℕ) (hv : v < n) : ∃ j : Fin 3, a (colorVar v j) = true := by
      obtain ⟨j, hj⟩ := h (vertexClause v) (mem_formula.mpr (Or.inl ⟨v, hv, rfl⟩))
      exact ⟨j, by simpa only [vertex_clause_literal] using hj⟩
    let col (v : ℕ) : Fin 3 := if hv : v < n then (vh v hv).choose else 0
    have col_true (v : ℕ) (hv : v < n) : a (colorVar v (col v)) = true := by
      simpa only [col, dite_eq_left hv] using (vh v hv).choose_spec
    refine ⟨col, fun e he hc => ?_⟩
    obtain ⟨h₁, h₂,-⟩ := hb e he
    obtain ⟨j, hj⟩ := h _ (mem_formula.mpr (Or.inr ⟨e, he, col e.1, rfl⟩))
    rw [edge_clause_literals] at hj
    by_cases hz : j = 0
    · simp [hz, col_true _ h₁] at hj
    · simp [hz, hc, col_true _ h₂] at hj
  · rintro ⟨col, hcol⟩
    let a (x : ℕ) := decide ((col (x / 3)).val = x % 3)
    have test (v : ℕ) (k : Fin 3) : a (colorVar v k) = decide (col v = k) := by
      have hk := k.isLt
      have hd : colorVar v k / 3 = v := by unfold colorVar; omega
      have hm : colorVar v k % 3 = k := by unfold colorVar; omega
      simp [a, hd, hm, Fin.ext_iff]
    refine ⟨a, (form a).mpr ?_⟩
    intro C hC
    rcases mem_formula.mp hC with ⟨v, _, rfl⟩ | ⟨e, he, k, rfl⟩
    · exact ⟨col v, by simp [vertex_clause_literal, test]⟩
    · by_cases h₁ : col e.1 = k
      · have h₂ : col e.2 ≠ k := fun h => hcol e he (h₁.trans h.symm)
        refine ⟨1, ?_⟩
        change a (colorVar e.2 k) = false
        simp [test, h₂]
      · refine ⟨0, ?_⟩
        change a (colorVar e.1 k) = false
        simp [test, h₁]

end Coloring

section Encoding

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)

private theorem ofFn_sum {a b : ℕ} {α : Type} (f : Fin a ⊕ Fin b → α) :
    List.ofFn (fun i => f (finSumFinEquiv.symm i)) =
      List.ofFn (fun i => f (.inl i)) ++ List.ofFn (fun i => f (.inr i)) := by
  rw [List.ofFn_add]
  congr 1 <;> apply congrArg List.ofFn <;> funext i
  · change f (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) = _
    simp
  · change f (finSumFinEquiv.symm (finSumFinEquiv (.inr i))) = _
    simp

private def makeChord (w : ℕ) (p q : Pos) : ℕ × ℕ :=
  (position w p, position w q)

private def makeGuard (n m i j : ℕ) :=
  makeChord (width n m) (guardPos n i j 0) (guardPos n i j 1)

private def makeSwitch (n m i : ℕ) :=
  makeChord (width n m) (switchPos i 0) (switchPos i 1)

private def makeWire (n m i j : ℕ) (l : Literal) :=
  makeChord (width n m) (wirePos n m i j l 0) (wirePos n m i j l 1)

private theorem chords_render (n : ℕ) (F : List Clause) :
    chords n F =
      ((List.range (n + F.length)).flatMap fun i =>
        [makeGuard n F.length i 0, makeGuard n F.length i 1]) ++
      (((List.range n).map (makeSwitch n F.length)) ++
        (F.zipIdx.flatMap fun (C, i) =>
          [makeWire n F.length i 0 C.1, makeWire n F.length i 1 C.2.1,
           makeWire n F.length i 2 C.2.2])) := by
  have zip : F.zipIdx = List.ofFn (fun i : Fin F.length => (F[i.val], i.val)) := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      simp
  let inner := (Equiv.refl (Fin n)).sumCongr
    (finProdFinEquiv (m := F.length) (n := 3))
  let outer := (finProdFinEquiv (m := n + F.length) (n := 2)).sumCongr
    (inner.trans finSumFinEquiv)
  change List.ofFn (fun i => chord n F (outer.symm (finSumFinEquiv.symm i))) = _
  rw [ofFn_sum (fun v => chord n F (outer.symm v))]
  congr 1
  · change List.ofFn (fun i => chord n F (.inl (finProdFinEquiv.symm i))) = _
    rw [ofFn_product (fun v => chord n F (.inl v)), List.flatMap_def,
      ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    simp [chord, endpoint, makeGuard, makeChord, List.ofFn_succ]
  · change List.ofFn (fun i => chord n F (.inr (inner.symm (finSumFinEquiv.symm i)))) = _
    rw [ofFn_sum (fun v => chord n F (.inr (inner.symm v)))]
    congr 1
    · simp only [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
      rfl
    · change List.ofFn
        (fun i => chord n F (.inr (.inr (finProdFinEquiv.symm i)))) = _
      rw [ofFn_product (fun v => chord n F (.inr (.inr v))), zip, List.flatMap_def, List.map_ofFn]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext i
      simp [chord, endpoint, makeWire, makeChord, List.ofFn_succ, literal]

end Encoding

section PolynomialTime

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

variable {α : Type} [BitstringEncoding α]

private theorem rawAdd {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a + g a) :=
  (hf.pair hg).comp BinaryNatArith.natAdd_raw

private theorem rawMul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a * g a) :=
  (hf.pair hg).comp BinaryNatArith.natMul_raw

private theorem rawSub {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a - g a) :=
  (hf.pair hg).comp BinaryNatArith.natSub_raw

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem rawIfLt {β : Type} [BitstringEncoding β] {f g : α → ℕ} {x y : α → β}
    (hf : PolyRaw f) (hg : PolyRaw g) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => if f a < g a then x a else y a) :=
  (PolyRaw.ite (rawLt hf hg) hx hy).congr (fun _ => by simp)

private theorem rawWidth {n m : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) :
    PolyRaw (fun a => width (n a) (m a)) :=
  rawAdd (rawAdd (rawMul (.const 40) hn) (rawMul (.const 3) hm)) (.const 5)

private theorem rawPosition {w : α → ℕ} {p : α → Pos} (hw : PolyRaw w) (hp : PolyRaw p) :
    PolyRaw (fun a => position (w a) (p a)) :=
  rawAdd (rawMul hw (hp.comp .fst)) (hp.comp .snd)

private theorem rawGuardPos {n i : α → ℕ} (hn : PolyRaw n) (hi : PolyRaw i) (s e : ℕ) :
    PolyRaw (fun a => guardPos (n a) (i a) s e) :=
  (rawAdd (rawMul (.const 12) hi) (rawIfLt hi hn (.const _) (.const _))).pair (.const 0)

private theorem rawMakeGuard {n m i : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m)
    (hi : PolyRaw i) (s : ℕ) : PolyRaw (fun a => makeGuard (n a) (m a) (i a) s) :=
  (rawPosition (rawWidth hn hm) (rawGuardPos hn hi s 0)).pair
    (rawPosition (rawWidth hn hm) (rawGuardPos hn hi s 1))

private theorem rawMakeSwitch {n m i : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) (hi : PolyRaw i) :
    PolyRaw (fun a => makeSwitch (n a) (m a) (i a)) := by
  have first (j : ℕ) := rawPosition (rawWidth hn hm)
    ((rawAdd (rawMul (.const 12) hi) (.const j)).pair (.const 0))
  exact (first 3).pair (first 7)

private theorem rawMakeWire {n m i : α → ℕ} {l : α → Literal}
    (hn : PolyRaw n) (hm : PolyRaw m) (hi : PolyRaw i) (hl : PolyRaw l) (j : ℕ) :
    PolyRaw (fun a => makeWire (n a) (m a) (i a) j (l a)) := by
  have hp : PolyRaw (fun a => 12 * (l a).1 + port (l a).2) :=
    rawAdd (rawMul (.const 12) (hl.comp .fst))
      (PolyRaw.ite (hl.comp .snd) (.const 8) (.const 2))
  have hW := rawWidth hn hm
  have hleft := rawAdd (rawAdd (rawMul (.const 3) hi) (.const j)) (.const 1)
  exact (rawPosition hW (hp.pair hleft)).pair (rawPosition hW
      ((rawAdd (rawMul (.const 12) (rawAdd hn hi)) (.const 5)).pair
        (rawSub hW (rawAdd (rawAdd (rawMul (.const 3) hp) (.const j)) (.const 1)))))

private def nvars (F : List Clause) : ℕ := 3 * F.length + 1

private theorem polyInstance : PolyRaw (fun F => instanceOf (nvars F) F) := by
  have hn : PolyRaw nvars := rawAdd (rawMul (.const 3) PolyRaw.length) (.const 1)
  have hm : PolyRaw (fun F : List Clause => F.length) := PolyRaw.length
  have hcount := rawAdd hn hm
  have rg : PolyRaw (fun F => List.range (nvars F + F.length)) :=
    PolyRaw.range hcount (Polynomial.C 4 * Polynomial.X + 1) (fun F => by
      have h := PolyRaw.length_le_encode_list F
      simp [nvars]
      omega)
  have rs : PolyRaw (fun F => List.range (nvars F)) :=
    PolyRaw.range hn (Polynomial.C 3 * Polynomial.X + 1) (fun F => by
      have h := PolyRaw.length_le_encode_list F
      simp [nvars]
      omega)
  have g (j : ℕ) : PolyRaw
      (fun p : List Clause × ℕ => makeGuard (nvars p.1) p.1.length p.2 j) :=
    rawMakeGuard (PolyRaw.fst.comp hn) (PolyRaw.fst.comp hm) .snd j
  have s : PolyRaw (fun p : List Clause × ℕ => makeSwitch (nvars p.1) p.1.length p.2) :=
    rawMakeSwitch (PolyRaw.fst.comp hn) (PolyRaw.fst.comp hm) .snd
  have guards := PolyRaw.listFlatMap
    (f := fun F i => [makeGuard (nvars F) F.length i 0, makeGuard (nvars F) F.length i 1])
    rg ((g 0).cons (g 1).singleton)
  have switches := PolyRaw.listMap (f := fun F => makeSwitch (nvars F) F.length) rs s
  have wi : PolyRaw (fun p : List Clause × (Clause × ℕ) => p.2.2) := PolyRaw.snd.comp .snd
  have wC : PolyRaw (fun p : List Clause × (Clause × ℕ) => p.2.1) := PolyRaw.snd.comp .fst
  have wire {l : List Clause × (Clause × ℕ) → Literal} (hl : PolyRaw l) (j : ℕ) :=
    rawMakeWire (PolyRaw.fst.comp hn) (PolyRaw.fst.comp hm) wi hl j
  have wires := PolyRaw.listFlatMapIdx (h := fun F : List Clause => F)
    (f := fun F (C, i) =>
      [makeWire (nvars F) F.length i 0 C.1, makeWire (nvars F) F.length i 1 C.2.1,
       makeWire (nvars F) F.length i 2 C.2.2]) PolyRaw.id
    ((wire (wC.comp .fst) 0).cons
      ((wire ((wC.comp .snd).comp .fst) 1).cons (wire ((wC.comp .snd).comp .snd) 2).singleton))
  exact ((guards.append (switches.append wires)).pair (rawMul hcount (.const 2))).congr
    fun F => by simp only [instanceOf, chords_render]

private abbrev GraphRecord := List Bool × GraphColoring.GraphColoringInstance

private def vertexCount (q : GraphRecord) : ℕ := min q.2.1 (3 * q.1.length)

private theorem polyFormula : PolyRaw (fun q : GraphRecord => formula (vertexCount q) q.2.2.1) := by
  have hn : PolyRaw (fun q : GraphRecord => q.2.1) := PolyRaw.snd.comp .fst
  have hlen : PolyRaw (fun q : GraphRecord => 3 * q.1.length) :=
    rawMul (.const 3) (PolyRaw.fst.comp PolyRaw.length)
  have hv : PolyRaw vertexCount :=
    (rawIfLt hn hlen hn hlen).congr (fun q => by
      simp only [vertexCount]
      split <;> omega)
  have hr : PolyRaw (fun q => List.range (vertexCount q)) :=
    PolyRaw.range hv Polynomial.X (fun q => by
      have hi := FrameLoop.length_bitEncode_bits q.1
      simp only [vertexCount, PolyRaw.encode_prod, List.length_append, Polynomial.eval_X,
        length_delimit]
      omega)
  have color {β : Type} [BitstringEncoding β] {f : β → ℕ} (hf : PolyRaw f) (j : ℕ) :
      PolyRaw (fun a => colorVar (f a) j) := rawAdd (rawMul (.const 3) hf) (.const j)
  have positive (j : ℕ) : PolyRaw (fun p : GraphRecord × ℕ => (colorVar p.2 j, true)) :=
    (color .snd j).pair (.const true)
  have clauses := PolyRaw.listMap (f := fun _ i => vertexClause i) hr
    ((positive 0).pair ((positive 1).pair (positive 2)))
  have edge (j : ℕ) : PolyRaw (fun p : GraphRecord × (ℕ × ℕ) => edgeClause p.2 j) := by
    have first : PolyRaw (fun p : GraphRecord × (ℕ × ℕ) => (colorVar p.2.1 j, false)) :=
      (color (PolyRaw.snd.comp .fst) j).pair (.const false)
    have second : PolyRaw (fun p : GraphRecord × (ℕ × ℕ) => (colorVar p.2.2 j, false)) :=
      (color (PolyRaw.snd.comp .snd) j).pair (.const false)
    exact first.pair (second.pair second)
  have links := PolyRaw.listFlatMap
    (h := fun q : GraphRecord => q.2.2.1)
    (f := fun _ e => [edgeClause e 0, edgeClause e 1, edgeClause e 2])
    ((PolyRaw.snd.comp .snd).comp .fst) ((edge 0).cons ((edge 1).cons (edge 2).singleton))
  exact clauses.append links

end PolynomialTime

section Reduction

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private theorem encodeE_length (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 2 * es.length ≤ (encodeE n es).length := by
  have h : 2 * es.length ≤
      (es.flatMap fun e => List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ [false])).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append, List.length_replicate]
      omega
  simp only [encodeE, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem reduce_graph_record :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ n es,
      f (encodeE n es) = bitEncode (encodeE n es, GraphColoring.Hardness.target n es) := by
  refine ⟨fun x => delimit (bitEncode x) ++ GraphColoring.Transducer.convF x,
    polyPack polyEncode GraphColoring.Transducer.isPolyTime_convF, fun n es => ?_⟩
  simp only [Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_pair,
    GraphColoring.Hardness.convF_encodeE]

/-- **SAT reduces to PARTITION INTO CLIQUES on circle graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Keil and Stewart (2006), Theorem 2.1; Garey and Johnson
(1979), [GT15]. -/
public theorem satDec_polyManyOneRed_partitionIntoCliquesCircleGraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesCircleGraphDec := by
  obtain ⟨g, hg, ge⟩ := reduce_graph_record
  obtain ⟨f, hf, fe⟩ := polyFormula.comp polyInstance
  refine ⟨f ∘ g ∘ reduceCol, (isPolyTime_reduceCol.comp hg).comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  simp only [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, ge, fe]
  let q := GraphColoring.Hardness.target n es
  have hq : vertexCount (encodeE n es, q) = q.1 := by
    have h := encodeE_length n es
    exact Nat.min_eq_left (by simp only [q, GraphColoring.Hardness.target]; omega)
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, hq]
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1,(hb e he).2.1⟩
  have he : ∀ e ∈ q.2.1, e.1 < q.1 ∧ e.2 < q.1 ∧ e.1 ≠ e.2 := fun e he =>
    let h := (GraphColoring.Hardness.wellFormed_target hr).2 e he
    ⟨h.1, h.2.1, h.2.2.1⟩
  let F := formula q.1 q.2.1
  change (_ ∧ _) ↔ partitionIntoCliquesCircleGraphDec (bitEncode (instanceOf (nvars F) F)) = true
  have bound : inRange (nvars F) F :=
    formula_inRange (fun e hm => ⟨(he e hm).1, (he e hm).2.1⟩)
  exact (and_iff_right hr).trans ((GraphColoring.Hardness.colorable_target_iff hb).symm.trans
    ((satisfiable_formula he).symm.trans (decision_instance (by simp [nvars]) bound).symm))

end Reduction

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesCircleGraph
