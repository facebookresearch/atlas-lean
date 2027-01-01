/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimizingDummyActivitiesPertDefs
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.FinCases
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to minimizing dummy activities in PERT networks

The reduction goes through vertex cover. Each vertex has two neighbors in an attached
triangle gadget and misses at least one edge of that gadget. The precedence graph has tasks
for vertices and edges, with precedence given by incidence. A distinguished task precedes
all edge tasks. The incidence constraints force two dummy arcs per edge, and a vertex cover
determines how to route the distinguished task to all edge tasks within the remaining budget.

The reduction writes the arc list by a bounded iteration over framed records and uses
binary arithmetic to write the instance's task count and dummy budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert

open Relation

private def Incident {V E : Type} (ends : E → V × V) (v : V) (e : E) : Prop :=
  v = (ends e).1 ∨ v = (ends e).2

private def Supports {V E : Type} (ends : E → V × V) : Option V → E → Prop
  | none, _ => True
  | some v, e => Incident ends v e

/-- Distinct edge labels have distinct endpoint sets. Every vertex lies on at least two
edges and misses some edge. -/
private structure Separated {V E : Type} (ends : E → V × V) : Prop where
  loopless : ∀ e, (ends e).1 ≠ (ends e).2
  unique : ∀ {e e'}, Incident ends (ends e).1 e' → Incident ends (ends e).2 e' → e = e'
  degree : ∀ v, ∃ e e', e ≠ e' ∧ Incident ends v e ∧ Incident ends v e'
  misses : ∀ v, ∃ e, ¬ Incident ends v e

private theorem Separated.row {V E : Type} {ends : E → V × V} (h : Separated ends)
    (v : V) (w : Option V) (hs : ∀ e, Supports ends w e → Incident ends v e) :
    w = some v := by
  cases w with
  | none =>
    obtain ⟨e, he⟩ := h.misses v
    exact (he (hs e trivial)).elim
  | some w =>
    by_contra hne
    have hn : w ≠ v := fun he => hne (congrArg some he)
    obtain ⟨e, e', he, hw, hw'⟩ := h.degree w
    have hu := hs e hw
    have hu' := hs e' hw'
    apply he
    apply h.unique <;> unfold Incident at hw hu hw' hu' ⊢ <;> grind

private theorem Separated.col {V E : Type} {ends : E → V × V} (h : Separated ends)
    (e e' : E) (hs : ∀ v, Supports ends v e → Supports ends v e') : e = e' :=
  h.unique (hs (some (ends e).1) (Or.inl rfl)) (hs (some (ends e).2) (Or.inr rfl))

private def Precedes {I V E : Type} (row : Option V → I) (col : E → I)
    (ends : E → V × V) (i j : I) : Prop :=
  ∃ v e, i = row v ∧ j = col e ∧ Supports ends v e

private theorem precedes_iff {I V E : Type} {row : Option V → I} {col : E → I}
    {ends : E → V × V} (hr : Function.Injective row) (hc : Function.Injective col)
    (v : Option V) (e : E) :
    Precedes row col ends (row v) (col e) ↔ Supports ends v e := by
  constructor
  · rintro ⟨v', e', hv, he, h⟩
    rwa [hr hv, hc he]
  · exact fun h => ⟨v, e, rfl, rfl, h⟩

private theorem transGen_precedes {I V E : Type} {row : Option V → I} {col : E → I}
    {ends : E → V × V} (hd : ∀ v e, row v ≠ col e) {i j : I} :
    TransGen (Precedes row col ends) i j ↔ Precedes row col ends i j := by
  refine ⟨fun h => ?_, TransGen.single⟩
  induction h with
  | single _ => assumption
  | tail _ h ih =>
    obtain ⟨_, e, _, rfl, _⟩ := ih
    obtain ⟨v, _, hve, _, _⟩ := h
    exact (hd v e hve.symm).elim

private def Cover {V E : Type} (ends : E → V × V) (S : Finset V) : Prop :=
  ∀ e, (ends e).1 ∈ S ∨ (ends e).2 ∈ S

open Classical in
private theorem cover_of_realization {n m k : ℕ} {V E : Type} [Fintype E]
    (row : Option V → Fin n) (col : E → Fin n) (ends : E → V × V)
    (hr : Function.Injective row) (hc : Function.Injective col)
    (hd : ∀ v e, row v ≠ col e) (hs : Separated ends)
    (tail head : Fin n → Fin m) (A : Finset (Fin m × Fin m))
    (events : ∀ x, ∃ i, tail i = x ∨ head i = x)
    (tasks : ∀ i, (tail i, head i) ∈ A)
    (taskInj : Function.Injective (fun i => (tail i, head i)))
    (bound : A.card ≤ n + (2 * Fintype.card E + k))
    (acyclic : ∀ x, ¬ TransGen (fun a b => (a, b) ∈ A) x x)
    (realizes : ∀ i j, ReflTransGen (fun a b => (a, b) ∈ A) (head i) (tail j) ↔
      Precedes row col ends i j) :
    ∃ S : Finset V, S.card ≤ k ∧ Cover ends S := by
  let R := ReflTransGen (fun a b => (a, b) ∈ A)
  let H := head ∘ row
  let T := tail ∘ col
  have ht (v : Option V) (e : E) : R (H v) (T e) ↔ Supports ends v e :=
    (realizes _ _).trans (precedes_iff hr hc _ _)
  have hh {v w} (h : R (H (some v)) (H w)) : w = some v :=
    hs.row v w fun e he => (ht _ _).mp (h.trans ((ht _ _).mpr he))
  have tt {e e'} (h : R (T e) (T e')) : e = e' :=
    hs.col e e' fun v hv => (ht _ _).mp (((ht _ _).mpr hv).trans h)
  have hH : Function.Injective H := by
    intro v w h
    cases v with
    | none =>
      cases w with
      | none => rfl
      | some w =>
        have h' : R (H (some w)) (H none) := by rw [h]
        exact (Option.some_ne_none w (hh h').symm).elim
    | some v => exact (hh (show R (H (some v)) (H w) by rw [h])).symm
  have hT : Function.Injective T := fun _ _ h => tt (by rw [h])
  have separate (v : Option V) (e : E) : H v ≠ T e := by
    intro h
    have reach (w : V) (hw : Incident ends w e) : v = some w :=
      hh (show R (H (some w)) (H v) by rw [h]; exact (ht _ _).2 hw)
    exact hs.loopless e (Option.some.inj ((reach _ (Or.inl rfl)).symm.trans
      (reach _ (Or.inr rfl))))
  have middle {v : Option V} {e : E} {x : Fin m} (h₁ : R (H v) x) (h₂ : R x (T e)) :
      (∃ w, H w = x) ∨ x = T e := by
    obtain ⟨i, hi | hi⟩ := events x
    · obtain ⟨_, e', _, he', _⟩ := (realizes (row v) i).mp (hi ▸ h₁)
      have heq : T e' = x := (congrArg tail he').symm.trans hi
      exact Or.inr (heq.symm.trans (congrArg T (tt (heq ▸ h₂))))
    · obtain ⟨w, _, hw, _, _⟩ := (realizes i (col e)).mp (hi ▸ h₂)
      exact Or.inl ⟨w, (congrArg head hw).symm.trans hi⟩
  have dummy {v : Option V} {e : E} {a b : Fin m} (ha : R (H v) a) (hb : R b (T e)) :
      (a, b) ∉ Finset.univ.image (fun i => (tail i, head i)) := by
    intro hm
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨_, e', _, hi, _⟩ := (realizes _ _).mp ha
    obtain ⟨w, _, hi', _, _⟩ := (realizes _ _).mp hb
    exact hd w e' (hi'.symm.trans hi)
  have mandatory (v : V) (e : E) (hv : Incident ends v e) : (H (some v), T e) ∈ A := by
    rcases ReflTransGen.cases_head ((ht (some v) e).mpr hv) with he | ⟨x, hx, hx'⟩
    · exact (separate _ _ he).elim
    · rcases middle (ReflTransGen.single hx) hx' with ⟨w, rfl⟩ | rfl
      · have hw := hh (ReflTransGen.single hx)
        subst w
        exact (acyclic _ (TransGen.single hx)).elim
      · exact hx
  let vEnd (p : E × Bool) := if p.2 then (ends p.1).1 else (ends p.1).2
  let arc (p : E × Bool) := (H (some (vEnd p)), T p.1)
  have hArc : Function.Injective arc := by
    rintro ⟨e, b⟩ ⟨e', b'⟩ h
    obtain ⟨hv, he⟩ := Prod.mk.inj h
    change T e = T e' at he
    have he' := hT he
    subst e'
    have hv' := Option.some.inj (hH hv)
    cases b <;> cases b' <;> simp_all [vEnd, hs.loopless e, (hs.loopless e).symm]
  have hend (p : E × Bool) : Incident ends (vEnd p) p.1 := by
    rcases p with ⟨e, b⟩
    cases b <;> simp [vEnd, Incident]
  let D := Finset.univ.image arc
  let B := A.filter (fun p => p.1 = H none ∧ ∃ e, R p.2 (T e))
  let J := Finset.univ.image (fun i => (tail i, head i))
  have hD : D ⊆ A := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact mandatory _ _ (hend q)
  have hJ : J ⊆ A := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact tasks i
  have dJ : Disjoint D J := by
    rw [Finset.disjoint_left]
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact dummy (v := some (vEnd q)) (e := q.1) ReflTransGen.refl ReflTransGen.refl
  have bJ : Disjoint B J := by
    rw [Finset.disjoint_left]
    intro p hp
    obtain ⟨_, he, e, ht'⟩ := Finset.mem_filter.mp hp
    exact dummy (v := none) (e := e) (by rw [he]) ht'
  have bd : Disjoint B D := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨_, h, _⟩ := Finset.mem_filter.mp hp
    exact Option.some_ne_none _ (hH h)
  have bnd : B.card ≤ k := by
    have h := Finset.card_le_card (show (B ∪ D) ∪ J ⊆ A from
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) hD) hJ)
    rw [Finset.card_union_of_disjoint (disjoint_sup_left.mpr ⟨bJ, dJ⟩),
      Finset.card_union_of_disjoint bd] at h
    simp only [D, J, Finset.card_image_of_injective _ hArc,
      Finset.card_image_of_injective _ taskInj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin] at h
    omega
  have chooseVertex (p : B) : ∃ v : V, ∀ e, R p.val.2 (T e) → Incident ends v e := by
    obtain ⟨_, he, e₀, h₀⟩ := Finset.mem_filter.mp p.property
    have hstep : (H none, p.val.2) ∈ A := he ▸ (Finset.mem_filter.mp p.property).1
    rcases middle (ReflTransGen.single hstep) h₀ with ⟨w, hw⟩ | hw
    · cases w with
      | none => exact (acyclic _ (TransGen.single (hw ▸ hstep))).elim
      | some v => exact ⟨v, fun e h => (ht (some v) e).mp (hw ▸ h)⟩
    · refine ⟨(ends e₀).1, fun e he' => ?_⟩
      have := tt (show R (T e₀) (T e) from hw ▸ he')
      subst e
      exact Or.inl rfl
  let S := B.attach.image (fun p => (chooseVertex p).choose)
  refine ⟨S, (Finset.card_image_le.trans (by simpa using bnd)), ?_⟩
  intro e
  rcases ReflTransGen.cases_head ((ht none e).mpr trivial) with he | ⟨x, hx, hx'⟩
  · exact (separate _ _ he).elim
  · let p : B := ⟨(H none, x), Finset.mem_filter.mpr ⟨hx, rfl, e, hx'⟩⟩
    have hp : (chooseVertex p).choose ∈ S := Finset.mem_image.mpr ⟨p, by simp, rfl⟩
    rcases (chooseVertex p).choose_spec e hx' with h | h
    · exact Or.inl (h ▸ hp)
    · exact Or.inr (h ▸ hp)

open Classical in
private theorem feasible_of_cover {i : MinimizingDummyActivitiesInstance} {V E : Type}
    [Fintype E] (row : Option V → Fin i.1) (col : E → Fin i.1) (ends : E → V × V)
    (hr : Function.Injective row) (hd : ∀ v e, row v ≠ col e)
    (graph : ∀ x y, (Graph i).Adj x y ↔ Precedes row col ends x y)
    (S : Finset V) (cover : Cover ends S) (bound : 2 * Fintype.card E + S.card ≤ i.2.2) :
    MinimizingDummyActivitiesFeasible i := by
  let ev : Fin i.1 ⊕ Fin i.1 ≃ Fin (i.1 + i.1) := finSumFinEquiv
  let L (x : Fin i.1) := ev (.inl x)
  let H (x : Fin i.1) := ev (.inr x)
  let job (x : Fin i.1) := (L x, H x)
  let inc (p : E × Bool) :=
    (H (row (some (if p.2 then (ends p.1).1 else (ends p.1).2))), L (col p.1))
  let select (v : V) := (H (row none), H (row (some v)))
  let J := Finset.univ.image job
  let D := Finset.univ.image inc
  let B := S.image select
  let A := (J ∪ D) ∪ B
  have mem {a b} (h : (a, b) ∈ A) :
      (∃ x, a = L x ∧ b = H x) ∨
      (∃ v e, Incident ends v e ∧ a = H (row (some v)) ∧ b = L (col e)) ∨
      ∃ v ∈ S, a = H (row none) ∧ b = H (row (some v)) := by
    simp only [A, Finset.mem_union, J, D, B, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with (⟨x, h⟩ | ⟨⟨e, c⟩, h⟩) | ⟨v, hv, h⟩
    · exact Or.inl ⟨x, (Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
    · have ⟨ha, hb⟩ := Prod.mk.inj h
      cases c
      · exact Or.inr (Or.inl ⟨_, e, Or.inr rfl, ha.symm, hb.symm⟩)
      · exact Or.inr (Or.inl ⟨_, e, Or.inl rfl, ha.symm, hb.symm⟩)
    · exact Or.inr (Or.inr ⟨v, hv, (Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩)
  have memInc {v e} (h : Incident ends v e) : (H (row (some v)), L (col e)) ∈ A := by
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    rcases h with rfl | rfl
    · exact Finset.mem_image.mpr ⟨(e, true), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(e, false), Finset.mem_univ _, rfl⟩
  have memSelect {v} (hv : v ∈ S) : (H (row none), H (row (some v))) ∈ A :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  let rank : Fin i.1 ⊕ Fin i.1 → ℕ
    | .inl x => if x ∈ Set.range col then 3 else 0
    | .inr x => if x = row none then 1 else if x ∈ Set.range row then 2 else 4
  have noCol (v) : row v ∉ Set.range col := by
    rintro ⟨e, he⟩
    exact hd v e he.symm
  have noRow (e) : col e ∉ Set.range row := by
    rintro ⟨v, hv⟩
    exact hd v e hv
  have row_ne (v : V) : row (some v) ≠ row none := fun h => Option.some_ne_none _ (hr h)
  have increases {a b} (h : (a, b) ∈ A) : rank (ev.symm a) < rank (ev.symm b) := by
    rcases mem h with ⟨x, rfl, rfl⟩ | ⟨v, e, _, rfl, rfl⟩ | ⟨v, _, rfl, rfl⟩
    · by_cases hc : x ∈ Set.range col
      · obtain ⟨e, rfl⟩ := hc
        have hcol : col e ∈ Set.range col := Set.mem_range_self e
        simp only [L, H, Equiv.symm_apply_apply, rank, ite_eq_left hcol, ite_eq_right (noRow e),
          ite_eq_right (hd none e).symm]
        decide
      · simp only [L, H, Equiv.symm_apply_apply, rank, ite_eq_right hc]
        split
        · decide
        · split <;> decide
    · simp [L, H, rank, row_ne]
    · simp [H, rank, row_ne]
  let known (x : Fin i.1) (a : Fin i.1 ⊕ Fin i.1) : Prop :=
    match a with
    | .inl y => Precedes row col ends x y
    | .inr y => x = y ∨ Precedes row col ends x y ∨
        x = row none ∧ ∃ v ∈ S, y = row (some v)
  have persist (x : Fin i.1) {a b} (h : (a, b) ∈ A) :
      known x (ev.symm a) → known x (ev.symm b) := by
    rcases mem h with ⟨j, rfl, rfl⟩ | ⟨v, e, hv, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩
    · simpa only [L, H, Equiv.symm_apply_apply, known] using
        (fun h => Or.inr (Or.inl h))
    · simp only [L, H, Equiv.symm_apply_apply, known]
      rintro (rfl | ⟨w, f, _, hf, _⟩ | ⟨rfl, _, _, _⟩)
      · exact ⟨some v, e, rfl, rfl, hv⟩
      · exact (hd _ _ hf).elim
      · exact ⟨none, e, rfl, rfl, trivial⟩
    · simp only [H, Equiv.symm_apply_apply, known]
      rintro (rfl | ⟨_, e, _, he, _⟩ | ⟨_, w, _, he⟩)
      · exact Or.inr (Or.inr ⟨rfl, v, hv, rfl⟩)
      · exact (hd _ _ he).elim
      · exact ((row_ne w) he.symm).elim
  refine ⟨i.1 + i.1, L, H, A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := ev.surjective x
    cases y with
    | inl j => exact ⟨j, Or.inl rfl⟩
    | inr j => exact ⟨j, Or.inr rfl⟩
  · intro j
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  · intro a b h
    exact Sum.inl.inj (ev.injective (Prod.mk.inj h).1)
  · have hj : J.card ≤ i.1 := Finset.card_image_le.trans (by simp)
    have hd' : D.card ≤ 2 * Fintype.card E := Finset.card_image_le.trans (by simp [mul_comm])
    have hb : B.card ≤ S.card := Finset.card_image_le
    have hu := Finset.card_union_le J D
    have ht := Finset.card_union_le (J ∪ D) B
    change ((J ∪ D) ∪ B).card ≤ _
    omega
  · intro x h
    have lt : ∀ {a b}, TransGen (fun a b => (a, b) ∈ A) a b →
        rank (ev.symm a) < rank (ev.symm b) := by
      intro a b hp
      induction hp with
      | single h => exact increases h
      | tail _ h ih => exact ih.trans (increases h)
    exact (lt_irrefl _) (lt h)
  · intro x y
    rw [show (Graph i).Adj = Precedes row col ends from funext fun a => funext fun b =>
      propext (graph a b), transGen_precedes hd]
    constructor
    · intro h
      have reach (z) (hz : ReflTransGen (fun a b => (a, b) ∈ A) (H x) z) :
          known x (ev.symm z) := by
        induction hz with
        | refl => simp [known, H]
        | tail _ h ih => exact persist x h ih
      simpa only [known, L, Equiv.symm_apply_apply] using reach _ h
    · rintro ⟨v, e, rfl, rfl, hv⟩
      cases v with
      | some v => exact ReflTransGen.single (memInc hv)
      | none =>
        rcases cover e with h | h
        · exact (ReflTransGen.single (memSelect h)).tail (memInc (Or.inl rfl))
        · exact (ReflTransGen.single (memSelect h)).tail (memInc (Or.inr rfl))


private abbrev Vertex (n : ℕ) := Fin (n + 1) × Fin 4

private abbrev Edge (n m : ℕ) := (Fin (n + 1) × Fin 5) ⊕ Fin m

private def localEnds : Fin 5 → Fin 4 × Fin 4
  | 0 => (1, 2)
  | 1 => (1, 3)
  | 2 => (2, 3)
  | 3 => (0, 1)
  | 4 => (0, 2)

private def edgeEnds {n m : ℕ} (src : Fin m → Fin n × Fin n) :
    Edge n m → Vertex n × Vertex n
  | .inl (i, j) => ((i, (localEnds j).1), (i, (localEnds j).2))
  | .inr e => (((src e).1.castSucc, 0), ((src e).2.castSucc, 0))

private theorem local_lt (e : Fin 5) : (localEnds e).1 < (localEnds e).2 := by
  fin_cases e <;> decide

private theorem edgeEnds_separated {n m : ℕ} (src : Fin m → Fin n × Fin n)
    (hinj : Function.Injective src) (hlt : ∀ j, (src j).1 < (src j).2) :
    Separated (edgeEnds src) := by
  have ordered : ∀ e : Edge n m,
      ((edgeEnds src e).1.1 : ℕ) < (edgeEnds src e).2.1 ∨
      ((edgeEnds src e).1.1 = (edgeEnds src e).2.1 ∧
        (edgeEnds src e).1.2 < (edgeEnds src e).2.2) := by
    rintro (⟨i, j⟩ | j)
    · exact Or.inr ⟨rfl, local_lt j⟩
    · exact Or.inl (hlt j)
  have ninj : Function.Injective (edgeEnds src) := by
    rintro (⟨i, j⟩ | j) (⟨i', j'⟩ | j') h
    · have he := Prod.mk.inj h
      have hi := (Prod.mk.inj he.1).1
      have hj : localEnds j = localEnds j' :=
        Prod.ext (Prod.mk.inj he.1).2 (Prod.mk.inj he.2).2
      subst i'
      have hloc : j = j' := by fin_cases j <;> fin_cases j' <;> simp_all +decide
      subst j'
      rfl
    · have he := Prod.mk.inj h
      exact ((hlt j').ne (Fin.ext (by
        have h₁ := Fin.val_eq_of_eq (Prod.mk.inj he.1).1
        have h₂ := Fin.val_eq_of_eq (Prod.mk.inj he.2).1
        simpa using h₁.symm.trans h₂))).elim
    · have he := Prod.mk.inj h
      exact ((hlt j).ne (Fin.ext (by
        have h₁ := Fin.val_eq_of_eq (Prod.mk.inj he.1).1
        have h₂ := Fin.val_eq_of_eq (Prod.mk.inj he.2).1
        simpa using h₁.trans h₂.symm))).elim
    · congr 1
      apply hinj
      exact Prod.ext
        (Fin.ext (congrArg (fun p : Vertex n × Vertex n => p.1.1.val) h))
        (Fin.ext (congrArg (fun p : Vertex n × Vertex n => p.2.1.val) h))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    have h := ordered e
    rw [he] at h
    simp at h
  · intro e f he hf
    unfold Incident at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact ((ordered e).elim (fun h => h.ne (congrArg (fun a => a.1.val) (he.trans hf.symm)))
        (fun h => h.2.ne (congrArg Prod.snd (he.trans hf.symm)))).elim
    · exact ninj (Prod.ext he hf)
    · have he' := ordered e
      rw [he, hf] at he'
      have hf' := ordered f
      rcases he' with he' | ⟨he', he''⟩ <;> rcases hf' with hf' | ⟨hf', hf''⟩
      · omega
      · rw [hf'] at he'
        exact (lt_irrefl _ he').elim
      · rw [he'] at hf'
        exact (lt_irrefl _ hf').elim
      · exact (lt_asymm he'' hf'').elim
    · exact ((ordered e).elim (fun h => h.ne (congrArg (fun a => a.1.val) (he.trans hf.symm)))
        (fun h => h.2.ne (congrArg Prod.snd (he.trans hf.symm)))).elim
  · rintro ⟨i, j⟩
    fin_cases j
    · exact ⟨.inl (i, 3), .inl (i, 4), by simp, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨.inl (i, 0), .inl (i, 1), by simp, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨.inl (i, 0), .inl (i, 2), by simp, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨.inl (i, 1), .inl (i, 2), by simp, Or.inr rfl, Or.inr rfl⟩
  · rintro ⟨i, j⟩
    fin_cases j
    · exact ⟨.inl (i, 0), by simp +decide [Incident, edgeEnds, localEnds]⟩
    · exact ⟨.inl (i, 2), by simp +decide [Incident, edgeEnds, localEnds]⟩
    · exact ⟨.inl (i, 1), by simp +decide [Incident, edgeEnds, localEnds]⟩
    · exact ⟨.inl (i, 0), by simp +decide [Incident, edgeEnds, localEnds]⟩

open Classical in
private theorem cover_padding {n m k : ℕ} (src : Fin m → Fin n × Fin n) :
    (∃ S : Finset (Vertex n), S.card ≤ 2 * (n + 1) + k ∧ Cover (edgeEnds src) S) ↔
      ∃ S : Finset (Fin n), S.card ≤ k ∧ Cover src S := by
  let base : Fin n ↪ Vertex n :=
    ⟨fun i => (i.castSucc, 0), fun i j h => Fin.ext (congrArg (fun p : Vertex n => p.1.val) h)⟩
  let add (a : Fin 4) : Fin (n + 1) ↪ Vertex n :=
    ⟨fun i => (i, a), fun _ _ h => (Prod.mk.inj h).1⟩
  constructor
  · rintro ⟨S, hS, hcov⟩
    let C := Finset.univ.filter (fun i : Fin n => base i ∈ S)
    have hCS : C.map base ⊆ S := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hp
      exact (Finset.mem_filter.mp hj).2
    have grow (i : Fin (n + 1)) : ∃ a : Fin 4, ∃ b : Fin 4,
        a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ (i, a) ∈ S ∧ (i, b) ∈ S := by
      have h₀ : (i, 1) ∈ S ∨ (i, 2) ∈ S := hcov (.inl (i, 0))
      have h₁ : (i, 1) ∈ S ∨ (i, 3) ∈ S := hcov (.inl (i, 1))
      have h₂ : (i, 2) ∈ S ∨ (i, 3) ∈ S := hcov (.inl (i, 2))
      rcases h₀ with h | h <;> rcases h₁ with h' | h' <;> rcases h₂ with h'' | h''
      all_goals first
        | exact ⟨1, 2, by decide, by decide, by decide, by assumption, by assumption⟩
        | exact ⟨1, 3, by decide, by decide, by decide, by assumption, by assumption⟩
        | exact ⟨2, 3, by decide, by decide, by decide, by assumption, by assumption⟩
    choose a b ha hb hab hma hmb using grow
    let ea : Fin (n + 1) ↪ Vertex n := ⟨fun i => (i, a i), fun _ _ h => (Prod.mk.inj h).1⟩
    let eb : Fin (n + 1) ↪ Vertex n := ⟨fun i => (i, b i), fun _ _ h => (Prod.mk.inj h).1⟩
    let A := Finset.univ.map ea
    let B := Finset.univ.map eb
    have hA : A ⊆ S := by rintro _ hp; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp; exact hma i
    have hB : B ⊆ S := by rintro _ hp; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp; exact hmb i
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hp hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hq
      have he : (j, b j) = (i, a i) := hj
      obtain ⟨hij, h⟩ := Prod.mk.inj he
      subst j
      exact hab i h.symm
    have hbase (p : Vertex n) (h : p ∈ C.map base) : p.2 = 0 := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h
      rfl
    have hAC : Disjoint A (C.map base) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
      exact ha i (hbase _ hq)
    have hBC : Disjoint B (C.map base) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
      exact hb i (hbase _ hq)
    have hcount := Finset.card_le_card (Finset.union_subset (Finset.union_subset hA hB) hCS)
    rw [Finset.card_union_of_disjoint (disjoint_sup_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB] at hcount
    simp only [A, B, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcount
    refine ⟨C, by omega, fun e => ?_⟩
    exact (hcov (.inr e)).imp (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · rintro ⟨S, hS, hcov⟩
    let A := Finset.univ.map (add 1)
    let B := Finset.univ.map (add 2)
    refine ⟨(A ∪ B) ∪ S.map base, ?_, ?_⟩
    · have ha : A.card = n + 1 := by simp [A]
      have hb : B.card = n + 1 := by simp [B]
      have hc := Finset.card_union_le A B
      have hd := Finset.card_union_le (A ∪ B) (S.map base)
      rw [Finset.card_map] at hd
      omega
    · rintro (⟨i, j⟩ | e)
      · have ha : (i, (1 : Fin 4)) ∈ (A ∪ B) ∪ S.map base :=
          Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        have hb : (i, (2 : Fin 4)) ∈ (A ∪ B) ∪ S.map base :=
          Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        fin_cases j
        · exact Or.inl ha
        · exact Or.inl ha
        · exact Or.inl hb
        · exact Or.inr ha
        · exact Or.inr hb
      · exact (hcov e).imp
          (fun h => Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, h, rfl⟩))
          (fun h => Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, h, rfl⟩))


private def spokes (c u v : ℕ) : List (ℕ × ℕ) := [(0, c), (u, c), (v, c)]

private def paddingArcs (d i : ℕ) : List (ℕ × ℕ) :=
  (List.finRange 5).flatMap fun (j : Fin 5) =>
    spokes (1 + 4 * d + 5 * i + j) (1 + 4 * i + (localEnds j).1)
      (1 + 4 * i + (localEnds j).2)

private def originalArcs (d i : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  spokes (1 + 8 * d + i) (1 + 4 * e.1) (1 + 4 * e.2)

private def instanceOf (n k : ℕ) (es : List (ℕ × ℕ)) : MinimizingDummyActivitiesInstance :=
  let d := n + 1
  let K := 10 * d + 2 * (d + es.length) + k
  (1 + 4 * d + K,
    (List.ofFn fun i : Fin d => paddingArcs d i).flatten ++
      (List.ofFn fun i : Fin es.length => originalArcs d (d + i) (es.get i)).flatten,
    K)

private def rowNum {n : ℕ} : Option (Vertex n) → ℕ
  | none => 0
  | some (a, b) => 1 + 4 * a + b

private def colNum {n m : ℕ} : Edge n m → ℕ
  | .inl (a, b) => 1 + 4 * (n + 1) + 5 * a + b
  | .inr e => 1 + 8 * (n + 1) + (n + 1 + e)

private theorem rowNum_lt {n : ℕ} (v : Option (Vertex n)) : rowNum v < 1 + 4 * (n + 1) := by
  rcases v with _ | ⟨a, b⟩
  · simp [rowNum]
  · have ha := a.isLt
    have hb := b.isLt
    simp only [rowNum]
    omega

private theorem rowNum_inj {n : ℕ} : Function.Injective (rowNum (n := n)) := by
  rintro (_ | ⟨a, b⟩) (_ | ⟨c, d⟩) h
  · rfl
  · simp only [rowNum] at h; omega
  · simp only [rowNum] at h; omega
  · have hb := b.isLt
    have hd := d.isLt
    simp only [rowNum] at h
    have h₁ : a.val = c.val := by omega
    have h₂ : b.val = d.val := by omega
    exact congrArg some (Prod.ext (Fin.ext h₁) (Fin.ext h₂))

private theorem colNum_ge {n m : ℕ} (e : Edge n m) : 1 + 4 * (n + 1) ≤ colNum e := by
  rcases e with ⟨_, _⟩ | _ <;> simp only [colNum] <;> omega

private theorem colNum_inj {n m : ℕ} : Function.Injective (colNum (n := n) (m := m)) := by
  rintro (⟨a, b⟩ | a) (⟨c, d⟩ | c) h
  · have hb := b.isLt
    have hd := d.isLt
    simp only [colNum] at h
    have h₁ : a.val = c.val := by omega
    have h₂ : b.val = d.val := by omega
    exact congrArg Sum.inl (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
  · have ha := a.isLt
    have hb := b.isLt
    simp only [colNum] at h
    omega
  · have hc := c.isLt
    have hd := d.isLt
    simp only [colNum] at h
    omega
  · exact congrArg Sum.inr (Fin.ext (by simp only [colNum] at h; omega))

private def liftEnds {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (i : Fin es.length) : Fin n × Fin n :=
  let h := hb (es.get i) (List.get_mem es i)
  (⟨(es.get i).1, h.1.trans h.2⟩, ⟨(es.get i).2, h.2⟩)

private def rowTask (n k : ℕ) (es : List (ℕ × ℕ)) (v : Option (Vertex n)) :
    Fin (instanceOf n k es).1 :=
  ⟨rowNum v, by have := rowNum_lt v; dsimp [instanceOf]; omega⟩

private def colTask (n k : ℕ) (es : List (ℕ × ℕ)) (e : Edge n es.length) :
    Fin (instanceOf n k es).1 :=
  ⟨colNum e, by
    rcases e with ⟨a, b⟩ | a
    · have ha := a.isLt
      have hb := b.isLt
      dsimp [colNum, instanceOf]
      omega
    · have ha := a.isLt
      dsimp [colNum, instanceOf]
      omega⟩

private theorem task_disjoint (n k : ℕ) (es : List (ℕ × ℕ)) (v : Option (Vertex n))
    (e : Edge n es.length) : rowTask n k es v ≠ colTask n k es e := by
  intro h
  have he : rowNum v = colNum e := Fin.val_eq_of_eq h
  have := rowNum_lt v
  have := colNum_ge e
  omega

private def arcBlock {n m : ℕ} (src : Fin m → Fin n × Fin n) (e : Edge n m) :
    List (ℕ × ℕ) :=
  spokes (colNum e) (rowNum (some (edgeEnds src e).1)) (rowNum (some (edgeEnds src e).2))

private def edgeLabels (n m : ℕ) : List (Edge n m) :=
  ((List.ofFn fun i : Fin (n + 1) => (List.finRange 5).map
    (fun j => (Sum.inl (i, j) : Edge n m))).flatten) ++
    (List.ofFn fun j : Fin m => Sum.inr j)

private theorem mem_edgeLabels {n m : ℕ} (e : Edge n m) : e ∈ edgeLabels n m := by
  cases e with
  | inl p =>
    obtain ⟨i, j⟩ := p
    apply List.mem_append_left
    apply List.mem_flatten.mpr
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_map.mpr ⟨j, by simp, rfl⟩⟩
  | inr e => exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨e, rfl⟩)

private theorem edgeLabels_nodup (n m : ℕ) : (edgeLabels n m).Nodup := by
  unfold edgeLabels
  rw [List.nodup_append, List.nodup_ofFn]
  refine ⟨?_, fun a b h => Sum.inr.inj h, ?_⟩
  · rw [← List.flatMap_id']
    apply List.nodup_flatMap.mpr
    refine ⟨?_, ?_⟩
    · intro L hL
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hL
      exact (List.nodup_finRange 5).map fun a b h => (Prod.mk.inj (Sum.inl.inj h)).2
    · apply List.pairwise_ofFn.mpr
      intro a b hab e he hf
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      obtain ⟨j', _, h⟩ := List.mem_map.mp hf
      exact hab.ne (Prod.mk.inj (Sum.inl.inj h)).1.symm
  · intro a ha b hb h
    subst b
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨L, hL, h⟩ := List.mem_flatten.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hL
    simp at h

private theorem instance_layout {n k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    (instanceOf n k es).2.1 = (edgeLabels n es.length).flatMap (arcBlock (liftEnds hb)) := by
  have move (ls : List (List (Edge n es.length))) :
      ls.flatten.flatMap (arcBlock (liftEnds hb)) =
        (ls.map (fun l => l.flatMap (arcBlock (liftEnds hb)))).flatten := by
    induction ls with
    | nil => rfl
    | cons l ls ih => simp only [List.flatten_cons, List.flatMap_append, ih, List.map_cons]
  simp only [instanceOf, edgeLabels, List.flatMap_append, move, List.map_ofFn, Function.comp_def]
  congr 1
  rw [List.flatMap_def, List.map_ofFn]
  rfl

private theorem block_mem {n m : ℕ} (src : Fin m → Fin n × Fin n) (e : Edge n m)
    (a b : ℕ) : (a, b) ∈ arcBlock src e ↔
      ∃ v, a = rowNum v ∧ b = colNum e ∧ Supports (edgeEnds src) v e := by
  simp only [arcBlock, spokes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨none, rfl, rfl, trivial⟩
    · exact ⟨some _, rfl, rfl, Or.inl rfl⟩
    · exact ⟨some _, rfl, rfl, Or.inr rfl⟩
  · rintro ⟨(_ | v), rfl, rfl, hv⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · rcases hv with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

private theorem instance_structure {n k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hn : es.Nodup) :
    WellFormed (instanceOf n k es) ∧
    ∀ x y, (Graph (instanceOf n k es)).Adj x y ↔
      Precedes (rowTask n k es) (colTask n k es) (edgeEnds (liftEnds hb)) x y := by
  let src := liftEnds hb
  have hsrc : Function.Injective src := by
    intro i j h
    apply (List.nodup_iff_injective_get.mp hn)
    exact Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)
  have hs := edgeEnds_separated src hsrc
    (fun j => (hb (es.get j) (List.get_mem es j)).1)
  have mem (a b : ℕ) : (a, b) ∈ (instanceOf n k es).2.1 ↔
      ∃ v e, a = rowNum v ∧ b = colNum e ∧ Supports (edgeEnds src) v e := by
    rw [instance_layout hb, List.mem_flatMap]
    simp only [mem_edgeLabels, true_and, block_mem]
    exact exists_comm
  have adj (a b) : (Graph (instanceOf n k es)).Adj a b ↔
      Precedes (rowTask n k es) (colTask n k es) (edgeEnds src) a b := by
    simp only [Graph, Precedes, mem, Fin.ext_iff]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, adj⟩
  · rw [instance_layout hb, List.nodup_flatMap]
    refine ⟨?_, (edgeLabels_nodup n es.length).imp ?_⟩
    · intro e _
      have hu : rowNum (some (edgeEnds src e).1) ≠ rowNum (some (edgeEnds src e).2) :=
        fun h => hs.loopless e (Option.some.inj (rowNum_inj h))
      have h₁ : rowNum (some (edgeEnds src e).1) ≠ 0 := by
        rcases (edgeEnds src e).1 with ⟨a, b⟩
        simp [rowNum]
      have h₂ : rowNum (some (edgeEnds src e).2) ≠ 0 := by
        rcases (edgeEnds src e).2 with ⟨a, b⟩
        simp [rowNum]
      change (arcBlock src e).Nodup
      simpa [arcBlock, spokes] using And.intro (And.intro h₁.symm h₂.symm) hu
    · intro e f hef p hp hq
      obtain ⟨_, _, he, _⟩ := (block_mem src e p.1 p.2).mp hp
      obtain ⟨_, _, hf, _⟩ := (block_mem src f p.1 p.2).mp hq
      exact hef (colNum_inj (he.symm.trans hf))
  · rintro ⟨a, b⟩ h
    obtain ⟨v, e, rfl, rfl, _⟩ := (mem a b).mp h
    exact ⟨(rowTask n k es v).isLt, (colTask n k es e).isLt⟩
  · intro x h
    have heq := funext fun a => funext fun b => propext (adj a b)
    rw [heq, transGen_precedes (task_disjoint n k es)] at h
    obtain ⟨v, e, hv, he, _⟩ := h
    exact task_disjoint n k es v e (hv.symm.trans he)
  · simp [instanceOf]
  · simp [instanceOf]

private theorem instance_correct {n k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hn : es.Nodup) :
    MinimizingDummyActivitiesFeasible (instanceOf n k es) ↔
      ∃ S : Finset (Fin n), S.card ≤ k ∧ Cover (liftEnds hb) S := by
  let row := rowTask n k es
  let col := colTask n k es
  let src := liftEnds hb
  have hr : Function.Injective row := fun _ _ h => rowNum_inj (Fin.val_eq_of_eq h)
  have hc : Function.Injective col := fun _ _ h => colNum_inj (Fin.val_eq_of_eq h)
  have hd := task_disjoint n k es
  have hsrc : Function.Injective src := by
    intro i j h
    apply (List.nodup_iff_injective_get.mp hn)
    exact Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)
  have hs := edgeEnds_separated src hsrc
    (fun j => (hb (es.get j) (List.get_mem es j)).1)
  have adj := (instance_structure (k := k) hb hn).2
  have heq := funext fun a => funext fun b => propext (adj a b)
  have count : (instanceOf n k es).2.2 =
      2 * Fintype.card (Edge n es.length) + (2 * (n + 1) + k) := by
    simp only [instanceOf, Edge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  rw [← cover_padding]
  constructor
  · rintro ⟨m, tail, head, A, ev, task, hinj, bnd, ac, hrel⟩
    rw [count] at bnd
    simp only [heq, transGen_precedes hd] at hrel
    exact cover_of_realization row col (edgeEnds src) hr hc hd hs tail head A
      ev task hinj bnd ac hrel
  · rintro ⟨S, hS, hcov⟩
    exact feasible_of_cover row col (edgeEnds src) hr hd adj S hcov (by rw [count]; omega)


open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open BitstringEncoding ComplexityTheory

private theorem edges_spec {n : ℕ} {bits : List Bool} (hlen : bits.length = (pairs n).length) :
    (edgesOfBits n bits).Nodup ∧
      (∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n) ∧
      ∀ u v : Fin n, u < v →
        ((u.val, v.val) ∈ edgesOfBits n bits ↔ (toGraph n bits).Adj u v) := by
  let z := (pairs n).zip bits
  have hfields : z.map Prod.fst = pairs n := List.map_fst_zip (by omega)
  have heq : edgesOfBits n bits = (z.filter Prod.snd).map Prod.fst := by
    change z.filterMap _ = _
    induction z with
    | nil => rfl
    | cons p z ih =>
      obtain ⟨e, b⟩ := p
      cases b <;> simp [ih]
  have sub : (edgesOfBits n bits).Sublist (pairs n) := by
    rw [heq, ← hfields]
    exact List.filter_sublist.map _
  refine ⟨(pairs_nodup n).sublist sub, fun ⟨a,b⟩ h => mem_pairs.mp (sub.subset h), ?_⟩
  intro u v huv
  have hp : (u.val, v.val) ∈ pairs n := mem_pairs.mpr ⟨huv, v.isLt⟩
  obtain ⟨⟨q, b⟩, hq, he⟩ := List.mem_map.mp (hfields.symm ▸ hp)
  change q = (u.val, v.val) at he
  subst q
  have lookup (b' : Bool) (hb' : ((u.val, v.val), b') ∈ z) :
      adjBits n bits u.val v.val = b' := by
    have hle : u.val ≤ v.val := huv.le
    rw [adjBits, min_eq_left hle, max_eq_right hle]
    change (z.lookup (u.val, v.val)).getD false = b'
    rw [KGVerify.lookup_of_mem (hfields ▸ pairs_nodup n) hb']
    rfl
  constructor
  · intro h
    obtain ⟨⟨e, b'⟩, he', hp'⟩ := List.mem_map.mp (heq ▸ h)
    change e = (u.val, v.val) at hp'
    subst e
    obtain ⟨he', hb'⟩ := List.mem_filter.mp he'
    exact ⟨huv.ne, (lookup b' he').trans hb'⟩
  · intro h
    rw [heq]
    exact List.mem_map.mpr
      ⟨((u.val, v.val), b), List.mem_filter.mpr ⟨hq, (lookup b hq).symm.trans h.2⟩, rfl⟩

private theorem cover_source {n : ℕ} {bits : List Bool} (hlen : bits.length = (pairs n).length)
    (S : Finset (Fin n)) :
    Cover (liftEnds (edges_spec hlen).2.1) S ↔
      (toGraph n bits).IsVertexCover (S : Set (Fin n)) := by
  set es := edgesOfBits n bits
  let src := liftEnds (edges_spec hlen).2.1
  have hsrc (j : Fin es.length) : (src j).1 < (src j).2 :=
    ((edges_spec hlen).2.1 _ (List.get_mem es j)).1
  constructor
  · intro h
    have cov (a b : Fin n) (hlt : a < b) (hab : (toGraph n bits).Adj a b) : a ∈ S ∨ b ∈ S := by
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp (((edges_spec hlen).2.2 a b hlt).mpr hab)
      have he : src j = (a, b) :=
        Prod.ext (Fin.ext (congrArg Prod.fst hj)) (Fin.ext (congrArg Prod.snd hj))
      have hj' := h j
      change (src j).1 ∈ S ∨ (src j).2 ∈ S at hj'
      rwa [he] at hj'
    intro a b hab
    rcases lt_or_gt_of_ne hab.1 with hlt | hlt
    · exact cov a b hlt hab
    · exact (cov b a hlt hab.symm).symm
  · intro h j
    apply h
    exact ((edges_spec hlen).2.2 _ _ (hsrc j)).mp (List.get_mem es j)

private theorem acceptance {n k : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bits) =
      minimizingDummyActivitiesDec (bitEncode (instanceOf n k (edgesOfBits n bits))) := by
  obtain ⟨hn, hb, _⟩ := edges_spec hlen
  apply Bool.eq_iff_iff.mpr
  rw [vertexCoverDec, kgDec_encodeKG_eq_true]
  simp only [hlen, true_and, minimizingDummyActivitiesDec, bitDecode_bitEncode,
    decide_eq_true_eq, (instance_structure hb hn).1, instance_correct hb hn, cover_source hlen]
  constructor
  · rintro ⟨S, hS, hc⟩
    exact ⟨S, hS.le, hc⟩
  · rintro ⟨S, hS, hc⟩
    obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq hS (by simpa using hk)
    exact ⟨T, hT, fun _ _ he => (hc he).imp (@hST _) (@hST _)⟩

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open KeyTheorems.PHCollapse (polySize polyConst)
open Polynomial
open Function

private abbrev Bits := List Bool

private def frames (rs : List Bits) : Bits := rs.flatMap delimit

private def frameState (ctx : Bits) (i : ℕ) (rs : List Bits) (out : Bits) : Bits :=
  delimit ctx ++ (delimit (List.replicate i true) ++ (delimit (frames rs) ++ out))

private def applyRow (f : Bits → Bits) (ctx : Bits) (i : ℕ) (r : Bits) : Bits :=
  f (delimit ctx ++ (delimit (List.replicate i true) ++ r))

private def gather (f : Bits → Bits) (ctx : Bits) (i : ℕ) : List Bits → Bits
  | [] => []
  | r :: rs => applyRow f ctx i r ++ gather f ctx (i + 1) rs

private def advance (f : Bits → Bits) (s : Bits) : Bits :=
  let ctx := firstFrame s
  let index := firstFrame (afterFrame s)
  let rem := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  if rem.isEmpty then s else
    delimit ctx ++ (delimit (true :: index) ++ (delimit (afterFrame rem) ++
      (out ++ f (delimit ctx ++ (delimit index ++ firstFrame rem)))))

private theorem advance_poly {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (advance f) := by
  have hctx := polyFirstFrame
  have hi := polyAfterFrame.comp polyFirstFrame
  have htail := polyAfterFrame.comp polyAfterFrame
  have hr := htail.comp polyFirstFrame
  have ho := htail.comp polyAfterFrame
  have h := (polyPack hctx (polyPack hi (hr.comp polyFirstFrame))).comp hf
  have hinc := polyAppend (polyConst [true]) hi
  have hid : IsPolyTime (id : Bits → Bits) := by
    let copy := scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
    have eq : ∀ s, copy s = s := by
      intro s
      induction s <;> simp_all [copy, scan]
    convert (polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()) using 1
    exact (funext eq).symm
  exact polyIte (hr.comp polyIsEmpty) hid
    (polyPack hctx (polyPack hinc (polyPack (hr.comp polyAfterFrame) (polyAppend ho h))))

private def pad (size : ℕ) (s : Bits) : Bits :=
  delimit s ++ List.replicate (size - (delimit s).length) false

private def step (f : Bits → Bits) (x : Bits) : Bits :=
  List.zipWith xor (List.replicate x.length false)
    (delimit (advance f (firstFrame x)) ++ List.replicate x.length false)

private theorem step_poly {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hz := polySize X
  simp only [eval_X] at hz
  exact (polyPair hz (polyPack ((polyFirstFrame.comp (advance_poly hf))) hz)).comp
    Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor

private theorem step_length (f : Bits → Bits) (x : Bits) : (step f x).length = x.length := by
  simp [step, List.length_zipWith]

private theorem zip_take (n : ℕ) (s : Bits) :
    List.zipWith xor (List.replicate n false) s = s.take n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => cases s <;> simp [List.replicate_succ, ih]

private theorem step_pad (f : Bits → Bits) {L : ℕ} {s : Bits}
    (h : (delimit s).length ≤ L) (h' : (delimit (advance f s)).length ≤ L) :
    step f (pad L s) = pad L (advance f s) := by
  have hlen : (pad L s).length = L := by
    simp only [pad, List.length_append, List.length_replicate]
    omega
  have hfirst : firstFrame (pad L s) = s := firstFrame_delimit _ _
  rw [step, hlen, hfirst, zip_take, List.take_append, List.take_of_length_le h']
  simp only [pad, List.take_replicate, Nat.min_eq_left (Nat.sub_le _ _)]

private theorem advance_cons (f : Bits → Bits) (ctx : Bits) (i : ℕ) (r : Bits) (rs : List Bits)
    (out : Bits) :
    advance f (frameState ctx i (r :: rs) out) =
      frameState ctx (i + 1) rs (out ++ applyRow f ctx i r) := by
  have hne : (delimit r ++ rs.flatMap delimit).isEmpty = false := by cases r <;> rfl
  simp only [advance, frameState, frames, List.flatMap_cons, firstFrame_delimit,
    afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte, applyRow, List.replicate_succ]

private theorem pad_run (f : Bits → Bits) (ctx : Bits) (B L fuel : ℕ)
    (i : ℕ) (rs : List Bits) (out : Bits) (hfuel : rs.length ≤ fuel)
    (hB : ∀ j ≤ i + rs.length, ∀ r ∈ rs, (applyRow f ctx j r).length ≤ B)
    (hL : 4 * ctx.length + 4 * (i + rs.length) + 4 * (frames rs).length +
      7 + 2 * (out.length + rs.length * B) ≤ L) :
    (step f)^[fuel] (pad L (frameState ctx i rs out)) =
      pad L (frameState ctx (i + rs.length) [] (out ++ gather f ctx i rs)) := by
  have hs : (delimit (frameState ctx i rs out)).length ≤ L := by
    simp only [frameState, length_delimit, List.length_append, List.length_replicate]
    omega
  induction fuel generalizing i rs out with
  | zero =>
    have hr : rs = [] := List.length_eq_zero_iff.mp (by omega)
    subst rs
    simp [gather]
  | succ fuel ih =>
    rw [iterate_succ_apply]
    cases rs with
    | nil =>
      have he : advance f (frameState ctx i [] out) = frameState ctx i [] out := by
        simp [advance, frameState, frames]
      rw [step_pad f hs (by simpa only [he] using hs), he]
      exact by simpa [gather] using ih i [] out (by simp) (by simp) hL hs
    | cons r rs =>
      have hf' : rs.length ≤ fuel := by simpa using hfuel
      have hb := hB i (by simp) r (by simp)
      have ht : (frames rs).length ≤ (frames (r :: rs)).length := by simp [frames]
      have hl' : 4 * ctx.length + 4 * (i + 1 + rs.length) + 4 * (frames rs).length +
          7 + 2 * ((out ++ applyRow f ctx i r).length + rs.length * B) ≤ L := by
        simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul] at hL ⊢
        omega
      have ha := advance_cons f ctx i r rs out
      have hs' : (delimit (frameState ctx (i + 1) rs (out ++ applyRow f ctx i r))).length ≤ L := by
        simp only [frameState, length_delimit, List.length_append, List.length_replicate]
        simp only [List.length_append] at hl'
        omega
      rw [step_pad f hs (ha.symm ▸ hs'), ha,
        ih (i + 1) rs (out ++ applyRow f ctx i r) hf' (by
          intro j hj b hb
          exact hB j (by simp only [List.length_cons]; omega) b (List.mem_cons_of_mem _ hb))
          hl' hs']
      simp [gather, Nat.add_comm, Nat.add_left_comm, List.append_assoc]

private theorem frames_size (rs : List Bits) : rs.length ≤ (frames rs).length := by
  induction rs with
  | nil => simp [frames]
  | cons r rs ih => simp only [frames, List.length_cons, List.flatMap_cons,
      List.length_append, length_delimit] at *; omega

private theorem frame_mem_size {r : Bits} {rs : List Bits} (h : r ∈ rs) :
    r.length ≤ (frames rs).length := by
  induction rs with
  | nil => simp at h
  | cons a rs ih =>
    simp only [frames, List.flatMap_cons, List.length_append, length_delimit] at *
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm
      omega

set_option maxHeartbeats 800000 in
-- The bound expands the encoded lengths of three nested frames and their accumulated output.
private theorem poly_gather {f : Bits → Bits} (hf : IsPolyTime f) :
    ∃ g : Bits → Bits, IsPolyTime g ∧
      ∀ ctx rs, g (delimit ctx ++ frames rs) = gather f ctx 0 rs := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let q := C 12 * X + C 7 + C 2 * X * p.comp (C 5 * X + C 2)
  let start (x : Bits) := delimit (delimit (firstFrame x) ++
    (delimit [] ++ (delimit (afterFrame x) ++ []))) ++ List.replicate (q.eval x.length) false
  have hstart : IsPolyTime start :=
    polyPack (polyPack polyFirstFrame (polyPack (polyConst [])
      (polyPack polyAfterFrame (polyConst [])))) (polySize q)
  let finish (s : Bits) := afterFrame (afterFrame (afterFrame (firstFrame s)))
  have hfinish : IsPolyTime finish :=
    ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  let g (x : Bits) := finish ((step f)^[(bitEncode (start x)).length + 1] (start x))
  have hs : IsPolyTime (fun x : Bits => (step f)^[(bitEncode x).length + 1] x) :=
    IsPolyTime.iterate (step_poly hf) 0 (by
      intro s
      simp only [length_bitEncode_bits, step_length, Nat.add_zero, le_refl])
  refine ⟨g, (hstart.comp hs).comp hfinish, ?_⟩
  intro ctx rs
  let x := delimit ctx ++ frames rs
  let L := (delimit (frameState ctx 0 rs [])).length + q.eval x.length
  have hstartEq : start x = pad L (frameState ctx 0 rs []) := by
    simp [start, x, frameState, pad, L]
  have hlen : (start x).length = L := by
    rw [hstartEq]
    simp only [pad, List.length_append, List.length_replicate, L]
    omega
  have hctx : ctx.length ≤ x.length := by simp only [x, List.length_append, length_delimit]; omega
  have hfr : (frames rs).length ≤ x.length := by simp [x]
  have hnum : rs.length ≤ x.length := (frames_size rs).trans hfr
  have hxL : x.length ≤ L := by
    simp only [L, frameState, x, length_delimit, List.length_append, List.length_replicate]
    omega
  have hargs (j : ℕ) (hj : j ≤ rs.length) (r : Bits) (hr : r ∈ rs) :
      (applyRow f ctx j r).length ≤ p.eval (5 * x.length + 2) := by
    apply (hp _).trans
    apply TM2Composition.eval_mono
    have := (frame_mem_size hr).trans hfr
    simp only [List.length_append, length_delimit, List.length_replicate]
    omega
  have hmul : rs.length * p.eval (5 * x.length + 2) ≤ x.length * p.eval (5 * x.length + 2) :=
    Nat.mul_le_mul_right _ hnum
  change g x = _
  rw [show g x = finish ((step f)^[(bitEncode (start x)).length + 1] (start x)) from rfl]
  have hfuel : rs.length ≤ (bitEncode (start x)).length + 1 := by
    rw [length_bitEncode_bits, hlen]
    omega
  rw [hstartEq, pad_run f ctx (p.eval (5 * x.length + 2)) L _ 0 rs []
    (by simpa only [hstartEq] using hfuel) (by simpa using hargs) (by
      simp only [L, q, eval_add, eval_mul, eval_C, eval_X, eval_comp, Nat.zero_add,
        List.length_nil, Nat.mul_assoc]
      omega)]
  simp [finish, pad, frameState]

open Computability
open GraphColoring.Transducer (convF isPolyTime_convF)
open GraphColoring.Hardness (convF_encodeE target)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private def Binary (f : Bits → ℕ) : Prop := IsPolyTime (fun x => encodeNat (f x))

private theorem binConst (n : ℕ) : Binary (fun _ => n) := polyConst _

private theorem binAdd {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary (fun x => f x + g x) := by
  simpa [Binary, decode_encodeNat] using polyEncodeAdd hf hg

private theorem binMul {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary (fun x => f x * g x) := by
  simpa [Binary, decode_encodeNat] using polyEncodeMul hf hg

private theorem binRead {f : Bits → Bits} (hf : IsPolyTime f) :
    Binary (fun x => decodeNat (f x)) := by
  simpa [Binary, decode_encodeNat] using polyEncodeAdd hf (binConst 0)

private theorem binLength : Binary List.length := by
  let step (_ : Unit) (_ : Bool) := ((), [true])
  let write := scan step (fun _ => [false]) ()
  have hw (x : Bits) : write x = List.replicate x.length true ++ [false] := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      simp only [write, scan, step, List.singleton_append] at ih ⊢
      rw [ih, List.length_cons, List.replicate_succ, List.cons_append]
  have h := ((polyScan step (fun _ => [false]) ()).comp isPolyTime_convF).comp polyFirstFrame
  have eq : (fun x : Bits => encodeNat x.length) = firstFrame ∘ convF ∘ write := by
    funext x
    change encodeNat x.length = firstFrame (convF (write x))
    rw [hw, show List.replicate x.length true ++ [false] = encodeE x.length [] by
      simp [encodeE_eq, edgeBits], convF_encodeE]
    change encodeNat x.length =
      firstFrame (delimit (encodeNat (x.length + 3 * ([] : List (ℕ × ℕ)).length)) ++ _)
    simp
  unfold Binary
  rw [eq]
  exact h

private theorem polyChunks {α : Type} (items : List α) (f : α → Bits → Bits)
    (hf : ∀ a ∈ items, IsPolyTime (f a)) :
    IsPolyTime (fun x => items.flatMap (fun a => f a x)) := by
  induction items with
  | nil => exact polyConst []
  | cons a items ih => exact polyAppend (hf a (by simp)) (ih fun b h => hf b (by simp [h]))

private theorem binSpokes {c u v : Bits → ℕ} (hc : Binary c) (hu : Binary u) (hv : Binary v) :
    IsPolyTime (fun x => bitEncode (spokes (c x) (u x) (v x))) := by
  have frame {a : Bits → ℕ} (ha : Binary a) :
      IsPolyTime (fun x => delimit (delimit (encodeNat (a x)) ++ encodeNat (c x))) :=
    (polyPack ha hc).comp polyDelimit
  exact polyAppend (frame (binConst 0))
    (polyAppend (frame hu) (polyAppend (frame hv) (polyConst [])))

private def writeArcs (x : Bits) : Bits :=
  let d := decodeNat (firstFrame x)
  let rest := afterFrame x
  let i := (firstFrame rest).length
  let record := afterFrame rest
  if record.isEmpty then bitEncode (paddingArcs d i)
  else bitEncode (originalArcs d i (decodeNat (firstFrame record), decodeNat (afterFrame record)))

private theorem writeArcs_poly : IsPolyTime writeArcs := by
  have hd := binRead polyFirstFrame
  have hi := ((polyAfterFrame.comp polyFirstFrame).comp (show IsPolyTime
    (fun x : Bits => encodeNat x.length) from binLength))
  have hr := polyAfterFrame.comp polyAfterFrame
  have ha := binRead (hr.comp polyFirstFrame)
  have hb := binRead (hr.comp polyAfterFrame)
  let one := binConst 1
  let four := binConst 4
  let five := binConst 5
  let eight := binConst 8
  have hlocal : IsPolyTime (fun x : Bits => bitEncode
      (paddingArcs (decodeNat (firstFrame x)) (firstFrame (afterFrame x)).length)) := by
    simp only [paddingArcs, bitEncode_eq_flatMap, List.flatMap_assoc]
    refine polyChunks (List.finRange 5) _ fun j _ => ?_
    have hc := binAdd (binAdd (binAdd one (binMul four hd)) (binMul five hi)) (binConst j)
    have hu := binAdd (binAdd one (binMul four hi)) (binConst (localEnds j).1)
    have hv := binAdd (binAdd one (binMul four hi)) (binConst (localEnds j).2)
    simpa only [bitEncode_eq_flatMap, Function.comp_apply] using binSpokes hc hu hv
  exact polyIte (hr.comp polyIsEmpty) hlocal
    (binSpokes (binAdd (binAdd one (binMul eight hd)) hi)
      (binAdd one (binMul four ha)) (binAdd one (binMul four hb)))

private theorem applyRow_padding (d i : ℕ) :
    applyRow writeArcs (encodeNat d) i [] = bitEncode (paddingArcs d i) := by
  have eq : firstFrame (delimit (List.replicate i true)) = List.replicate i true := by
    simpa only [List.append_nil] using firstFrame_delimit (List.replicate i true) []
  have eq' : afterFrame (delimit (List.replicate i true)) = [] := by
    simpa only [List.append_nil] using afterFrame_delimit (List.replicate i true) []
  simp [applyRow, writeArcs, decode_encodeNat, eq, eq']

private theorem applyRow_edge (d i : ℕ) (e : ℕ × ℕ) :
    applyRow writeArcs (encodeNat d) i (bitEncode e) = bitEncode (originalArcs d i e) := by
  obtain ⟨u, v⟩ := e
  change writeArcs (delimit (encodeNat d) ++
    (delimit (List.replicate i true) ++ (delimit (encodeNat u) ++ encodeNat v))) = _
  have h : (delimit (encodeNat u) ++ encodeNat v).isEmpty = false := by cases encodeNat u <;> rfl
  simp [writeArcs, h, decode_encodeNat]

private theorem gather_append (f : Bits → Bits) (ctx : Bits) (i : ℕ) (xs ys : List Bits) :
    gather f ctx i (xs ++ ys) = gather f ctx i xs ++ gather f ctx (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [gather]
  | cons a xs ih =>
    simp [gather, ih, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem gather_blocks {α : Type} (r : α → Bits) (b : ℕ → α → List (ℕ × ℕ))
    (ctx : Bits) (hb : ∀ i a, applyRow writeArcs ctx i (r a) = bitEncode (b i a))
    (i : ℕ) (xs : List α) :
    gather writeArcs ctx i (xs.map r) =
      bitEncode ((List.ofFn fun j : Fin xs.length => b (i + j) (xs.get j)).flatten) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, gather, hb, ih, List.ofFn_succ, List.flatten_cons]
    simp only [bitEncode_eq_flatMap, List.flatMap_append, Fin.val_zero, Nat.add_zero,
      List.get_eq_getElem, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    have h (j : Fin xs.length) : i + 1 + j.val = i + (j.val + 1) := by omega
    simp only [h]

private theorem gather_arcs (n k : ℕ) (es : List (ℕ × ℕ)) :
    gather writeArcs (encodeNat (n + 1)) 0
      (List.replicate (n + 1) [] ++ es.map bitEncode) = bitEncode (instanceOf n k es).2.1 := by
  rw [gather_append, List.length_replicate, Nat.zero_add, gather_blocks bitEncode
    (originalArcs (n+1)) _ (applyRow_edge (n+1))]
  have h := gather_blocks (fun _ : Unit => ([] : Bits)) (fun i _ => paddingArcs (n + 1) i)
    _ (fun i _ => applyRow_padding (n + 1) i) 0 (List.replicate (n + 1) ())
  simp only [List.map_replicate, List.length_replicate, Nat.zero_add] at h
  rw [h]
  simp only [instanceOf, bitEncode_eq_flatMap, List.flatMap_append, Fin.val_cast]

private def padRecordStep (q : Fin 3) (b : Bool) : Fin 3 × Bits :=
  if q = 0 then (if b then 0 else 1, if b then [] else [false])
  else if q = 1 then (if b then 1 else 2, if b then [false] else [])
  else (2, [])

private def padRecords (s : Bits) : Bits :=
  scan padRecordStep (fun _ => []) 0 s

private theorem padRecords_encode (n k : ℕ) (bits : Bits) :
    padRecords (encodeKG k n bits) = frames (List.replicate (n + 1) []) := by
  unfold padRecords encodeKG
  have done (s : Bits) : scan padRecordStep (fun _ => []) (2 : Fin 3) s = [] := by
    induction s <;> simp_all +decide [scan, padRecordStep]
  have count (m : ℕ) :
      scan padRecordStep (fun _ => []) (1 : Fin 3) (List.replicate m true ++ false :: bits) =
        List.replicate m false := by
    induction m with
    | zero => simpa +decide [scan, padRecordStep] using done bits
    | succ m ih => simp +decide [List.replicate_succ, scan, padRecordStep, ih]
  have hh : frames (List.replicate (n + 1) []) = List.replicate (n + 1) false := by
    generalize n + 1 = d
    induction d with
    | zero => rfl
    | succ d ih => simp [frames, List.replicate_succ, delimit, ← ih]
  rw [hh]
  induction k with
  | zero => simp [scan, padRecordStep, count, List.replicate_succ]
  | succ k ih => simpa [scan, padRecordStep, List.replicate_succ] using ih

private def codedRows (s : Bits) : Bits :=
  padRecords s ++ firstFrame (afterFrame (cliqueToDensest s))

private def baseCount (s : Bits) : ℕ := decodeNat (firstFrame (cliqueToDensest s))

private def coverSize (s : Bits) : ℕ :=
  decodeNat (firstFrame (afterFrame (afterFrame (cliqueToDensest s))))

private def writeInstance (g : Bits → Bits) (s : Bits) : Bits :=
  let d := baseCount s + 1
  let rs := codedRows s
  let K := 10 * d + 2 * (marks [true] rs).length + coverSize s
  if (cliqueToDensest s).isEmpty || decide (baseCount s < coverSize s) then []
  else delimit (encodeNat (1 + 4 * d + K)) ++
    (delimit (g (delimit (encodeNat d) ++ rs)) ++ encodeNat K)

private theorem writeInstance_poly {g : Bits → Bits} (hg : IsPolyTime g) :
    IsPolyTime (writeInstance g) := by
  have hdata := isPolyTime_cliqueToDensest
  have hn := hdata.comp polyFirstFrame
  have hk := ((hdata.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hd := binAdd (binRead hn) (binConst 1)
  have hrows : IsPolyTime codedRows :=
    polyAppend (polyScan _ _ _) ((hdata.comp polyAfterFrame).comp polyFirstFrame)
  have hm : Binary (fun x => (marks [true] (codedRows x)).length) :=
    (hrows.comp (polyBlocks [] (fun _ => []) (fun _ => [true]))).comp binLength
  have hK := binAdd (binAdd (binMul (binConst 10) hd) (binMul (binConst 2) hm)) (binRead hk)
  have hN := binAdd (binAdd (binConst 1) (binMul (binConst 4) hd)) hK
  have hbad : IsPolyTime (fun x => (cliqueToDensest x).isEmpty ||
      decide (baseCount x < coverSize x)) :=
    IsPolyTime.combine Bool.or (hdata.comp polyIsEmpty) (polyNatLt hn hk)
  exact polyIte hbad (polyConst []) (polyPack hN (polyPack ((polyPack hd hrows).comp hg) hK))

private theorem false_empty : minimizingDummyActivitiesDec [] = false := rfl

private theorem writeInstance_correct (g : Bits → Bits)
    (hg : ∀ ctx rs, g (delimit ctx ++ frames rs) = gather writeArcs ctx 0 rs)
    (s : Bits) : vertexCoverDec s = minimizingDummyActivitiesDec (writeInstance g s) := by
  cases h : decodeKG s with
  | none =>
    rw [vertexCoverDec, kgDec_of_decodeKG_eq_none h]
    simpa [writeInstance, cliqueToDensest, h] using false_empty.symm
  | some inp =>
    obtain ⟨k, n, bits⟩ := inp
    rw [decodeKG_eq_some_iff] at h
    subst s
    let s := encodeKG k n bits
    change vertexCoverDec s = minimizingDummyActivitiesDec (writeInstance g s)
    by_cases hb : bits.length = (pairs n).length
    · let es := edgesOfBits n bits
      have hd : cliqueToDensest s = bitEncode (n, es, k, k.choose 2) := by
        simp [s, es, cliqueToDensest, hb]
      have hfields : cliqueToDensest s = delimit (encodeNat n) ++
          (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := hd
      have hn : baseCount s = n := by simp [baseCount, hfields, decode_encodeNat]
      have hk : coverSize s = k := by simp [coverSize, hfields, decode_encodeNat]
      have hempty : (cliqueToDensest s).isEmpty = false := by
        rw [hfields]
        cases encodeNat n <;> rfl
      by_cases hkn : k ≤ n
      · have hr : codedRows s = frames (List.replicate (n + 1) [] ++ es.map bitEncode) := by
          simp only [codedRows, hfields, firstFrame_delimit, afterFrame_delimit]
          have hpad : padRecords s = frames (List.replicate (n + 1) []) :=
            padRecords_encode n k bits
          rw [hpad]
          simp [frames, bitEncode_eq_flatMap, List.flatMap_map]
        have hl : (marks [true] (codedRows s)).length = n + 1 + es.length := by
          rw [hr]
          change (marks [true] ((List.replicate (n + 1) [] ++ es.map bitEncode).flatMap
            delimit)).length = _
          rw [List.flatMap_def, marks_frames]
          simp
        have heq : writeInstance g s = bitEncode (instanceOf n k es) := by
          simp only [writeInstance, hn, hk, hempty, Bool.false_or,
            Nat.not_lt.mpr hkn, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hl, hr, hg, gather_arcs]
          rfl
        exact (acceptance hb hkn).trans (congrArg minimizingDummyActivitiesDec heq.symm)
      · have hfalse : vertexCoverDec s = false := by
          rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
          rintro ⟨_, S, hS, _⟩
          have hc := Finset.card_le_univ S
          rw [Fintype.card_fin, hS] at hc
          exact hkn hc
        rw [hfalse]
        simp only [writeInstance, hn, hk, hempty, Nat.lt_of_not_ge hkn, decide_true,
          Bool.false_or, ↓reduceIte]
        exact false_empty.symm
    · have hfalse : vertexCoverDec s = false := by
        rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
        exact fun h => hb h.1
      have hd : cliqueToDensest s = [] := by simp [s, cliqueToDensest, hb]
      rw [hfalse]
      simp only [writeInstance, hd, List.isEmpty_nil, Bool.true_or, ↓reduceIte]
      exact false_empty.symm

/-- **SAT reduces to MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND44]; Krishnamoorthy and Deo
(1979). -/
public theorem satDec_polyManyOneRed_minimizingDummyActivities :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimizingDummyActivitiesDec
    := by
  obtain ⟨g, hg, hspec⟩ := poly_gather writeArcs_poly
  exact ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans
      ⟨writeInstance g, writeInstance_poly hg, writeInstance_correct g hspec⟩

end MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert
