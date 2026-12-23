/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphBurningDefs

import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to graph burning

`MetaMathlibExt.Complexity.NPComplete.GraphBurning.satDec_polyManyOneRed_graphBurning`
passes through vertex cover and dominating set. Each hub has an arm for every hub, and
the tips of two arms are joined when their hubs are adjacent. Isolated vertices
reserve the smaller radii. A distance lower bound at a private leaf of each hub
turns any successful burning sequence into a dominating set.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphBurning

open SimpleGraph

private abbrev radius (b : ℕ) := 3 * (b + 1) + 1

private abbrev Node (m b : ℕ) :=
  Fin (radius b) ⊕ (Fin m × (Fin 1 ⊕ (Fin m × Fin (b + 1))))

private def hub {m b : ℕ} (u : Fin m) : Node m b := .inr (u, .inl 0)

private def arm {m b : ℕ} (u p : Fin m) (t : Fin (b + 1)) : Node m b :=
  .inr (u, .inr (p, t))

private inductive Wire {m : ℕ} (A : SimpleGraph (Fin m)) (b : ℕ) :
    Node m b → Node m b → Prop
  | start (u p : Fin m) : Wire A b (hub u) (arm u p 0)
  | next (u p : Fin m) (t : Fin b) :
      Wire A b (arm u p t.castSucc) (arm u p t.succ)
  | join {u v : Fin m} (hlt : u < v) (h : A.Adj u v) :
      Wire A b (arm u v (Fin.last b)) (arm v u (Fin.last b))

private def armed {m : ℕ} (A : SimpleGraph (Fin m)) (b : ℕ) : SimpleGraph (Node m b) :=
  SimpleGraph.fromRel (Wire A b)

private theorem wire_ne {m b : ℕ} {A : SimpleGraph (Fin m)} {x y : Node m b}
    (h : Wire A b x y) : x ≠ y := by
  cases h with
  | start u p => simp [hub, arm]
  | next u p t => simp [arm, Fin.ext_iff]
  | join hlt _ =>
    intro h
    exact hlt.ne (Prod.mk.inj (Sum.inr.inj h)).1

private theorem wire_adj {m b : ℕ} {A : SimpleGraph (Fin m)} {x y : Node m b}
    (h : Wire A b x y) : (armed A b).Adj x y :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨wire_ne h, Or.inl h⟩

private theorem armDist {m b : ℕ} (A : SimpleGraph (Fin m)) (u p : Fin m)
    (t : Fin (b + 1)) : (armed A b).edist (hub u) (arm u p t) ≤ ((t.val + 1 : ℕ) : ℕ∞) := by
  induction t using Fin.induction with
  | zero =>
    exact (SimpleGraph.edist_eq_one_iff_adj.mpr (wire_adj (.start u p))).le
  | succ t ih =>
    have he := SimpleGraph.edist_eq_one_iff_adj.mpr (wire_adj (Wire.next (A := A) u p t))
    have h := (SimpleGraph.edist_triangle (v := arm u p t.castSucc)).trans (add_le_add ih he.le)
    simpa only [Nat.cast_add, Nat.cast_one, Fin.val_castSucc, Fin.val_succ] using h

private theorem hubDist {m b : ℕ} {A : SimpleGraph (Fin m)} {u v : Fin m}
    (h : u = v ∨ A.Adj u v) :
    (armed A b).edist (hub u) (hub v) ≤ ((2 * (b + 1) + 1 : ℕ) : ℕ∞) := by
  rcases h with rfl | ha
  · simp
  have hj : (armed A b).Adj (arm u v (Fin.last b)) (arm v u (Fin.last b)) := by
    rcases lt_or_gt_of_ne ha.ne with hlt | hlt
    · exact wire_adj (.join hlt ha)
    · exact (wire_adj (.join hlt ha.symm)).symm
  have h₁ := armDist (b := b) A u v (Fin.last b)
  have h₂ := armDist (b := b) A v u (Fin.last b)
  rw [edist_comm] at h₂
  calc
    _ ≤ (armed A b).edist (hub u) (arm u v (Fin.last b)) +
        (armed A b).edist (arm u v (Fin.last b)) (hub v) := SimpleGraph.edist_triangle
    _ ≤ (armed A b).edist (hub u) (arm u v (Fin.last b)) +
        ((armed A b).edist (arm u v (Fin.last b)) (arm v u (Fin.last b)) +
          (armed A b).edist (arm v u (Fin.last b)) (hub v)) :=
      add_le_add le_rfl SimpleGraph.edist_triangle
    _ ≤ ((b + 1 : ℕ) : ℕ∞) + (1 + ((b + 1 : ℕ) : ℕ∞)) :=
      add_le_add h₁ (add_le_add (edist_eq_one_iff_adj.mpr hj).le h₂)
    _ = _ := by push_cast; rw [two_mul]; ac_rfl

private def Covers {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ x : Fin k → V, ∀ v, ∃ j : Fin k, G.edist (x j) v ≤ ((k - 1 - j.val : ℕ) : ℕ∞)

private def Dominates {V : Type} (A : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ s : Finset V, s.card ≤ b ∧ ∀ v, ∃ u ∈ s, u = v ∨ A.Adj u v

private theorem burn_of_domination {m b : ℕ} {A : SimpleGraph (Fin m)}
    (hm : 0 < m) (h : Dominates A b) : Covers (armed A b) (radius b + b) := by
  classical
  obtain ⟨s, hs, hd⟩ := h
  let x (j : Fin (radius b + b)) : Node m b :=
    if hlt : j.val < b then hub (s.toList[j.val]?.getD ⟨0, hm⟩)
    else .inl ⟨j.val - b, by omega⟩
  have cover (v : Fin m) : ∃ j : Fin (radius b + b), j.val < b ∧
      (armed A b).edist (x j) (hub v) ≤ ((2 * (b + 1) + 1 : ℕ) : ℕ∞) := by
    obtain ⟨u, hu, huv⟩ := hd v
    obtain ⟨j, hj⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hu)
    have hjb : j < b := hj.1.trans_le (by simpa using hs)
    let i : Fin (radius b + b) := ⟨j, by omega⟩
    refine ⟨i, hjb, ?_⟩
    simpa [x, i, hjb, List.getElem?_eq_getElem hj.1, hj.2] using hubDist (b := b) huv
  have room (j : Fin (radius b + b)) (hj : j.val < b) : radius b ≤ radius b + b - 1 - j.val :=
    by omega
  refine ⟨x, ?_⟩
  rintro (i | ⟨v, t⟩)
  · let j : Fin (radius b + b) := ⟨b + i.val, by have := i.isLt; omega⟩
    refine ⟨j, ?_⟩
    have hx : x j = .inl i := by simp [x, j]
    simp [hx]
  · rcases t with t | ⟨p, t⟩
    · have ht : t = 0 := Subsingleton.elim _ _
      subst t
      obtain ⟨j, hj, he⟩ := cover v
      have hbound : 2 * (b + 1) + 1 ≤ radius b := by
        dsimp only [radius]
        omega
      exact ⟨j, he.trans (ENat.natCast_le_natCast.mpr (hbound.trans (room j hj)))⟩
    · obtain ⟨j, hj, he⟩ := cover v
      refine ⟨j, (SimpleGraph.edist_triangle (v := hub v)).trans
        ((add_le_add he (armDist A v p t)).trans ?_)⟩
      rw [← Nat.cast_add]
      have hbound : 2 * (b + 1) + 1 + (t.val + 1) ≤ radius b := by
        dsimp only [radius]
        have := t.isLt
        omega
      exact ENat.natCast_le_natCast.mpr (hbound.trans (room j hj))

private def level {m : ℕ} (A : SimpleGraph (Fin m)) [DecidableRel A.Adj]
    (z u : Fin m) : ℕ :=
  if u = z then 0 else if A.Adj u z then 1 else 2

private def height {m b : ℕ} (A : SimpleGraph (Fin m)) [DecidableRel A.Adj] (z : Fin m) :
    Node m b → ℕ
  | .inl _ => 0
  | .inr (u, .inl _) => b + 1 + (2 * (b + 1) + 1) * level A z u
  | .inr (u, .inr (p, t)) =>
    let h := b + 1 + (2 * (b + 1) + 1) * level A z u
    if (u = z ∧ p = z) ∨ level A z p < level A z u then h - (t.val + 1)
    else h + (t.val + 1)

private theorem level_step {m : ℕ} {A : SimpleGraph (Fin m)} [DecidableRel A.Adj]
    (z : Fin m) {u v : Fin m} (h : A.Adj u v) :
    level A z u ≤ level A z v + 1 ∧ level A z v ≤ level A z u + 1 := by
  by_cases hu : u = z
  · subst u; simp [level, h.symm, h.ne.symm]
  by_cases hv : v = z
  · subst v; simp [level, h, hu]
  simp only [level, hu, hv, ite_false]
  split <;> split <;> omega

private theorem height_step {m b : ℕ} {A : SimpleGraph (Fin m)} [DecidableRel A.Adj]
    (z : Fin m) {x y : Node m b} (h : Wire A b x y) :
    height A z x ≤ height A z y + 1 ∧ height A z y ≤ height A z x + 1 := by
  cases h with
  | start u p =>
    simp only [hub, arm, height, Fin.val_zero, Nat.zero_add]
    split <;> omega
  | next u p t =>
    simp only [arm, height, Fin.val_castSucc, Fin.val_succ]
    split <;> omega
  | @join u v hlt ha =>
    have hs := level_step z ha
    have hu : ¬ (u = z ∧ v = z) := fun h => ha.ne (h.1.trans h.2.symm)
    have hv : ¬ (v = z ∧ u = z) := fun h => hu h.symm
    have bound (i : Fin m) : level A z i ≤ 2 := by unfold level; split_ifs <;> omega
    have hu' := bound u
    have hv' := bound v
    simp only [arm, height, Fin.val_last, hu, hv, false_or]
    interval_cases level A z u <;> interval_cases level A z v <;> split_ifs <;> omega

private theorem height_walk {m b : ℕ} {A : SimpleGraph (Fin m)} [DecidableRel A.Adj]
    (z : Fin m) {x y : Node m b} (p : (armed A b).Walk x y) :
    height A z x ≤ height A z y + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have ht := (SimpleGraph.fromRel_adj _ _ _).mp h
    rcases ht.2 with h | h
    · have := (height_step z h).1
      simp only [Walk.length_cons]
      omega
    · have := (height_step z h).2
      simp only [Walk.length_cons]
      omega

private theorem leaf_zero {m b : ℕ} (A : SimpleGraph (Fin m)) [DecidableRel A.Adj] (z : Fin m) :
    height A z (arm (b := b) z z (Fin.last b)) = 0 := by
  simp [height, arm, level]

private theorem leaf_round {m b : ℕ} {A : SimpleGraph (Fin m)}
    {u z : Fin m} {t : Fin 1 ⊕ Fin m × Fin (b + 1)} {j : Fin (radius b + b)}
    (h : (armed A b).edist (.inr (u, t)) (arm z z (Fin.last b)) ≤
      ((radius b + b - 1 - j.val : ℕ) : ℕ∞)) : u = z ∨ A.Adj u z := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
  rw [← hp] at h
  have hl := ENat.natCast_le_natCast.mp h
  dsimp only [radius] at hl
  have hh := height_walk z p
  rw [leaf_zero, zero_add] at hh
  have hu : level A z u = 2 := by simp [level, hn.1, hn.2]
  cases t with
  | inl t =>
    simp only [height, hu] at hh
    omega
  | inr t =>
    obtain ⟨q, t⟩ := t
    have := t.isLt
    simp only [height, hu] at hh
    split at hh <;> omega

private theorem iso_walk {m b : ℕ} {A : SimpleGraph (Fin m)} {x : Node m b}
    {i : Fin (radius b)} (p : (armed A b).Walk (.inl i) x) : x = .inl i := by
  cases p with
  | nil => rfl
  | cons h _ =>
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h | h <;> cases h

private theorem domination_of_burn {m b : ℕ} (A : SimpleGraph (Fin m))
    (hm : 0 < m) (h : Covers (armed A b) (radius b + b)) : Dominates A b := by
  classical
  obtain ⟨x, hx⟩ := h
  let isolated := Finset.univ.filter fun j => ∃ i : Fin (radius b), x j = .inl i
  let active := Finset.univ.filter fun j => ¬ ∃ i : Fin (radius b), x j = .inl i
  have hiso (i : Fin (radius b)) : ∃ j, x j = .inl i := by
    obtain ⟨j, hj⟩ := hx (.inl i)
    rw [edist_comm] at hj
    obtain ⟨p, _⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hj)
    exact ⟨j, iso_walk p⟩
  let j (i : Fin (radius b)) := (hiso i).choose
  have hj (i : Fin (radius b)) : x (j i) = .inl i := (hiso i).choose_spec
  have hinj : Function.Injective j := by
    intro i i' e
    exact Sum.inl.inj ((hj i).symm.trans ((congrArg x e).trans (hj i')))
  have hcard : radius b ≤ isolated.card := by
    have hi : Finset.univ.image j ⊆ isolated := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hj i⟩
    simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card hi
  have hsum : isolated.card + active.card = radius b + b := by
    simpa [isolated, active] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (radius b + b))))
        (p := fun j => ∃ i : Fin (radius b), x j = .inl i)
  let project (v : Node m b) : Fin m :=
    match v with
    | .inl _ => ⟨0, hm⟩
    | .inr p => p.1
  let s := active.image (project ∘ x)
  refine ⟨s, Finset.card_image_le.trans (by omega), ?_⟩
  intro z
  obtain ⟨i, hi⟩ := hx (arm z z (Fin.last b))
  cases hxi : x i with
  | inl q =>
    rw [hxi] at hi
    obtain ⟨p, _⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hi)
    simpa [arm] using iso_walk p
  | inr q =>
    obtain ⟨u, t⟩ := q
    refine ⟨u, Finset.mem_image.mpr ⟨i, ?_, by simp [project, hxi]⟩, ?_⟩
    · simp [active, hxi]
    · rw [hxi] at hi
      exact leaf_round hi

/-! ### From a vertex cover to a dominating set -/

private abbrev Role (n : ℕ) := Fin (n + 1) ⊕ ((Fin n × Fin n) ⊕ Fin 1)

private def extra {n : ℕ} : Role n := .inl (Fin.last n)

private def marker {n : ℕ} : Role n := .inr (.inr 0)

private def demand {n : ℕ} (u v : Fin n) : Role n := .inr (.inl (u, v))

private def candidate {n : ℕ} (u : Fin n) : Role n := .inl u.castSucc

private def BaseWire {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Role n → Role n → Prop
  | .inl i, .inl j => i < j
  | .inl i, .inr (.inl (u, v)) =>
    if u < v ∧ G.Adj u v then i = u.castSucc ∨ i = v.castSucc else i = Fin.last n
  | .inl i, .inr (.inr _) => i = Fin.last n
  | .inr _, _ => False

private def base {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : SimpleGraph (Role n) :=
  SimpleGraph.fromRel (BaseWire G)

private theorem marker_covered {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {x : Role n} :
    x = marker ∨ (base G).Adj x marker ↔ x = marker ∨ x = extra := by
  rcases x with i | (⟨u, v⟩ | t)
  · simp [base, BaseWire, marker, extra, SimpleGraph.fromRel_adj]
  · simp [base, BaseWire, marker, extra, SimpleGraph.fromRel_adj]
  · have ht : t = 0 := Subsingleton.elim _ _
    subst t
    exact iff_of_true (Or.inl rfl) (Or.inl rfl)

private theorem demand_covered {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (hlt : u < v) (he : G.Adj u v) (x : Role n) :
    x = demand u v ∨ (base G).Adj x (demand u v) ↔
      x = demand u v ∨ x = candidate u ∨ x = candidate v := by
  rcases x with x | (⟨a, b⟩ | t) <;>
    simp [base, BaseWire, demand, candidate, SimpleGraph.fromRel_adj, hlt, he]

private theorem cover_to_base {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Finset (Fin n)} (hs : s.card ≤ k) (hc : G.IsVertexCover (s : Set (Fin n))) :
    Dominates (base G) (k + 1) := by
  let f : Fin n ↪ Role n :=
    ⟨candidate, fun _ _ h => Fin.ext (congrArg (fun i : Fin (n + 1) => i.val) (Sum.inl.inj h))⟩
  let S := insert extra (s.map f)
  have hex : extra ∈ S := Finset.mem_insert_self ..
  have hins (u : Fin n) (hu : u ∈ s) : candidate u ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
  refine ⟨S, (Finset.card_insert_le _ _).trans (by simpa using Nat.succ_le_succ hs), ?_⟩
  rintro (i | (⟨u, v⟩ | t))
  · refine ⟨extra, hex, ?_⟩
    by_cases hi : i = Fin.last n
    · exact Or.inl (by simpa [extra] using hi.symm)
    · have hlt : i < Fin.last n := lt_of_le_of_ne (Fin.le_last i) hi
      right
      exact (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun e => hi (Sum.inl.inj e.symm), Or.inr hlt⟩
  · by_cases he : u < v ∧ G.Adj u v
    · change ∃ x ∈ S, x = demand u v ∨ (base G).Adj x (demand u v)
      rcases hc he.2 with hu | hv
      · exact ⟨candidate u, hins u hu, (demand_covered he.1 he.2 _).mpr (Or.inr (Or.inl rfl))⟩
      · exact ⟨candidate v, hins v hv, (demand_covered he.1 he.2 _).mpr (Or.inr (Or.inr rfl))⟩
    · refine ⟨extra, hex, Or.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simp [extra], ?_⟩)⟩
      exact Or.inl (by simp [BaseWire, extra, he])
  · have ht : t = 0 := Subsingleton.elim _ _
    subst t
    exact ⟨extra, hex, marker_covered.mpr (Or.inr rfl)⟩

private theorem base_to_cover {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : Dominates (base G) (k + 1)) :
    ∃ s : Finset (Fin n), s.card ≤ k ∧ G.IsVertexCover (s : Set (Fin n)) := by
  classical
  by_cases hn : 0 < n
  · obtain ⟨S, hS, hd⟩ := h
    obtain ⟨a, ha, htag⟩ := hd marker
    have htag := marker_covered.mp htag
    let pick : Role n → Fin n
      | .inl i => if hi : i.val < n then ⟨i.val, hi⟩ else ⟨0, hn⟩
      | .inr (.inl (u, _)) => u
      | .inr (.inr _) => ⟨0, hn⟩
    let s := (S.erase a).image pick
    have hd' : (S.erase a).card ≤ k := by rw [Finset.card_erase_of_mem ha]; omega
    have chosen (x : Role n) (hx : x ∈ S) (hne : x ≠ a) : pick x ∈ s :=
      Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩, rfl⟩
    have edge (u v : Fin n) (hlt : u < v) (he : G.Adj u v) : u ∈ s ∨ v ∈ s := by
      obtain ⟨x, hx, hz⟩ := hd (demand u v)
      have hn₁ : demand u v ≠ a := by rcases htag with rfl | rfl <;> simp [demand, marker, extra]
      have hn₂ (i : Fin n) : candidate i ≠ a := by
        rcases htag with rfl | rfl
        · simp [candidate, marker]
        · intro e
          have h := congrArg Fin.val (Sum.inl.inj e)
          simpa [candidate, extra] using (i.isLt.ne : i.val ≠ n) h
      rcases (demand_covered hlt he x).mp hz with rfl | rfl | rfl
      · exact Or.inl (chosen _ hx hn₁)
      · exact Or.inl (by simpa [pick, candidate, u.isLt] using chosen _ hx (hn₂ u))
      · exact Or.inr (by simpa [pick, candidate, v.isLt] using chosen _ hx (hn₂ v))
    refine ⟨s, Finset.card_image_le.trans hd', ?_⟩
    intro u v he
    rcases lt_or_gt_of_ne he.ne with hlt | hlt
    · exact edge _ _ hlt he
    · exact (edge _ _ hlt he.symm).symm
  · exact ⟨∅, by simp, fun {u} _ _ => (hn (Nat.zero_lt_of_lt u.isLt)).elim⟩

/-! ### Encoding the graph -/

private abbrev baseSize (n : ℕ) := (n + 1) + (n * n + 1)

private def roleIndex (n : ℕ) : Role n ≃ Fin (baseSize n) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

private def rowIndex (m b : ℕ) :
    (Fin m × (Fin 1 ⊕ (Fin m × Fin (b + 1)))) ≃ Fin (m * (1 + m * (b + 1))) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)).trans finProdFinEquiv

private abbrev nodeCount (m b : ℕ) := radius b + m * (1 + m * (b + 1))

private def nodeIndex (m b : ℕ) : Node m b ≃ Fin (nodeCount m b) :=
  (Equiv.sumCongr (Equiv.refl _) (rowIndex m b)).trans finSumFinEquiv

private def rowCode (m b u : ℕ) := radius b + (1 + m * (b + 1)) * u

private def armCode (m b u p t : ℕ) := rowCode m b u + 1 + (b + 1) * p + t

private theorem nodeIndex_hub (m b : ℕ) (u : Fin m) :
    (nodeIndex m b (hub u)).val = rowCode m b u := by
  simp [nodeIndex, rowIndex, hub, rowCode, finProdFinEquiv_apply_val, Nat.add_comm]

private theorem nodeIndex_arm (m b : ℕ) (u p : Fin m) (t : Fin (b + 1)) :
    (nodeIndex m b (arm u p t)).val = armCode m b u p t := by
  simp [nodeIndex, rowIndex, arm, armCode, rowCode, finProdFinEquiv_apply_val]
  ac_rfl

private theorem wire_increasing {m b : ℕ} {A : SimpleGraph (Fin m)} {x y : Node m b}
    (h : Wire A b x y) : (nodeIndex m b x).val < (nodeIndex m b y).val := by
  cases h with
  | start u p =>
    rw [nodeIndex_hub, nodeIndex_arm]
    unfold armCode
    omega
  | next u p t =>
    rw [nodeIndex_arm, nodeIndex_arm]
    simp [armCode]
  | @join u v huv he =>
    rw [nodeIndex_arm, nodeIndex_arm]
    have h₁ : (u.val + 1) ≤ v.val := huv
    have hp := Nat.mul_le_mul_left (1 + m * (b + 1)) h₁
    have hl := Nat.mul_le_mul_left (b + 1) (Nat.succ_le_of_lt v.isLt)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m (b + 1)] at hp
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hl
    simp only [armCode, rowCode, Fin.val_last, Nat.mul_comm m (b + 1)]
    omega

private def entry {m b : ℕ} (u p : Fin m) (t : Fin (b + 1)) : Node m b × Node m b :=
  (if ht : t.val = 0 then hub u else arm u p ⟨t.val - 1, by have := t.isLt; omega⟩, arm u p t)

private theorem entry_succ {m b : ℕ} (u p : Fin m) (t : Fin b) :
    entry u p t.succ = (arm u p t.castSucc, arm u p t.succ) := by
  simp only [entry, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  rfl

private def chains (m b : ℕ) : List (Node m b × Node m b) :=
  (((List.finRange m).product (List.finRange m)).product (List.finRange (b + 1))).map
    fun ((u, p), t) => entry u p t

private def bridge {m b : ℕ} (e : Fin m × Fin m) : Node m b × Node m b :=
  (arm e.1 e.2 (Fin.last b), arm e.2 e.1 (Fin.last b))

private theorem entry_wire {m b : ℕ} (A : SimpleGraph (Fin m)) (u p : Fin m)
    (t : Fin (b + 1)) : Wire A b (entry u p t).1 (entry u p t).2 := by
  cases t using Fin.cases with
  | zero => exact .start u p
  | succ t =>
    rw [entry_succ]
    exact .next u p t

private theorem chains_nodup (m b : ℕ) : (chains m b).Nodup := by
  apply ((List.nodup_finRange _).product (List.nodup_finRange _) |>.product
    (List.nodup_finRange _)).map
  rintro ⟨⟨u, p⟩, t⟩ ⟨⟨v, q⟩, s⟩ h
  simpa [entry, arm, and_assoc] using congrArg Prod.snd h

private theorem bridge_inj {m b : ℕ} : Function.Injective (bridge (m := m) (b := b)) := by
  rintro ⟨u, p⟩ ⟨v, q⟩ h
  simpa [bridge, arm] using congrArg Prod.fst h

private def network {m : ℕ} (b : ℕ) (es : List (Fin m × Fin m)) : GraphBurningInstance :=
  (nodeCount m b,
    (chains m b ++ es.map bridge).map (fun e : Node m b × Node m b =>
      ((nodeIndex m b e.1).val, (nodeIndex m b e.2).val)),
    radius b + b)

private theorem network_mem {m b : ℕ} {es : List (Fin m × Fin m)} {A : SimpleGraph (Fin m)}
    (hA : ∀ u v, u < v → (A.Adj u v ↔ (u, v) ∈ es))
    (hord : ∀ e ∈ es, e.1 < e.2) (x y : Node m b) :
    ((nodeIndex m b x).val, (nodeIndex m b y).val) ∈ (network b es).2.1 ↔ Wire A b x y := by
  have inj : Function.Injective (fun e : Node m b × Node m b =>
      ((nodeIndex m b e.1).val, (nodeIndex m b e.2).val)) :=
    fun a z h => Prod.ext ((nodeIndex m b).injective (Fin.ext (Prod.mk.inj h).1))
      ((nodeIndex m b).injective (Fin.ext (Prod.mk.inj h).2))
  have hm : ((nodeIndex m b x).val, (nodeIndex m b y).val) ∈ (network b es).2.1 ↔
      (x, y) ∈ chains m b ++ es.map bridge := by
    constructor
    · intro h
      obtain ⟨e, he, hx⟩ := List.mem_map.mp h
      have hh := @inj e (x, y) hx
      exact hh ▸ he
    · intro h
      exact List.mem_map.mpr ⟨(x, y), h, rfl⟩
  rw [hm]
  constructor
  · intro h
    rcases List.mem_append.mp h with hc | hj
    · obtain ⟨⟨⟨u, p⟩, t⟩, _, he⟩ := List.mem_map.mp hc
      change entry u p t = (x, y) at he
      have h := entry_wire A u p t
      rw [he] at h
      exact h
    · obtain ⟨⟨u, v⟩, he, hv⟩ := List.mem_map.mp hj
      have hl := hord (u, v) he
      have h : Wire A b (bridge (u, v)).1 (bridge (u, v)).2 :=
        Wire.join hl ((hA u v hl).mpr he)
      rw [hv] at h
      exact h
  · intro h
    cases h with
    | start u p =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨((u, p), 0), by simp, rfl⟩)
    | next u p t =>
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨((u, p), t.succ), by simp, entry_succ u p t⟩
    | @join u v hl he =>
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨(u, v), (hA u v hl).mp he, rfl⟩)

private theorem network_wellFormed {m b : ℕ} {es : List (Fin m × Fin m)}
    {A : SimpleGraph (Fin m)} (hA : ∀ u v, u < v → (A.Adj u v ↔ (u, v) ∈ es))
    (hord : ∀ e ∈ es, e.1 < e.2) (hd : es.Nodup) : WellFormed (network b es) := by
  have inc (x y : Node m b)
      (h : ((nodeIndex m b x).val, (nodeIndex m b y).val) ∈ (network b es).2.1) :=
    wire_increasing ((network_mem hA hord x y).mp h)
  refine ⟨⟨?_, ?_⟩, by dsimp [network, nodeCount, radius]; omega,
    by dsimp [network, radius]; omega⟩
  · apply List.Nodup.map
    · intro x y h
      exact Prod.ext ((nodeIndex m b).injective (Fin.ext (Prod.mk.inj h).1))
        ((nodeIndex m b).injective (Fin.ext (Prod.mk.inj h).2))
    rw [List.nodup_append]
    refine ⟨chains_nodup m b, hd.map bridge_inj, ?_⟩
    rintro e hc _ hb rfl
    obtain ⟨⟨⟨u, p⟩, t⟩, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨v, q⟩, hvq, he⟩ := List.mem_map.mp hb
    have hneq := (hord (v, q) hvq).ne
    cases t using Fin.cases with
    | zero =>
      simpa [bridge, entry, hub, arm] using congrArg Prod.fst he
    | succ t =>
      have endpoints := he.trans (entry_succ u p t)
      let owner : Node m b → Fin m := Sum.elim (fun _ => u) Prod.fst
      have hv : v = u := congrArg (owner ∘ Prod.fst) endpoints
      have hq : q = u := congrArg (owner ∘ Prod.snd) endpoints
      exact hneq (hv.trans hq.symm)
  · rintro ⟨a, c⟩ he
    obtain ⟨⟨x, y⟩, _, hxy⟩ := List.mem_map.mp he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact ⟨(nodeIndex m b x).isLt, (nodeIndex m b y).isLt,
      (inc x y he).ne, fun h => (Nat.lt_asymm (inc x y he) (inc y x h))⟩

private def networkIso {m b : ℕ} {es : List (Fin m × Fin m)} {A : SimpleGraph (Fin m)}
    (hA : ∀ u v, u < v → (A.Adj u v ↔ (u, v) ∈ es))
    (hord : ∀ e ∈ es, e.1 < e.2) : armed A b ≃g Graph (network b es) where
  toEquiv := nodeIndex m b
  map_rel_iff' := by
    intro x y
    change (SimpleGraph.fromRel (fun i j : Fin (nodeCount m b) =>
      (i.val, j.val) ∈ (network b es).2.1)).Adj (nodeIndex m b x) (nodeIndex m b y) ↔
      (SimpleGraph.fromRel (Wire A b)).Adj x y
    rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, (nodeIndex m b).injective.ne_iff,
      network_mem hA hord x y, network_mem hA hord y x]

private theorem covers_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : Covers G k ↔ Covers H k := by
  have implication {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
      Covers G k → Covers H k := by
    rintro ⟨x, hx⟩
    refine ⟨f ∘ x, fun v => ?_⟩
    obtain ⟨j, hj⟩ := hx (f.symm v)
    refine ⟨j, ?_⟩
    simpa [Function.comp_def] using (f.edist_eq (x j) (f.symm v)).le.trans hj
  exact ⟨implication e, implication e.symm⟩

private theorem domination_iso {V W : Type} {A : SimpleGraph V} {B : SimpleGraph W}
    (e : A ≃g B) (k : ℕ) : Dominates A k ↔ Dominates B k := by
  have implication {V W : Type} {A : SimpleGraph V} {B : SimpleGraph W} (f : A ≃g B) :
      Dominates A k → Dominates B k := by
    rintro ⟨s, hs, hd⟩
    refine ⟨s.map f.toEquiv.toEmbedding, by simpa using hs, fun v => ?_⟩
    obtain ⟨u, hu, hh⟩ := hd (f.symm v)
    refine ⟨f u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
    rcases hh with h | h
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr (by simpa using f.map_rel_iff.mpr h)
  exact ⟨implication e, implication e.symm⟩

private theorem roleIndex_candidate {n : ℕ} (i : Fin (n + 1)) :
    (roleIndex n (.inl i)).val = i.val := by simp [roleIndex]

private theorem roleIndex_demand {n : ℕ} (u v : Fin n) :
    (roleIndex n (demand u v)).val = n + 1 + (v.val + n * u.val) := by
  simp [roleIndex, demand, finProdFinEquiv_apply_val]

private theorem roleIndex_marker (n : ℕ) :
    (roleIndex n marker).val = n + 1 + n * n := by simp [roleIndex, marker]

private def roles (n : ℕ) : List (Role n) :=
  ((List.finRange (n + 1)).map Sum.inl ++
    ((List.finRange n).product (List.finRange n)).map (fun p => demand p.1 p.2)) ++ [marker]

private theorem roles_all {n : ℕ} (v : Role n) : v ∈ roles n := by
  rcases v with i | (⟨u, v⟩ | t)
  · simp [roles]
  · simp [roles, demand]
  · have ht : t = 0 := Subsingleton.elim _ _
    subst t
    simp [roles, marker]

private theorem roles_nodup (n : ℕ) : (roles n).Nodup := by
  rw [roles, List.nodup_append, List.nodup_append]
  refine ⟨⟨(List.nodup_finRange _).map Sum.inl_injective,
    ((List.nodup_finRange _).product (List.nodup_finRange _)).map ?_, ?_⟩, by simp, ?_⟩
  · intro x y h
    exact Sum.inl.inj (Sum.inr.inj h)
  · rintro e h _ he rfl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨p, _, hp⟩ := List.mem_map.mp he
    cases hp
  · rintro e he _ hm rfl
    obtain rfl := List.mem_singleton.mp hm
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp he
      cases hi
    · obtain ⟨p, _, hp⟩ := List.mem_map.mp he
      cases hp

private def incoming {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Role n → List (Role n)
  | .inl j => ((List.finRange (n + 1)).filter (· < j)).map Sum.inl
  | .inr (.inl (u, v)) =>
    if u < v ∧ G.Adj u v then [candidate u, candidate v] else [extra]
  | .inr (.inr _) => [extra]

private theorem incoming_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Role n) : u ∈ incoming G v ↔ BaseWire G u v := by
  rcases v with j | (⟨a, b⟩ | t) <;> rcases u with i | u
  · simp [incoming, BaseWire]
  · simp [incoming, BaseWire]
  · by_cases h : a < b ∧ G.Adj a b <;> simp [incoming, BaseWire, h, candidate, extra]
  · by_cases h : a < b ∧ G.Adj a b <;> simp [incoming, BaseWire, h, candidate, extra]
  · simp [incoming, BaseWire, extra]
  · simp [incoming, BaseWire, extra]

private theorem incoming_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Role n) : (incoming G v).Nodup := by
  rcases v with j | (⟨a, b⟩ | t)
  · exact ((List.nodup_finRange _).filter _).map Sum.inl_injective
  · by_cases h : a < b ∧ G.Adj a b
    · simpa [incoming, h, candidate] using h.1.ne
    · simp [incoming, h]
  · simp [incoming]

private def listed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin (baseSize n) × Fin (baseSize n)) :=
  (roles n).flatMap fun v => (incoming G v).map fun u => (roleIndex n u, roleIndex n v)

private theorem listed_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Role n) :
    (roleIndex n u, roleIndex n v) ∈ listed G ↔ BaseWire G u v := by
  constructor
  · intro h
    obtain ⟨v', _, hv⟩ := List.mem_flatMap.mp h
    obtain ⟨u', hu', he⟩ := List.mem_map.mp hv
    obtain ⟨rfl, rfl⟩ := (Prod.mk.inj he).imp
      (fun h => (roleIndex n).injective h) (fun h => (roleIndex n).injective h)
    exact (incoming_mem G _ _).mp hu'
  · intro h
    exact List.mem_flatMap.mpr ⟨v, roles_all v, List.mem_map.mpr
      ⟨u, (incoming_mem G _ _).mpr h, rfl⟩⟩

private theorem listed_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (listed G).Nodup := by
  rw [listed, List.nodup_flatMap]
  refine ⟨fun v _ => (incoming_nodup G v).map ?_, (roles_nodup n).imp ?_⟩
  · intro a b h
    exact (roleIndex n).injective (Prod.mk.inj h).1
  · intro u v hne e hu hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, _, hh⟩ := List.mem_map.mp hv
    exact hne ((roleIndex n).injective (Prod.mk.inj hh).2).symm

private theorem baseWire_lt {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Role n} (h : BaseWire G u v) : roleIndex n u < roleIndex n v := by
  rcases u with i | u
  · rcases v with j | (⟨a, b⟩ | t)
    · change i < j at h
      rwa [Fin.lt_def, roleIndex_candidate, roleIndex_candidate]
    · change roleIndex n (.inl i) < roleIndex n (demand a b)
      rw [Fin.lt_def, roleIndex_candidate, roleIndex_demand]
      have := i.isLt
      omega
    · have ht : t = 0 := Subsingleton.elim _ _
      subst t
      change roleIndex n (.inl i) < roleIndex n marker
      rw [Fin.lt_def, roleIndex_candidate, roleIndex_marker]
      have := i.isLt
      omega
  · exact False.elim h

private def core {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    SimpleGraph (Fin (baseSize n)) :=
  (base G).comap (roleIndex n).symm

private def coreIso {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    base G ≃g core G where
  toEquiv := roleIndex n
  map_rel_iff' := by intro u v; simp [core]

private theorem core_listed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {i j}
    (hij : i < j) : (core G).Adj i j ↔ (i, j) ∈ listed G := by
  obtain ⟨u, rfl⟩ := (roleIndex n).surjective i
  obtain ⟨v, rfl⟩ := (roleIndex n).surjective j
  change (core G).Adj ((coreIso G) u) ((coreIso G) v) ↔ _
  rw [(coreIso G).map_rel_iff, listed_mem, base, SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2.resolve_right (fun hr => hij.asymm (baseWire_lt hr)), ?_⟩
  exact fun h => ⟨fun e => hij.ne (congrArg (roleIndex n) e), Or.inl h⟩

private theorem listed_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin (baseSize n) × Fin (baseSize n)) (he : e ∈ listed G) : e.1 < e.2 := by
  obtain ⟨u, hu⟩ := (roleIndex n).surjective e.1
  obtain ⟨v, hv⟩ := (roleIndex n).surjective e.2
  rw [← hu, ← hv]
  apply baseWire_lt (G := G)
  exact (listed_mem G u v).mp (by rw [hu, hv]; exact he)

private def instanceOfCover {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    GraphBurningInstance :=
  network (k + 1) (listed G)

private theorem cover_correct {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk : k ≤ n) :
    (WellFormed (instanceOfCover G k) ∧ GraphBurningFeasible (instanceOfCover G k)) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ G.IsVertexCover (s : Set (Fin n)) := by
  have hadj (u v : Fin (baseSize n)) (h : u < v) := core_listed G h
  have hord := listed_lt G
  have hw := network_wellFormed (b := k + 1) hadj hord (listed_nodup G)
  have hm : 0 < baseSize n := by dsimp only [baseSize]; omega
  have he := covers_iso (networkIso (b := k + 1) hadj hord) (radius (k + 1) + (k + 1))
  have hd := domination_iso (coreIso G) (k + 1)
  change (WellFormed (network (k + 1) (listed G)) ∧
    Covers (Graph (network (k + 1) (listed G))) (radius (k + 1) + (k + 1))) ↔ _
  rw [and_iff_right hw, ← he, iff_comm]
  constructor
  · rintro ⟨s, hs, hc⟩
    exact burn_of_domination hm (hd.mp (cover_to_base hs.le hc))
  · intro h
    obtain ⟨s, hs, hc⟩ := base_to_cover (hd.mpr (domination_of_burn _ hm h))
    obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
      (by simpa using hk)
    exact ⟨t, ht, fun _ _ e => (hc e).imp (fun h => hst h) (fun h => hst h)⟩

/-! ### Polynomial-time output -/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open KeyTheorems.PHCollapse (polyConst polySize polyLengthLe polyEncode)

private abbrev Bits := List Bool

private def unary (n : ℕ) : Bits := List.replicate n false

private def indexed (a : Bits) (i : ℕ) : Bits := delimit (unary i) ++ a

private noncomputable def tableTape (p : Polynomial ℕ) (a : Bits) (i : ℕ) (out : Bits) : Bits :=
  let credits := (Polynomial.X * p).eval (indexed a i).length
  delimit (unary i) ++ (delimit a ++ (delimit (unary credits) ++ out))

private noncomputable def tableAdvance (p : Polynomial ℕ) (f : Bits → Bits) (s : Bits) : Bits :=
  let a := firstFrame (afterFrame s)
  let i := (firstFrame s).tail.length
  tableTape p a i (f (indexed a i) ++ afterFrame (afterFrame (afterFrame s)))

private noncomputable def tableStep (p : Polynomial ℕ) (f : Bits → Bits) (s : Bits) : Bits :=
  if (firstFrame s).isEmpty || decide (s.length < (tableAdvance p f s).length) then s
  else tableAdvance p f s

private theorem tableTape_poly (p : Polynomial ℕ) {a out : Bits → Bits} {i : Bits → ℕ}
    (ha : IsPolyTime a) (hi : IsPolyTime fun s => unary (i s)) (ho : IsPolyTime out) :
    IsPolyTime fun s => tableTape p (a s) (i s) (out s) := by
  exact polyPack hi (polyPack ha (polyPack
    ((polyPack hi ha).comp (polySize (Polynomial.X * p))) ho))

private theorem tableStep_poly (p : Polynomial ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (tableStep p f) := by
  have ha := polyAfterFrame.comp polyFirstFrame
  have hi : IsPolyTime (fun s => unary ((firstFrame s).tail.length)) :=
    by simpa only [unary, Polynomial.eval_X, Function.comp_def] using
      (polyFirstFrame.comp polyTail).comp (polySize Polynomial.X)
  have ho := polyAppend ((polyPack hi ha).comp hf) ((polyAfterFrame.comp polyAfterFrame).comp
    polyAfterFrame)
  have h := tableTape_poly p ha hi ho
  have idp : IsPolyTime (id : Bits → Bits) :=
    KeyTheorems.PHCollapse.polyDecode polyEncode
  have good := (polyPair idp h).comp polyLengthLe
  have empty := polyFirstFrame.comp polyIsEmpty
  have gate := IsPolyTime.combine Bool.or empty (polyNotB good)
  convert polyIte gate idp h using 2 with s
  simp [tableStep, tableAdvance, indexed, Bool.or_eq_true]

private theorem table_fits (p : Polynomial ℕ) (a : Bits) (i : ℕ) {out block : Bits}
    (hblock : block.length ≤ p.eval (indexed a i).length) :
    (tableTape p a i (block ++ out)).length ≤ (tableTape p a (i + 1) out).length := by
  let n := (indexed a i).length
  change block.length ≤ p.eval n at hblock
  have hnext : (indexed a (i + 1)).length = n + 2 := by
    simp [n, indexed, unary, length_delimit]
    omega
  have hmono := TM2Composition.eval_mono p (Nat.le_add_right n 2)
  have hcredit : n * p.eval n + block.length ≤ (n + 2) * p.eval (n + 2) := by
    apply le_trans _ (Nat.mul_le_mul_left _ hmono)
    rw [Nat.add_mul, Nat.two_mul]
    omega
  simp only [tableTape, Polynomial.eval_mul, Polynomial.eval_X, List.length_append,
    length_delimit, unary, List.length_replicate, hnext]
  dsimp only [n] at *
  omega

private theorem table_run (p : Polynomial ℕ) {f : Bits → Bits}
    (hf : ∀ s, (f s).length ≤ p.eval s.length) (a : Bits) (i : ℕ) (out : Bits)
    (t : ℕ) (ht : i ≤ t) :
    (tableStep p f)^[t] (tableTape p a i out) =
      tableTape p a 0 ((List.range i).flatMap (fun j => f (indexed a j)) ++ out) := by
  induction i generalizing t out with
  | zero =>
    simp only [List.range_zero, List.flatMap_nil, List.nil_append]
    exact Function.iterate_fixed (by simp [tableStep, tableTape, unary]) _
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      have hstep : tableStep p f (tableTape p a (i + 1) out) =
          tableTape p a i (f (indexed a i) ++ out) := by
        have h := table_fits p a i (out := out) (hf (indexed a i))
        have e : tableAdvance p f (tableTape p a (i + 1) out) =
            tableTape p a i (f (indexed a i) ++ out) := by
          simp [tableAdvance, tableTape, unary, List.replicate_succ]
        have hne : (firstFrame (tableTape p a (i + 1) out)).isEmpty = false := by
          simp [tableTape, unary, List.replicate_succ]
        simp [tableStep, hne, e, Nat.not_lt.mpr h]
      rw [Function.iterate_succ_apply, hstep, ih _ _ (by omega)]
      simp [List.range_succ, List.append_assoc]

private theorem polyTable {n : Bits → ℕ} {f : Bits → Bits}
    (hn : IsPolyTime fun s => unary (n s)) (hf : IsPolyTime f) :
    IsPolyTime fun s => (List.range (n s)).flatMap (fun j => f (indexed s j)) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have h := (tableStep_poly p hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold tableStep
    split
    · omega
    · rename_i hn
      simp at hn
      omega)
  have idp : IsPolyTime (id : Bits → Bits) := KeyTheorems.PHCollapse.polyDecode polyEncode
  have run := (tableTape_poly p idp hn (polyConst [])).comp h
  convert run.comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame) using 2 with s
  simp only [Function.comp_apply]
  rw [table_run p hp _ _ _ _ (by simp [length_bitEncode_bits, tableTape, unary]; omega)]
  simp [tableTape]

private abbrev Tally (f : Bits → ℕ) := IsPolyTime fun s => unary (f s)

private theorem tally_len {f : Bits → Bits} (hf : IsPolyTime f) : Tally fun s => (f s).length := by
  simpa only [Tally, unary, Function.comp_def, Polynomial.eval_X] using
    hf.comp (polySize Polynomial.X)

private theorem tally_const (n : ℕ) : Tally fun _ => n := polyConst (unary n)

private theorem tally_idx : Tally fun s => (firstFrame s).length := tally_len polyFirstFrame

private theorem Tally.lift {f : Bits → ℕ} (h : Tally f) : Tally (f ∘ afterFrame) :=
  polyAfterFrame.comp h

private theorem Tally.add {f g : Bits → ℕ} (h : Tally f) (hh : Tally g) :
    Tally fun s => f s + g s := by
  simpa only [Tally, unary, List.replicate_add] using polyAppend h hh

private theorem Tally.mul {f g : Bits → ℕ} (h : Tally f) (hh : Tally g) :
    Tally fun s => f s * g s := by
  have ht := polyTable h (polyAfterFrame.comp hh)
  simpa only [Tally, indexed, afterFrame_delimit, unary, List.flatMap_def, List.map_const',
    List.length_range, List.flatten_replicate_replicate, Function.comp_def] using ht

private theorem Tally.le {f g : Bits → ℕ} (h : Tally f) (hh : Tally g) :
    IsPolyTime fun s => decide (f s ≤ g s) := by
  simpa [Function.comp_def, unary] using (polyPair hh h).comp polyLengthLe

private theorem Tally.lt {f g : Bits → ℕ} (h : Tally f) (hh : Tally g) :
    IsPolyTime fun s => decide (f s < g s) := by
  simpa only [← decide_not, Nat.not_le] using polyNotB (hh.le h)

private theorem Tally.eq {f g : Bits → ℕ} (h : Tally f) (hh : Tally g) :
    IsPolyTime fun s => decide (f s = g s) := by
  convert IsPolyTime.combine Bool.and (h.le hh) (hh.le h) using 2 with s
  simp [le_antisymm_iff]

private theorem Tally.sub {f g : Bits → ℕ} (h : Tally f) (hh : Tally g) :
    Tally fun s => f s - g s := by
  let q (s : Bits) := if g (afterFrame s) ≤ (firstFrame s).length then [false] else []
  have ht : IsPolyTime q := by
    simpa [q, decide_eq_true_eq] using polyIte (hh.lift.le tally_idx)
      (polyConst [false]) (polyConst [])
  convert polyTable h ht using 2 with s
  have eq (a d : ℕ) :
      (List.range a).flatMap (fun i => if d ≤ i then [false] else []) = unary (a - d) := by
    induction a with
    | zero => simp [unary]
    | succ a ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
      split
      · change List.replicate (a - d) false ++ List.replicate 1 false =
          List.replicate (a + 1 - d) false
        rw [← List.replicate_add]
        congr 1
        omega
      · rw [List.append_nil]
        congr 1
        omega
  simpa [q, indexed, unary] using (eq (f s) (g s)).symm

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding in
private theorem polyBinaryLength : IsPolyTime fun w : Bits => bitEncode w.length := by
  let bound : Polynomial ℕ := Polynomial.C 710 * Polynomial.X + Polynomial.C 306
  refine Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool) _ bound rfl ?_
  intro w
  let st := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (w.map (fun _ => EmitSS.U))
  have hA : st .A = TM2Program.cnt EmitSS.U w.length := by simp [st, TM2Program.cnt]
  obtain ⟨v, out, h, he, _⟩ := UnaryNat.run_raw w.length [] false st hA
    (by simp [st]) (by simp [st]) (by simp [st]) (by simp [st])
  exact ⟨v, out, by simpa [bound, st] using h, by simpa [BinaryNatEncoding.bitEncode_nat] using he⟩

private theorem Tally.binary {f : Bits → ℕ} (h : Tally f) :
    IsPolyTime fun s => bitEncode (f s) := by
  simpa [unary, Function.comp_def] using h.comp polyBinaryLength

private theorem table_of {n : Bits → ℕ} {body : Bits → ℕ → Bits} (hn : Tally n)
    (hf : IsPolyTime fun s => body (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (List.range (n s)).flatMap (body s) := by
  simpa [indexed, unary] using polyTable hn hf

private def pairFlags (n u v : ℕ) : Bits :=
  (pairs n).map fun e => decide ((u, v) = e)

private def agree (a b : Bits) : Bool := !a.headD false || b.headD false

private def sees (n : ℕ) (bits : Bits) (u v : ℕ) : Bool :=
  all2 (fun _ => agree) [] (bitEncode (pairFlags n u v)) (bitEncode bits)

private theorem sees_spec {n u v : ℕ} {bits : Bits} (hlen : bits.length = (pairs n).length)
    (huv : u < v) (hv : v < n) : sees n bits u v = true ↔ adjBits n bits u v = true := by
  let P (e : ℕ × ℕ) (b : Bool) := !decide ((u, v) = e) || b
  have e : sees n bits u v = (((pairs n).zip bits).all fun q => P q.1 q.2) := by
    change all2 _ [] (((pairFlags n u v).map bitEncode).map delimit).flatten
      ((bits.map bitEncode).map delimit).flatten = _
    rw [all2_frames]
    simp only [pairFlags, List.length_map, hlen, decide_true, Bool.true_and, List.map_map,
      List.zip_map, List.all_map]
    rfl
  rw [e, KGVerify.all_zip_pairs hlen P]
  constructor
  · intro h
    simpa [P] using h u v huv hv
  · intro h i j _ _
    by_cases he : (u, v) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp [P, h]
    · simp [P, he]

private theorem pairFlags_poly {n u v : Bits → ℕ} (hn : Tally n) (hu : Tally u)
    (hv : Tally v) : IsPolyTime fun s => pairFlags (n s) (u s) (v s) := by
  have reverse (n : ℕ) :
      (List.range n).reverse = (List.range n).map (fun j => n - 1 - j) := by
    rw [List.range_eq_range', List.reverse_range', Nat.zero_add, ← List.range_eq_range']
  have row (u v i : ℕ) (l : List ℕ) :
      ((l.filter (i < ·)).map (i, ·)).map (fun e => decide ((u, v) = e)) =
        l.flatMap (fun j => if i < j then [decide ((u, v) = (i, j))] else []) := by
    induction l with
    | nil => rfl
    | cons j l ih => by_cases h : i < j <;> simp [h, ih]
  simp only [pairFlags, pairs, List.map_flatMap, row, reverse, List.flatMap_map]
  apply table_of hn
  apply table_of hn.lift
  have col := (hn.lift.lift.sub (tally_const 1)).sub tally_idx
  have row := tally_idx.lift
  have eq : IsPolyTime fun s =>
      decide ((u (afterFrame (afterFrame s)), v (afterFrame (afterFrame s))) =
        ((firstFrame (afterFrame s)).length, (n (afterFrame (afterFrame s)) - 1) -
          (firstFrame s).length)) := by
    simpa [Function.comp_def, Prod.mk.injEq] using
      IsPolyTime.combine Bool.and (hu.lift.lift.eq row) (hv.lift.lift.eq col)
  simpa [Function.comp_def, decide_eq_true_eq] using
    polyIte (row.lt col) (eq.comp isPolyTime_singleton) (polyConst [])

private theorem sees_poly {n u v : Bits → ℕ} {f : Bits → Bits} (hn : Tally n) (hu : Tally u)
    (hv : Tally v) (hf : IsPolyTime f) :
    IsPolyTime fun s => sees (n s) (f s) (u s) (v s) := by
  apply polyAll2 (P := fun _ => agree) _ (polyConst [])
    ((pairFlags_poly hn hu hv).comp polyEncode) (hf.comp polyEncode)
  exact IsPolyTime.combine Bool.or
    (polyNotB (polyHead (polyAfterFrame.comp polyFirstFrame)))
    (polyHead (polyAfterFrame.comp polyAfterFrame))

private def prefStep (reading b : Bool) : Bool × Bits :=
  if reading then (b, if b then [true, false] else [false]) else (false, [b])

private def pref := scan prefStep (fun _ => []) true

private theorem pref_eq (n : ℕ) (x : Bits) :
    pref (List.replicate n true ++ false :: x) = indexed x n := by
  have pass (s : Bits) : scan prefStep (fun _ => []) false s = s := by
    induction s with
    | nil => rfl
    | cons z s ih => simp [scan, prefStep, ih]
  unfold pref
  induction n with
  | zero => simp [scan, prefStep, indexed, unary, delimit, pass]
  | succ n ih => simpa [List.replicate_succ, scan, prefStep, indexed, unary, delimit] using ih

private def emit (a d : ℕ) : Bits := delimit (bitEncode (a, d))

private theorem emit_poly {a d : Bits → ℕ} (ha : Tally a) (hd : Tally d) :
    IsPolyTime fun s => emit (a s) (d s) :=
  (polyPack ha.binary hd.binary).comp polyDelimit

private theorem rowCode_tally {m b u : Bits → ℕ} (hm : Tally m) (hb : Tally b) (hu : Tally u) :
    Tally fun s => rowCode (m s) (b s) (u s) := by
  let one := tally_const 1
  let len := hb.add one
  exact (((tally_const 3).mul len).add one).add ((one.add (hm.mul len)).mul hu)

private theorem armCode_tally {m b u p t : Bits → ℕ} (hm : Tally m) (hb : Tally b)
    (hu : Tally u) (hp : Tally p) (ht : Tally t) :
    Tally fun s => armCode (m s) (b s) (u s) (p s) (t s) :=
  (((rowCode_tally hm hb hu).add (tally_const 1)).add ((hb.add (tally_const 1)).mul hp)).add ht

private def emitChain (m b u p t : ℕ) : Bits :=
  if t = 0 then emit (rowCode m b u) (armCode m b u p t)
  else emit (armCode m b u p (t - 1)) (armCode m b u p t)

private def emitJoin (m b u v : ℕ) : Bits :=
  emit (armCode m b u v b) (armCode m b v u b)

private theorem emitChain_poly {m b u p t : Bits → ℕ} (hm : Tally m) (hb : Tally b)
    (hu : Tally u) (hp : Tally p) (ht : Tally t) :
    IsPolyTime fun s => emitChain (m s) (b s) (u s) (p s) (t s) := by
  have h := armCode_tally hm hb hu hp ht
  simpa [emitChain, decide_eq_true_eq] using
    polyIte (ht.eq (tally_const 0)) (emit_poly (rowCode_tally hm hb hu) h)
      (emit_poly (armCode_tally hm hb hu hp (ht.sub (tally_const 1))) h)

private theorem emitJoin_poly {m b u v : Bits → ℕ} (hm : Tally m) (hb : Tally b)
    (hu : Tally u) (hv : Tally v) :
    IsPolyTime fun s => emitJoin (m s) (b s) (u s) (v s) :=
  emit_poly (armCode_tally hm hb hu hv hb) (armCode_tally hm hb hv hu hb)

private def chainBits (m b : ℕ) : Bits :=
  (List.range m).flatMap fun u => (List.range m).flatMap fun p =>
    (List.range (b + 1)).flatMap (emitChain m b u p)

private theorem chainBits_poly {m b : Bits → ℕ} (hm : Tally m) (hb : Tally b) :
    IsPolyTime fun s => chainBits (m s) (b s) := by
  unfold chainBits
  apply table_of hm
  apply table_of hm.lift
  apply table_of ((hb.add (tally_const 1)).lift.lift)
  exact emitChain_poly hm.lift.lift.lift hb.lift.lift.lift tally_idx.lift.lift
    tally_idx.lift tally_idx

private def cliqueJoins (n b : ℕ) : Bits :=
  (List.range (n + 1)).flatMap fun v => (List.range (n + 1)).flatMap fun u =>
    if u < v then emitJoin (baseSize n) b u v else []

private theorem cliqueJoins_poly {n b : Bits → ℕ} (hn : Tally n) (hb : Tally b)
    (hm : Tally fun s => baseSize (n s)) : IsPolyTime fun s => cliqueJoins (n s) (b s) := by
  unfold cliqueJoins
  have h := hn.add (tally_const 1)
  apply table_of h
  apply table_of h.lift
  simpa [Function.comp_def, decide_eq_true_eq] using
    polyIte (tally_idx.lt tally_idx.lift)
      (emitJoin_poly hm.lift.lift hb.lift.lift tally_idx tally_idx.lift) (polyConst [])

private def demandCode (n u v : ℕ) : ℕ := n + 1 + (v + n * u)

private def demandJoin (n b : ℕ) (arcs : Bits) (u v : ℕ) : Bits :=
  let d := demandCode n u v
  if decide (u < v) && sees n arcs u v then
    emitJoin (baseSize n) b u d ++ emitJoin (baseSize n) b v d
  else emitJoin (baseSize n) b n d

private theorem demandJoin_poly {n b u v : Bits → ℕ} {f : Bits → Bits}
    (hn : Tally n) (hb : Tally b) (hu : Tally u) (hv : Tally v)
    (hm : Tally fun s => baseSize (n s)) (hf : IsPolyTime f) :
    IsPolyTime fun s => demandJoin (n s) (b s) (f s) (u s) (v s) := by
  have hd : Tally fun s => demandCode (n s) (u s) (v s) :=
    (hn.add (tally_const 1)).add (hv.add (hn.mul hu))
  have h := IsPolyTime.combine Bool.and (hu.lt hv) (sees_poly hn hu hv hf)
  exact polyIte h (polyAppend (emitJoin_poly hm hb hu hd) (emitJoin_poly hm hb hv hd))
    (emitJoin_poly hm hb hn hd)

private def demandJoins (n b : ℕ) (arcs : Bits) : Bits :=
  (List.range n).flatMap fun u => (List.range n).flatMap (demandJoin n b arcs u)

private theorem demandJoins_poly {n b : Bits → ℕ} {f : Bits → Bits} (hn : Tally n) (hb : Tally b)
    (hm : Tally fun s => baseSize (n s)) (hf : IsPolyTime f) :
    IsPolyTime fun s => demandJoins (n s) (b s) (f s) := by
  unfold demandJoins
  apply table_of hn
  apply table_of hn.lift
  exact demandJoin_poly hn.lift.lift hb.lift.lift tally_idx.lift tally_idx hm.lift.lift
    ((polyAfterFrame.comp polyAfterFrame).comp hf)

private def output (n k : ℕ) (arcs : Bits) : Bits :=
  let b := k + 1
  let m := baseSize n
  delimit (bitEncode (nodeCount m b)) ++
    (delimit (chainBits m b ++ (cliqueJoins n b ++ demandJoins n b arcs) ++
      emitJoin m b n (n + 1 + n * n)) ++ bitEncode (radius b + b))

private theorem output_poly {n k : Bits → ℕ} {f : Bits → Bits} (hn : Tally n) (hk : Tally k)
    (hf : IsPolyTime f) : IsPolyTime fun s => output (n s) (k s) (f s) := by
  let one := tally_const 1
  let hnn := hn.mul hn
  let m := (hn.add one).add (hnn.add one)
  let b := hk.add one
  let r := ((tally_const 3).mul (b.add one)).add one
  let nodes := r.add (m.mul (one.add (m.mul (b.add one))))
  exact polyPack nodes.binary (polyPack (polyAppend
    (polyAppend (chainBits_poly m b)
      (polyAppend (cliqueJoins_poly hn b m) (demandJoins_poly hn b m hf)))
    (emitJoin_poly m b hn ((hn.add one).add hnn))) (r.add b).binary)

private def convertCover (s : Bits) : Bits :=
  let k := (firstFrame (pref s)).length
  let r := pref (afterFrame (pref s))
  let n := (firstFrame r).length
  if k ≤ n then output n k (afterFrame r) else []

private theorem convertCover_poly : IsPolyTime convertCover := by
  have hp : IsPolyTime pref := polyScan _ _ _
  have hq := (hp.comp polyAfterFrame).comp hp
  have hk := tally_len (hp.comp polyFirstFrame)
  have hn := tally_len (hq.comp polyFirstFrame)
  convert polyIte (hk.le hn) (output_poly hn hk (hq.comp polyAfterFrame)) (polyConst [])
    using 2 with s
  simp only [convertCover, Function.comp_def, decide_eq_true_eq]

private instance instBitGraphAdj (n : ℕ) (bits : Bits) : DecidableRel (toGraph n bits).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ adjBits n bits u v = true))

private theorem range_as_fin (n : ℕ) (f : ℕ → Bits) :
    (List.range n).flatMap f = (List.finRange n).flatMap (fun i => f i.val) := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

private theorem chainBits_eq (m b : ℕ) :
    chainBits m b = (chains m b).flatMap
      (fun e => emit (nodeIndex m b e.1).val (nodeIndex m b e.2).val) := by
  simp only [chainBits, range_as_fin, chains, List.product, List.flatMap_map, List.flatMap_assoc]
  congr 1
  funext u
  congr 1
  funext p
  congr 1
  funext t
  by_cases ht : t.val = 0 <;> simp [emitChain, entry, ht, nodeIndex_hub, nodeIndex_arm]

private theorem emitJoin_eq {m b : ℕ} (u v : Fin m) :
    emitJoin m b u.val v.val =
      emit (nodeIndex m b (bridge (u, v)).1).val (nodeIndex m b (bridge (u, v)).2).val := by
  simp [emitJoin, bridge, nodeIndex_arm]

private theorem joinBits_eq {n b : ℕ} {bits : Bits} (hlen : bits.length = (pairs n).length) :
    (cliqueJoins n b ++ demandJoins n b bits) ++ emitJoin (baseSize n) b n (n + 1 + n * n) =
      (listed (toGraph n bits)).flatMap (fun e => emitJoin (baseSize n) b e.1.val e.2.val) := by
  unfold listed
  simp only [roles, List.flatMap_append, List.flatMap_map, List.product, List.flatMap_assoc,
    List.flatMap_singleton]
  congr 1
  · congr 1
    · simp only [cliqueJoins, range_as_fin, incoming, List.flatMap_map, roleIndex_candidate]
      congr 1
      funext v
      simp only [← Fin.lt_def]
      induction List.finRange (n + 1) with
      | nil => rfl
      | cons u l ih => by_cases h : u < v <;> simp [h, ih]
    · simp only [demandJoins, range_as_fin]
      congr 1
      funext u
      congr 1
      funext v
      have h : (decide (u.val < v.val) && sees n bits u.val v.val) = true ↔
          u < v ∧ (toGraph n bits).Adj u v := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ← Fin.lt_def]
        apply and_congr_right
        intro huv
        rw [sees_spec hlen huv v.isLt]
        change _ ↔ u ≠ v ∧ _
        simp [huv.ne]
      have hd : (roleIndex n (.inr (.inl (u, v)))).val = demandCode n u.val v.val :=
        roleIndex_demand u v
      unfold demandJoin
      simp only [h, demand, incoming, hd]
      split <;> simp [candidate, extra, roleIndex_candidate]
  · have hm : (roleIndex n (.inr (.inr 0))).val = n + 1 + n * n := roleIndex_marker n
    simp [marker, incoming, extra, roleIndex_candidate, hm]

private theorem output_spec {n k : ℕ} {bits : Bits} (hlen : bits.length = (pairs n).length) :
    output n k bits = bitEncode (instanceOfCover (toGraph n bits) k) := by
  change output n k bits = delimit (bitEncode (nodeCount (baseSize n) (k + 1))) ++
    (delimit (bitEncode (network (k + 1) (listed (toGraph n bits))).2.1) ++
      bitEncode (radius (k + 1) + (k + 1)))
  unfold output
  simp only [network, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_map, List.flatMap_append]
  rw [chainBits_eq, List.append_assoc, joinBits_eq hlen]
  simp only [emitJoin_eq, emit]

private theorem convertCover_correct (k n : ℕ) (bits : Bits)
    (hlen : bits.length = (pairs n).length) :
    vertexCoverDec (encodeKG k n bits) =
      graphBurningDec (convertCover (encodeKG k n bits)) := by
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hlen]
  simp only [convertCover, encodeKG, pref_eq, indexed, firstFrame_delimit, afterFrame_delimit,
    unary, List.length_replicate]
  split
  · rename_i hk
    rw [output_spec hlen]
    simpa [graphBurningDec, bitDecode_bitEncode] using (cover_correct (toGraph n bits) hk).symm
  · rename_i hk
    change _ ↔ false = true
    constructor
    · rintro ⟨s, hs, _⟩
      have h := s.card_le_univ
      simp only [hs, Fintype.card_fin] at h
      exact (hk h).elim
    · simp

private def coverSource (x : Bits) : Bits := isToVc (flipKG (reduceClique x))

private theorem coverSource_spec (x : Bits) :
    ∃ k n bits, coverSource x = encodeKG k n bits ∧ bits.length = (pairs n).length := by
  have enc (k n : ℕ) (bits : Bits) (h : bits.length = (pairs n).length) :
      ∃ k' n' bits', isToVc (flipKG (encodeKG k n bits)) = encodeKG k' n' bits' ∧
        bits'.length = (pairs n').length := by
    simp only [flipKG, isToVc, decodeKG_encodeKG]
    split
    · exact ⟨n - k, n, bits.map not, rfl, by simpa using h⟩
    · exact ⟨1, 0, [], rfl, rfl⟩
  unfold coverSource reduceClique
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact enc 1 0 [] rfl
  | some φ => exact enc _ _ _ (by simp [cliqueBits])

/-- **SAT reduces to GRAPH BURNING.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Bessy, Bonato, Janssen, Rautenbach and Roshanbin (2017). -/
public theorem satDec_polyManyOneRed_graphBurning :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphBurningDec
    := by
  refine ⟨convertCover ∘ coverSource, ?_, fun x => ?_⟩
  · exact ((isPolyTime_reduceClique.comp isPolyTime_flipKG).comp
      isPolyTime_isToVc).comp convertCover_poly
  · rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
      indSetDec_eq_vertexCoverDec_isToVc, Function.comp_apply]
    change vertexCoverDec (coverSource x) = graphBurningDec (convertCover (coverSource x))
    obtain ⟨k, n, bits, he, hlen⟩ := coverSource_spec x
    rw [he]
    exact convertCover_correct k n bits hlen

end MetaMathlibExt.Complexity.NPComplete.GraphBurning
