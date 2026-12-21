/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceSchedulingDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Preorder.Finite

/-!
# SAT reduces to precedence constrained scheduling on two dedicated processors
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling

open MetaMathlibExt BitstringEncoding ComplexityTheory
open PrecedenceConstrainedScheduling (Task taskLength Prec running)
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

private abbrev Edges := List (ℕ × ℕ)
private abbrev Bits := List Bool

private def deadline (n : ℕ) : ℕ := n + n * n

private def cut (k : ℕ) : ℕ := k + k * k

private def late (n k : ℕ) : ℕ := n + k * k

private def vertexSlot (n k t : ℕ) : Prop := t < k ∨ cut k ≤ t ∧ t < late n k

private instance instDecidableVertexSlot (n k t : ℕ) : Decidable (vertexSlot n k t) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ _))

private def allowed (es : Edges) (u v : ℕ) : Prop := u = v ∨ (u, v) ∈ es ∨ (v, u) ∈ es

private instance instDecidableAllowed (es : Edges) (u v : ℕ) : Decidable (allowed es u v) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private def vertexId (n u : ℕ) : ℕ := deadline n + u

private def pairId (n u v : ℕ) : ℕ := deadline n + (n + (v + n * u))

private def pairArcs (cs : List ℕ) (n k : ℕ) (es : Edges) (u v : ℕ) : Edges :=
  let p := pairId n u v
  [(vertexId n u, p), (vertexId n v, p)] ++
    if allowed es u v then [] else cs.flatMap fun i => if i < cut k then [(i, p)] else []

private def arcs (cs vs : List ℕ) (n k : ℕ) (es : Edges) : Edges :=
  (cs.flatMap fun i => cs.flatMap fun j => if i < j then [(i, j)] else []) ++
    (vs.flatMap fun u => vs.flatMap fun v => pairArcs cs n k es u v)

private def processors (cs vs ps : List ℕ) (n k : ℕ) : List ℕ :=
  (cs.map fun t => if vertexSlot n k t then 1 else 0) ++
    (vs.map fun _ => 0) ++ (ps.map fun _ => 1)

private def instanceOf (cs vs ps : List ℕ) (n k : ℕ) (es : Edges) : DedicatedProcessorsInstance :=
  let procs := processors cs vs ps n k
  ((procs.map fun _ => 1, 2, arcs cs vs n k es, deadline n), procs)

private def gadget (n k : ℕ) (es : Edges) : DedicatedProcessorsInstance :=
  instanceOf (List.range (deadline n)) (List.range n) (List.range (n * n)) n k es

/-! ## Indexed jobs and their precedence relation -/

private abbrev Job (n : ℕ) := Fin (deadline n) ⊕ (Fin n ⊕ (Fin n × Fin n))

private abbrev clock {n : ℕ} (t : Fin (deadline n)) : Job n := .inl t
private abbrev vertex {n : ℕ} (v : Fin n) : Job n := .inr (.inl v)
private abbrev pair {n : ℕ} (p : Fin n × Fin n) : Job n := .inr (.inr p)

private def before {n : ℕ} (k : ℕ) (es : Edges) : Job n → Job n → Prop
  | .inl i, .inl j => i < j
  | .inl i, .inr (.inr p) => i.val < cut k ∧ ¬allowed es p.1 p.2
  | .inr (.inl v), .inr (.inr p) => v = p.1 ∨ v = p.2
  | _, _ => False

private def jobProc {n : ℕ} (k : ℕ) : Job n → ℕ
  | .inl i => if vertexSlot n k i then 1 else 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

private theorem order_before {n k : ℕ} {es : Edges} : IsStrictOrder (Job n) (before k es) where
  irrefl a := by rcases a with a | (a | a) <;> simp [before]
  trans a b c := by
    rcases b with b | (b | b)
    · rcases a with a | (a | a) <;> rcases c with c | (c | c)
      all_goals first
        | exact lt_trans
        | exact fun h h' => ⟨(show a.val < b.val from h).trans h'.1, h'.2⟩
        | simp [before]
    · rcases a with a | (a | a) <;> simp [before]
    · rcases c with c | (c | c) <;> simp [before]

private def numbering (n : ℕ) : Job n ≃ Fin (deadline n + deadline n) :=
  (Equiv.sumCongr (.refl _) ((Equiv.sumCongr (.refl _) finProdFinEquiv).trans
    finSumFinEquiv)).trans finSumFinEquiv

private def asTask (n k : ℕ) (es : Edges) : Job n ≃ Task (gadget n k es).1 :=
  (numbering n).trans (finCongr (by simp [gadget, instanceOf, processors, deadline, Nat.add_assoc]))

private theorem asTask_pair {n k : ℕ} {es : Edges} (p : Fin n × Fin n) :
    (asTask n k es (pair p)).val = pairId n p.1 p.2 := rfl

private theorem mem_pairArcs {n k a b : ℕ} {es : Edges} (u v : ℕ) :
    (a, b) ∈ pairArcs (List.range (deadline n)) n k es u v ↔
      b = pairId n u v ∧ (a = vertexId n u ∨ a = vertexId n v ∨
        a < deadline n ∧ a < cut k ∧ ¬allowed es u v) := by
  have hm (i : ℕ) : (a, b) ∈ (if i < cut k then [(i, pairId n u v)] else []) ↔
      i < cut k ∧ a = i ∧ b = pairId n u v := by
    by_cases hi : i < cut k <;> simp [hi]
  by_cases h : allowed es u v
  · simp [pairArcs, h]
    tauto
  · simp only [pairArcs, h, ite_false, List.mem_append, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range, hm, not_false_eq_true, and_true]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, hic, rfl, rfl⟩) <;> simp_all
    · rintro ⟨rfl, ha⟩
      rcases ha with ha | ha | ⟨ha, hac⟩
      · exact .inl (.inl ⟨ha, rfl⟩)
      · exact .inl (.inr ⟨ha, rfl⟩)
      · exact .inr ⟨a, ha, hac, rfl, rfl⟩

private theorem mem_arcs {n k a b : ℕ} {es : Edges} :
    (a, b) ∈ arcs (List.range (deadline n)) (List.range n) n k es ↔
      ∃ s t : Job n, before k es s t ∧ (asTask n k es s).val = a ∧ (asTask n k es t).val = b := by
  simp only [arcs, List.mem_append, List.mem_flatMap, List.mem_range, mem_pairArcs]
  constructor
  · rintro (⟨i, hi, j, hj, hij⟩ | ⟨u, hu, v, hv, rfl, ha⟩)
    · have h : i < j ∧ a = i ∧ b = j := by
        by_cases h : i < j
        · simp only [h, ite_true, List.mem_singleton, Prod.mk.injEq] at hij
          exact ⟨h, hij.1, hij.2⟩
        · simp [h] at hij
      exact ⟨clock ⟨i, hi⟩, clock ⟨j, hj⟩, h.1, h.2.1.symm, h.2.2.symm⟩
    · let p : Fin n × Fin n := (⟨u, hu⟩, ⟨v, hv⟩)
      rcases ha with rfl | rfl | ⟨ha, hak, he⟩
      · exact ⟨vertex p.1, pair p, .inl rfl, rfl, rfl⟩
      · exact ⟨vertex p.2, pair p, .inr rfl, rfl, rfl⟩
      · exact ⟨clock ⟨a, ha⟩, pair p, ⟨hak, he⟩, rfl, rfl⟩
  · rintro ⟨s, t, h, rfl, rfl⟩
    rcases s with i | (u | q) <;> rcases t with j | (v | p) <;> try contradiction
    · have hij : i.val < j.val := h
      exact .inl ⟨i, i.isLt, j, j.isLt, by
        change (i.val, j.val) ∈ _
        simp [hij]⟩
    · exact .inr ⟨p.1, p.1.isLt, p.2, p.2.isLt, rfl, .inr (.inr ⟨i.isLt, h⟩)⟩
    · rcases (show u = p.1 ∨ u = p.2 from h) with rfl | rfl
      · exact .inr ⟨p.1, p.1.isLt, p.2, p.2.isLt, rfl, .inl rfl⟩
      · exact .inr ⟨p.1, p.1.isLt, p.2, p.2.isLt, rfl, .inr (.inl rfl)⟩

private theorem prec_asTask {n k : ℕ} {es : Edges} (a b : Job n) :
    Prec (gadget n k es).1 (asTask n k es a) (asTask n k es b) ↔ before k es a b := by
  change (_, _) ∈ arcs _ _ _ _ _ ↔ _
  rw [mem_arcs]
  constructor
  · rintro ⟨s, t, hs, hae, hbe⟩
    have ha := (asTask n k es).injective (Fin.ext hae)
    have hb := (asTask n k es).injective (Fin.ext hbe)
    rwa [ha, hb] at hs
  · intro h
    exact ⟨a, b, h, rfl, rfl⟩

private theorem length_one {n k : ℕ} {es : Edges} (t : Task (gadget n k es).1) :
    taskLength (gadget n k es).1 t = 1 := by
  have h := List.get_mem (gadget n k es).1.1 t
  simp only [gadget, instanceOf, List.mem_map] at h
  obtain ⟨_, _, he⟩ := h
  exact he.symm

private theorem proc_asTask {n k : ℕ} {es : Edges} (a : Job n) :
    processor (gadget n k es) (asTask n k es a) = jobProc k a := by
  rcases a with i | (v | p)
  · change (gadget n k es).2.getD i.val 0 = _
    rw [List.getD_eq_getElem _ _ (by simp [gadget, instanceOf, processors]; omega)]
    simp only [gadget, instanceOf, processors, jobProc]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp)]
    simp
  · change (gadget n k es).2.getD (vertexId n v) 0 = _
    rw [List.getD_eq_getElem _ _ (by simp [gadget, instanceOf, processors, vertexId]; omega)]
    simp only [gadget, instanceOf, processors, jobProc, vertexId]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp
  · change (gadget n k es).2.getD (pairId n p.1 p.2) 0 = _
    have ht := (asTask n k es (pair p)).isLt
    rw [asTask_pair] at ht
    rw [List.getD_eq_getElem _ _ (by simpa [gadget, instanceOf] using ht)]
    simp only [gadget, instanceOf, processors, jobProc]
    rw [List.getElem_append_right (by simp [pairId])]
    simp

private theorem gadget_wf {n k : ℕ} {es : Edges} (hn : 0 < n) : WellFormed (gadget n k es) := by
  refine ⟨⟨⟨?_, Nat.two_pos, ?_, ?_, hn.trans_le (Nat.le_add_right ..)⟩, ?_, ?_⟩, rfl⟩
  · simp [gadget, instanceOf]
  · rintro ⟨a, b⟩ h
    obtain ⟨s, t, -, rfl, rfl⟩ := mem_arcs.mp h
    exact ⟨(asTask n k es s).isLt, (asTask n k es t).isLt⟩
  · have ho : IsStrictOrder (Job n) (before k es) := order_before
    refine { irrefl := ?_, trans := ?_ }
    · intro a haa
      obtain ⟨a, rfl⟩ := (asTask n k es).surjective a
      exact ho.irrefl a ((prec_asTask a a).mp haa)
    · intro a b c hab hbc
      obtain ⟨a, rfl⟩ := (asTask n k es).surjective a
      obtain ⟨b, rfl⟩ := (asTask n k es).surjective b
      obtain ⟨c, rfl⟩ := (asTask n k es).surjective c
      exact (prec_asTask a c).mpr (ho.trans a b c ((prec_asTask a b).mp hab)
        ((prec_asTask b c).mp hbc))
  · simp [gadget, instanceOf]
  · intro p hp
    change p < 2
    simp only [gadget, instanceOf, processors, List.mem_append, List.mem_map] at hp
    rcases hp with (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) | ⟨a, -, rfl⟩
    · split <;> decide
    · decide
    · decide

private def Slots {n : ℕ} (k : ℕ) (es : Edges) : Prop :=
  ∃ σ : Job n → ℕ, (∀ a, σ a < deadline n) ∧
    (∀ a b, before k es a b → σ a < σ b) ∧
    ∀ a b, jobProc k a = jobProc k b → σ a = σ b → a = b

private theorem feasible_iff_slots {n k : ℕ} {es : Edges} :
    DedicatedProcessorsFeasible (gadget n k es) ↔ Slots (n := n) k es := by
  constructor
  · rintro ⟨σ, -, hd, hr, hs⟩
    refine ⟨σ ∘ asTask n k es, ?_, ?_, ?_⟩
    · intro a
      have h := hd (asTask n k es a)
      rwa [length_one] at h
    · intro a b hab
      have h := hr _ _ ((prec_asTask a b).mpr hab)
      rwa [length_one] at h
    · intro a b he ht
      by_contra hne
      have h := hs (asTask n k es a) (asTask n k es b)
        (fun e => hne ((asTask n k es).injective e)) (by simpa only [proc_asTask] using he)
      rw [length_one, length_one] at h
      change σ (asTask n k es a) = σ (asTask n k es b) at ht
      omega
  · rintro ⟨σ, hd, hr, hs⟩
    let e := asTask n k es
    refine ⟨σ ∘ e.symm, ?_, ?_, ?_, ?_⟩
    · intro u
      change (running (gadget n k es).1 (σ ∘ e.symm) u).card ≤ 2
      rw [← Finset.card_range 2]
      apply Finset.card_le_card_of_injOn (processor (gadget n k es))
      · rintro t -
        obtain ⟨t, rfl⟩ := e.surjective t
        change _ ∈ Finset.range 2
        rw [Finset.mem_range, proc_asTask]
        rcases t with i | (v | p)
        · change (if vertexSlot n k i then 1 else 0) < 2
          split <;> decide
        · exact Nat.two_pos
        · exact Nat.one_lt_two
      · intro a ha b hb hp
        obtain ⟨a, rfl⟩ := e.surjective a
        obtain ⟨b, rfl⟩ := e.surjective b
        have time (c : Job n) (hc : e c ∈ running (gadget n k es).1 (σ ∘ e.symm) u) :
            σ c = u := by
          have h := (Finset.mem_filter.mp hc).2
          rw [length_one] at h
          simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
          omega
        exact congrArg e (hs _ _ (by simpa only [e, proc_asTask] using hp)
          ((time a ha).trans (time b hb).symm))
    · intro a
      rw [length_one]
      exact hd (e.symm a)
    · intro a b hab
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      rw [length_one]
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        Nat.succ_le_of_lt (hr a b ((prec_asTask a b).mp hab))
    · intro a b hne hp
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      rw [length_one, length_one]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      exact lt_or_gt_of_ne fun h => hne (congrArg e (hs a b
        (by simpa only [e, proc_asTask] using hp) h))

/-! ## Filling and counting two blocks of time -/

private theorem fillBlocks {α : Type} [Fintype α]
    (s : Finset α) (a b : ℕ) (hab : a + s.card ≤ b) :
    ∃ f : α → ℕ, Function.Injective f ∧
      (∀ x ∈ s, a ≤ f x ∧ f x < a + s.card) ∧
      (∀ x ∉ s, b ≤ f x ∧ f x < b + (Fintype.card α - s.card)) := by
  classical
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let e' := Fintype.equivFinOfCardEq ((Fintype.card_coe sᶜ).trans (Finset.card_compl s))
  let f (x : α) := if hx : x ∈ s then a + (e ⟨x, hx⟩).val
    else b + (e' ⟨x, Finset.mem_compl.mpr hx⟩).val
  have ha (x) (hx : x ∈ s) : a ≤ f x ∧ f x < a + s.card := by
    simp only [f, dite_eq_left hx]
    exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (e ⟨x, hx⟩).isLt a⟩
  have hb (x) (hx : x ∉ s) : b ≤ f x ∧ f x < b + (Fintype.card α - s.card) := by
    simp only [f, dite_eq_right hx]
    exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (e' ⟨x, Finset.mem_compl.mpr hx⟩).isLt b⟩
  refine ⟨f, ?_, ha, hb⟩
  intro x y h
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · have he : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Fin.ext (by simpa [f, hx, hy] using h)
    exact congrArg Subtype.val (e.injective he)
  · have := (ha x hx).2
    have := (hb y hy).1
    omega
  · have := (hb x hx).1
    have := (ha y hy).2
    omega
  · have he : e' ⟨x, Finset.mem_compl.mpr hx⟩ = e' ⟨y, Finset.mem_compl.mpr hy⟩ :=
      Fin.ext (by simpa [f, hx, hy] using h)
    exact congrArg Subtype.val (e'.injective he)

private theorem countBlocks {α : Type} [Fintype α] {f : α → ℕ} (hf : Function.Injective f)
    {a b c d : ℕ} (hbc : b ≤ c)
    (hs : ∀ x, (a ≤ f x ∧ f x < b) ∨ (c ≤ f x ∧ f x < d))
    (hcard : Fintype.card α = b - a + (d - c)) :
    ((Finset.univ : Finset α).filter fun x => f x < b).card = b - a := by
  let s := (Finset.univ : Finset α).filter fun x => f x < b
  let t := (Finset.univ : Finset α).filter fun x => ¬f x < b
  have hst : s.card + t.card = Fintype.card α :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => f x < b)
  have he : s.card ≤ b - a := by
    rw [← Nat.card_Ico a b]
    apply Finset.card_le_card_of_injOn f _ hf.injOn
    intro x hx
    have hx' : f x < b := (Finset.mem_filter.mp hx).2
    change f x ∈ Finset.Ico _ _
    rw [Finset.mem_Ico]
    rcases hs x with h | h
    · exact h
    · omega
  have hl : t.card ≤ d - c := by
    rw [← Nat.card_Ico c d]
    apply Finset.card_le_card_of_injOn f _ hf.injOn
    intro x hx
    have hx' : ¬f x < b := (Finset.mem_filter.mp hx).2
    change f x ∈ Finset.Ico _ _
    rw [Finset.mem_Ico]
    rcases hs x with h | h
    · exact (hx' h.2).elim
    · exact h
  change s.card = b - a
  omega

private theorem cut_le_late {n k : ℕ} (hk : k ≤ n) : cut k ≤ late n k :=
  Nat.add_le_add_right hk _

private theorem late_le_deadline {n k : ℕ} (hk : k ≤ n) : late n k ≤ deadline n :=
  Nat.add_le_add_left (Nat.mul_le_mul hk hk) _

private theorem clock_time {n k : ℕ} {es : Edges} {σ : Job n → ℕ}
    (hd : ∀ a, σ a < deadline n) (hr : ∀ a b, before k es a b → σ a < σ b)
    (i : Fin (deadline n)) : σ (clock i) = i.val := by
  let f (j : Fin (deadline n)) : Fin (deadline n) := ⟨σ (clock j), hd (clock j)⟩
  have h : StrictMono f := fun a b hab => hr (clock a) (clock b) hab
  exact congrArg Fin.val (congrFun h.eq_id i)

private theorem slots_sound {n k : ℕ} {es : Edges} (hk : k ≤ n) (hs : Slots (n := n) k es) :
    ∃ s : Finset (Fin n), s.card = k ∧ ∀ p ∈ s ×ˢ s, allowed es p.1 p.2 := by
  obtain ⟨σ, hd, hr, hi⟩ := hs
  have hc := clock_time hd hr
  let fv (v : Fin n) := σ (vertex v)
  let fp (p : Fin n × Fin n) := σ (pair p)
  have hv (v) : vertexSlot n k (fv v) := by
    by_contra hn
    let t : Fin (deadline n) := ⟨fv v, hd (vertex v)⟩
    have he := hi (clock t) (vertex v) (by simp [jobProc, t, hn]) (hc t)
    cases he
  have hp (p) : ¬vertexSlot n k (fp p) := by
    intro h
    let t : Fin (deadline n) := ⟨fp p, hd (pair p)⟩
    have he := hi (clock t) (pair p) (by simp [jobProc, t, h]) (hc t)
    cases he
  have hiv : Function.Injective fv := fun a b h => by
    simpa using hi (vertex a) (vertex b) rfl h
  have hip : Function.Injective fp := fun a b h => by
    simpa using hi (pair a) (pair b) rfl h
  have hkv : k ≤ cut k := Nat.le_add_right ..
  have hcl := cut_le_late hk
  have hld := late_le_deadline hk
  let s := (Finset.univ : Finset (Fin n)).filter fun v => fv v < k
  let r := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => fp p < cut k
  have hsc : s.card = k := by
    simpa [s] using countBlocks hiv (a := 0) (d := late n k) hkv
      (fun v => by simpa [vertexSlot] using hv v) (by simp [cut, late]; omega)
  have hrc : r.card = k * k := by
    have hslot (p) : (k ≤ fp p ∧ fp p < cut k) ∨ (late n k ≤ fp p ∧ fp p < deadline n) := by
      have h := hp p
      have h' : fp p < deadline n := hd (pair p)
      unfold vertexSlot at h
      omega
    have hkk := Nat.mul_le_mul hk hk
    have hs := countBlocks hip hcl hslot (by simp [cut, late, deadline]; omega)
    simpa [r, cut] using hs
  have endpoint (p : Fin n × Fin n) (v : Fin n) (he : v = p.1 ∨ v = p.2) (hp' : p ∈ r) :
      v ∈ s := by
    have ht : fp p < cut k := (Finset.mem_filter.mp hp').2
    have ho : fv v < fp p := hr (vertex v) (pair p) he
    have hv' := hv v
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold vertexSlot at hv'
    omega
  have hsub : r ⊆ s ×ˢ s := fun p hp' =>
    Finset.mem_product.mpr ⟨endpoint p p.1 (.inl rfl) hp', endpoint p p.2 (.inr rfl) hp'⟩
  have he : r = s ×ˢ s := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_product, hsc, hrc])
  refine ⟨s, hsc, fun p hp' => ?_⟩
  by_contra hno
  have hp'' : p ∈ r := he.symm ▸ hp'
  have hlt : fp p < cut k := (Finset.mem_filter.mp hp'').2
  let t : Fin (deadline n) := ⟨fp p, hd (pair p)⟩
  have h := hr (clock t) (pair p) ⟨hlt, hno⟩
  rw [hc t] at h
  exact (lt_irrefl (fp p)) h

private theorem slots_complete {n k : ℕ} {es : Edges} (hk : k ≤ n)
    (s : Finset (Fin n)) (hs : s.card = k) (ha : ∀ p ∈ s ×ˢ s, allowed es p.1 p.2) :
    Slots (n := n) k es := by
  have hkv : k ≤ cut k := Nat.le_add_right ..
  have hcl := cut_le_late hk
  have hld := late_le_deadline hk
  have hkk : k * k ≤ n * n := Nat.mul_le_mul hk hk
  let r := s ×ˢ s
  have hrc : r.card = k * k := by simp [r, hs]
  obtain ⟨fv, hiv, hve, hvl⟩ := fillBlocks s 0 (cut k) (by simpa [hs] using hkv)
  obtain ⟨fp, hip, hpe, hpl⟩ := fillBlocks r k (late n k) (by simpa [hrc, cut] using hcl)
  simp only [hs, Fintype.card_fin, zero_add, Nat.zero_le, true_and] at hve hvl
  simp only [hrc, Fintype.card_prod, Fintype.card_fin] at hpe hpl
  have hv (v) : vertexSlot n k (fv v) ∧ fv v < late n k := by
    by_cases hv : v ∈ s
    · have := hve v hv
      unfold vertexSlot
      omega
    · obtain ⟨hl, hu⟩ := hvl v hv
      unfold vertexSlot cut late at *
      omega
  have hp (p) : ¬vertexSlot n k (fp p) ∧ fp p < deadline n := by
    by_cases hp : p ∈ r
    · obtain ⟨hl, hu⟩ := hpe p hp
      unfold vertexSlot cut at *
      omega
    · obtain ⟨hl, hu⟩ := hpl p hp
      unfold vertexSlot cut late deadline at *
      omega
  let σ : Job n → ℕ := Sum.elim Fin.val (Sum.elim fv fp)
  refine ⟨σ, ?_, ?_, ?_⟩
  · rintro (i | (v | p))
    · exact i.isLt
    · exact (hv v).2.trans_le hld
    · exact (hp p).2
  · rintro (i | (v | q)) (j | (w | p)) hr <;> try contradiction
    · exact hr
    · obtain ⟨hlt, hno⟩ := hr
      exact hlt.trans_le (hcl.trans (hpl p (fun h => hno (ha p h))).1)
    · by_cases h : p ∈ r
      · have hv' : v ∈ s := by
          obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp h
          rcases (show v = p.1 ∨ v = p.2 from hr) with rfl | rfl <;> assumption
        exact (hve v hv').trans_le (hpe p h).1
      · exact (hv v).2.trans_le (hpl p h).1
  · rintro (i | (v | p)) (j | (w | q)) hr ht <;> simp only [jobProc, σ, Sum.elim_inl,
      Sum.elim_inr] at hr ht ⊢
    · exact congrArg Sum.inl (Fin.ext ht)
    · simp [ht, (hv w).1] at hr
    · simp [ht, (hp q).1] at hr
    · simp [← ht, (hv v).1] at hr
    · exact congrArg vertex (hiv ht)
    · contradiction
    · simp [← ht, (hp p).1] at hr
    · contradiction
    · exact congrArg pair (hip ht)

/-! ## Preservation of the decoded decision -/

private theorem allowed_iff {n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    (u v : Fin n) : allowed (edgesOfBits n bits) u v ↔ u = v ∨ (toGraph n bits).Adj u v := by
  by_cases h : u = v
  · simp [h, allowed]
  have hn : u.val ≠ v.val := fun e => h (Fin.ext e)
  have edge (a b : Fin n) (hab : a < b) :
      ((a.val, b.val) ∈ edgesOfBits n bits ∨ (b.val, a.val) ∈ edgesOfBits n bits) ↔
        (toGraph n bits).Adj a b := by
    have hn' : (b.val, a.val) ∉ edgesOfBits n bits := fun hh =>
      (not_lt_of_ge hab.le) (edge_increasing hh).1
    simp only [hn', or_false, mem_edges hb hab b.isLt]
    exact ⟨fun h => ⟨ne_of_lt hab, h⟩, And.right⟩
  simp only [allowed, h, hn, false_or]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact edge u v hlt
  · rw [or_comm, edge v u hgt, (toGraph n bits).adj_comm]

private theorem gadget_iff {n k : ℕ} {bits : Bits} (hk : k ≤ n)
    (hb : bits.length = (pairs n).length) :
    DedicatedProcessorsFeasible (gadget n k (edgesOfBits n bits)) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  rw [feasible_iff_slots]
  constructor
  · intro h
    obtain ⟨s, hsc, hs⟩ := slots_sound hk h
    refine ⟨s, ⟨?_, hsc⟩⟩
    intro u hu v hv hne
    exact ((allowed_iff hb u v).mp (hs (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩))).resolve_left hne
  · rintro ⟨s, hs⟩
    refine slots_complete hk s hs.card_eq fun ⟨u, v⟩ h => (allowed_iff hb u v).mpr ?_
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp h
    by_cases huv : u = v
    · exact .inl huv
    · exact .inr (hs.isClique hu hv huv)

private def noInstance : DedicatedProcessorsInstance := (([], 0, [], 0), [])

private def yesInstance : DedicatedProcessorsInstance := (([], 2, [], 1), [])

private theorem accept_encode (i : DedicatedProcessorsInstance) :
    twoDedicatedProcessorPrecedenceSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ DedicatedProcessorsFeasible i := by
  simp [twoDedicatedProcessorPrecedenceSchedulingDec, bitDecode_bitEncode]

private theorem reject_no : twoDedicatedProcessorPrecedenceSchedulingDec (bitEncode noInstance) =
    false := by
  rw [Bool.eq_false_iff]
  intro ha
  exact Nat.lt_irrefl 0 ((accept_encode _).mp ha).1.1.1.2.1

private theorem accept_yes : twoDedicatedProcessorPrecedenceSchedulingDec (bitEncode yesInstance) =
    true := by
  rw [accept_encode]
  refine ⟨⟨⟨⟨by simp [yesInstance], by decide, by simp [yesInstance], ?_, by decide⟩,
    rfl, by simp [yesInstance]⟩, rfl⟩, ?_⟩
  · exact { irrefl := fun a => a.elim0, trans := fun a => a.elim0 }
  · refine ⟨Fin.elim0, fun t => (Finset.card_le_univ _).trans (by decide),
      fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩

private abbrev Packed := ℕ × Edges × ℕ × ℕ
private abbrev Input := Bits × Packed

-- Use the original input length as a bound even on arbitrary emitter inputs.
private def boundedN (x : Input) : ℕ := min x.2.1 x.1.length

private def emit (x : Input) : DedicatedProcessorsInstance :=
  let n := boundedN x
  let k := x.2.2.2.1
  if n < k then noInstance else if k = 0 then yesInstance else gadget n k x.2.2.1

private def reduce (x : Bits) : Bits :=
  bitEncode ((bitDecode (α := Packed) (cliqueToDensest x)).elim noInstance fun p => emit (x, p))

private theorem reduce_correct (x : Bits) :
    cliqueDec x = twoDedicatedProcessorPrecedenceSchedulingDec (reduce x) := by
  cases hx : decodeKG x with
  | none =>
    rw [cliqueDec, kgDec_of_decodeKG_eq_none hx, reduce, cliqueToDensest, hx]
    exact reject_no.symm
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [cliqueDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · have hn : boundedN (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2) = n := by
        apply min_eq_left
        simp [encodeKG]
        omega
      simp only [hb, true_and, reduce, cliqueToDensest, decodeKG_encodeKG, ite_true,
        bitDecode_bitEncode, Option.elim_some, emit, hn]
      by_cases hk : n < k
      · simp only [hk, ↓reduceIte, reject_no, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs⟩
        exact (not_le_of_gt hk) (hs.card_eq ▸ (by simpa using Finset.card_le_univ s))
      · simp only [hk, ↓reduceIte]
        by_cases h0 : k = 0
        · subst k
          simp only [↓reduceIte, accept_yes, iff_true]
          exact ⟨∅, by simp⟩
        · simp only [h0, ↓reduceIte, accept_encode,
            gadget_wf ((Nat.pos_of_ne_zero h0).trans_le (Nat.le_of_not_gt hk)), true_and]
          exact (gadget_iff (Nat.le_of_not_gt hk) hb).symm
    · simp [hb, reduce, cliqueToDensest, reject_no, show bitDecode (α := Packed) [] = none by rfl]

/-! ## Polynomial-time emission -/

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private theorem polyLt {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => decide (f x < g x)) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem polyEq {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => decide (f x = g x)) :=
  (hf.pair hg).comp PolyRaw.natEq

private theorem polyMem {α : Type} [BitstringEncoding α] {u v : α → ℕ} {es : α → Edges}
    (hu : PolyRaw u) (hv : PolyRaw v) (he : PolyRaw es) :
    PolyRaw (fun x => decide ((u x, v x) ∈ es x)) := by
  obtain ⟨U, hU, hUe⟩ := hu
  obtain ⟨V, hV, hVe⟩ := hv
  obtain ⟨E, hE, hEe⟩ := he
  let test (a b : Bits) : Bool :=
    decide (Computability.decodeNat (firstFrame a) = Computability.decodeNat (firstFrame b)) &&
    decide (Computability.decodeNat (afterFrame a) = Computability.decodeNat (afterFrame b))
  have ht : IsPolyTime (fun s => test (firstFrame s) (afterFrame s)) :=
    IsPolyTime.combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame))
  refine ⟨fun w => [anyF test (delimit (U w) ++ V w) (E w)],
    polyBit (polyAnyF ht (polyPack hU hV) hE), fun x => ?_⟩
  simp only [hUe, hVe, hEe]
  rw [anyF_decode (Q := fun p => decide (p = (u x, v x))) (bitDecode_bitEncode _)]
  · simp only [PolyRaw.encode_bool, List.cons.injEq, and_true]
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]
  · intro b p hp
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    have h₃ : Computability.decodeNat (firstFrame b) = p.1 := Option.some.inj h₁
    have h₄ : Computability.decodeNat (afterFrame b) = p.2 := Option.some.inj h₂
    simp [test, h₃, h₄, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat,
      Prod.ext_iff, eq_comm]

private theorem polyClockProc {α : Type} [BitstringEncoding α] {n k t : α → ℕ}
    (hn : PolyRaw n) (hk : PolyRaw k) (ht : PolyRaw t) :
    PolyRaw (fun x => if vertexSlot (n x) (k x) (t x) then (1 : ℕ) else 0) := by
  have hkk := hk.natMul hk
  have hcut := hk.natAdd hkk
  have hlate := hn.natAdd hkk
  have h := PolyRaw.boolOp Bool.or (polyLt ht hk) (PolyRaw.boolOp Bool.and
    ((hcut.pair ht).comp BinaryNatArith.natLe_raw) (polyLt ht hlate))
  exact (h.ite (PolyRaw.const 1) (PolyRaw.const 0)).congr fun x => by
    by_cases hx : t x < k x ∨ k x + k x * k x ≤ t x ∧ t x < n x + k x * k x <;>
      simp [vertexSlot, cut, late, hx]

private theorem polyPairArcs {α : Type} [BitstringEncoding α] {cs : α → List ℕ} {n k u v : α → ℕ}
    {es : α → Edges} (hc : PolyRaw cs) (hn : PolyRaw n) (hk : PolyRaw k) (he : PolyRaw es)
    (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => pairArcs (cs x) (n x) (k x) (es x) (u x) (v x)) := by
  have hd := hn.natAdd (hn.natMul hn)
  have hp := hd.natAdd (hn.natAdd (hv.natAdd (hn.natMul hu)))
  have hcut := hk.natAdd (hk.natMul hk)
  have hguard := PolyRaw.boolOp Bool.or (polyEq hu hv)
    (PolyRaw.boolOp Bool.or (polyMem hu hv he) (polyMem hv hu he))
  have hlock : PolyRaw (fun x => (cs x).flatMap fun i =>
      if i < cut (k x) then [(i, pairId (n x) (u x) (v x))] else []) := by
    apply PolyRaw.listFlatMap hc
    have hi : PolyRaw (fun x : α × ℕ => x.2) := PolyRaw.snd
    exact ((polyLt hi (PolyRaw.fst.comp hcut)).ite
      ((hi.pair (PolyRaw.fst.comp hp)).singleton) PolyRaw.nil).congr fun x => by
        by_cases hx : x.2 < k x.1 + k x.1 * k x.1 <;> simp [cut, pairId, deadline, hx]
  have hg : PolyRaw (fun x => if allowed (es x) (u x) (v x) then [] else
      (cs x).flatMap fun i => if i < cut (k x) then [(i, pairId (n x) (u x) (v x))] else []) :=
    (hguard.ite PolyRaw.nil hlock).congr fun x => by
      simp [allowed]
      split_ifs <;> simp_all
  exact (PolyRaw.cons ((hd.natAdd hu).pair hp)
    (PolyRaw.cons ((hd.natAdd hv).pair hp) hg)).congr fun _ => rfl

private theorem polyInstance {α : Type} [BitstringEncoding α] {cs vs ps : α → List ℕ}
    {n k : α → ℕ} {es : α → Edges} (hc : PolyRaw cs) (hv : PolyRaw vs) (hp : PolyRaw ps)
    (hn : PolyRaw n) (hk : PolyRaw k) (he : PolyRaw es) :
    PolyRaw (fun x => instanceOf (cs x) (vs x) (ps x) (n x) (k x) (es x)) := by
  have hp' : PolyRaw (fun x => processors (cs x) (vs x) (ps x) (n x) (k x)) := by
    unfold processors
    apply PolyRaw.append
    · apply PolyRaw.append
      · exact PolyRaw.listMap hc
          (polyClockProc (PolyRaw.fst.comp hn) (PolyRaw.fst.comp hk) PolyRaw.snd)
      · exact PolyRaw.listMap hv (PolyRaw.const 0)
    · exact PolyRaw.listMap hp (PolyRaw.const 1)
  have hchain : PolyRaw (fun x => (cs x).flatMap fun i => (cs x).flatMap fun j =>
      if i < j then [(i, j)] else []) := by
    apply PolyRaw.listFlatMap hc
    apply PolyRaw.listFlatMap (PolyRaw.fst.comp hc)
    have hi : PolyRaw (fun x : (α × ℕ) × ℕ => x.1.2) := PolyRaw.fst.comp PolyRaw.snd
    exact ((polyLt hi PolyRaw.snd).ite ((hi.pair PolyRaw.snd).singleton)
      PolyRaw.nil).congr fun _ => by simp
  have harcs : PolyRaw (fun x => arcs (cs x) (vs x) (n x) (k x) (es x)) := by
    apply PolyRaw.append hchain
    apply PolyRaw.listFlatMap hv
    apply PolyRaw.listFlatMap (PolyRaw.fst.comp hv)
    have hx : PolyRaw (fun x : (α × ℕ) × ℕ => x.1.1) := PolyRaw.fst.comp PolyRaw.fst
    exact polyPairArcs (hx.comp hc) (hx.comp hn) (hx.comp hk) (hx.comp he)
      (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd
  exact ((PolyRaw.listMap hp' (PolyRaw.const 1)).pair ((PolyRaw.const 2).pair
    (harcs.pair (hn.natAdd (hn.natMul hn))))).pair hp'

open Polynomial in
private theorem polyEmit : PolyRaw emit := by
  have hn' : PolyRaw (fun x : Input => x.2.1) := PolyRaw.snd_fst
  have hlen := (PolyRaw.fst (α := Bits) (β := Packed)).comp PolyRaw.length
  have hn : PolyRaw boundedN := ((polyLt hn' hlen).ite hn' hlen).congr fun x => by
    simp only [decide_eq_true_eq, boundedN]
    split_ifs with h
    · exact (min_eq_left h.le).symm
    · exact (min_eq_right (Nat.le_of_not_gt h)).symm
  have hk : PolyRaw (fun x : Input => x.2.2.2.1) := PolyRaw.snd.comp (PolyRaw.snd.comp
    PolyRaw.snd_fst)
  have he : PolyRaw (fun x : Input => x.2.2.1) := PolyRaw.snd.comp PolyRaw.snd_fst
  have hbound (x : Input) : boundedN x ≤ (bitEncode x).length := by
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    have hb : x.1.length ≤ (bitEncode x.1).length := PolyRaw.length_le_encode_list _
    have hnle : boundedN x ≤ x.1.length := min_le_right ..
    omega
  have hsq (x : Input) : boundedN x * boundedN x ≤ (bitEncode x).length ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (hbound x) (hbound x)
  have hv := PolyRaw.range hn X (by simpa using hbound)
  have hp := PolyRaw.range (hn.natMul hn) (X ^ 2) (by simpa using hsq)
  have hc := PolyRaw.range (hn.natAdd (hn.natMul hn)) (X + X ^ 2) (fun x => by
    simpa using Nat.add_le_add (hbound x) (hsq x))
  exact ((polyLt hn hk).ite (PolyRaw.const noInstance)
    ((polyEq hk (PolyRaw.const 0)).ite (PolyRaw.const yesInstance)
      (polyInstance hc hv hp hn hk he))).congr fun x => by simp [emit, gadget, deadline]

private theorem polyReduce : IsPolyTime reduce := by
  obtain ⟨F, hF, hFe⟩ := polyEmit
  have h := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hf := polyIte (h.comp polyIsEmpty) (polyConst (bitEncode noInstance))
    ((polyPack (polyEncode (α := Bits)) h).comp hF)
  convert hf using 2 with x
  have hx : cliqueToDensest x = [] ∨ ∃ p : Packed, cliqueToDensest x = bitEncode p := by
    unfold cliqueToDensest
    split
    · split <;> [exact .inr ⟨_, rfl⟩; exact .inl rfl]
    · exact .inl rfl
  rcases hx with hx | ⟨p, hx⟩
  · simp [reduce, hx, show bitDecode (α := Packed) [] = none by rfl]
  · have hp : (bitEncode p).isEmpty = false := by
      rw [PolyRaw.encode_prod]
      cases bitEncode p.1 <;> rfl
    simp only [reduce, Function.comp_apply, hx, hp, Bool.false_eq_true, ↓reduceIte,
      bitDecode_bitEncode, Option.elim_some, ← PolyRaw.encode_pair, hFe]

/-- **SAT reduces to PRECEDENCE CONSTRAINED SCHEDULING on 2 dedicated processors.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS9], comment (Goyal, 1976). -/
public theorem satDec_polyManyOneRed_twoDedicatedProcessorPrecedenceScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoDedicatedProcessorPrecedenceSchedulingDec :=
  satDec_polyManyOneRed_cliqueDec.trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling
