/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntegralFlowHomologousArcsDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to integral flow with homologous arcs

The theorem `satDec_polyManyOneRed_integralFlowHomologousArcs` constructs a polynomial-time
many-one reduction from SAT. Unit-capacity flow gadgets encode independent sets, and a
polynomial-time serializer produces the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

private abbrev Node (n m : ℕ) := Fin 2 ⊕ (Fin n ⊕ (Fin m × Fin 3))

private def source {n m : ℕ} : Node n m := .inl 0

private def sink {n m : ℕ} : Node n m := .inl 1

private def vertex {n m : ℕ} (i : Fin n) : Node n m := .inr (.inl i)

private def gadget {n m : ℕ} (e : Fin m) (j : Fin 3) : Node n m := .inr (.inr (e, j))

private def unitCapacity {n m : ℕ} : Node n m → Node n m → ℕ
  | .inl a, .inr (.inl _) => if a = 0 then 1 else 0
  | .inr (.inl _), .inl a => if a = 1 then 1 else 0
  | .inl a, .inr (.inr (_, b)) => if a = 0 ∧ b ≠ 2 then 1 else 0
  | .inr (.inr (_, b)), .inl a => if a = 0 ∧ b = 2 then 1 else 0
  | .inr (.inr (e, b)), .inr (.inr (e', b')) =>
      if e = e' ∧ b ≠ 2 ∧ b' = 2 then 1 else 0
  | _, _ => 0

private def selectedFlow {n m : ℕ} (edges : Fin m → Fin n × Fin n) (x : Fin n → ℕ) :
    Node n m → Node n m → ℕ
  | .inl a, .inr (.inl i) => if a = 0 then x i else 0
  | .inr (.inl i), .inl a => if a = 1 then x i else 0
  | .inl a, .inr (.inr (e, b)) =>
      if a = 0 then if b = 0 then x (edges e).1 else if b = 1 then x (edges e).2 else 0
      else 0
  | .inr (.inr (e, b)), .inl a =>
      if a = 0 ∧ b = 2 then x (edges e).1 + x (edges e).2 else 0
  | .inr (.inr (e, b)), .inr (.inr (e', b')) =>
      if e = e' ∧ b' = 2 then
        if b = 0 then x (edges e).1 else if b = 1 then x (edges e).2 else 0
      else 0
  | _, _ => 0

private theorem selectedFlow_bounded {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (x : Fin n → ℕ) (hx : ∀ i, x i ≤ 1)
    (he : ∀ e, x (edges e).1 + x (edges e).2 ≤ 1) (u v : Node n m) :
    selectedFlow edges x u v ≤ unitCapacity u v := by
  rcases u with a | i | ⟨e, b⟩ <;> rcases v with a' | i' | ⟨e', b'⟩
  all_goals try (fin_cases a)
  all_goals try (fin_cases a')
  all_goals try (fin_cases b)
  all_goals try (fin_cases b')
  all_goals dsimp only [selectedFlow, unitCapacity]
  all_goals (try split_ifs) <;> simp_all

private theorem selectedFlow_conserved {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (x : Fin n → ℕ) (v : Node n m) (hs : v ≠ source) (ht : v ≠ sink) :
    ∑ u, selectedFlow edges x u v = ∑ w, selectedFlow edges x v w := by
  rcases v with a | i | ⟨e, b⟩
  · fin_cases a <;> simp_all [source, sink]
  · simp [selectedFlow, Fintype.sum_sum_type]
  · fin_cases b <;>
      simp [selectedFlow, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_three]

private theorem selectedFlow_value {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (x : Fin n → ℕ) :
    (∑ u, selectedFlow edges x u sink) = ∑ i, x i := by
  simp [selectedFlow, sink, Fintype.sum_sum_type]

private theorem selectedFlow_sink_out {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (x : Fin n → ℕ) (u : Node n m) : selectedFlow edges x sink u = 0 := by
  rcases u with a | i | ⟨e, b⟩ <;> simp [selectedFlow, sink]

private theorem selectedFlow_homologous {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (x : Fin n → ℕ) (e : Fin m) :
    selectedFlow edges x (vertex (edges e).1) sink =
      selectedFlow edges x source (gadget e 0) ∧
    selectedFlow edges x (vertex (edges e).2) sink =
      selectedFlow edges x source (gadget e 1) := by
  simp [selectedFlow, vertex, source, sink, gadget]

private def Compatible {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (f : Node n m → Node n m → ℕ) : Prop :=
  (∀ u v, f u v ≤ unitCapacity u v) ∧
  (∀ v, v ≠ source → v ≠ sink → ∑ u, f u v = ∑ w, f v w) ∧
  (∀ e, f (vertex (edges e).1) sink = f source (gadget e 0) ∧
    f (vertex (edges e).2) sink = f source (gadget e 1))

private theorem sum_single_in {n m : ℕ} {f : Node n m → Node n m → ℕ}
    (hc : ∀ u v, f u v ≤ unitCapacity u v) (v a : Node n m)
    (h : ∀ u, u ≠ a → unitCapacity u v = 0) : ∑ u, f u v = f a v := by
  apply Finset.sum_eq_single a
  · intro u _ hu
    exact Nat.eq_zero_of_le_zero ((hc u v).trans_eq (h u hu))
  · simp

private theorem sum_single_out {n m : ℕ} {f : Node n m → Node n m → ℕ}
    (hc : ∀ u v, f u v ≤ unitCapacity u v) (v a : Node n m)
    (h : ∀ u, u ≠ a → unitCapacity v u = 0) : ∑ u, f v u = f v a := by
  apply Finset.sum_eq_single a
  · intro u _ hu
    exact Nat.eq_zero_of_le_zero ((hc v u).trans_eq (h u hu))
  · simp

private theorem input_capacity {n m : ℕ} (e : Fin m) (j : Fin 3) (hj : j ≠ 2)
    (u : Node n m) (hu : u ≠ source) : unitCapacity u (gadget e j) = 0 := by
  rcases u with a | i | ⟨d, b⟩
  · fin_cases a <;> simp_all [source, gadget, unitCapacity]
  · rfl
  · simp [gadget, unitCapacity, hj]

private theorem output_capacity {n m : ℕ} (e : Fin m) (j : Fin 3) (hj : j ≠ 2)
    (u : Node n m) (hu : u ≠ gadget e 2) : unitCapacity (gadget e j) u = 0 := by
  rcases u with a | i | ⟨d, b⟩
  · simp [gadget, unitCapacity, hj]
  · rfl
  · simp only [gadget, ne_eq, Sum.inr.injEq, Prod.mk.injEq] at hu
    simp [gadget, unitCapacity, hj]
    tauto

private theorem compatible_edge_bound {n m : ℕ} {edges : Fin m → Fin n × Fin n}
    {f : Node n m → Node n m → ℕ} (hf : Compatible edges f) (e : Fin m) :
    f (vertex (edges e).1) sink + f (vertex (edges e).2) sink ≤ 1 := by
  obtain ⟨hc, hb, hh⟩ := hf
  have wire (j : Fin 3) (hj : j ≠ 2) :
      f source (gadget e j) = f (gadget e j) (gadget e 2) := by
    have h := hb (gadget e j) (by simp [gadget, source]) (by simp [gadget, sink])
    rw [sum_single_in hc _ source (input_capacity e j hj),
      sum_single_out hc _ (gadget e 2) (output_capacity e j hj)] at h
    exact h
  have hj := hb (gadget e 2) (by simp [gadget, source]) (by simp [gadget, sink])
  rw [sum_single_out hc _ source (by
    intro u hu
    rcases u with a | i | ⟨d, b⟩
    · fin_cases a <;> simp_all [source, gadget, unitCapacity]
    · rfl
    · simp [gadget, unitCapacity])] at hj
  have hle : f (gadget e 0) (gadget e 2) + f (gadget e 1) (gadget e 2) ≤
      ∑ u, f u (gadget e 2) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun u => f u (gadget e 2))
      (show ({gadget e 0, gadget e 1} : Finset (Node n m)) ⊆ Finset.univ from
        Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    simpa [gadget] using h
  rw [(hh e).1, (hh e).2, wire 0 (by decide), wire 1 (by decide)]
  exact hle.trans (hj ▸ hc (gadget e 2) source)

private theorem compatible_value {n m : ℕ} {edges : Fin m → Fin n × Fin n}
    {f : Node n m → Node n m → ℕ} (hf : Compatible edges f) :
    ∑ u, f u sink = ∑ i, f (vertex i) sink := by
  have hz (u : Fin 2) : f (.inl u) sink = 0 :=
    Nat.eq_zero_of_le_zero (hf.1 _ _)
  have hg (p : Fin m × Fin 3) : f (.inr (.inr p)) sink = 0 := by
    have h := hf.1 (.inr (.inr p)) sink
    simpa [sink, unitCapacity] using h
  simp [Fintype.sum_sum_type, hz, hg, vertex]

private theorem compatible_iff {n m : ℕ} (edges : Fin m → Fin n × Fin n) (k : ℕ) :
    (∃ f : Node n m → Node n m → ℕ, Compatible edges f ∧ k ≤ ∑ u, f u sink) ↔
      ∃ x : Fin n → ℕ, (∀ i, x i ≤ 1) ∧
        (∀ e, x (edges e).1 + x (edges e).2 ≤ 1) ∧ k ≤ ∑ i, x i := by
  constructor
  · rintro ⟨f, hf, hk⟩
    refine ⟨fun i => f (vertex i) sink, fun i => hf.1 _ _,
      compatible_edge_bound hf, ?_⟩
    rwa [compatible_value hf] at hk
  · rintro ⟨x, hx, he, hk⟩
    refine ⟨selectedFlow edges x, ⟨selectedFlow_bounded edges x hx he,
      selectedFlow_conserved edges x, selectedFlow_homologous edges x⟩, ?_⟩
    rwa [selectedFlow_value]

private def numbering (n m : ℕ) : Node n m ≃ Fin (2 + (n + m * 3)) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

private def vertexArcs {n m : ℕ} (i : Fin n) : List (Node n m × Node n m) :=
  [(source, vertex i), (vertex i, sink)]

private def edgeArcs {n m : ℕ} (e : Fin m) : List (Node n m × Node n m) :=
  [(source, gadget e 0), (source, gadget e 1), (gadget e 0, gadget e 2),
    (gadget e 1, gadget e 2), (gadget e 2, source)]

private def typedArcs (n m : ℕ) : List (Node n m × Node n m) :=
  (List.finRange n).flatMap vertexArcs ++ (List.finRange m).flatMap edgeArcs

private theorem typedArcs_mem {n m : ℕ} (u v : Node n m) :
    (u, v) ∈ typedArcs n m ↔ unitCapacity u v = 1 := by
  rcases u with a | i | ⟨e, b⟩ <;> rcases v with a' | i' | ⟨e', b'⟩
  all_goals simp only [typedArcs, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and, vertexArcs, edgeArcs, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, source, sink, vertex, gadget, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, false_and, and_false, false_or, or_false,
    unitCapacity]
  all_goals try (fin_cases a)
  all_goals try (fin_cases a')
  all_goals try (fin_cases b)
  all_goals try (fin_cases b')
  all_goals simp [eq_comm]

private theorem typedArcs_nodup (n m : ℕ) : (typedArcs n m).Nodup := by
  rw [typedArcs, List.nodup_append, List.nodup_flatMap, List.nodup_flatMap]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i _
    simp [vertexArcs, source, sink, vertex]
  · apply List.Pairwise.imp (R := fun i j : Fin n => i ≠ j) _ (List.nodup_finRange n)
    intro i j hij
    simp [List.disjoint_left, vertexArcs, source, sink, vertex, hij]
  · intro e _
    simp [edgeArcs, source, gadget]
  · apply List.Pairwise.imp (R := fun i j : Fin m => i ≠ j) _ (List.nodup_finRange m)
    intro i j hij
    simp [List.disjoint_left, edgeArcs, source, gadget, hij]
  · intro a ha b hb
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hb
    simp only [vertexArcs, List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [edgeArcs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases hi with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [source, sink, vertex, gadget]

private theorem typedArcs_loopless {n m : ℕ} (u : Node n m) :
    (u, u) ∉ typedArcs n m := by
  rw [typedArcs_mem]
  rcases u with a | i | ⟨e, b⟩ <;> simp [unitCapacity]

private abbrev label {n m : ℕ} (u : Node n m) : ℕ := (numbering n m u).val

private theorem label_injective (n m : ℕ) : Function.Injective (@label n m) :=
  Fin.val_injective.comp (numbering n m).injective

private abbrev arcLabels {n m : ℕ} (a : Node n m × Node n m) : ℕ × ℕ :=
  (label a.1, label a.2)

private abbrev network {n m : ℕ} (edges : Fin m → Fin n × Fin n) (k : ℕ) :
    IntegralFlowHomologousArcsInstance :=
  (2 + (n + m * 3), ((typedArcs n m).map arcLabels).map (fun a => (a.1, a.2, 1)),
    label (source : Node n m), label (sink : Node n m), k, (List.finRange m).flatMap fun e =>
      [(arcLabels (n := n) (m := m) (vertex (edges e).1, sink),
          arcLabels (n := n) (m := m) (source, gadget e 0)),
        (arcLabels (n := n) (m := m) (vertex (edges e).2, sink),
          arcLabels (n := n) (m := m) (source, gadget e 1))])

private theorem network_arcs {n m : ℕ} (edges : Fin m → Fin n × Fin n) (k : ℕ) :
    arcs (network edges k) = (typedArcs n m).map arcLabels := by
  simp [arcs, List.map_map]

private theorem network_wellFormed {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    {k : ℕ} (hk : 0 < k) : WellFormed (network edges k) := by
  have hinj : Function.Injective (@arcLabels n m) := by
    intro a b h
    exact Prod.ext ((label_injective n m) (congrArg Prod.fst h))
      ((label_injective n m) (congrArg Prod.snd h))
  refine ⟨⟨?_, ?_⟩, ?_, (numbering n m source).isLt, (numbering n m sink).isLt, hk, ?_⟩
  · rw [network_arcs]
    exact (typedArcs_nodup n m).map hinj
  · rw [network_arcs]
    intro a ha
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp ha
    refine ⟨(numbering n m u).isLt, (numbering n m v).isLt, ?_⟩
    intro h
    have he : u = v := label_injective n m h
    subst v
    exact typedArcs_loopless u huv
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.zero_lt_one
  · intro h hh
    obtain ⟨e, _, hh⟩ := List.mem_flatMap.mp hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> constructor <;> rw [network_arcs] <;>
      apply List.mem_map_of_mem <;> rw [typedArcs_mem] <;> rfl

private theorem unit_lookup (as : List (ℕ × ℕ)) (u v : ℕ) :
    (((as.map fun a => (a.1, a.2, (1 : ℕ))).find? fun a =>
      decide (a.1 = u ∧ a.2.1 = v)).map fun a => a.2.2).getD 0 =
      if (u, v) ∈ as then 1 else 0 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    by_cases h : a = (u, v)
    · subst a
      simp
    · have hn : ¬ (a.1 = u ∧ a.2 = v) := by simpa [Prod.ext_iff] using h
      have hn' : (decide (a.1 = u) && decide (a.2 = v)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        tauto
      simpa [List.find?, hn', Ne.symm h] using ih

private theorem network_capacity {n m : ℕ} (edges : Fin m → Fin n × Fin n)
    (k : ℕ) (u v : Node n m) :
    capacity (network edges k) (label u) (label v) = unitCapacity u v := by
  rw [capacity, network, unit_lookup]
  have hm : (label u, label v) ∈ (typedArcs n m).map arcLabels ↔
      (u, v) ∈ typedArcs n m := by
    constructor
    · rintro h
      obtain ⟨⟨a, b⟩, hab, h⟩ := List.mem_map.mp h
      have ha := label_injective n m (congrArg Prod.fst h)
      have hb := label_injective n m (congrArg Prod.snd h)
      change a = u at ha
      change b = v at hb
      subst a b
      exact hab
    · exact List.mem_map_of_mem
  simp only [hm, typedArcs_mem]
  rcases u with a | i | ⟨e, b⟩ <;> rcases v with a' | i' | ⟨e', b'⟩ <;>
    simp only [unitCapacity] <;> split_ifs <;> omega

private theorem network_feasible_iff {n m : ℕ} (edges : Fin m → Fin n × Fin n) (k : ℕ) :
    IntegralFlowHomologousArcsFeasible (network edges k) ↔
      ∃ f : Node n m → Node n m → ℕ, Compatible edges f ∧ k ≤ ∑ u, f u sink := by
  let E := numbering n m
  have src : (⟨label (source : Node n m), (E source).isLt⟩ : Fin (2 + (n + m * 3))) =
      E source := rfl
  have snk : (⟨label (sink : Node n m), (E sink).isLt⟩ : Fin (2 + (n + m * 3))) =
      E sink := rfl
  have out_zero (f : Node n m → Node n m → ℕ)
      (hc : ∀ u v, f u v ≤ unitCapacity u v) (v : Node n m) : f sink v = 0 := by
    apply Nat.eq_zero_of_le_zero
    have h := hc sink v
    rcases v with a | i | ⟨e, b⟩ <;> simpa [unitCapacity, sink] using h
  constructor
  · rintro ⟨hs, ht, f, ⟨_, hc, hb⟩, hh, hk⟩
    let g (u v : Node n m) := f (E u) (E v)
    have hcap (u v : Node n m) : g u v ≤ unitCapacity u v := by
      have h := Nat.cast_le.mp (hc (E u) (E v))
      change g u v ≤ capacity (network edges k) (label u) (label v) at h
      rwa [network_capacity] at h
    refine ⟨g, ⟨hcap, ?_, ?_⟩, ?_⟩
    · intro v hvs hvt
      have h := hb (E v) (by change E v ≠ E source; exact fun h => hvs (E.injective h))
        (by change E v ≠ E sink; exact fun h => hvt (E.injective h))
      rw [← E.sum_comp, ← E.sum_comp] at h
      change (∑ u, (g u v : ℝ)) = ∑ w, (g v w : ℝ) at h
      exact_mod_cast h
    · intro e
      constructor
      · apply hh
          (arcLabels (n := n) (m := m) (vertex (edges e).1, sink),
            arcLabels (source, gadget e 0)) _
          (E (vertex (edges e).1)) (E sink) (E source) (E (gadget e 0)) rfl rfl
        exact List.mem_flatMap.mpr ⟨e, List.mem_finRange _, List.mem_cons_self⟩
      · apply hh
          (arcLabels (n := n) (m := m) (vertex (edges e).2, sink),
            arcLabels (source, gadget e 1)) _
          (E (vertex (edges e).2)) (E sink) (E source) (E (gadget e 1)) rfl rfl
        exact List.mem_flatMap.mpr ⟨e, List.mem_finRange _, by simp⟩
    · change (k : ℝ) ≤ (∑ u, (f u (E sink) : ℝ)) - ∑ v, (f (E sink) v : ℝ) at hk
      rw [← E.sum_comp, ← E.sum_comp] at hk
      change (k : ℝ) ≤ (∑ u, (g u sink : ℝ)) - ∑ v, (g sink v : ℝ) at hk
      simp only [out_zero g hcap, Nat.cast_zero, Finset.sum_const_zero, sub_zero] at hk
      exact_mod_cast hk
  · rintro ⟨g, ⟨hc, hb, hh⟩, hk⟩
    let f (u v : Fin (2 + (n + m * 3))) := g (E.symm u) (E.symm v)
    have eval (u v : Node n m) : f (E u) (E v) = g u v := by simp [f]
    refine ⟨(E source).isLt, (E sink).isLt, f, ⟨fun _ _ => Nat.cast_nonneg _, ?_, ?_⟩,
      ?_, ?_⟩
    · intro u v
      obtain ⟨u, rfl⟩ := E.surjective u
      obtain ⟨v, rfl⟩ := E.surjective v
      change (f (E u) (E v) : ℝ) ≤ (capacity (network edges k) (label u) (label v) : ℝ)
      rw [eval, network_capacity]
      exact_mod_cast hc u v
    · intro v hvs hvt
      obtain ⟨v, rfl⟩ := E.surjective v
      have h := hb v (by intro h; apply hvs; exact congrArg E h)
        (by intro h; apply hvt; exact congrArg E h)
      rw [← E.sum_comp, ← E.sum_comp]
      simp only [eval]
      exact_mod_cast h
    · intro h hmem u v u' v' huv huv'
      obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hmem
      have inj : Function.Injective (fun p : Fin (2 + (n + m * 3)) ×
          Fin (2 + (n + m * 3)) => (p.1.val, p.2.val)) := by
        intro p q hpq
        exact Prod.ext (Fin.ext (congrArg Prod.fst hpq))
          (Fin.ext (congrArg Prod.snd hpq))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · have h₁ := inj (a₁ := (u, v)) (a₂ := (E (vertex (edges e).1), E sink)) huv
        have h₂ := inj (a₁ := (u', v')) (a₂ := (E source, E (gadget e 0))) huv'
        cases h₁
        cases h₂
        simpa only [eval] using (hh e).1
      · have h₁ := inj (a₁ := (u, v)) (a₂ := (E (vertex (edges e).2), E sink)) huv
        have h₂ := inj (a₁ := (u', v')) (a₂ := (E source, E (gadget e 1))) huv'
        cases h₁
        cases h₂
        simpa only [eval] using (hh e).2
    · change (k : ℝ) ≤ (∑ u, (f u (E sink) : ℝ)) - ∑ v, (f (E sink) v : ℝ)
      rw [← E.sum_comp, ← E.sum_comp]
      simp only [eval, out_zero g hc, Nat.cast_zero, Finset.sum_const_zero, sub_zero]
      exact_mod_cast hk

private theorem network_selection_iff {n m : ℕ} (edges : Fin m → Fin n × Fin n) (k : ℕ) :
    IntegralFlowHomologousArcsFeasible (network edges k) ↔
      ∃ x : Fin n → ℕ, (∀ i, x i ≤ 1) ∧
        (∀ e, x (edges e).1 + x (edges e).2 ≤ 1) ∧ k ≤ ∑ i, x i := by
  rw [network_feasible_iff, compatible_iff]

private theorem network_independent_iff {n m : ℕ}
    (edges : Fin m → Fin n × Fin n) (k : ℕ) :
    IntegralFlowHomologousArcsFeasible (network edges k) ↔
      ∃ S : Finset (Fin n), k ≤ S.card ∧
        ∀ e, ¬ ((edges e).1 ∈ S ∧ (edges e).2 ∈ S) := by
  classical
  rw [network_selection_iff]
  constructor
  · rintro ⟨x, hx, he, hk⟩
    let S := Finset.univ.filter fun i => x i = 1
    have hsum : (∑ i, x i) = S.card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      have := hx i
      split_ifs <;> omega
    refine ⟨S, hsum ▸ hk, ?_⟩
    intro e h
    have h₁ : x (edges e).1 = 1 := (Finset.mem_filter.mp h.1).2
    have h₂ : x (edges e).2 = 1 := (Finset.mem_filter.mp h.2).2
    have := he e
    omega
  · rintro ⟨S, hk, he⟩
    refine ⟨fun i => if i ∈ S then 1 else 0, fun i => by dsimp only; split_ifs <;> omega, ?_, ?_⟩
    · intro e
      have := he e
      dsimp only
      split_ifs <;> simp_all
    · simpa using hk

private def paddedEdges {n m : ℕ} (edges : Fin m → Fin n × Fin n) :
    Fin m → Fin (n + 1) × Fin (n + 1) :=
  fun e => ((edges e).1.castSucc, (edges e).2.castSucc)

private theorem padded_independent_iff {n m : ℕ} (edges : Fin m → Fin n × Fin n) (k : ℕ) :
    IntegralFlowHomologousArcsFeasible (network (paddedEdges edges) (k + 1)) ↔
      ∃ S : Finset (Fin n), k ≤ S.card ∧
        ∀ e, ¬ ((edges e).1 ∈ S ∧ (edges e).2 ∈ S) := by
  classical
  rw [network_selection_iff]
  constructor
  · rintro ⟨x, hx, he, hk⟩
    have hsum : k ≤ ∑ i : Fin n, x i.castSucc := by
      rw [Fin.sum_univ_castSucc] at hk
      have := hx (Fin.last n)
      omega
    apply (network_independent_iff edges k).mp
    rw [network_selection_iff]
    exact ⟨fun i => x i.castSucc, fun i => hx i.castSucc, he, hsum⟩
  · intro h
    obtain ⟨x, hx, he, hk⟩ := (network_selection_iff edges k).mp
      ((network_independent_iff edges k).mpr h)
    refine ⟨Fin.lastCases 1 x, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simpa using hx j
    · intro e
      simpa [paddedEdges] using he e
    · simpa [Fin.sum_univ_castSucc] using Nat.add_le_add_right hk 1

private def numberedVertex (i : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(0, 2 + i, 1), (2 + i, 1, 1)]

private def numberedGadget (n e : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(0, 2 + (n + e * 3), 1), (0, 2 + (n + e * 3 + 1), 1),
    (2 + (n + e * 3), 2 + (n + e * 3 + 2), 1),
    (2 + (n + e * 3 + 1), 2 + (n + e * 3 + 2), 1),
    (2 + (n + e * 3 + 2), 0, 1)]

private def numberedTies (n e : ℕ) (ends : ℕ × ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((2 + ends.1, 1), (0, 2 + (n + e * 3))),
    ((2 + ends.2, 1), (0, 2 + (n + e * 3 + 1)))]

private def rawNetwork (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    IntegralFlowHomologousArcsInstance :=
  (2 + (n + es.length * 3),
    (List.range n).flatMap numberedVertex ++
      (List.range es.length).flatMap (numberedGadget n), 0, 1, k,
    (List.range es.length).flatMap fun e => numberedTies n e (es.getD e (0, 0)))

private theorem flatMap_finRange {α : Type*} (n : ℕ) (f : ℕ → List α) :
    (List.finRange n).flatMap (fun i => f i.val) = (List.range n).flatMap f := by
  rw [← List.flatMap_map, List.map_coe_finRange_eq_range]

private theorem numbering_values {n m : ℕ} :
    label (source : Node n m) = 0 ∧ label (sink : Node n m) = 1 ∧
    (∀ i : Fin n, label (vertex i : Node n m) = 2 + i.val) ∧
    ∀ (e : Fin m) (j : Fin 3), label (gadget e j : Node n m) =
      2 + (n + e.val * 3 + j.val) := by
  refine ⟨rfl, rfl, fun i => ?_, fun e j => ?_⟩
  · rfl
  · simp [label, numbering, gadget, finProdFinEquiv_apply_val,
      Nat.add_left_comm, Nat.add_comm, Nat.mul_comm]

private theorem network_raw {n : ℕ} (es : List (ℕ × ℕ))
    (edges : Fin es.length → Fin n × Fin n)
    (he : ∀ e : Fin es.length, ((edges e).1.val, (edges e).2.val) = es[e]) (k : ℕ) :
    network edges k = rawNetwork n es k := by
  obtain ⟨hs, ht, hv, hg⟩ := numbering_values (n := n) (m := es.length)
  have hval (e : Fin es.length) :
      ((edges e).1.val, (edges e).2.val) = es.getD e.val (0, 0) := by
    rw [List.getD_eq_getElem _ _ e.isLt]
    exact he e
  have hv' : ((List.finRange n).flatMap vertexArcs).map
      (fun a : Node n es.length × Node n es.length =>
        (label a.1, label a.2, (1 : ℕ))) =
      (List.range n).flatMap numberedVertex := by
    rw [List.map_flatMap]
    simpa only [vertexArcs, List.map_cons, List.map_nil, hs, ht, hv, numberedVertex] using
      flatMap_finRange n numberedVertex
  have hg' : ((List.finRange es.length).flatMap edgeArcs).map
      (fun a : Node n es.length × Node n es.length =>
        (label a.1, label a.2, (1 : ℕ))) =
      (List.range es.length).flatMap (numberedGadget n) := by
    rw [List.map_flatMap]
    simpa only [edgeArcs, List.map_cons, List.map_nil, hs, hg, Fin.val_zero,
      Fin.val_one, show (2 : Fin 3).val = 2 from rfl, Nat.add_zero, numberedGadget] using
      flatMap_finRange es.length (numberedGadget n)
  have hh : ((List.finRange es.length).flatMap fun e =>
      [(arcLabels (n := n) (m := es.length) (vertex (edges e).1, sink),
          arcLabels (n := n) (m := es.length) (source, gadget e 0)),
        (arcLabels (n := n) (m := es.length) (vertex (edges e).2, sink),
          arcLabels (n := n) (m := es.length) (source, gadget e 1))]) =
      (List.range es.length).flatMap (fun e => numberedTies n e (es.getD e (0, 0))) := by
    rw [← flatMap_finRange]
    apply List.flatMap_congr
    intro e _
    have h₁ : (edges e).1.val = (es.getD e.val (0, 0)).1 := congrArg Prod.fst (hval e)
    have h₂ : (edges e).2.val = (es.getD e.val (0, 0)).2 := congrArg Prod.snd (hval e)
    simp only [arcLabels, hs, ht, hv, hg, Fin.val_zero, Fin.val_one, Nat.add_zero,
      numberedTies, h₁, h₂]
  simp only [network, rawNetwork, typedArcs, List.map_append, List.map_map, hh]
  simp only [Function.comp_def, hv', hg', hs, ht]

private theorem listedEdges_property (ps : List (ℕ × ℕ)) (bs : List Bool)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (∀ e ∈ markedEdges ps bs, P e) ↔
      (ps.zip bs).all (fun pb => !pb.2 || decide (P pb.1)) = true := by
  induction ps generalizing bs with
  | nil => simp [markedEdges]
  | cons p ps ih =>
    cases bs with
    | nil => simp [markedEdges]
    | cons b bs =>
      cases b
      · simp [markedEdges]
      · simp [markedEdges]

private theorem listedEdges_bounds {n : ℕ} {bits : List Bool} {e : ℕ × ℕ}
    (h : e ∈ edgesOfBits n bits) : e.1 < n ∧ e.2 < n := by
  unfold edgesOfBits markedEdges at h
  obtain ⟨⟨p, b⟩, hp, he⟩ := List.mem_filterMap.mp h
  cases b with
  | false => simp at he
  | true =>
    have hep : p = e := Option.some.inj he
    subst p
    have hn := mem_pairs.mp (List.of_mem_zip hp).1
    exact ⟨hn.1.trans hn.2, hn.2⟩

private theorem independent_edges {n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (S : Finset (Fin n)) :
    (toGraph n bits).IsIndepSet (S : Set (Fin n)) ↔
      ∀ e ∈ edgesOfBits n bits,
        ¬ (e.1 ∈ S.image Fin.val ∧ e.2 ∈ S.image Fin.val) := by
  classical
  rw [edgesOfBits, listedEdges_property, KGVerify.all_zip_pairs hb
    (fun p b => !b || decide (¬ (p.1 ∈ S.image Fin.val ∧ p.2 ∈ S.image Fin.val)))]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  have mem (i : Fin n) : i.val ∈ S.image Fin.val ↔ i ∈ S := by
    simp [Fin.val_inj]
  constructor
  · intro hs i j hij hj
    by_cases h : adjBits n bits i j = true
    · right
      rintro ⟨hiS, hjS⟩
      have hi : i < n := hij.trans hj
      have h₁ : (⟨i, hi⟩ : Fin n) ∈ S := (mem _).mp hiS
      have h₂ : (⟨j, hj⟩ : Fin n) ∈ S := (mem _).mp hjS
      have hne : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ :=
        fun he => (Nat.ne_of_lt hij) (Fin.mk.inj he)
      exact hs h₁ h₂ hne ⟨hne, h⟩
    · left
      simpa using h
  · intro hs a ha b hb' hab hadj
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases hs a.val b.val hlt b.isLt with h | h
      · have he : adjBits n bits a.val b.val = true := hadj.2
        rw [he] at h
        contradiction
      · exact h ⟨(mem a).mpr ha, (mem b).mpr hb'⟩
    · rcases hs b.val a.val hlt a.isLt with h | h
      · have he : adjBits n bits b.val a.val = true := hadj.symm |>.2
        rw [he] at h
        contradiction
      · exact h ⟨(mem b).mpr hb', (mem a).mpr ha⟩

private def edgesWithin (n : ℕ) (es : List (ℕ × ℕ))
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : Fin es.length → Fin n × Fin n :=
  fun e => (⟨es[e].1, (he _ (List.getElem_mem e.isLt)).1⟩,
    ⟨es[e].2, (he _ (List.getElem_mem e.isLt)).2⟩)

private theorem rawNetwork_independent {n : ℕ} (es : List (ℕ × ℕ))
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (k : ℕ) :
    IntegralFlowHomologousArcsFeasible (rawNetwork (n + 1) es (k + 1)) ↔
      ∃ S : Finset (Fin n), k ≤ S.card ∧
        ∀ e ∈ es, ¬ (e.1 ∈ S.image Fin.val ∧ e.2 ∈ S.image Fin.val) := by
  classical
  let E := edgesWithin n es he
  have eqn := network_raw es (paddedEdges E) (fun e => rfl) (k + 1)
  rw [← eqn, padded_independent_iff]
  apply exists_congr
  intro S
  apply and_congr_right
  intro _
  have hm (i : Fin n) : i.val ∈ S.image Fin.val ↔ i ∈ S := by
    simp [Fin.val_inj]
  rw [List.forall_mem_iff_getElem]
  constructor
  · intro h i hi hbad
    apply h ⟨i, hi⟩
    constructor
    · apply (hm (E ⟨i, hi⟩).1).mp
      simpa only [E, edgesWithin, Fin.getElem_fin] using hbad.1
    · apply (hm (E ⟨i, hi⟩).2).mp
      simpa only [E, edgesWithin, Fin.getElem_fin] using hbad.2
  · intro h e hbad
    apply h e.val e.isLt
    constructor
    · simpa only [E, edgesWithin, Fin.getElem_fin] using (hm (E e).1).mpr hbad.1
    · simpa only [E, edgesWithin, Fin.getElem_fin] using (hm (E e).2).mpr hbad.2

private theorem graph_correct {n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (k : ℕ) :
    indSetDec (encodeKG k n bits) = integralFlowHomologousArcsDec
      (MetaMathlibExt.BitstringEncoding.bitEncode
        (rawNetwork (n + 1) (edgesOfBits n bits) (k + 1))) := by
  classical
  let es := edgesOfBits n bits
  have he : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun _ h => listedEdges_bounds h
  let E := edgesWithin n es he
  have eqn := network_raw es (paddedEdges E) (fun e => rfl) (k + 1)
  have hw : WellFormed (rawNetwork (n + 1) es (k + 1)) := by
    rw [← eqn]
    exact network_wellFormed _ (by omega)
  rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [integralFlowHomologousArcsDec,
    MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right hw, rawNetwork_independent es he]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, hS.card_eq.ge, (independent_edges hb S).mp hS.isIndepSet⟩
  · rintro ⟨S, hS, heS⟩
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
    refine ⟨T, ?_, hT⟩
    have h := (independent_edges hb S).mpr heS
    exact h.mono (by simpa using hTS)

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

private theorem polyIdentity : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyRange {F : Bits → ℕ → Bits} {fuel : Bits → Bits}
    (hF : IsPolyTime fun s => F (firstFrame s) (afterFrame s).length)
    (hfuel : IsPolyTime fuel) :
    IsPolyTime fun x => (List.range (fuel x).length).flatMap (F x) := by
  obtain ⟨p, hp⟩ := IsPolyTime.length_bound hF
  let q := (Polynomial.X + 1) * p
  let pack (x u a : Bits) := delimit x ++ (delimit u ++
    (delimit (List.replicate (q.eval (delimit x ++ u).length) false) ++ a))
  let answer (s : Bits) := afterFrame (afterFrame (afterFrame s))
  let candidate (s : Bits) := pack (firstFrame s) (firstFrame (afterFrame s)).tail
    (F (firstFrame s) (firstFrame (afterFrame s)).tail.length ++ answer s)
  let step (s : Bits) := if (firstFrame (afterFrame s)).isEmpty then s
    else if decide ((candidate s).length ≤ s.length) then candidate s else s
  have hp' (x u : Bits) : (F x u.length).length ≤ p.eval (delimit x ++ u).length := by
    simpa only [firstFrame_delimit, afterFrame_delimit] using hp (delimit x ++ u)
  have pack_poly {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
      (hc : IsPolyTime c) : IsPolyTime fun s => pack (a s) (b s) (c s) := by
    exact polyPack ha (polyPack hb (polyPack ((polyPack ha hb).comp (polySize q)) hc))
  have ans_poly : IsPolyTime answer :=
    (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have cand_poly : IsPolyTime candidate := by
    have htail := (polyAfterFrame.comp polyFirstFrame).comp polyTail
    have block := (polyPack polyFirstFrame htail).comp hF
    apply pack_poly polyFirstFrame htail
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      polyAppend block ans_poly
  have step_poly : IsPolyTime step :=
    polyIte ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty) polyIdentity
      (polyIte ((polyPair polyIdentity cand_poly).comp polyLengthLe) cand_poly polyIdentity)
  have shrinks (s : Bits) : (bitEncode (step s)).length ≤ (bitEncode s).length + 0 := by
    simp only [step, length_bitEncode_bits, decide_eq_true_eq]
    split_ifs <;> omega
  have run (u x a : Bits) (t : ℕ) (ht : u.length ≤ t) :
      step^[t] (pack x u a) = pack x [] ((List.range u.length).flatMap (F x) ++ a) := by
    induction u generalizing a t with
    | nil =>
      have hfix : step (pack x [] a) = pack x [] a := by
        simp [step, pack]
      simpa using Function.iterate_fixed hfix t
    | cons b u ih =>
      obtain _ | t := t
      · simp at ht
      have hlen : (pack x u (F x u.length ++ a)).length ≤ (pack x (b :: u) a).length := by
        let z := (delimit x ++ u).length
        have hmono : p.eval z ≤ p.eval (z + 1) :=
          TM2Composition.eval_mono p (Nat.le_succ z)
        have hcost := hp' x u
        have hbudget : q.eval z + (F x u.length).length ≤ q.eval (z + 1) := by
          dsimp only [q]
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_one]
          calc
            (z + 1) * p.eval z + (F x u.length).length ≤
                (z + 1) * p.eval (z + 1) + p.eval (z + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hmono) (hcost.trans hmono)
            _ = (z + 1 + 1) * p.eval (z + 1) := by ring
        simp only [pack, List.length_append, length_delimit, List.length_replicate,
          List.length_cons]
        dsimp only [z] at hbudget
        simp only [List.length_append, length_delimit, Nat.add_assoc] at hbudget ⊢
        omega
      have hstep : step (pack x (b :: u) a) = pack x u (F x u.length ++ a) := by
        simp only [step, candidate, answer, pack, firstFrame_delimit,
          afterFrame_delimit, List.isEmpty_cons, Bool.false_eq_true, ite_false,
          List.tail_cons, decide_eq_true_eq]
        exact ite_eq_left hlen
      rw [Function.iterate_succ_apply, hstep, ih _ t (by simpa using ht)]
      simp [List.range_succ, List.append_assoc]
  have hiter := step_poly.iterate 0 shrinks
  have whole := ((pack_poly polyIdentity hfuel (polyConst [])).comp hiter).comp ans_poly
  convert whole using 2 with x
  dsimp only [Function.comp_def, answer]
  rw [run (fuel x) x [] _ (by
    simp only [pack, length_bitEncode_bits, List.length_append, length_delimit,
      List.length_replicate]
    omega)]
  simp [pack]

private theorem polyLengthCode : IsPolyTime fun x : Bits => encodeNat x.length := by
  have framed : IsPolyTime fun x : Bits => delimit (encodeNat x.length) := by
    apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component true)
      (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
      (start := UnaryNat.Lab.emit .hv) (done := UnaryNat.Lab.done) (Equiv.refl Bool) _
      (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
    intro x
    let tapeState := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k)))
      EmitSS.K.A (x.map fun _ => EmitSS.U)
    obtain ⟨T, hrun, hout, _⟩ := UnaryNat.run_framed x.length [] false tapeState
      (by simp [tapeState, TM2Program.cnt]) (by simp [tapeState]) (by simp [tapeState])
      (by simp [tapeState])
    refine ⟨false, T, ?_, ?_⟩
    · simpa [UnaryNat.component, tapeState] using hrun
    · simpa [UnaryNat.component, Equiv.refl_symm] using hout
  convert framed.comp polyFirstFrame using 2 with x
  change encodeNat x.length = firstFrame (delimit (encodeNat x.length))
  rw [← List.append_nil (delimit (encodeNat x.length)), firstFrame_delimit]

private abbrev PolyNat (f : Bits → ℕ) := IsPolyTime fun x => encodeNat (f x)

private theorem natConst (n : ℕ) : PolyNat fun _ => n := polyConst _

private theorem natAdd {f g : Bits → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat fun x => f x + g x := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem natMul {f g : Bits → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    PolyNat fun x => f x * g x := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

private theorem natDecode {f : Bits → Bits} (hf : IsPolyTime f) :
    PolyNat fun x => decodeNat (f x) := by
  simpa only [decode_encodeNat, Nat.add_zero] using
    polyEncodeAdd hf (polyConst (encodeNat 0))

private theorem natLt {f g : Bits → ℕ} (hf : PolyNat f) (hg : PolyNat g) :
    IsPolyTime fun x => decide (f x < g x) := by
  simpa only [decode_encodeNat] using polyNatLt hf hg

private theorem polyArc {a b : Bits → ℕ} (ha : PolyNat a) (hb : PolyNat b) :
    IsPolyTime fun x => bitEncode ([(a x, b x, 1)] : List (ℕ × ℕ × ℕ)) := by
  convert (polyPack ha (polyPack hb (natConst 1))).comp polyDelimit using 1
  funext x
  change delimit _ ++ [] = _
  exact List.append_nil _

private theorem polyTie {a b c d : Bits → ℕ} (ha : PolyNat a) (hb : PolyNat b)
    (hc : PolyNat c) (hd : PolyNat d) : IsPolyTime fun x =>
      bitEncode ([((a x, b x), (c x, d x))] : List ((ℕ × ℕ) × (ℕ × ℕ))) := by
  convert (polyPack (polyPack ha hb) (polyPack hc hd)).comp polyDelimit using 1
  funext x
  change delimit _ ++ [] = _
  exact List.append_nil _

private def graphData := cliqueToDensest

private def inputSize (x : Bits) := decodeNat (firstFrame (graphData x)) + 1

private def inputEdges (x : Bits) := firstFrame (afterFrame (graphData x))

private def edgeCount (x : Bits) := (FrameMap.frameMarks (inputEdges x)).length

private def inputDemand (x : Bits) :=
  decodeNat (firstFrame (afterFrame (afterFrame (graphData x)))) + 1

private theorem polyInputEdges : IsPolyTime inputEdges :=
  (CliqueReduction.isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame

private theorem polyInputSize : PolyNat inputSize :=
  natAdd (natDecode (CliqueReduction.isPolyTime_cliqueToDensest.comp polyFirstFrame)) (natConst 1)

private theorem polyEdgeCount : PolyNat edgeCount :=
  (polyInputEdges.comp (polyScan _ _ _)).comp polyLengthCode

private theorem polyInputDemand : PolyNat inputDemand :=
  natAdd (natDecode (((CliqueReduction.isPolyTime_cliqueToDensest.comp polyAfterFrame).comp
    polyAfterFrame).comp polyFirstFrame)) (natConst 1)

private def vertexOutput (x : Bits) (j : ℕ) : Bits :=
  if j < inputSize x then bitEncode (numberedVertex j) else []

private def gadgetOutput (x : Bits) (j : ℕ) : Bits :=
  if j < edgeCount x then bitEncode (numberedGadget (inputSize x) j) else []

private def tiesOutput (x : Bits) (j : ℕ) : Bits :=
  let e := frameAt (encodeNat j) (inputEdges x)
  if j < edgeCount x then
    bitEncode (numberedTies (inputSize x) j (decodeNat (firstFrame e), decodeNat (afterFrame e)))
  else []

private theorem polyVertexOutput :
    IsPolyTime fun s => vertexOutput (firstFrame s) (afterFrame s).length := by
  have hj := polyAfterFrame.comp polyLengthCode
  have hn := polyFirstFrame.comp polyInputSize
  have hv := natAdd (natConst 2) hj
  simpa [vertexOutput, numberedVertex,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap] using
    polyIte (natLt hj hn)
      (polyAppend (polyArc (natConst 0) hv) (polyArc hv (natConst 1))) (polyConst [])

private theorem polyGadgetOutput :
    IsPolyTime fun s => gadgetOutput (firstFrame s) (afterFrame s).length := by
  have hj := polyAfterFrame.comp polyLengthCode
  have hn := polyFirstFrame.comp polyInputSize
  have hm := polyFirstFrame.comp polyEdgeCount
  have hbase := natAdd hn (natMul hj (natConst 3))
  have h₀ := natAdd (natConst 2) hbase
  have h₁ := natAdd (natConst 2) (natAdd hbase (natConst 1))
  have h₂ := natAdd (natConst 2) (natAdd hbase (natConst 2))
  simpa [gadgetOutput, numberedGadget,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap] using
    polyIte (natLt hj hm)
      (polyAppend (polyArc (natConst 0) h₀) (polyAppend (polyArc (natConst 0) h₁)
        (polyAppend (polyArc h₀ h₂) (polyAppend (polyArc h₁ h₂)
          (polyArc h₂ (natConst 0)))))) (polyConst [])

private theorem polyTiesOutput :
    IsPolyTime fun s => tiesOutput (firstFrame s) (afterFrame s).length := by
  have hj := polyAfterFrame.comp polyLengthCode
  have hn := polyFirstFrame.comp polyInputSize
  have hm := polyFirstFrame.comp polyEdgeCount
  have hedges := polyFirstFrame.comp polyInputEdges
  have he := polyFrameAt hj hedges
  have hu := natAdd (natConst 2) (natDecode (he.comp polyFirstFrame))
  have hv := natAdd (natConst 2) (natDecode (he.comp polyAfterFrame))
  have hbase := natAdd hn (natMul hj (natConst 3))
  have h₀ := natAdd (natConst 2) hbase
  have h₁ := natAdd (natConst 2) (natAdd hbase (natConst 1))
  simpa [tiesOutput, numberedTies, Function.comp_def,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap] using
    polyIte (natLt hj hm)
      (polyAppend (polyTie hu (natConst 1) (natConst 0) h₀)
        (polyTie hv (natConst 1) (natConst 0) h₁)) (polyConst [])

private def output (x : Bits) : Bits :=
  let count := x.length + 1
  let as := (List.range count).flatMap (vertexOutput x) ++
    (List.range count).flatMap (gadgetOutput x)
  let hs := (List.range count).flatMap (tiesOutput x)
  delimit (encodeNat (2 + (inputSize x + edgeCount x * 3))) ++
    (delimit as ++ (delimit (encodeNat 0) ++ (delimit (encodeNat 1) ++
      (delimit (encodeNat (inputDemand x)) ++ hs))))

private theorem polyOutput : IsPolyTime output := by
  have fuel : IsPolyTime fun x : Bits => false :: x := polyAppend (polyConst [false]) polyIdentity
  have hv := polyRange polyVertexOutput fuel
  have hg := polyRange polyGadgetOutput fuel
  have hh := polyRange polyTiesOutput fuel
  exact polyPack (natAdd (natConst 2) (natAdd polyInputSize (natMul polyEdgeCount (natConst 3))))
    (polyPack (polyAppend hv hg) (polyPack (natConst 0)
      (polyPack (natConst 1) (polyPack polyInputDemand hh))))

private theorem bounded_range (n t : ℕ) (h : n ≤ t) (f : ℕ → Bits) :
    (List.range t).flatMap (fun i => if i < n then f i else []) =
      (List.range n).flatMap f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.flatMap_append, List.flatMap_map]
  have tail : (List.range d).flatMap (fun i => if n + i < n then f (n + i) else []) = [] := by
    simp
  rw [tail, List.append_nil]
  apply List.flatMap_congr
  intro i hi
  simp [List.mem_range.mp hi]

private theorem encode_flatMap {α : Type*} [BitstringEncoding α]
    (n : ℕ) (f : ℕ → List α) :
    bitEncode ((List.range n).flatMap f) = (List.range n).flatMap (fun i => bitEncode (f i)) := by
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_assoc]

private theorem data_encode {k n : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) :
    graphData (encodeKG k n bits) =
      delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
        (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
  simp only [graphData, cliqueToDensest, decodeKG_encodeKG, hb, ite_true]
  rfl

private theorem count_encoded_edges (es : List (ℕ × ℕ)) :
    (FrameMap.frameMarks (bitEncode es)).length = es.length := by
  change (FrameMap.frameMarks ((es.map bitEncode).map delimit).flatten).length = _
  rw [FrameMap.frameMarks_frames, List.length_replicate, List.length_map]

private theorem output_encode {k n : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) :
    output (encodeKG k n bits) =
      bitEncode (rawNetwork (n + 1) (edgesOfBits n bits) (k + 1)) := by
  let x := encodeKG k n bits
  let es := edgesOfBits n bits
  have hd := data_encode (k := k) hb
  have hn : inputSize x = n + 1 := by
    simp [inputSize, x, hd]
  have he : inputEdges x = bitEncode es := by
    simp [inputEdges, x, hd, es]
  have hm : edgeCount x = es.length := by
    rw [edgeCount, he, count_encoded_edges]
  have hk : inputDemand x = k + 1 := by
    simp [inputDemand, x, hd]
  have hnle : n + 1 ≤ x.length + 1 := by
    simp only [x, encodeKG, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hmle : es.length ≤ x.length + 1 := by
    have hlen : es.length ≤ bits.length :=
      (List.length_filterMap_le _ _).trans (by simp)
    simp only [x, encodeKG, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hv : (List.range (x.length + 1)).flatMap (vertexOutput x) =
      bitEncode ((List.range (n + 1)).flatMap numberedVertex) := by
    change (List.range (x.length + 1)).flatMap
      (fun j => if j < inputSize x then bitEncode (numberedVertex j) else []) = _
    rw [hn]
    rw [bounded_range _ _ hnle, encode_flatMap]
  have hg : (List.range (x.length + 1)).flatMap (gadgetOutput x) =
      bitEncode ((List.range es.length).flatMap (numberedGadget (n + 1))) := by
    change (List.range (x.length + 1)).flatMap
      (fun j => if j < edgeCount x then
        bitEncode (numberedGadget (inputSize x) j) else []) = _
    rw [hn, hm]
    rw [bounded_range _ _ hmle, encode_flatMap]
  have tie (i : ℕ) : tiesOutput x i = if i < es.length then
      bitEncode (numberedTies (n + 1) i (es.getD i (0, 0))) else [] := by
    by_cases hi : i < es.length
    · have hd' := frameAt_decode (bitDecode_bitEncode es)
        (j := encodeNat i) (by simpa using hi)
      have hp := decode_pair_fields hd'
      change some (decodeNat (firstFrame _)) = some _ ∧
        some (decodeNat (afterFrame _)) = some _ at hp
      have hp' : (decodeNat (firstFrame (frameAt (encodeNat i) (bitEncode es))),
          decodeNat (afterFrame (frameAt (encodeNat i) (bitEncode es)))) = _ :=
        Prod.ext (Option.some.inj hp.1) (Option.some.inj hp.2)
      simp only [decode_encodeNat] at hp'
      simp only [tiesOutput, hm, he, hi, ite_true, hn, hp',
        List.getD_eq_getElem _ _ hi, List.get_eq_getElem]
    · simp [tiesOutput, hm, hi]
  have hh : (List.range (x.length + 1)).flatMap (tiesOutput x) =
      bitEncode ((List.range es.length).flatMap
        (fun i => numberedTies (n + 1) i (es.getD i (0, 0)))) := by
    rw [show (tiesOutput x) = (fun i => if i < es.length then
      bitEncode (numberedTies (n + 1) i (es.getD i (0, 0))) else []) from funext tie]
    rw [bounded_range _ _ hmle, encode_flatMap]
  change output x = _
  simp only [output, hv, hg, hh, hn, hm, hk]
  simp only [rawNetwork, bitEncode, toEncoding]
  simp only [List.map_append, List.flatten_append]
  rfl

private def reduce (x : Bits) : Bits := if (graphData x).isEmpty then [] else output x

private theorem polyReduce : IsPolyTime reduce :=
  polyIte (CliqueReduction.isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst []) polyOutput

private theorem reduction_correct (k n : ℕ) (bits : Bits) :
    indSetDec (encodeKG k n bits) = integralFlowHomologousArcsDec (reduce (encodeKG k n bits)) := by
  by_cases hb : bits.length = (pairs n).length
  · have hd := data_encode (k := k) hb
    have hn : graphData (encodeKG k n bits) ≠ [] := by
      intro h
      rw [hd] at h
      have hlen := congrArg List.length h
      simp only [List.length_append, length_delimit, List.length_nil] at hlen
      omega
    simp only [reduce, List.isEmpty_iff, hn, ite_false, output_encode hb]
    exact graph_correct hb k
  · have hd : graphData (encodeKG k n bits) = [] := by
      simp [graphData, cliqueToDensest, hb]
    rw [reduce, hd]
    change indSetDec (encodeKG k n bits) = false
    rw [Bool.eq_false_iff, ne_eq, indSetDec, kgDec_encodeKG_eq_true]
    exact fun h => hb h.1

/-- **SAT reduces to INTEGRAL FLOW WITH HOMOLOGOUS ARCS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND35]; Sahni (1974). -/
public theorem satDec_polyManyOneRed_integralFlowHomologousArcs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec integralFlowHomologousArcsDec := by
  refine ⟨reduce ∘ flipKG ∘ reduceClique,
    isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp polyReduce), fun x => ?_⟩
  simp only [Function.comp_apply, satDec_eq_cliqueDec_reduceClique,
    cliqueDec_eq_indSetDec_flipKG]
  unfold flipKG
  split
  · exact reduction_correct _ _ _
  · exact reduction_correct 1 0 []

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs
