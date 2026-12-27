/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegralDefs
import CSLibExt.Algorithms.Lean.Graph.ArcNetworkIntegral
import CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsMemNP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# UNDIRECTED FLOW WITH LOWER BOUNDS with non-integral flows belongs to NP

This module proves `undirectedFlowWithLowerBoundsNonIntegral_mem_NP`.

The proof shows that allowing real flows does not change the problem. Fix the direction of each
edge from a feasible real flow. What remains is a directed flow problem with natural lower bounds
and capacities. The standard reduction to maximum flow adds a super-source, a super-sink and an
arc from `t` back to `s` that carries the excess over `R`. The integral arc max-flow theorem then
gives a natural maximum flow, which saturates every arc at the super-source and super-sink.
Adding the lower bounds back yields a natural flow for the original instance. So the decision
problem equals the integral one, which is already known to be in NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegral

open MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBounds
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

section Helpers

open MathlibExt.Combinatorics.Graph.ArcNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] {E : Type*} [Fintype E]

/-- Net inflow of an arc flow `x` at the vertex `v`. -/
private def net (tail head : E → V) (x : E → ℝ) (v : V) : ℝ :=
  ∑ e, ((if head e = v then x e else 0) - (if tail e = v then x e else 0))

private theorem mulVec_eq_net [DecidableEq E] (tail head : E → V) (x : E → ℝ) (v : V) :
    (incidenceMatrix tail head).mulVec x v = net tail head x v := by
  rw [incidence_mulVec, net, Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter]

private theorem net_sum (tail head : E → V) (x : E → ℝ) : ∑ v, net tail head x v = 0 := by
  simp only [net]
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib]

omit [Fintype V] in
private theorem net_sub (tail head : E → V) (a b : E → ℝ) (v : V) :
    net tail head (fun e => a e - b e) v = net tail head a v - net tail head b v := by
  simp only [net]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

omit [Fintype V] in
private theorem net_add (tail head : E → V) (a b : E → ℝ) (v : V) :
    net tail head (fun e => a e + b e) v = net tail head a v + net tail head b v := by
  simp only [net]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- Tails in the auxiliary network: original arcs, arcs out of the super-source `inr false`,
arcs into the super-sink `inr true`, and the return arc from `t` to `s`. -/
private def auxTail (tail : E → V) (t : V) : E ⊕ V ⊕ V ⊕ Unit → V ⊕ Bool :=
  Sum.elim (fun e => .inl (tail e))
    (Sum.elim (fun _ => .inr false) (Sum.elim .inl (fun _ => .inl t)))

/-- Heads in the auxiliary network. -/
private def auxHead (head : E → V) (s : V) : E ⊕ V ⊕ V ⊕ Unit → V ⊕ Bool :=
  Sum.elim (fun e => .inl (head e))
    (Sum.elim .inl (Sum.elim (fun _ => .inr true) (fun _ => .inl s)))

private theorem aux_net_inl (tail head : E → V) (s t : V) (z : E ⊕ V ⊕ V ⊕ Unit → ℝ) (v : V) :
    net (auxTail tail t) (auxHead head s) z (.inl v) =
      net tail head (fun e => z (.inl e)) v + z (.inr (.inl v)) - z (.inr (.inr (.inl v))) +
        (if s = v then z (.inr (.inr (.inr ()))) else 0) -
        (if t = v then z (.inr (.inr (.inr ()))) else 0) := by
  simp [net, Fintype.sum_sum_type, auxTail, auxHead, Finset.sum_sub_distrib]
  ring

private theorem aux_net_src (tail head : E → V) (s t : V) (z : E ⊕ V ⊕ V ⊕ Unit → ℝ) :
    net (auxTail tail t) (auxHead head s) z (.inr false) = -∑ v, z (.inr (.inl v)) := by
  simp [net, Fintype.sum_sum_type, auxTail, auxHead, Finset.sum_sub_distrib]

private theorem aux_net_snk (tail head : E → V) (s t : V) (z : E ⊕ V ⊕ V ⊕ Unit → ℝ) :
    net (auxTail tail t) (auxHead head s) z (.inr true) = ∑ v, z (.inr (.inr (.inl v))) := by
  simp [net, Fintype.sum_sum_type, auxTail, auxHead, Finset.sum_sub_distrib]

omit [Fintype V] in
/-- Integrality of flows with lower bounds: a real arc flow between natural lower bounds and
capacities, conserved away from `s` and `t`, with net inflow at least `R` at `t`, can be
replaced by a natural one with the same properties. -/
private theorem exists_nat_lower [Finite V] (tail head : E → V) (l c : E → ℕ) (s t : V)
    (R : ℕ) (x : E → ℝ) (hl : ∀ e, (l e : ℝ) ≤ x e) (hc : ∀ e, x e ≤ c e)
    (hcons : ∀ v, v ≠ s → v ≠ t → net tail head x v = 0)
    (hR : (R : ℝ) ≤ net tail head x t) :
    ∃ y : E → ℕ, (∀ e, l e ≤ y e) ∧ (∀ e, y e ≤ c e) ∧
      (∀ v, v ≠ s → v ≠ t → net tail head (fun e => (y e : ℝ)) v = 0) ∧
      (R : ℝ) ≤ net tail head (fun e => (y e : ℝ)) t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hlc : ∀ e, l e ≤ c e := fun e => by exact_mod_cast (hl e).trans (hc e)
  have hx0 : ∀ e, 0 ≤ x e := fun e => (Nat.cast_nonneg _).trans (hl e)
  have hst : ∑ v ∈ ({s, t} : Finset V), net tail head x v = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => ?_)]
    · exact net_sum tail head x
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hcons v hv.1 hv.2
  set lin : V → ℕ := fun v => ∑ e, if head e = v then l e else 0 with hlin
  set lout : V → ℕ := fun v => ∑ e, if tail e = v then l e else 0 with hlout
  have hlnet : ∀ v, net tail head (fun e => (l e : ℝ)) v = (lin v : ℝ) - lout v := by
    intro v
    simp only [net, hlin, hlout, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
      Finset.sum_sub_distrib]
  have hlsum : ∑ v, lin v = ∑ v, lout v := by
    simp only [hlin, hlout]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun v e => if tail e = v then l e else 0)]
    simp
  have hnetle : net tail head x t ≤ ∑ e, (c e : ℝ) := by
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs <;> linarith [hx0 e, hc e]
  set Rt : V → ℕ := fun v => lin v + if v = s then R else 0 with hRt
  set Rh : V → ℕ := fun v => lout v + if v = t then R else 0 with hRh
  have hRsum : ∑ v, Rt v = ∑ v, Rh v := by
    simp only [hRt, hRh, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      hlsum]
  let u' : E ⊕ V ⊕ V ⊕ Unit → ℕ :=
    Sum.elim (fun e => c e - l e) (Sum.elim Rt (Sum.elim Rh (fun _ => ∑ e, c e)))
  let x' : E ⊕ V ⊕ V ⊕ Unit → ℝ :=
    Sum.elim (fun e => x e - l e)
      (Sum.elim (fun v => (Rt v : ℝ))
        (Sum.elim (fun v => (Rh v : ℝ)) (fun _ => net tail head x t - R)))
  have hx'feas : IsArcFeasible (auxTail tail t) (auxHead head s) (fun e => (u' e : ℝ))
      (.inr false) (.inr true) x' := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (e | v | v | _)
      · simp only [x', Sum.elim_inl]
        linarith [hl e]
      · exact Nat.cast_nonneg _
      · exact Nat.cast_nonneg _
      · simp only [x', Sum.elim_inr]
        linarith
    · rintro (e | v | v | _)
      · simp only [x', u', Sum.elim_inl]
        rw [Nat.cast_sub (hlc e)]
        linarith [hc e]
      · exact le_rfl
      · exact le_rfl
      · simp only [x', u', Sum.elim_inr, Nat.cast_sum]
        linarith
    · rintro (v | b) hv1 hv2
      · rw [mulVec_eq_net, aux_net_inl]
        simp only [x', Sum.elim_inl, Sum.elim_inr, hRt, hRh]
        rw [net_sub, hlnet]
        push_cast
        by_cases hvs : v = s <;> by_cases hvt : v = t
        · subst hvs hvt
          simp at hst ⊢
          linarith
        · subst hvs
          rw [Finset.sum_pair (Ne.symm (Ne.symm hvt))] at hst
          simp [hvt, Ne.symm hvt]
          linarith
        · subst hvt
          simp [hvs, Ne.symm hvs]
          ring
        · simp [hvs, hvt, Ne.symm hvs, Ne.symm hvt, hcons v hvs hvt]
      · cases b
        · exact absurd rfl hv1
        · exact absurd rfl hv2
  obtain ⟨g, hgfeas, hmax, -, -⟩ :=
    Cslib.Algorithms.Lean.Graph.ArcNetworkIntegral.exists_nat_arc_max_flow_min_cut
      (auxTail tail t) (auxHead head s) u' (.inr false) (.inr true) (by simp)
  have hle := hmax x' hx'feas
  rw [mulVec_eq_net, mulVec_eq_net, aux_net_src, aux_net_src, neg_neg, neg_neg] at hle
  have hle' : ∑ v, Rt v ≤ ∑ v, g (.inr (.inl v)) := by
    simp only [x', Sum.elim_inr, Sum.elim_inl] at hle
    exact_mod_cast hle
  have hcapS : ∀ v, g (.inr (.inl v)) ≤ Rt v := fun v => by
    have h := hgfeas.2.1 (.inr (.inl v))
    simp only [u', Sum.elim_inr, Sum.elim_inl] at h
    exact_mod_cast h
  have hcapT : ∀ v, g (.inr (.inr (.inl v))) ≤ Rh v := fun v => by
    have h := hgfeas.2.1 (.inr (.inr (.inl v)))
    simp only [u', Sum.elim_inr, Sum.elim_inl] at h
    exact_mod_cast h
  have hsatS : ∀ v, g (.inr (.inl v)) = Rt v := fun v =>
    (Finset.sum_eq_sum_iff_of_le (fun v _ => hcapS v)).mp
      (le_antisymm (Finset.sum_le_sum fun v _ => hcapS v) hle') v (Finset.mem_univ v)
  have hgcons : ∀ v, net (auxTail tail t) (auxHead head s) (fun e => (g e : ℝ)) (.inl v) = 0 :=
    fun v => by
      rw [← mulVec_eq_net]
      exact hgfeas.2.2 (.inl v) (by simp) (by simp)
  have htot := net_sum (auxTail tail t) (auxHead head s) (fun e => (g e : ℝ))
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun v _ => hgcons v), Fintype.sum_bool,
    aux_net_src, aux_net_snk, zero_add] at htot
  have hsumT : ∑ v, g (.inr (.inr (.inl v))) = ∑ v, Rh v := by
    rw [← hRsum, ← Finset.sum_congr rfl fun v _ => hsatS v]
    have h : (∑ v, (g (.inr (.inr (.inl v))) : ℝ)) = ∑ v, (g (.inr (.inl v)) : ℝ) := by linarith
    exact_mod_cast h
  have hsatT : ∀ v, g (.inr (.inr (.inl v))) = Rh v := fun v =>
    (Finset.sum_eq_sum_iff_of_le (fun v _ => hcapT v)).mp hsumT v (Finset.mem_univ v)
  have hgE : ∀ e, g (.inl e) ≤ c e - l e := fun e => by
    have h := hgfeas.2.1 (.inl e)
    simp only [u', Sum.elim_inl] at h
    exact_mod_cast h
  set a : ℝ := (g (.inr (.inr (.inr ()))) : ℝ) with ha
  have hy : ∀ v, net tail head (fun e => ((g (.inl e) + l e : ℕ) : ℝ)) v =
      (if t = v then (R : ℝ) + a else 0) - (if s = v then (R : ℝ) + a else 0) := by
    intro v
    have h0 := hgcons v
    rw [aux_net_inl, hsatS, hsatT] at h0
    simp only [Nat.cast_add]
    rw [net_add, hlnet]
    simp only [hRt, hRh, Nat.cast_add, Nat.cast_ite, Nat.cast_zero] at h0
    by_cases hvs : s = v <;> by_cases hvt : t = v <;>
      simp only [hvs, hvt, ite_true, ite_false, eq_comm] at h0 ⊢ <;> linarith
  refine ⟨fun e => g (.inl e) + l e, fun e => Nat.le_add_left _ _, fun e => ?_,
    fun v hvs hvt => ?_, ?_⟩
  · have := hgE e
    have := hlc e
    beta_reduce
    omega
  · rw [hy]
    simp [Ne.symm hvs, Ne.symm hvt]
  · rw [hy]
    by_cases hts : s = t
    · subst hts
      simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.sum_singleton] at hst
      rw [sub_self]
      linarith
    · simp only [ite_true, hts, ite_false, sub_zero]
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      linarith

private theorem lowerBound_comm (i : UndirectedFlowWithLowerBoundsInstance) (u v : ℕ) :
    lowerBound i v u = lowerBound i u v := by
  simp only [lowerBound, edgeRecord, or_comm]

private theorem net_prod {n : ℕ} (g : Fin n → Fin n → ℝ) (v : Fin n) :
    net Prod.fst Prod.snd (fun p : Fin n × Fin n => g p.1 p.2) v =
      (∑ u, g u v) - ∑ w, g v w := by
  rw [net, Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp

/-- A feasible real flow can be rounded to a feasible natural flow. -/
private theorem feasible_of_nonIntegral (i : UndirectedFlowWithLowerBoundsInstance)
    (h : NonIntegralFeasible i) : UndirectedFlowWithLowerBoundsFeasible i := by
  classical
  obtain ⟨hs, ht, f, ⟨hnn, hcap, hcons⟩, hadj, hR⟩ := h
  let D : Fin i.1 → Fin i.1 → Prop := fun u v =>
    f u v ≠ 0 ∨ (f v u = 0 ∧ u < v ∧ (Graph i).Adj u v)
  have hD0 : ∀ u v, ¬D u v → f u v = 0 := fun u v h => by
    by_contra h'
    exact h (Or.inl h')
  have hDrev : ∀ u v, (Graph i).Adj u v → D u v → f v u = 0 := by
    intro u v huv hd
    rcases hd with hd | hd
    · exact ((hadj u v huv).1.resolve_left hd)
    · exact hd.1
  have hDnot : ∀ u v, (Graph i).Adj u v → D u v → ¬D v u := by
    intro u v huv hd hd'
    have h1 := hDrev u v huv hd
    have h2 := hDrev v u huv.symm hd'
    rcases hd with hd | hd
    · exact hd h2
    · rcases hd' with hd' | hd'
      · exact hd' hd.1
      · exact lt_asymm hd.2.1 hd'.2.1
  have hDor : ∀ u v, (Graph i).Adj u v → D u v ∨ D v u := by
    intro u v huv
    by_contra hcon
    simp only [D, not_or, not_and, ne_eq, not_not] at hcon
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcon
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact h2 h3 hlt huv
    · exact huv.ne heq
    · exact h4 h1 hgt huv.symm
  let lo : Fin i.1 × Fin i.1 → ℕ := fun p =>
    if D p.1 p.2 ∧ (Graph i).Adj p.1 p.2 then lowerBound i p.1 p.2 else 0
  let up : Fin i.1 × Fin i.1 → ℕ := fun p => if D p.1 p.2 then capacity i p.1 p.2 else 0
  obtain ⟨y, hylo, hyup, hycons, hyR⟩ :=
    exists_nat_lower Prod.fst Prod.snd lo up ⟨i.2.2.1, hs⟩ ⟨i.2.2.2.1, ht⟩ i.2.2.2.2
      (fun p => f p.1 p.2)
      (by
        rintro ⟨u, v⟩
        simp only [lo]
        split_ifs with hd
        · have h1 := hDrev u v hd.2 hd.1
          have h2 := (hadj u v hd.2).2
          rwa [h1, max_eq_left (hnn u v)] at h2
        · exact_mod_cast hnn u v)
      (by
        rintro ⟨u, v⟩
        simp only [up]
        split_ifs with hd
        · exact hcap u v
        · rw [hD0 u v hd, Nat.cast_zero])
      (by
        intro v hvs hvt
        rw [net_prod (fun u w => f u w), hcons v hvs hvt, sub_self])
      (by rwa [net_prod (fun u w => f u w)])
  have hyup' : ∀ u v, ¬D u v → y (u, v) = 0 := by
    intro u v hd
    have := hyup (u, v)
    simp only [up, hd, ite_false] at this
    omega
  refine ⟨hs, ht, fun u v => y (u, v), ⟨fun u v => Nat.cast_nonneg _, fun u v => ?_,
    fun v hvs hvt => ?_⟩, fun u v huv => ⟨?_, ?_⟩, ?_⟩
  · have := hyup (u, v)
    simp only [up] at this
    beta_reduce
    split_ifs at this <;> exact_mod_cast (by omega : y (u, v) ≤ capacity i u v)
  · have := hycons v hvs hvt
    rw [net_prod (fun u w => (y (u, w) : ℝ)), sub_eq_zero] at this
    exact this
  · by_cases hd : D u v
    · exact Or.inr (hyup' v u (hDnot u v huv hd))
    · exact Or.inl (hyup' u v hd)
  · rcases hDor u v huv with hd | hd
    · have := hylo (u, v)
      simp only [lo, hd, huv, and_self, ite_true] at this
      exact this.trans (le_max_left _ _)
    · have := hylo (v, u)
      simp only [lo, hd, huv.symm, and_self, ite_true, lowerBound_comm] at this
      exact this.trans (le_max_right _ _)
  · rwa [net_prod (fun u w => (y (u, w) : ℝ))] at hyR

private theorem nonIntegral_of_feasible (i : UndirectedFlowWithLowerBoundsInstance)
    (h : UndirectedFlowWithLowerBoundsFeasible i) : NonIntegralFeasible i := by
  obtain ⟨hs, ht, f, hfeas, hadj, hR⟩ := h
  refine ⟨hs, ht, fun u v => (f u v : ℝ), hfeas, fun u v huv => ⟨?_, ?_⟩, hR⟩
  · rcases (hadj u v huv).1 with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  · beta_reduce
    exact_mod_cast (hadj u v huv).2

private theorem nonIntegralDec_eq : nonIntegralDec = undirectedFlowWithLowerBoundsDec := by
  funext x
  unfold nonIntegralDec undirectedFlowWithLowerBoundsDec
  cases MetaMathlibExt.BitstringEncoding.bitDecode
      (α := UndirectedFlowWithLowerBoundsInstance) x with
  | none => rfl
  | some i =>
    exact decide_eq_decide.mpr
      (Iff.rfl.and ⟨feasible_of_nonIntegral i, nonIntegral_of_feasible i⟩)

end Helpers

/-- **UNDIRECTED FLOW WITH LOWER BOUNDS belongs to NP when non-integral flows are allowed.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem undirectedFlowWithLowerBoundsNonIntegral_mem_NP :
    nonIntegralDec ∈ Cslib.Complexity.NP := by
  rw [nonIntegralDec_eq]
  exact undirectedFlowWithLowerBounds_mem_NP

end MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsNonIntegral
