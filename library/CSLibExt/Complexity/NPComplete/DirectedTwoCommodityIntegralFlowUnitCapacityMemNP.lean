/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Unit-capacity directed two-commodity integral flow belongs to NP

A certificate is a pair of lists of arc records. Each list selects, by endpoints, the arcs
carrying a unit of one commodity. The verifier runs on the decoded instance and certificate. It
checks that the instance is well-formed and that no arc is selected by both lists. It counts
selected **input** arcs, so redundant certificate records cannot increase the flow. Away
from the commodity's two terminals it checks conservation, but only at endpoints of arcs: the
binary vertex count need not be polynomial in the input length. For the sink it compares the
demand with the truncated difference of incoming and outgoing units, which suffices because both
demands of a well-formed instance are positive.

A well-formed feasible instance whose encoding has length `ℓ` has an accepted certificate whose
encoding has length at most `3 * ℓ + 1`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacity

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Inst := DirectedTwoCommodityIntegralFlowInstance
private abbrev Edge := ℕ × ℕ
private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Cert := List Triple × List Triple

private abbrev ends (a : Triple) : Edge := (a.1, a.2.1)

/-! ### Flow as counts of marked arcs -/

private def marked (E C : List Edge) (u v : ℕ) : ℕ :=
  if (u, v) ∈ E ∧ (u, v) ∈ C then 1 else 0

private def flow (i : Inst) (C : List Edge) (u v : Fin i.1) : ℕ :=
  marked (arcs i) C u v

private def degree (E C : List Edge) (coord : Edge → ℕ) (v : ℕ) :=
  E.countP fun e => decide (coord e = v ∧ e ∈ C)

private def balanced (E C : List Edge) (st : Triple) (v : ℕ) : Prop :=
  v = st.1 ∨ v = st.2.1 ∨ degree E C Prod.snd v = degree E C Prod.fst v

private def passes (E C : List Edge) (st : Triple) : Prop :=
  (∀ e ∈ E, balanced E C st e.1 ∧ balanced E C st e.2) ∧
    st.2.2 ≤ degree E C Prod.snd st.2.1 - degree E C Prod.fst st.2.1

private theorem cap_eq {i : Inst} (hw : UnitWellFormed i) (u v : ℕ) :
    capacity i u v = if (u, v) ∈ arcs i then 1 else 0 := by
  unfold capacity
  cases h : i.2.1.find? (fun a => decide (a.1 = u ∧ a.2.1 = v)) with
  | none =>
    have hn : (u, v) ∉ arcs i := by
      intro hm
      obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
      exact List.find?_eq_none.mp h a ha (decide_eq_true (Prod.mk.inj he))
    simp [hn]
  | some a =>
    have ha := List.mem_of_find?_eq_some h
    have he := List.find?_some h
    simp only [decide_eq_true_eq] at he
    have hm : (u, v) ∈ arcs i := List.mem_map.mpr ⟨a, ha, Prod.ext he.1 he.2⟩
    simp [hm, hw.2.1 a ha]

-- For a fixed vertex, the other endpoint indexes the incident arcs injectively.
private theorem count_incident {n : ℕ} (key : ℕ → Edge) (idx : Edge → ℕ)
    (hk : ∀ u, idx (key u) = u) (p : Edge → Bool) (E : List Edge) (hd : E.Nodup)
    (hr : ∀ e ∈ E, p e → idx e < n ∧ key (idx e) = e) :
    E.countP p = ∑ u : Fin n, if key u ∈ E ∧ p (key u) then 1 else 0 := by
  induction E with
  | nil => simp
  | cons a E ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    rw [List.countP_cons, ih ht (fun e he => hr e (List.mem_cons_of_mem _ he))]
    by_cases hp : p a
    · obtain ⟨hb, he⟩ := hr a (by simp) hp
      let j : Fin n := ⟨idx a, hb⟩
      have one : (1 : ℕ) = ∑ u : Fin n, if u = j then 1 else 0 := by simp
      rw [ite_eq_left hp, one, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = j
      · subst u; simp [j, he, ha, hp]
      · have hne : key u ≠ a := fun h => hu (Fin.ext ((hk u).symm.trans (congrArg idx h)))
        simp [hu, hne]
    · rw [ite_eq_right hp, Nat.add_zero]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : key u = a <;> simp [hu, hp]

private theorem degrees {i : Inst} (hw : UnitWellFormed i) (C : List Edge) (v : Fin i.1) :
    (∑ u, (flow i C u v : ℝ)) = degree (arcs i) C Prod.snd v ∧
    (∑ u, (flow i C v u : ℝ)) = degree (arcs i) C Prod.fst v := by
  have hd := hw.1.1.1
  have hr := hw.1.1.2
  constructor
  · unfold degree
    rw [count_incident (n := i.1) (fun u => (u, v)) Prod.fst (fun _ => rfl) _ _ hd
      (fun e he hp => ⟨(hr e he).1, Prod.ext rfl (of_decide_eq_true hp).1.symm⟩)]
    simp [flow, marked]
  · unfold degree
    rw [count_incident (n := i.1) (fun u => (v, u)) Prod.snd (fun _ => rfl) _ _ hd
      (fun e he hp => ⟨(hr e he).2.1, Prod.ext (of_decide_eq_true hp).1.symm rfl⟩)]
    simp [flow, marked]

private theorem passes_iff {i : Inst} (hw : UnitWellFormed i) (C : List Edge) (st : Triple)
    (hs : st.1 < i.1) (ht : st.2.1 < i.1) (hp : 0 < st.2.2) :
    passes (arcs i) C st ↔ CommodityFlow i st (flow i C) := by
  have sink : ((st.2.2 : ℝ) ≤ (∑ u, (flow i C u ⟨st.2.1, ht⟩ : ℝ)) -
      ∑ u, (flow i C ⟨st.2.1, ht⟩ u : ℝ)) ↔
      st.2.2 ≤ degree (arcs i) C Prod.snd st.2.1 - degree (arcs i) C Prod.fst st.2.1 := by
    rw [(degrees hw C _).1, (degrees hw C _).2, le_sub_iff_add_le]
    norm_cast
    dsimp only
    omega
  constructor
  · rintro ⟨hc, hq⟩
    refine ⟨hs, ht, ⟨fun _ _ => by positivity, ?_, ?_⟩, sink.mpr hq⟩
    · intro u v
      dsimp only
      rw [cap_eq hw]
      unfold flow marked
      split_ifs <;> norm_num
      tauto
    · intro v hvs hvt
      have hb : balanced (arcs i) C st v := by
        by_cases h : ∃ e ∈ arcs i, e.1 = v ∨ e.2 = v
        · obtain ⟨e, he, heq | heq⟩ := h
          · exact heq ▸ (hc e he).1
          · exact heq ▸ (hc e he).2
        · push Not at h
          refine Or.inr (Or.inr ?_)
          unfold degree
          rw [List.countP_eq_zero.mpr (fun e he h' => (h e he).2 (of_decide_eq_true h').1),
            List.countP_eq_zero.mpr (fun e he h' => (h e he).1 (of_decide_eq_true h').1)]
      rw [(degrees hw C v).1, (degrees hw C v).2]
      exact congrArg Nat.cast ((hb.resolve_left (fun h => hvs (Fin.ext h))).resolve_left
        (fun h => hvt (Fin.ext h)))
  · rintro ⟨_, _, ⟨_, _, hc⟩, hq⟩
    have hb (v : ℕ) (hv : v < i.1) : balanced (arcs i) C st v := by
      by_cases h : v = st.1
      · exact .inl h
      by_cases h' : v = st.2.1
      · exact .inr (.inl h')
      have he := hc ⟨v, hv⟩ (fun e => h (congrArg Fin.val e)) (fun e => h' (congrArg Fin.val e))
      rw [(degrees hw C _).1, (degrees hw C _).2] at he
      exact .inr (.inr (Nat.cast_injective (R := ℝ) he))
    exact ⟨fun e he => ⟨hb _ (hw.1.1.2 e he).1, hb _ (hw.1.1.2 e he).2.1⟩, sink.mp hq⟩

private def check (i : Inst) (c : Cert) : Prop :=
  UnitWellFormed i ∧
  (∀ e ∈ arcs i, ¬(e ∈ c.1.map ends ∧ e ∈ c.2.map ends)) ∧
  passes (arcs i) (c.1.map ends) i.2.2.1 ∧ passes (arcs i) (c.2.map ends) i.2.2.2

private theorem check_iff {i : Inst} (hw : UnitWellFormed i) (c : Cert) :
    check i c ↔ (∀ u v, flow i (c.1.map ends) u v + flow i (c.2.map ends) u v ≤ capacity i u v) ∧
      CommodityFlow i i.2.2.1 (flow i (c.1.map ends)) ∧
      CommodityFlow i i.2.2.2 (flow i (c.2.map ends)) := by
  obtain ⟨hs, ht, hp⟩ := hw.1.2.2.1
  obtain ⟨hs', ht', hp'⟩ := hw.1.2.2.2
  rw [check, and_iff_right hw, passes_iff hw _ _ hs ht hp, passes_iff hw _ _ hs' ht' hp']
  refine and_congr_left' ⟨?_, ?_⟩
  · intro h u v
    rw [cap_eq hw]
    unfold flow marked
    by_cases he : (u.val, v.val) ∈ arcs i
    · have := h _ he
      simp only [he, true_and, ite_true]
      split_ifs <;> first | decide | tauto
    · simp [he]
  · rintro h e he ⟨h₁, h₂⟩
    have hl := h ⟨e.1, (hw.1.1.2 e he).1⟩ ⟨e.2, (hw.1.1.2 e he).2.1⟩
    simp [flow, marked, cap_eq hw, he, h₁, h₂] at hl

private def used {i : Inst} (f : Fin i.1 → Fin i.1 → ℕ) (a : Triple) : Bool :=
  if hu : a.1 < i.1 then
    if hv : a.2.1 < i.1 then decide (f ⟨a.1, hu⟩ ⟨a.2.1, hv⟩ = 1) else false
  else false

private theorem recover {i : Inst} (hw : UnitWellFormed i) (f : Fin i.1 → Fin i.1 → ℕ)
    (hf : ∀ u v, f u v ≤ capacity i u v) :
    flow i ((i.2.1.filter (used (i := i) f)).map ends) = f := by
  funext u v
  have h := hf u v
  rw [cap_eq hw] at h
  unfold flow marked
  by_cases he : (u.val, v.val) ∈ arcs i
  · rw [ite_eq_left he] at h
    have hm : (u.val, v.val) ∈ (i.2.1.filter (used (i := i) f)).map ends ↔ f u v = 1 := by
      constructor
      · intro ha
        obtain ⟨⟨x, y, z⟩, ha, hxy⟩ := List.mem_map.mp ha
        simp only [ends, Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        simpa [used, u.isLt, v.isLt] using (List.mem_filter.mp ha).2
      · intro h1
        obtain ⟨⟨x, y, z⟩, ha, hxy⟩ := List.mem_map.mp he
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨ha, by simp [used, h1]⟩, rfl⟩
    simp only [hm, he, true_and]
    split <;> omega
  · simp only [he, false_and, ite_false] at h ⊢
    omega

private theorem complete {i : Inst} (hw : UnitWellFormed i)
    (h : DirectedTwoCommodityIntegralFlowFeasible i) :
    ∃ c : Cert, check i c ∧ (bitEncode c).length ≤ 3 * (bitEncode i).length + 1 := by
  obtain ⟨f, g, hcap, hf, hg⟩ := h
  refine ⟨(i.2.1.filter (used f), i.2.1.filter (used g)), (check_iff hw _).mpr ?_, ?_⟩
  · dsimp only
    rw [recover hw f fun u v => (Nat.le_add_right _ _).trans (hcap u v),
      recover hw g fun u v => (Nat.le_add_left _ _).trans (hcap u v)]
    exact ⟨hcap, hf, hg⟩
  · have hu := length_bitEncode_sublist (l₂ := i.2.1) (List.filter_sublist (p := used f))
    have hv := length_bitEncode_sublist (l₂ := i.2.1) (List.filter_sublist (p := used g))
    simp only [length_bitEncode_prod]
    omega

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le

/-- **DIRECTED TWO-COMMODITY INTEGRAL FLOW belongs to NP when every capacity is `1` and `R₁ =
1`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem directedTwoCommodityIntegralFlowUnitCapacity_mem_NP :
    unitCapacityDec ∈ Cslib.Complexity.NP := by
  classical
  have test : PolyRaw fun z : Inst × Cert => decide (check z.1 z.2) := by
    simp only [check, passes, balanced, degree, UnitWellFormed, WellFormed, arcs,
      List.countP_eq_length_filter, ← List.dedup_eq_self, ↓List.decide_forall_mem,
      Bool.decide_and, Bool.decide_or, decide_not, ne_eq]
    fun_prop
  have c := polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
    polyCanonical_nat)
  have d := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (P := fun i => UnitWellFormed i ∧ DirectedTwoCommodityIntegralFlowFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list c)
      (polyCanonical_prod c c)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list d)
      (polyDecodable_prod d d)))
    (polyCanonical_prod (polyCanonical_list c) (polyCanonical_list c))
    (polyDecodable_prod (polyDecodable_list d) (polyDecodable_list d)) (fun x => ?_) test
    (fun i c h => ?_) (Polynomial.C 3 * Polynomial.X + 1) (fun i hi => ?_)
  · unfold unitCapacityDec
    cases bitDecode (α := Inst) x <;> simp
  · have h := of_decide_eq_true h
    exact ⟨h.1, _, _, (check_iff h.1 c).mp h⟩
  · obtain ⟨c, hc, hl⟩ := complete hi.1 hi.2
    exact ⟨c, decide_eq_true hc, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowUnitCapacity
