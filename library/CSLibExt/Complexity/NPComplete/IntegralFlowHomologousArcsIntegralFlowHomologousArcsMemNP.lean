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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# INTEGRAL FLOW WITH HOMOLOGOUS ARCS belongs to NP

A certificate for an instance is a list of natural numbers. Its entries are paired in order with
the arcs `(u, v)` of the instance, each entry as the flow on its arc; an arc without an entry
carries no flow, and entries beyond the last arc are ignored. The check asks that the instance is
well formed, that no arc with an entry carries more than its capacity, that the two arcs of every
homologous pair carry equal flows, that the flow is conserved at every endpoint, other than the
source and the sink, of an arc with an entry, and that the net flow into the sink is at least the
requirement.

* `check_sound`: an instance with a passing certificate is well formed and has a flow that meets
  the four conditions of the problem.
* `check_complete`: a well-formed instance `i` with such a flow has a passing certificate, the list
  of the flows on its arcs, whose encoding has at most `|e(i)| (2 |e(i)| + 1)` bits, where `e(i)`
  is the encoding of `i`.
* `integralFlowHomologousArcs_mem_NP`: INTEGRAL FLOW WITH HOMOLOGOUS ARCS belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs

section Helpers

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := IntegralFlowHomologousArcsInstance

/-- The sum of the numbers `f` over the entries `((u, v), f)` of `l` with `side (u, v) = k`. When
`l` lists flows on arcs, this is the flow on the arc `k` if `side` is the identity, the flow out of
the vertex `k` if `side` is the first component, and the flow into `k` if it is the second. -/
private def load {K : Type} [DecidableEq K] (side : ℕ × ℕ → K) (l : List ((ℕ × ℕ) × ℕ)) (k : K) :
    ℕ :=
  (l.map fun b => if side b.1 = k then b.2 else 0).sum

/-- The check of a list `l` of entries `((u, v), f)`, each a flow `f` on the arc `(u, v)`, against a
decoded instance `i`: `i` is well formed; the flow on the arc of every entry is at most its
capacity; homologous arcs carry equal flows; the flow is conserved at every endpoint of an entry
other than the source and the sink; and the net flow into the sink is at least the requirement. -/
private def check (i : Inst) (l : List ((ℕ × ℕ) × ℕ)) : Bool :=
  @decide (WellFormed i) (by unfold WellFormed; infer_instance) &&
    l.all (fun b => decide (load id l b.1 ≤ capacity i b.1.1 b.1.2)) &&
    i.2.2.2.2.2.all (fun h => decide (load id l h.1 = load id l h.2)) &&
    (l.map (fun b => b.1.1) ++ l.map fun b => b.1.2).all (fun v => decide (v = i.2.2.1) ||
      (decide (v = i.2.2.2.1) || decide (load Prod.snd l v = load Prod.fst l v))) &&
    decide (i.2.2.2.2.1 + load Prod.fst l i.2.2.2.1 ≤ load Prod.snd l i.2.2.2.1)

private theorem load_eq_zero {K : Type} [DecidableEq K] {side : ℕ × ℕ → K}
    {l : List ((ℕ × ℕ) × ℕ)} {k : K} (h : ∀ b ∈ l, side b.1 ≠ k) : load side l k = 0 :=
  List.sum_eq_zero_iff.2 fun x hx => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact ite_eq_right (h b hb)

/-- When every arc of `l` has both endpoints below `n`, the flows into and out of a vertex `v` are
the sums of the flows on the pairs `(u, v)` and `(v, u)`, respectively, over all `u` below `n`. -/
private theorem sum_load {n : ℕ} {l : List ((ℕ × ℕ) × ℕ)} (h : ∀ b ∈ l, b.1.1 < n ∧ b.1.2 < n)
    (v : ℕ) : ∑ u : Fin n, load id l (u, v) = load Prod.snd l v ∧
      ∑ u : Fin n, load id l (v, u) = load Prod.fst l v := by
  induction l with
  | nil => simp [load]
  | cons b l ih =>
    obtain ⟨⟨h₁, h₂⟩, hl⟩ := List.forall_mem_cons.1 h
    have e₁ (u : Fin n) : b.1 = (u.val, v) ↔ u = ⟨b.1.1, h₁⟩ ∧ b.1.2 = v := by
      simp [Prod.ext_iff, Fin.ext_iff, eq_comm]
    have e₂ (u : Fin n) : b.1 = (v, u.val) ↔ u = ⟨b.1.2, h₂⟩ ∧ b.1.1 = v := by
      simp [Prod.ext_iff, Fin.ext_iff, eq_comm, and_comm]
    simp only [load, List.map_cons, List.sum_cons, Finset.sum_add_distrib, id] at ih ⊢
    simp [ih hl, e₁, e₂, ite_and]

private theorem check_iff {i : Inst} {l : List ((ℕ × ℕ) × ℕ)} : check i l = true ↔
    WellFormed i ∧ (∀ b ∈ l, load id l b.1 ≤ capacity i b.1.1 b.1.2) ∧
      (∀ h ∈ i.2.2.2.2.2, load id l h.1 = load id l h.2) ∧
      (∀ v ∈ l.map (fun b => b.1.1) ++ l.map (fun b => b.1.2), v ≠ i.2.2.1 → v ≠ i.2.2.2.1 →
        load Prod.snd l v = load Prod.fst l v) ∧
      i.2.2.2.2.1 + load Prod.fst l i.2.2.2.1 ≤ load Prod.snd l i.2.2.2.1 := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc, or_iff_not_imp_left, ne_eq]

/-- **Soundness.** If a list of entries on arcs of an instance passes the check, then the instance
is well formed and feasible. The proof takes the sum of the entries on each pair of vertices as the
flow there. -/
private theorem check_sound {i : Inst} {l : List ((ℕ × ℕ) × ℕ)} (hl : ∀ b ∈ l, b.1 ∈ arcs i)
    (h : check i l = true) : WellFormed i ∧ IntegralFlowHomologousArcsFeasible i := by
  obtain ⟨hw, hc, hh, hv, ht⟩ := check_iff.1 h
  have hs := sum_load fun b hb => ⟨(hw.1.2 _ (hl b hb)).1, (hw.1.2 _ (hl b hb)).2.1⟩
  refine ⟨hw, hw.2.2.1, hw.2.2.2.1, fun u v => load id l (u, v),
    ⟨fun _ _ => Nat.cast_nonneg _, fun u v => Nat.cast_le.2 ?_, fun v h₁ h₂ => ?_⟩,
    fun p hp u v u' v' e e' => ?_, ?_⟩
  · by_cases hm : ∃ b ∈ l, b.1 = (u.val, v.val)
    · obtain ⟨b, hb, e⟩ := hm
      simpa [e] using hc b hb
    · exact (load_eq_zero fun b hb e => hm ⟨b, hb, e⟩).trans_le (Nat.zero_le _)
  · rw [← Nat.cast_sum, ← Nat.cast_sum, (hs v).1, (hs v).2]
    by_cases hm : v.val ∈ l.map (fun b => b.1.1) ++ l.map fun b => b.1.2
    · rw [hv _ hm (fun e => h₁ (Fin.ext e)) fun e => h₂ (Fin.ext e)]
    · simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at hm
      rw [load_eq_zero hm.1, load_eq_zero hm.2]
  · simpa [e, e'] using hh p hp
  · rw [le_sub_iff_add_le, ← Nat.cast_sum, ← Nat.cast_sum, (hs _).1, (hs _).2]
    exact_mod_cast ht

/-- **Completeness.** A well-formed, feasible instance `i` has a list of natural numbers that passes
the check when paired with the arcs of `i` in order and whose encoding has at most
`|e(i)| (2 |e(i)| + 1)` bits, where `e(i)` is the encoding of `i`. -/
private theorem check_complete {i : Inst} (hw : WellFormed i)
    (hf : IntegralFlowHomologousArcsFeasible i) : ∃ w : List ℕ,
      check i ((arcs i).zip w) = true ∧
        (bitEncode w).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨_, _, f, ⟨-, hcap, hcons⟩, hh, hR⟩ := hf
  let g (e : ℕ × ℕ) := if h : e.1 < i.1 ∧ e.2 < i.1 then f ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ else 0
  have hg (e : ℕ × ℕ) : g e ≤ capacity i e.1 e.2 := by
    unfold g
    split
    · exact Nat.cast_le.1 (hcap _ _)
    · exact Nat.zero_le _
  have hz : (arcs i).zip ((arcs i).map g) = (arcs i).map fun e => (e, g e) := by
    simpa using List.zip_map' (f := id) (g := g) (l := arcs i)
  have hv (e : ℕ × ℕ) : load id ((arcs i).map fun e => (e, g e)) e = g e := by
    by_cases he : e ∈ arcs i
    · rw [load, List.map_map]
      refine (List.sum_map_eq_nsmul_single e _ fun e' h _ => ite_eq_right h).trans ?_
      simp [List.count_eq_one_of_mem hw.1.1 he]
    · rw [load_eq_zero fun b hb e' => he (by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        exact e' ▸ ha)]
      refine (Nat.eq_zero_of_le_zero ((hg e).trans_eq ?_)).symm
      rw [capacity, List.find?_eq_none.2 fun a ha h => he ?_]
      · rfl
      · exact List.mem_map.2 ⟨a, ha, Prod.ext (of_decide_eq_true h).1 (of_decide_eq_true h).2⟩
  have hs := sum_load (n := i.1) (l := (arcs i).map fun e => (e, g e))
    (List.forall_mem_map.2 fun e he => ⟨(hw.1.2 e he).1, (hw.1.2 e he).2.1⟩)
  have hgf (u v : Fin i.1) : g (u, v) = f u v := by simp [g]
  refine ⟨(arcs i).map g, hz ▸ check_iff.2 ⟨hw, fun b _ => (hv b.1).trans_le (hg b.1),
    fun p hp => ?_, fun v hm h₁ h₂ => ?_, ?_⟩, ?_⟩
  · have h₁ := hw.1.2 _ (hw.2.2.2.2.2 p hp).1
    have h₂ := hw.1.2 _ (hw.2.2.2.2.2 p hp).2
    simpa [hv, g, h₁, h₂] using hh p hp ⟨_, h₁.1⟩ ⟨_, h₁.2.1⟩ ⟨_, h₂.1⟩ ⟨_, h₂.2.1⟩ rfl rfl
  · have hn : v < i.1 := by
      simp only [List.map_map, List.mem_append, List.mem_map] at hm
      obtain ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ := hm
      · exact (hw.1.2 e he).1
      · exact (hw.1.2 e he).2.1
    have h := hcons ⟨v, hn⟩ (fun e => h₁ (congrArg Fin.val e)) fun e => h₂ (congrArg Fin.val e)
    dsimp only at h
    rw [← (hs v).1, ← (hs v).2]
    simp only [hv, hgf _ ⟨v, hn⟩, hgf ⟨v, hn⟩]
    exact_mod_cast h
  · rw [← (hs _).1, ← (hs _).2]
    simp only [hv, hgf _ ⟨_, hw.2.2.2.1⟩, hgf ⟨_, hw.2.2.2.1⟩]
    rw [le_sub_iff_add_le] at hR
    exact_mod_cast hR
  · refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun y hy => ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
      refine (PolyRaw.length_encode_nat_mono (hg e)).trans ?_
      unfold capacity
      cases h : i.2.1.find? fun a => a.1 = e.1 ∧ a.2.1 = e.2 with
      | none => exact Nat.zero_le _
      | some a =>
        exact (PolyRaw.length_encode_snd_le a.2).trans <| (PolyRaw.length_encode_snd_le a).trans <|
          (PolyRaw.length_encode_mem_le (List.mem_of_find?_eq_some h)).trans <|
          (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
    · rw [List.length_map, arcs, List.length_map]
      exact (PolyRaw.length_le_encode_list _).trans <|
        (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)

/-- The capacity from `u` to `v` is the capacity in the first of the arc records that a filter keeps
for these endpoints, or `0` when it keeps none. -/
private theorem capacity_eq (i : Inst) (u v : ℕ) : capacity i u v =
    ((i.2.1.filter fun a => decide (a.1 = u) && decide (a.2.1 = v)).headD (0, 0, 0)).2.2 := by
  rw [List.headD_eq_head?_getD, List.head?_filter, capacity]
  simp only [Bool.decide_and]
  cases i.2.1.find? _ <;> rfl

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check :
    PolyRaw fun z : Inst × List ((ℕ × ℕ) × ℕ) => check z.1 z.2 := by
  unfold check load
  simp only [WellFormed, arcs, capacity_eq, ← List.dedup_eq_self, List.decide_forall_mem,
    Bool.decide_and, ne_eq, decide_not, id]
  fun_prop

private theorem memNP : integralFlowHomologousArcsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  have hz : PolyRaw fun z : Inst × List ℕ => (z.1, (arcs z.1).zip z.2) := by
    unfold arcs
    exact .pair (by fun_prop) ((PolyRaw.pair (by fun_prop) (by fun_prop)).comp PolyRaw.zip)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cp))
      (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn
        (polyCanonical_list (polyCanonical_prod cp cp)))))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dp))
      (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn
        (polyDecodable_list (polyDecodable_prod dp dp)))))))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ IntegralFlowHomologousArcsFeasible i) (fun x => ?_)
    (hz.comp polyRaw_check) (fun i _ h => check_sound (fun _ hb => (List.of_mem_zip hb).1) h)
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i hi => ?_
  · cases hx : bitDecode (α := Inst) x <;> simp [integralFlowHomologousArcsDec, hx]
  · simpa using check_complete hi.1 hi.2

end Helpers

/-- **INTEGRAL FLOW WITH HOMOLOGOUS ARCS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem integralFlowHomologousArcs_mem_NP :
    integralFlowHomologousArcsDec ∈ Cslib.Complexity.NP
    := memNP

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowHomologousArcs
