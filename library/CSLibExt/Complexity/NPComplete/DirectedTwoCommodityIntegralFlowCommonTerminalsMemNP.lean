/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminalsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Two integral flows with common terminals: membership in NP

The certificate pairs each arc record, in input order, with its two flow values.
The verifier checks the decoded instance for well-formedness and computes the flow totals
from the entries. Since the vertex count is binary, it checks conservation only at listed
endpoints other than the terminals and checks the net inflow at the sink. At an unlisted
vertex both sums are zero.

For a well-formed instance with feasible flows, the certificate constructed from those flows
has encoded length at most twice the length of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open DirectedTwoCommodityIntegralFlow (arcs capacity CommodityFlow)

/-! ### The certificate and the checks on decoded data -/

private abbrev Instance := DirectedTwoCommodityIntegralFlowCommonTerminalsInstance
private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Entry := Triple × ℕ × ℕ

private def key (a : Triple) := (a.1, a.2.1)

private def incoming (f : Entry → ℕ) (v : ℕ) (e : Entry) := if e.1.2.1 = v then f e else 0
private def outgoing (f : Entry → ℕ) (v : ℕ) (e : Entry) := if e.1.1 = v then f e else 0

private def atVertex (E : List Entry) (f : Entry → ℕ) (st : Triple) (v : ℕ) : Prop :=
  v ≠ st.1 → v ≠ st.2.1 → (E.map (incoming f v)).sum = (E.map (outgoing f v)).sum

private def routed (E : List Entry) (f : Entry → ℕ) (st : Triple) : Prop :=
  st.2.2 + (E.map (outgoing f st.2.1)).sum ≤ (E.map (incoming f st.2.1)).sum ∧
    ∀ e ∈ E, atVertex E f st e.1.1 ∧ atVertex E f st e.1.2.1

private def flow₁ (e : Entry) := e.2.1
private def flow₂ (e : Entry) := e.2.2

private def check (i : Instance) (E : List Entry) : Prop :=
  WellFormed i ∧ E.map Prod.fst = i.1.2.1 ∧
  (∀ e ∈ E, flow₁ e + flow₂ e ≤ e.1.2.2) ∧
  routed E flow₁ i.1.2.2.1 ∧ routed E flow₂ i.1.2.2.2 ∧
  ∀ r ∈ i.2, ∀ e ∈ E, key e.1 = key r →
    (r.2.2 = 1 → flow₂ e = 0) ∧ (r.2.2 = 2 → flow₁ e = 0)

/-! ### Polynomial time of the checks -/

private instance instDecidableRouted (E : List Entry) (f : Entry → ℕ) (st : Triple) :
    Decidable (routed E f st) := by
  unfold routed atVertex
  infer_instance

private instance instDecidableCheck (i : Instance) (E : List Entry) : Decidable (check i E) := by
  unfold check WellFormed DirectedTwoCommodityIntegralFlow.WellFormed
  infer_instance

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun z : Instance × List Entry => decide (check z.1 z.2)) := by
  have impl (p q : Prop) [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  have nd (l : List (ℕ × ℕ)) : decide l.Nodup = decide (l.dedup = l) := by
    simp [List.dedup_eq_self]
  unfold instDecidableCheck check WellFormed DirectedTwoCommodityIntegralFlow.WellFormed
  simp only [Bool.decide_and, List.decide_forall_mem, Bool.decide_or, impl, nd]
  simp only [routed, atVertex, Bool.decide_and, List.decide_forall_mem, impl, ne_eq, decide_not]
  unfold arcs incoming outgoing flow₁ flow₂ key
  fun_prop

/-! ### From the sparse certificate to flows on all vertex pairs -/

private theorem cap_on {i : Instance} (hw : WellFormed i) {a : Triple} (ha : a ∈ i.1.2.1) :
    capacity i.1 a.1 a.2.1 = a.2.2 := by
  unfold capacity
  cases h : i.1.2.1.find? (fun b => decide (b.1 = a.1 ∧ b.2.1 = a.2.1)) with
  | none => exact absurd (List.find?_eq_none.mp h a ha) (by simp)
  | some b =>
    have he : key b = key a := by simpa [key] using List.find?_some h
    have hn : (i.1.2.1.map key).Nodup := hw.1.1.1
    rw [List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some h) ha he]
    rfl

private theorem cap_off {i : Instance} {u v : ℕ} (h : (u, v) ∉ arcs i.1) :
    capacity i.1 u v = 0 := by
  have hn : (i.1.2.1.find? fun a => decide (a.1 = u ∧ a.2.1 = v)) = none := by
    apply List.find?_eq_none.mpr
    intro a ha
    simp only [decide_eq_true_eq]
    exact fun he => h (List.mem_map.mpr ⟨a, ha, Prod.ext he.1 he.2⟩)
  rw [capacity, hn]; rfl

private def sparse (E : List Entry) (f : Entry → ℕ) (u v : ℕ) : ℕ :=
  (E.map fun e => if key e.1 = (u, v) then f e else 0).sum

private theorem sparse_off {i : Instance} {E : List Entry} (hE : E.map Prod.fst = i.1.2.1)
    {u v : ℕ} (h : (u, v) ∉ arcs i.1) (f : Entry → ℕ) : sparse E f u v = 0 := by
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
  exact ite_eq_right fun hk => h (List.mem_map.mpr ⟨e.1, hE ▸ List.mem_map_of_mem he, hk⟩)

private theorem sparse_on {i : Instance} {E : List Entry} (hw : WellFormed i)
    (hE : E.map Prod.fst = i.1.2.1) {e : Entry} (he : e ∈ E) (f : Entry → ℕ) :
    sparse E f e.1.1 e.1.2.1 = f e := by
  have nd : (E.map fun b => key b.1).Nodup := by
    change (E.map (key ∘ Prod.fst)).Nodup
    rw [← List.map_map, hE]
    exact hw.1.1.1
  unfold sparse
  rw [List.sum_map_eq_nsmul_single e _ _, List.count_eq_one_of_mem (nd.of_map _) he,
    one_smul]
  · simp [key]
  intro b hb hm
  exact ite_eq_right fun hk => hb (List.inj_on_of_nodup_map nd hm he hk)

private def bounded (E : List Entry) (n : ℕ) := ∀ e ∈ E, e.1.1 < n ∧ e.1.2.1 < n

private theorem bounds {i : Instance} {E : List Entry} (hw : WellFormed i)
    (hE : E.map Prod.fst = i.1.2.1) : bounded E i.1.1 := by
  intro e he
  have hm : e.1 ∈ i.1.2.1 := hE ▸ List.mem_map_of_mem he
  have h := hw.1.1.2 (key e.1) (List.mem_map_of_mem hm)
  exact ⟨h.1, h.2.1⟩

-- The two dense sums reduce to sums in list order. In particular, a vertex omitted
-- by the verifier has both sums zero.
private theorem totals {E : List Entry} {n : ℕ} (hb : bounded E n) (f : Entry → ℕ) (v : Fin n) :
    (∑ u : Fin n, sparse E f u v) = (E.map (incoming f v)).sum ∧
    (∑ u : Fin n, sparse E f v u) = (E.map (outgoing f v)).sum := by
  induction E with
  | nil => simp [sparse]
  | cons e E ih =>
    obtain ⟨hu, hw⟩ := hb e (by simp)
    obtain ⟨hi, ho⟩ := ih fun b hm => hb b (List.mem_cons_of_mem _ hm)
    have hc (u w : ℕ) : sparse (e :: E) f u w =
        (if key e.1 = (u, w) then f e else 0) + sparse E f u w := by simp [sparse]
    have aux (k : ℕ) (hk : k < n) : (∑ u : Fin n, if k = u.val then f e else 0) = f e := by
      simpa only [Fin.ext_iff] using (Finset.sum_ite_eq Finset.univ (⟨k, hk⟩ : Fin n)
        (fun _ => f e)).trans (ite_eq_left (Finset.mem_univ _))
    simp only [hc, Finset.sum_add_distrib, hi, ho, List.map_cons, List.sum_cons,
      Nat.add_right_cancel_iff, key, Prod.mk.injEq]
    constructor
    · by_cases h : e.1.2.1 = v.val <;> simp [h, incoming, aux _ hu]
    · by_cases h : e.1.1 = v.val <;> simp [h, outgoing, aux _ hw]

private theorem routed_sound {i : Instance} {E : List Entry} {f : Entry → ℕ}
    {st : Triple} (hb : bounded E i.1.1) (hs : st.1 < i.1.1) (ht : st.2.1 < i.1.1)
    (hc : ∀ u v : Fin i.1.1, sparse E f u v ≤ capacity i.1 u v) (hr : routed E f st) :
    CommodityFlow i.1 st (fun u v => sparse E f u v) := by
  refine ⟨hs, ht, ⟨fun _ _ => Nat.cast_nonneg _, fun u v => ?_, ?_⟩, ?_⟩
  · exact Nat.cast_le.mpr (hc u v)
  · intro v hvs hvt
    have h : (E.map (incoming f v)).sum = (E.map (outgoing f v)).sum := by
      by_cases hx : ∃ e ∈ E, e.1.1 = v.val ∨ e.1.2.1 = v.val
      · obtain ⟨e, he, hv⟩ := hx
        have hv' : atVertex E f st v := by
          rcases hv with h | h
          · rw [← h]; exact (hr.2 e he).1
          · rw [← h]; exact (hr.2 e he).2
        exact hv' (fun h => hvs (Fin.ext h)) (fun h => hvt (Fin.ext h))
      · push Not at hx
        apply congrArg List.sum
        exact List.map_congr_left fun e he => by simp [incoming, outgoing, (hx e he).1, (hx e he).2]
    rw [← (totals hb f v).1, ← (totals hb f v).2] at h
    dsimp only
    exact_mod_cast h
  · have hv := totals hb f (⟨st.2.1, ht⟩ : Fin i.1.1)
    rw [le_sub_iff_add_le]
    exact_mod_cast (show st.2.2 + (∑ u : Fin i.1.1, sparse E f st.2.1 u) ≤
      ∑ u : Fin i.1.1, sparse E f u st.2.1 by rw [hv.2, hv.1]; exact hr.1)

private theorem entry_of_arc {i : Instance} {E : List Entry} (hE : E.map Prod.fst = i.1.2.1)
    {u v : ℕ} (h : (u, v) ∈ arcs i.1) : ∃ e ∈ E, e.1.1 = u ∧ e.1.2.1 = v := by
  unfold arcs at h
  rw [← hE, List.map_map, List.mem_map] at h
  simpa using h

private theorem sound {i : Instance} {E : List Entry} (h : check i E) :
    WellFormed i ∧ DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible i := by
  obtain ⟨hw, hE, hc, hf, hg, hr⟩ := h
  have hb := bounds hw hE
  have hcap (u v : Fin i.1.1) :
      sparse E flow₁ u v + sparse E flow₂ u v ≤ capacity i.1 u v := by
    by_cases ha : (u.val, v.val) ∈ arcs i.1
    · obtain ⟨e, he, hu, hv⟩ := entry_of_arc (i := i) hE ha
      have hm : e.1 ∈ i.1.2.1 := hE ▸ List.mem_map_of_mem he
      rw [← hu, ← hv, sparse_on hw hE he, sparse_on hw hE he, cap_on hw hm]
      exact hc e he
    · rw [sparse_off (i := i) hE ha, sparse_off (i := i) hE ha]; exact Nat.zero_le _
  have h₁ := hw.1.2.2.1
  have h₂ := hw.1.2.2.2
  refine ⟨hw, fun u v => sparse E flow₁ u v, fun u v => sparse E flow₂ u v, hcap,
    routed_sound (i := i) hb h₁.1 h₁.2.1 (fun u v => (Nat.le_add_right _ _).trans (hcap u v)) hf,
    routed_sound (i := i) hb h₂.1 h₂.2.1 (fun u v => (Nat.le_add_left _ _).trans (hcap u v)) hg,
    ?_⟩
  intro r hmem u v hu hv
  obtain ⟨e, he, ha, hb⟩ := entry_of_arc (i := i) hE (hw.2.2.2.2 r hmem).1
  dsimp only
  rw [hu, hv, ← ha, ← hb, sparse_on hw hE he, sparse_on hw hE he]
  exact hr r hmem e he (Prod.ext ha hb)

/-! ### Constructing a certificate -/

private theorem routed_complete {i : Instance} {E : List Entry} {f : Entry → ℕ}
    {st : Triple} (hb : bounded E i.1.1)
    (hr : CommodityFlow i.1 st (fun u v => sparse E f u v)) : routed E f st := by
  obtain ⟨hs, ht, ⟨_, _, hc⟩, hd⟩ := hr
  have internal (v : ℕ) (hv : v < i.1.1) : atVertex E f st v := by
    intro h₁ h₂
    let u : Fin i.1.1 := ⟨v, hv⟩
    have h := hc u (fun h => h₁ (congrArg Fin.val h)) (fun h => h₂ (congrArg Fin.val h))
    dsimp only at h
    rw [← (totals hb f u).1, ← (totals hb f u).2]
    exact_mod_cast h
  constructor
  · rw [le_sub_iff_add_le] at hd
    let u : Fin i.1.1 := ⟨st.2.1, ht⟩
    rw [← (totals hb f u).1, ← (totals hb f u).2]
    exact_mod_cast hd
  · intro e he
    exact ⟨internal _ (hb e he).1, internal _ (hb e he).2⟩

private def extend {n : ℕ} (F : Fin n → Fin n → ℕ) (a : Triple) :=
  if h : a.1 < n ∧ a.2.1 < n then F ⟨a.1, h.1⟩ ⟨a.2.1, h.2⟩ else 0

private def entries (i : Instance) (F G : Fin i.1.1 → Fin i.1.1 → ℕ) : List Entry :=
  i.1.2.1.map fun a => (a, extend F a, extend G a)

private theorem complete {i : Instance} (hw : WellFormed i)
    (hy : DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible i) :
    ∃ E, check i E := by
  obtain ⟨F, G, hc, hf, hg, hr⟩ := hy
  let E := entries i F G
  have hE : E.map Prod.fst = i.1.2.1 := by simp [E, entries, Function.comp_def]
  have hb := bounds hw hE
  have get (e : Entry) (he : e ∈ E) :
      flow₁ e = F ⟨e.1.1, (hb e he).1⟩ ⟨e.1.2.1, (hb e he).2⟩ ∧
      flow₂ e = G ⟨e.1.1, (hb e he).1⟩ ⟨e.1.2.1, (hb e he).2⟩ := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    have h := hb _ he
    simp only [flow₁, flow₂, extend, dite_eq_left h, and_self]
  have pair (u v : Fin i.1.1) : sparse E flow₁ u v = F u v ∧ sparse E flow₂ u v = G u v := by
    by_cases ha : (u.val, v.val) ∈ arcs i.1
    · obtain ⟨e, he, hu, hv⟩ := entry_of_arc (i := i) hE ha
      have eu : (⟨e.1.1, (hb e he).1⟩ : Fin i.1.1) = u := Fin.ext hu
      have ev : (⟨e.1.2.1, (hb e he).2⟩ : Fin i.1.1) = v := Fin.ext hv
      rw [← hu, ← hv, sparse_on hw hE he, sparse_on hw hE he, (get e he).1,
        (get e he).2, eu, ev]
      exact ⟨rfl, rfl⟩
    · have h := hc u v
      rw [cap_off (i := i) ha] at h
      rw [sparse_off (i := i) hE ha, sparse_off (i := i) hE ha]; omega
  have hF : (fun u v : Fin i.1.1 => sparse E flow₁ u v) = F := funext fun u =>
    funext fun v => (pair u v).1
  have hG : (fun u v : Fin i.1.1 => sparse E flow₂ u v) = G := funext fun u =>
    funext fun v => (pair u v).2
  refine ⟨E, hw, hE, ?_, routed_complete (i := i) hb (hF.symm ▸ hf),
    routed_complete (i := i) hb (hG.symm ▸ hg), ?_⟩
  · intro e he
    have hm : e.1 ∈ i.1.2.1 := hE ▸ List.mem_map_of_mem he
    rw [(get e he).1, (get e he).2, ← cap_on hw hm]
    exact hc _ _
  · intro r hm e he hk
    rw [(get e he).1, (get e he).2]
    simp only [key, Prod.mk.injEq] at hk
    exact hr r hm _ _ hk.1 hk.2

/-! ### Bit length of the constructed certificate -/

-- If the two flows fit together on each arc, each value takes at most as many bits as
-- the capacity. Count the framing bits as we compare each entry with its arc record.
private theorem length_bound {E : List Entry} (hcap : ∀ e ∈ E, flow₁ e + flow₂ e ≤ e.1.2.2) :
    (bitEncode E).length ≤ 5 * (bitEncode (E.map Prod.fst)).length := by
  induction E with
  | nil => simp [PolyRaw.encode_nil]
  | cons e E ih =>
    obtain ⟨he, ht⟩ := List.forall_mem_cons.mp hcap
    have hf := PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans he)
    have hg := PolyRaw.length_encode_nat_mono ((Nat.le_add_left _ _).trans he)
    specialize ih ht
    simp only [List.map_cons, PolyRaw.encode_cons, List.length_append, length_delimit,
      PolyRaw.length_encode_prod, flow₁, flow₂] at hf hg ⊢
    omega

/-- **DIRECTED TWO-COMMODITY INTEGRAL FLOW with `s₁ = s₂`, `t₁ = t₂` and commodity-restricted arcs
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem directedTwoCommodityIntegralFlowCommonTerminals_mem_NP :
    directedTwoCommodityIntegralFlowCommonTerminalsDec ∈ Cslib.Complexity.NP := by
  classical
  have n := polyCanonical_nat
  have t := polyCanonical_prod n (polyCanonical_prod n n)
  have i : PolyCanonical Instance := polyCanonical_prod (polyCanonical_prod n
    (polyCanonical_prod (polyCanonical_list t) (polyCanonical_prod t t))) (polyCanonical_list t)
  have c := polyCanonical_list (polyCanonical_prod t (polyCanonical_prod n n))
  have n' := polyDecodable_nat
  have t' := polyDecodable_prod n' (polyDecodable_prod n' n')
  have i' : PolyDecodable Instance := polyDecodable_prod (polyDecodable_prod n'
    (polyDecodable_prod (polyDecodable_list t') (polyDecodable_prod t' t'))) (polyDecodable_list t')
  have c' := polyDecodable_list (polyDecodable_prod t' (polyDecodable_prod n' n'))
  refine mem_NP_of_polyRaw i i' c c'
    (P := fun j => WellFormed j ∧ DirectedTwoCommodityIntegralFlowCommonTerminalsFeasible j)
    (fun x => ?_) polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 2 * Polynomial.X) (fun j h => ?_)
  · cases hx : bitDecode (α := Instance) x <;>
      simp [directedTwoCommodityIntegralFlowCommonTerminalsDec, hx]
  · obtain ⟨E, hc⟩ := complete h.1 h.2
    refine ⟨E, decide_eq_true hc, ?_⟩
    have hb := length_bound hc.2.2.1
    rw [hc.2.1] at hb
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      PolyRaw.length_encode_prod]
    omega

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowCommonTerminals
