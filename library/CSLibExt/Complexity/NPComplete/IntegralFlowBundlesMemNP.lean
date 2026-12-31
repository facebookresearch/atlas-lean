/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntegralFlowBundlesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# INTEGRAL FLOW WITH BUNDLES belongs to NP

The verifier checks well-formedness and reads one natural number per arc, in arc-list order.
It sums the flows on arcs belonging to each bundle, so repetitions within a bundle do not count
an arc twice. It checks conservation at arc endpoints other than the source and sink: at all
other nonterminal vertices the flow is zero. At the sink it compares inflow with outflow plus
the requirement.

For a well-formed instance with a feasible flow, listing that flow along the arcs gives a passing
witness of encoded length at most `K * (2 * K + 1)`, where `K` is the length of the canonical
instance encoding. Each arc belongs to a bundle whose capacity bounds the flow on that arc.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundles

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded instances -/

-- Sum the flows listed at the positions whose arcs satisfy `Q`.
private def arcSum (A : List (ℕ × ℕ)) (F : List ℕ) (Q : ℕ × ℕ → Prop) [DecidablePred Q] : ℕ :=
  ((A.zip F).map fun p => if Q p.1 then p.2 else 0).sum

private def endpoints (A : List (ℕ × ℕ)) : List ℕ := A.flatMap fun a => [a.1, a.2]

private def check (i : IntegralFlowBundlesInstance) (F : List ℕ) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  let A := i.2.1
  let s := i.2.2.1
  let t := i.2.2.2.1
  let inflow := fun v => arcSum A F (fun a => a.2 = v)
  let outflow := fun v => arcSum A F (fun a => a.1 = v)
  decide (WellFormed i ∧ A.length = F.length ∧
    (∀ b ∈ i.2.2.2.2.1, arcSum A F (· ∈ b.1) ≤ b.2) ∧
    (∀ v ∈ endpoints A, v = s ∨ v = t ∨ inflow v = outflow v) ∧
    outflow t + i.2.2.2.2.2 ≤ inflow t)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem polyCheck : PolyRaw (fun z : IntegralFlowBundlesInstance × List ℕ =>
    check z.1 z.2) := by
  simp only [check, WellFormed, endpoints, arcSum, Bool.decide_and, Bool.decide_or,
    List.decide_forall_mem, List.decide_exists_mem, ← List.dedup_eq_self, ne_eq, decide_not]
  fun_prop

/-! ### Flows listed along the arcs -/

-- The flow on `(u, v)` given by the flows `F` listed along the arcs `A`: the sum of the `F_k` with
-- `A_k = (u, v)`.
private def flowOf (n : ℕ) (A : List (ℕ × ℕ)) (F : List ℕ) (u v : Fin n) : ℕ :=
  arcSum A F (· = ((u : ℕ), (v : ℕ)))

-- The flow `flowOf` vanishes off the arcs.
private theorem flowOf_eq_zero {n : ℕ} {A : List (ℕ × ℕ)} (F : List ℕ) {u v : Fin n}
    (h : ((u : ℕ), (v : ℕ)) ∉ A) : flowOf n A F u v = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  refine ite_eq_right fun he => h ?_
  rw [← he]
  exact (List.of_mem_zip hp).1

-- Summed over the pairs of vertices satisfying `Q`, `flowOf` gives the listed flows of the arcs
-- satisfying `Q`.
private theorem sum_flowOf {n : ℕ} {A : List (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 < n ∧ a.2 < n)
    (F : List ℕ) (Q : ℕ × ℕ → Prop) [DecidablePred Q] :
    ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => Q ((e.1 : ℕ), (e.2 : ℕ))),
        flowOf n A F e.1 e.2 = arcSum A F Q := by
  unfold flowOf arcSum
  have hZ : ∀ p ∈ A.zip F, p.1.1 < n ∧ p.1.2 < n := fun p hp => hA p.1 (List.of_mem_zip hp).1
  generalize A.zip F = Z at hZ ⊢
  induction Z with
  | nil => simp
  | cons p Z ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih fun q hq => hZ q (List.mem_cons_of_mem p hq)]
    congr 1
    obtain ⟨h₁, h₂⟩ := hZ p List.mem_cons_self
    have hiff (e : Fin n × Fin n) :
        p.1 = ((e.1 : ℕ), (e.2 : ℕ)) ↔ ((⟨p.1.1, h₁⟩, ⟨p.1.2, h₂⟩) : Fin n × Fin n) = e := by
      obtain ⟨⟨a, b⟩, x⟩ := p
      obtain ⟨u, v⟩ := e
      simp only [Prod.mk.injEq, Fin.ext_iff]
    simp only [hiff, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem vertex_sums {n : ℕ} {A : List (ℕ × ℕ)} (hA : ∀ a ∈ A, a.1 < n ∧ a.2 < n)
    (F : List ℕ) (v : Fin n) :
    arcSum A F (fun a => a.2 = (v : ℕ)) = ∑ u, flowOf n A F u v ∧
    arcSum A F (fun a => a.1 = (v : ℕ)) = ∑ w, flowOf n A F v w := by
  rw [← sum_flowOf hA F, ← sum_flowOf hA F]
  simp [Finset.sum_filter, Fintype.sum_prod_type, Fin.val_inj]

/-! ### Soundness -/

private theorem check_sound {i : IntegralFlowBundlesInstance} {F : List ℕ}
    (h : check i F = true) : WellFormed i ∧ IntegralFlowBundlesFeasible i := by
  obtain ⟨n, A, s, t, B, R⟩ := i
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hw, -, hcap, hcons, hreq⟩ := h
  refine ⟨hw, ?_⟩
  obtain ⟨⟨-, harcs⟩, hs, ht, -⟩ := hw
  have hA : ∀ a ∈ A, a.1 < n ∧ a.2 < n := fun a ha => ⟨(harcs a ha).1, (harcs a ha).2.1⟩
  refine ⟨hs, ht, flowOf n A F, fun _ _ huv => flowOf_eq_zero F huv,
    fun b hb => ?_, fun v hvs hvt => ?_, ?_⟩
  · rw [bundleFlow, sum_flowOf hA F (· ∈ b.1)]
    exact hcap b hb
  · by_cases hv : (v : ℕ) ∈ endpoints A
    · obtain ⟨hin, hout⟩ := vertex_sums hA F v
      rw [← hin, ← hout]
      exact ((hcons _ hv).resolve_left fun he => hvs (Fin.ext he)).resolve_left
        fun he => hvt (Fin.ext he)
    · -- An isolated vertex has neither incoming nor outgoing flow.
      have hin (u : Fin n) : flowOf n A F u v = 0 :=
        flowOf_eq_zero F fun ha => hv (List.mem_flatMap.2 ⟨_, ha, by simp⟩)
      have hout (w : Fin n) : flowOf n A F v w = 0 :=
        flowOf_eq_zero F fun ha => hv (List.mem_flatMap.2 ⟨_, ha, by simp⟩)
      simp [hin, hout]
  · obtain ⟨hin, hout⟩ := vertex_sums hA F ⟨t, ht⟩
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← hin, ← hout]
    dsimp only
    omega

/-! ### Completeness -/

-- The flow of `f` on a pair of numbers, `0` off the vertices.
private def flowAt {n : ℕ} (f : Fin n → Fin n → ℕ) (a : ℕ × ℕ) : ℕ :=
  if h : a.1 < n ∧ a.2 < n then f ⟨a.1, h.1⟩ ⟨a.2, h.2⟩ else 0

-- Listed along the arcs, the flows of a flow `f` that vanishes off the arcs give back `f`.
private theorem flowOf_map_flowAt {n : ℕ} {A : List (ℕ × ℕ)} (hnd : A.Nodup)
    (f : Fin n → Fin n → ℕ) (hf : ∀ u v : Fin n, ((u : ℕ), (v : ℕ)) ∉ A → f u v = 0) :
    flowOf n A (A.map (flowAt f)) = f := by
  funext u v
  unfold flowOf arcSum
  rw [← List.map_prod_left_eq_zip, List.map_map, ← List.sum_toFinset _ hnd]
  simp only [Function.comp_def]
  rw [Finset.sum_ite_eq']
  by_cases hm : ((u : ℕ), (v : ℕ)) ∈ A
  · rw [ite_eq_left (List.mem_toFinset.2 hm), flowAt, dite_eq_left ⟨u.isLt, v.isLt⟩]
  · rw [ite_eq_right (mt List.mem_toFinset.1 hm), hf u v hm]

private theorem check_complete {n : ℕ} {A : List (ℕ × ℕ)} {s t : ℕ}
    {B : List (List (ℕ × ℕ) × ℕ)} {R : ℕ} (hw : WellFormed (n, A, s, t, B, R)) (hs : s < n)
    (ht : t < n) {f : Fin n → Fin n → ℕ}
    (hzero : ∀ u v : Fin n, ((u : ℕ), (v : ℕ)) ∉ A → f u v = 0)
    (hcap : ∀ b ∈ B, bundleFlow b.1 f ≤ b.2)
    (hcons : ∀ v : Fin n, v ≠ ⟨s, hs⟩ → v ≠ ⟨t, ht⟩ → ∑ u, f u v = ∑ w, f v w)
    (hreq : (R : ℤ) ≤ (∑ u, (f u ⟨t, ht⟩ : ℤ)) - ∑ w, (f ⟨t, ht⟩ w : ℤ)) :
    check (n, A, s, t, B, R) (A.map (flowAt f)) = true := by
  have harcs := hw.1.2
  have hA : ∀ a ∈ A, a.1 < n ∧ a.2 < n := fun a ha => ⟨(harcs a ha).1, (harcs a ha).2.1⟩
  have hflow := flowOf_map_flowAt hw.1.1 f hzero
  simp only [check, decide_eq_true_eq]
  refine ⟨hw, by simp, fun b hb => ?_, fun v hv => ?_, ?_⟩
  · rw [← sum_flowOf hA, hflow]
    exact hcap b hb
  · obtain ⟨a, ha, hva⟩ := List.mem_flatMap.1 hv
    have hvn : v < n := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hva
      rcases hva with rfl | rfl
      · exact (hA a ha).1
      · exact (hA a ha).2
    refine or_iff_not_imp_left.2 fun hvs => or_iff_not_imp_left.2 fun hvt => ?_
    obtain ⟨hin, hout⟩ := vertex_sums hA (A.map (flowAt f)) ⟨v, hvn⟩
    rw [hin, hout, hflow]
    exact hcons _ (fun he => hvs (Fin.mk.inj he)) (fun he => hvt (Fin.mk.inj he))
  · obtain ⟨hin, hout⟩ := vertex_sums hA (A.map (flowAt f)) ⟨t, ht⟩
    rw [hin, hout, hflow]
    rw [← Nat.cast_sum, ← Nat.cast_sum] at hreq
    omega

-- For a well-formed instance and a flow respecting the bundle capacities, the list of arc flows
-- uses at most `K * (2 * K + 1)` bits, with `K` the length of the canonical instance encoding.
private theorem length_map_flowAt_le {n : ℕ} {A : List (ℕ × ℕ)} {s t : ℕ}
    {B : List (List (ℕ × ℕ) × ℕ)} {R : ℕ} (hw : WellFormed (n, A, s, t, B, R))
    {f : Fin n → Fin n → ℕ} (hcap : ∀ b ∈ B, bundleFlow b.1 f ≤ b.2) :
    let K := (bitEncode (n, A, s, t, B, R)).length
    (bitEncode (A.map (flowAt f))).length ≤ K * (2 * K + 1) := by
  intro K
  obtain ⟨⟨-, hA⟩, -, -, -, hcov, -⟩ := hw
  have hlen : (bitEncode A).length ≤ K ∧ (bitEncode B).length ≤ K := by
    simp only [K, PolyRaw.length_encode_prod]
    omega
  refine (PolyRaw.length_encode_list_le _ K ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b, hb, hab⟩ := hcov a ha
    have h₁ : flowAt f a ≤ bundleFlow b.1 f := by
      rw [flowAt, dite_eq_left ⟨(hA a ha).1, (hA a ha).2.1⟩]
      exact Finset.single_le_sum (f := fun e : Fin n × Fin n => f e.1 e.2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨Finset.mem_univ
          ((⟨a.1, (hA a ha).1⟩, ⟨a.2, (hA a ha).2.1⟩) : Fin n × Fin n), hab⟩)
    exact (PolyRaw.length_encode_nat_mono (h₁.trans (hcap b hb))).trans
      ((PolyRaw.length_encode_snd_le b).trans ((PolyRaw.length_encode_mem_le hb).trans hlen.2))
  · rw [List.length_map]
    exact (PolyRaw.length_le_encode_list A).trans hlen.1

/-! ### Membership in NP -/

/-- **INTEGRAL FLOW WITH BUNDLES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem integralFlowBundles_mem_NP :
    integralFlowBundlesDec ∈ Cslib.Complexity.NP := by
  have ca := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have da := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have cb := polyCanonical_list (polyCanonical_prod ca polyCanonical_nat)
  have db := polyDecodable_list (polyDecodable_prod da polyDecodable_nat)
  have ci : PolyCanonical IntegralFlowBundlesInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod ca
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod cb polyCanonical_nat))))
  have di : PolyDecodable IntegralFlowBundlesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod da
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod db polyDecodable_nat))))
  refine mem_NP_of_polyRaw ci di (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ IntegralFlowBundlesFeasible i) (fun x => ?_)
    polyCheck (fun _ _ h => check_sound h)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · cases hx : bitDecode (α := IntegralFlowBundlesInstance) x <;> simp [integralFlowBundlesDec, hx]
  · rintro ⟨n, A, s, t, B, R⟩ ⟨hw, hs, ht, f, hzero, hcap, hcons, hreq⟩
    refine ⟨A.map (flowAt f), check_complete hw hs ht hzero hcap hcons hreq, ?_⟩
    simpa using length_map_flowAt_le hw hcap

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundles
