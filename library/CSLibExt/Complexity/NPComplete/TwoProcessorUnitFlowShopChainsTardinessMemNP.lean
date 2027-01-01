/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS belongs to NP

A certificate for an instance `(d, A, K)` with `n` jobs is a pair `(S₁, S₂)` of lists of natural
numbers; `S₁ⱼ` and `S₂ⱼ` stand for the starting times of job `j` on `M₁` and on `M₂`. The check
`check` accepts it exactly when

* `S₁` and `S₂` have `n` entries each, and neither list has a repeated entry;
* every arc `(j, k)` has `j < n`, `k < n` and `S₂ⱼ < S₁ₖ`;
* two different arcs have different tails and different heads;
* `S₁ⱼ < S₂ⱼ` for every job `j`;
* `∑ⱼ (S₂ⱼ + 1 - dⱼ) ≤ K`, with truncated subtraction.

Starting times are compared, never enumerated, and the arcs have no cycle because `S₁` increases
along every arc.

* `check_sound`: an accepted certificate gives a well-formed instance and a schedule of total
  tardiness at most `K`, the starting times being the entries of `S₁` and `S₂`.
* `exists_certificate`: a well-formed instance with a schedule of total tardiness at most `K` has
  an accepted certificate of at most `3 m (2 m + 1) + 1` bits, where `m` is the number of bits of
  the encoding of the instance; the proof takes the starting times of that schedule.
* `twoProcessorUnitFlowShopChainsTardiness_mem_NP`: TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL
  TARDINESS WITH CHAINS belongs to NP, by the theorem
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` on verifiers of decoded values.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- The check of a certificate `(S₁, S₂)`, the starting times on `M₁` and on `M₂` with one number
per job, against an instance `(d, A, K)`. -/
private def check :
    TwoProcessorUnitFlowShopChainsTardinessInstance × List ℕ × List ℕ → Bool
  | ((d, A, K), S₁, S₂) =>
    decide (S₁.length = d.length) && decide (S₂.length = d.length) &&
    decide (S₁.dedup = S₁) && decide (S₂.dedup = S₂) &&
    (A.all fun a => decide (a.1 < d.length) && decide (a.2 < d.length) &&
      decide (S₂.getD a.1 0 < S₁.getD a.2 0)) &&
    (A.all fun a => A.all fun b => decide (a = b) || !decide (a.1 = b.1) && !decide (a.2 = b.2)) &&
    ((List.range d.length).all fun j => decide (S₁.getD j 0 < S₂.getD j 0)) &&
    decide (((List.range d.length).map fun j => S₂.getD j 0 + 1 - d.getD j 0).sum ≤ K)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

/-- **Soundness.** An accepted certificate gives a well-formed instance with a schedule of total
tardiness at most `K`: job `j` starts at `S₁ⱼ` on `M₁` and at `S₂ⱼ` on `M₂`. -/
private theorem check_sound (i : TwoProcessorUnitFlowShopChainsTardinessInstance)
    (c : List ℕ × List ℕ) (h : check (i, c) = true) :
    WellFormed i ∧ TwoProcessorUnitFlowShopChainsTardinessFeasible i := by
  obtain ⟨d, A, K⟩ := i
  obtain ⟨S₁, S₂⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hl₁, hl₂⟩, hn₁⟩, hn₂⟩, harc⟩, halign⟩, hord⟩, hK⟩ := h
  have hchain : ∀ j k : Fin d.length, Relation.TransGen (Arc (d, A, K)) j k →
      S₁.getD j 0 < S₁.getD k 0 := by
    intro j k hjk
    induction hjk with
    | single h => exact (hord j j.isLt).trans (harc _ h).2
    | @tail b _ _ h ih => exact ih.trans ((hord b b.isLt).trans (harc _ h).2)
  -- Distinct positions of a duplicate-free list hold distinct entries.
  have hinj : ∀ {l : List ℕ}, l.Nodup → l.length = d.length → ∀ j k : Fin d.length, j ≠ k →
      l.getD j 0 + 1 ≤ l.getD k 0 ∨ l.getD k 0 + 1 ≤ l.getD j 0 := by
    intro l hl hlen j k hjk
    have hj : (j : ℕ) < l.length := lt_of_lt_of_eq j.isLt hlen.symm
    have hk : (k : ℕ) < l.length := lt_of_lt_of_eq k.isLt hlen.symm
    have hne : l.getD j 0 ≠ l.getD k 0 := by
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
      exact fun he => hjk (Fin.ext (hl.getElem_inj_iff.mp he))
    omega
  refine ⟨⟨fun a ha => (harc a ha).1, fun a ha b hb hab =>
      (halign a ha b hb).resolve_right fun h => h.1 hab, fun a ha b hb hab =>
      (halign a ha b hb).resolve_right fun h => h.2 hab, fun j hj => lt_irrefl _ (hchain j j hj)⟩,
    fun j => S₁.getD j 0, fun j => S₂.getD j 0, hinj hn₁ hl₁, hinj hn₂ hl₂,
    fun j => hord j j.isLt, fun j k hjk => (harc _ hjk).2, le_of_eq_of_le ?_ hK⟩
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_range _).symm
  rw [List.getD_eq_getElem d _ j.isLt]
  rfl

/-- **Completeness.** A well-formed instance with a schedule of total tardiness at most `K` has an
accepted certificate, of at most `3 m (2 m + 1) + 1` bits when the encoding of the instance has `m`
bits. -/
private theorem exists_certificate (i : TwoProcessorUnitFlowShopChainsTardinessInstance)
    (h : WellFormed i ∧ TwoProcessorUnitFlowShopChainsTardinessFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      (Polynomial.C 3 * Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1) + 1).eval
        (bitEncode i).length := by
  obtain ⟨d, A, K⟩ := i
  obtain ⟨⟨hran, htail, hhead, -⟩, s₁, s₂, hd₁, hd₂, hord, harc, hK⟩ := h
  have hinj : ∀ {s : Fin d.length → ℕ}, (∀ j k, j ≠ k → s j + 1 ≤ s k ∨ s k + 1 ≤ s j) →
      Function.Injective s := by
    intro s hs j k hjk
    by_contra hne
    have := hs j k hne
    omega
  have hget : ∀ (s : Fin d.length → ℕ) (j : ℕ) (hj : j < d.length),
      (List.ofFn s).getD j 0 = s ⟨j, hj⟩ := fun s j hj => by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]
  refine ⟨(List.ofFn s₁, List.ofFn s₂), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self,
      List.length_ofFn]
    refine ⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, List.nodup_ofFn.mpr (hinj hd₁)⟩,
      List.nodup_ofFn.mpr (hinj hd₂)⟩, fun a ha => ⟨hran a ha, ?_⟩⟩, fun a ha b hb => ?_⟩,
      fun j hj => ?_⟩, le_of_eq_of_le ?_ hK⟩
    · rw [hget _ _ (hran a ha).1, hget _ _ (hran a ha).2]
      exact harc _ _ ha
    · exact or_iff_not_imp_left.mpr fun hab =>
        ⟨fun h => hab (htail a ha b hb h), fun h => hab (hhead a ha b hb h)⟩
    · rw [hget _ _ hj, hget _ _ hj]
      exact hord _
    · refine (Finset.sum_range _).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [hget _ _ j.isLt, List.getD_eq_getElem d _ j.isLt]
      rfl
  · -- Both starting times of job `j` are at most `dⱼ + K`.
    set m := (bitEncode (d, A, K)).length with hm
    simp only [PolyRaw.length_encode_prod] at hm
    have hn := PolyRaw.length_le_encode_list d
    have hle₂ : ∀ j, s₂ j ≤ d.get j + K := fun j => by
      have := (Finset.single_le_sum (f := fun j => s₂ j + 1 - dueDate (d, A, K) j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
      simp only [dueDate] at this
      omega
    have hbound : ∀ s : Fin d.length → ℕ, (∀ j, s j ≤ d.get j + K) →
        (bitEncode (List.ofFn s)).length ≤ m * (2 * m + 1) := by
      intro s hs
      refine (PolyRaw.length_encode_list_le _ m fun a ha => ?_).trans
        (Nat.mul_le_mul_right _ (by rw [List.length_ofFn]; omega))
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have h₁ := PolyRaw.length_encode_nat_mono (hs j)
      have h₂ := PolyRaw.length_encode_add_le (d.get j) K
      have h₃ := PolyRaw.length_encode_mem_le (List.get_mem d j)
      omega
    have h₁ := hbound s₁ fun j => (Nat.le_of_succ_le (hord j)).trans (hle₂ j)
    have h₂ := hbound s₂ hle₂
    simp only [PolyRaw.length_encode_prod, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith

/-- **TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitFlowShopChainsTardiness_mem_NP :
    twoProcessorUnitFlowShopChainsTardinessDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ TwoProcessorUnitFlowShopChainsTardinessFeasible i)
    (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (fun x => ?_) polyRaw_check check_sound _ exists_certificate
  unfold twoProcessorUnitFlowShopChainsTardinessDec
  cases bitDecode (α := TwoProcessorUnitFlowShopChainsTardinessInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness
