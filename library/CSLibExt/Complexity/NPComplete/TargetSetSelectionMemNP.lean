/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TargetSetSelectionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TARGET SET SELECTION belongs to NP

A certificate for an instance `(n, E, t, K)` is a list `S` of numbers. Its entries below `n` name
the vertices of a target set, and the other entries are ignored. The check `check` asks that the
instance is well formed, that `S` has at most `K` entries, and that running the activation process
from the named vertices for `|t|` rounds, which is `n` rounds on a well-formed instance, activates
every vertex. For a yes-instance, the numbers of the vertices of a target set of at most `K`
vertices, each listed once, pass the check.

* `mem_iterate_step`: on an instance with one threshold per vertex, the lists that the check
  computes round by round hold exactly the active vertices.
* `polyRaw_check`: the check is polynomial-time (`Cslib.Complexity.PolynomialEncoding.PolyRaw`).
* `targetSetSelection_mem_NP`: TARGET SET SELECTION belongs to NP, by `mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TargetSetSelection

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- The numbers below the number of thresholds that occur in `S`. -/
private def start (i : TargetSetSelectionInstance) (S : List ℕ) : List ℕ :=
  (List.range i.2.2.1.length).filter fun v => decide (v ∈ S)

/-- One round from a list `A` of active vertices, for the numbers below the number of thresholds:
such a number `v` is kept when it is in `A` or when at least `t(v)` such numbers in `A` other than
`v` are joined to `v` by an entry of the edge list. -/
private def step (i : TargetSetSelectionInstance) (A : List ℕ) : List ℕ :=
  (List.range i.2.2.1.length).filter fun v => decide (v ∈ A) ||
    !decide (((List.range i.2.2.1.length).filter fun w =>
      !decide (v = w) && (decide ((v, w) ∈ i.2.1) || decide ((w, v) ∈ i.2.1)) &&
        decide (w ∈ A)).length < i.2.2.1.getD v 0)

/-- The check of a certificate `S` against a decoded instance `(n, E, t, K)`: the instance is well
formed, `S` has at most `K` entries, and `|t|` rounds from `start` activate every number below
`|t|`. -/
private def check (z : TargetSetSelectionInstance × List ℕ) : Bool :=
  decide (z.1.2.1.dedup = z.1.2.1) &&
    z.1.2.1.all (fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ z.1.2.1)) &&
    decide (z.1.2.2.1.length = z.1.1) && z.1.2.2.1.all (fun t => decide (0 < t)) &&
    decide (0 < z.1.2.2.2) && !decide (z.1.1 < z.1.2.2.2) && !decide (z.1.2.2.2 < z.2.length) &&
    (List.range z.1.2.2.1.length).all fun v =>
      decide (v ∈ (step z.1)^[z.1.2.2.1.length] (start z.1 z.2))

private theorem check_iff {i : TargetSetSelectionInstance} {S : List ℕ} :
    check (i, S) = true ↔ WellFormed i ∧ S.length ≤ i.2.2.2 ∧
      ∀ v < i.2.2.1.length, v ∈ (step i)^[i.2.2.1.length] (start i S) := by
  simp [check, WellFormed, List.dedup_eq_self, and_assoc]

/-- On an instance with one threshold per vertex, `k` rounds of `step` from `start i S` list
exactly the vertices active after `k` rounds from the vertices whose numbers occur in `S`. -/
private theorem mem_iterate_step {i : TargetSetSelectionInstance} (hT : i.2.2.1.length = i.1)
    (S : List ℕ) (k : ℕ) (v : Fin i.1) :
    (v : ℕ) ∈ (step i)^[k] (start i S) ↔ v ∈ activated i {w | (w : ℕ) ∈ S} k := by
  induction k generalizing v with
  | zero => simp [start, activated, hT]
  | succ k ih =>
    rw [Function.iterate_succ_apply', activated, step, hT]
    set A := (step i)^[k] (start i S)
    set U := (List.range i.1).filter fun w => !decide ((v : ℕ) = w) &&
      (decide (((v : ℕ), w) ∈ i.2.1) || decide ((w, (v : ℕ)) ∈ i.2.1)) && decide (w ∈ A)
    have hn : ((Graph i).neighborSet v ∩ activated i {w | (w : ℕ) ∈ S} k).ncard = U.length := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← Set.ncard_coe_finset,
        ← Set.ncard_image_of_injective _ Fin.val_injective]
      congr 1
      ext u
      simp only [Set.mem_image, Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Graph,
        Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ← ih, List.coe_toFinset,
        List.mem_filter, List.mem_range, Set.mem_ofPred_eq, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      constructor
      · rintro ⟨w, ⟨⟨hne, h⟩, hA⟩, rfl⟩
        exact ⟨w.isLt, ⟨fun hv => hne (Fin.ext hv), h⟩, hA⟩
      · rintro ⟨hu, ⟨hne, h⟩, hA⟩
        exact ⟨⟨u, hu⟩, ⟨⟨fun hv => hne (congrArg Fin.val hv), h⟩, hA⟩, rfl⟩
    simp [threshold, hn, ← ih, U]

/-! ### The check is polynomial-time -/

private theorem length_thresholds_le (i : TargetSetSelectionInstance) :
    i.2.2.1.length ≤ (bitEncode i).length :=
  (PolyRaw.length_le_encode_list _).trans <| (PolyRaw.length_encode_fst_le i.2.2).trans <|
    (PolyRaw.length_encode_snd_le i.2).trans <| PolyRaw.length_encode_snd_le i

private theorem length_encode_filter_range_le (m : ℕ) (p : ℕ → Bool) :
    (bitEncode ((List.range m).filter p)).length ≤ m * (2 * m + 1) := by
  refine (PolyRaw.length_encode_list_le _ m fun x hx => ?_).trans
    (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by simp)))
  rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
  exact (List.mem_range.1 (List.mem_filter.1 hx).1).trans Nat.lt_two_pow_self

private theorem polyRaw_start :
    PolyRaw fun z : TargetSetSelectionInstance × List ℕ => start z.1 z.2 := by
  unfold start
  fun_prop

private theorem polyRaw_step :
    PolyRaw fun x : (TargetSetSelectionInstance × List ℕ) × List ℕ => step x.1.1 x.2 := by
  unfold step
  fun_prop

private theorem polyRaw_check : PolyRaw check := by
  have hr : PolyRaw fun z : TargetSetSelectionInstance × List ℕ =>
      (step z.1)^[z.1.2.2.1.length] (start z.1 z.2) := by
    refine PolyRaw.iterate_ctx (α := TargetSetSelectionInstance × List ℕ) (β := ℕ) (γ := List ℕ)
      (c := fun z => start z.1 z.2) (l := fun z => z.1.2.2.1) (g := fun z => step z.1)
      polyRaw_start (by fun_prop) polyRaw_step
      (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) fun z t _ => ?_
    have hm := (length_thresholds_le z.1).trans (PolyRaw.length_encode_fst_le z)
    have hl : (bitEncode ((step z.1)^[t] (start z.1 z.2))).length ≤
        z.1.2.2.1.length * (2 * z.1.2.2.1.length + 1) := by
      cases t with
      | zero => exact length_encode_filter_range_le _ _
      | succ t =>
        rw [Function.iterate_succ_apply']
        exact length_encode_filter_range_le _ _
    refine hl.trans ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    gcongr
  exact .and_comp (by fun_prop) (.all_comp (by fun_prop) (.decide_mem .snd (.comp .fst hr)))

/-! ### Membership in NP -/

/-- **TARGET SET SELECTION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem targetSetSelection_mem_NP :
    targetSetSelectionDec ∈ Cslib.Complexity.NP := by
  classical
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := TargetSetSelectionInstance) (β := List ℕ)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn))
      (polyCanonical_prod (polyCanonical_list cn) cn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn))
      (polyDecodable_prod (polyDecodable_list dn) dn)))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ TargetSetSelectionFeasible i) (fun x => ?_) polyRaw_check
    (fun i S h => ?_) (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1))
    fun i ⟨hw, S, hS, hact⟩ => ?_
  · unfold targetSetSelectionDec
    cases bitDecode (α := TargetSetSelectionInstance) x <;> simp
  · obtain ⟨hw, hS, h⟩ := check_iff.1 h
    refine ⟨hw, Finset.univ.filter fun v => (v : ℕ) ∈ S, ?_, Set.eq_univ_of_forall fun v => ?_⟩
    · rw [← Finset.card_map Fin.valEmbedding]
      refine (Finset.card_le_card fun u hu => ?_).trans ((List.toFinset_card_le S).trans hS)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
      simpa using hw
    · have hv := (mem_iterate_step hw.2.1 S _ v).1 (h v (hw.2.1.symm ▸ v.isLt))
      simpa [hw.2.1] using hv
  · have hn : i.1 ≤ (bitEncode i).length := hw.2.1 ▸ length_thresholds_le i
    refine ⟨S.toList.map Fin.val, check_iff.2 ⟨hw, by simpa using hS, fun v hv => ?_⟩, ?_⟩
    · have hs : {w : Fin i.1 | (w : ℕ) ∈ S.toList.map Fin.val} = S := by
        ext w
        simp [Fin.val_inj]
      refine (mem_iterate_step hw.2.1 _ _ ⟨v, hw.2.1 ▸ hv⟩).2 ?_
      simp only [hs, hw.2.1, hact, Set.mem_univ]
    · refine (bounded_nat_list_encode_length_le _ i.1 ?_ ?_).trans ?_
      · simpa using Finset.card_le_univ S
      · simp
      · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_one]
        gcongr

end MetaMathlibExt.Complexity.NPComplete.TargetSetSelection
