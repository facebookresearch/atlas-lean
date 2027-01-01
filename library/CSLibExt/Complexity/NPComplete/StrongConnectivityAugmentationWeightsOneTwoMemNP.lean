/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Strong connectivity augmentation with weights 1 or 2 and no arcs is in NP

The certificate lists the added arcs and gives each vertex two ranks. The verifier checks that the
instance is well formed, that the listed arcs join vertices and that their total weight fits the
budget. Every vertex except zero must have an arc from a vertex of smaller first rank and an arc
to a vertex of smaller second rank. Thus zero reaches every vertex both in the augmented digraph
and in its reverse.

For completeness, remove duplicate arcs and take the least numbers of steps from zero and to zero
as ranks; both are less than the vertex count. The matrix supplies a bound on that count even
though the input represents it in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwo

open MetaMathlibExt BitstringEncoding
open StrongConnectivityAugmentation (StrongConnectivityAugmentationInstance
  StrongConnectivityAugmentationFeasible arcDigraph weight)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Relation (ReflTransGen RelatesInSteps)

/-! ### The verifier on decoded data -/

-- A certificate lists the added arcs and, at position `v`, the two ranks of vertex `v`.
private abbrev Certificate := List (ℕ × ℕ) × List (ℕ × ℕ)

-- The two ranks of vertex `v`; a missing entry is read as `(0, 0)`.
private def rank (L : List (ℕ × ℕ)) (v : ℕ) : ℕ × ℕ := L.getD v (0, 0)

-- The instance is well formed, the listed arcs join vertices and fit the budget, and every vertex
-- but zero has an arc from a vertex of smaller first rank and an arc to one of smaller second rank.
private def check : StrongConnectivityAugmentationInstance × Certificate → Bool
  | ((n, E, M, B), (A, L)) =>
    decide (E = []) && decide (M.length = n) && (M.all fun r => decide (r.length = n)) &&
    decide (0 < B) && ((List.range M.length).all fun u => (List.range M.length).all fun v =>
      decide (weight M u v = 1) || decide (weight M u v = 2)) &&
    (A.all fun a => decide (a.1 < n) && decide (a.2 < n)) &&
    !decide (B < (A.map fun a => weight M a.1 a.2).sum) &&
    (List.range M.length).all fun v => decide (v = 0) ||
      ((A.any fun a => decide (a.2 = v) && decide ((rank L a.1).1 < (rank L v).1)) &&
        A.any fun a => decide (a.1 = v) && decide ((rank L a.2).2 < (rank L v).2))

attribute [local fun_prop] PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check weight rank
  fun_prop

private theorem check_iff {i : StrongConnectivityAugmentationInstance} {c : Certificate} :
    check (i, c) = true ↔ WellFormed i ∧ (∀ a ∈ c.1, a.1 < i.1 ∧ a.2 < i.1) ∧
      (c.1.map fun a => weight i.2.2.1 a.1 a.2).sum ≤ i.2.2.2 ∧ ∀ v < i.1, v = 0 ∨
        (∃ u, (u, v) ∈ c.1 ∧ (rank c.2 u).1 < (rank c.2 v).1) ∧
          ∃ u, (v, u) ∈ c.1 ∧ (rank c.2 u).2 < (rank c.2 v).2 := by
  obtain ⟨n, E, M, B⟩ := i
  simp only [check, WellFormed, StrongConnectivityAugmentation.WellFormed, Bool.and_eq_true,
    Bool.or_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, Prod.exists]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hr⟩, hB⟩, hw⟩, hA⟩, hs⟩, hL⟩
    refine ⟨⟨⟨by simp, rfl, hr, fun u hu v hv => ?_, hB⟩, rfl, hw⟩, hA, hs, fun v hv => ?_⟩
    · have := hw u hu v hv
      omega
    · simpa [and_assoc] using hL v hv
  · rintro ⟨⟨⟨-, rfl, hr, -, hB⟩, rfl, hw⟩, hA, hs, hL⟩
    exact ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hr⟩, hB⟩, hw⟩, hA⟩, hs⟩, fun v hv => by
      simpa [and_assoc] using hL v hv⟩

/-! ### Ranks and reachability -/

-- If every element but `z` has an `r`-predecessor of smaller rank, then `z` reaches everything.
private theorem reach_of_rank {α : Type} {r : α → α → Prop} {z : α} (d : α → ℕ)
    (h : ∀ v, v ≠ z → ∃ u, r u v ∧ d u < d v) (v : α) : ReflTransGen r z v := by
  induction v using (measure d).wf.induction with
  | h v ih =>
    by_cases hv : v = z
    · rw [hv]
    · obtain ⟨u, huv, hlt⟩ := h v hv
      exact (ih u hlt).tail huv

-- Conversely, if `z` reaches every element of `Fin n`, then the least number of steps from `z` is
-- such a rank, and it is less than `n`.
private theorem exists_rank {n : ℕ} {r : Fin n → Fin n → Prop} {z : Fin n}
    (h : ∀ v, ReflTransGen r z v) :
    ∃ d : Fin n → ℕ, (∀ v, d v < n) ∧ ∀ v, v ≠ z → ∃ u, r u v ∧ d u < d v := by
  classical
  have h' v : ∃ k, k < n ∧ RelatesInSteps r z v k := by
    obtain ⟨k, hk, hc⟩ := (h v).relatesInSteps_lt_encard
    exact ⟨k, by simpa using hc.trans_le (Set.encard_le_encard (Set.subset_univ _)), hk⟩
  refine ⟨fun v => Nat.find (h' v), fun v => (Nat.find_spec (h' v)).1, fun v hv => ?_⟩
  obtain ⟨hn, hs⟩ := Nat.find_spec (h' v)
  cases hd : Nat.find (h' v) with
  | zero => exact absurd (hd ▸ hs).zero.symm hv
  | succ k =>
    obtain ⟨u, hu, huv⟩ := (hd ▸ hs).succ
    have := Nat.find_min' (h' u) ⟨by omega, hu⟩
    exact ⟨u, huv, by simpa only [hd] using Nat.lt_succ_of_le this⟩

/-! ### Soundness and completeness -/

private theorem check_sound {i : StrongConnectivityAugmentationInstance} {c : Certificate}
    (h : check (i, c) = true) : WellFormed i ∧ StrongConnectivityAugmentationFeasible i := by
  obtain ⟨hw, hA, hs, hL⟩ := check_iff.mp h
  refine ⟨hw, c.1, hA, hs, fun u v => ?_⟩
  rw [hw.2.1, List.nil_append]
  let z : Fin i.1 := ⟨0, Nat.zero_lt_of_lt u.isLt⟩
  have hL' (v : Fin i.1) (hv : v ≠ z) := (hL v v.isLt).resolve_left fun h => hv (Fin.ext h)
  have hin := reach_of_rank (r := (arcDigraph i.1 c.1).Adj) (z := z)
    (fun v => (rank c.2 v).1) (fun v hv => by
      obtain ⟨⟨a, ha, hlt⟩, -⟩ := hL' v hv
      exact ⟨⟨a, (hA _ ha).1⟩, ha, hlt⟩) v
  have hout := reach_of_rank (r := Function.swap (arcDigraph i.1 c.1).Adj) (z := z)
    (fun v => (rank c.2 v).2) (fun v hv => by
      obtain ⟨-, a, ha, hlt⟩ := hL' v hv
      exact ⟨⟨a, (hA _ ha).2⟩, ha, hlt⟩) u
  exact (Relation.reflTransGen_swap.mp hout).trans hin

-- A list of pairs of numbers at most `n` has an encoding of length at most `6 n + 3` per entry.
private theorem length_encode_pairs_le {n : ℕ} {l : List (ℕ × ℕ)}
    (h : ∀ a ∈ l, a.1 ≤ n ∧ a.2 ≤ n) : (bitEncode l).length ≤ l.length * (6 * n + 3) := by
  refine (length_bitEncode_list_le (m := 3 * n + 1) fun a ha => ?_).trans_eq (by ring)
  have h₁ := (size_le_self a.1).trans (h a ha).1
  have h₂ := (size_le_self a.2).trans (h a ha).2
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

-- A well-formed feasible instance with an encoding of length `y` has an accepted certificate with
-- an encoding of length at most `12 (y + 1) ^ 3`.
private theorem exists_certificate {i : StrongConnectivityAugmentationInstance}
    (hw : WellFormed i) (hf : StrongConnectivityAugmentationFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤ 12 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨A, hA, hs, hreach⟩ := hf
  rw [hw.2.1, List.nil_append] at hreach
  have hn : i.1 ≤ (bitEncode i).length := by
    have := length_le_length_bitEncode i.2.2.1
    rw [hw.1.2.1] at this
    simp only [length_bitEncode_prod]
    omega
  have hD : ∀ a ∈ A.dedup, a.1 < i.1 ∧ a.2 < i.1 := fun a ha => hA a (List.mem_dedup.mp ha)
  have hlen : A.dedup.length ≤ i.1 * i.1 := by
    have := ((List.nodup_dedup A).subperm (l₂ := List.range i.1 ×ˢ List.range i.1)
      fun a ha => List.mem_product.mpr (by simpa using hD a ha)).length_le
    rwa [List.length_product, List.length_range] at this
  obtain ⟨L, hL, hLn, hrank⟩ : ∃ L : List (ℕ × ℕ), L.length = i.1 ∧
      (∀ a ∈ L, a.1 ≤ i.1 ∧ a.2 ≤ i.1) ∧ ∀ v < i.1, v = 0 ∨
        (∃ u, (u, v) ∈ A.dedup ∧ (rank L u).1 < (rank L v).1) ∧
          ∃ u, (v, u) ∈ A.dedup ∧ (rank L u).2 < (rank L v).2 := by
    rcases Nat.eq_zero_or_pos i.1 with h0 | h0
    · exact ⟨[], by simp [h0], by simp, by simp [h0]⟩
    obtain ⟨d, hd, hin⟩ := exists_rank (hreach ⟨0, h0⟩)
    obtain ⟨f, hf, hout⟩ := exists_rank fun v => Relation.reflTransGen_swap.mpr (hreach v ⟨0, h0⟩)
    have hget (v : Fin i.1) : rank (List.ofFn fun v => (d v, f v)) v = (d v, f v) := by
      rw [rank, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    refine ⟨List.ofFn fun v => (d v, f v), List.length_ofFn, ?_, fun v hv => ?_⟩
    · simp only [List.mem_ofFn]
      rintro _ ⟨v, rfl⟩
      exact ⟨(hd v).le, (hf v).le⟩
    · refine or_iff_not_imp_left.mpr fun h => ?_
      have hz : (⟨v, hv⟩ : Fin i.1) ≠ ⟨0, h0⟩ := fun e => h (congrArg Fin.val e)
      obtain ⟨a, ha, hda⟩ := hin _ hz
      obtain ⟨b, hb, hfb⟩ := hout _ hz
      rw [hget ⟨v, hv⟩]
      exact ⟨⟨a, List.mem_dedup.mpr ha, by rwa [hget]⟩, b, List.mem_dedup.mpr hb, by rwa [hget]⟩
  refine ⟨(A.dedup, L), check_iff.mpr ⟨hw, hD, ?_, hrank⟩, ?_⟩
  · exact (((List.dedup_sublist A).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans hs
  · have h₁ := length_encode_pairs_le fun a ha => (hD a ha).imp le_of_lt le_of_lt
    have h₂ := length_encode_pairs_le hLn
    rw [hL] at h₂
    have h₃ := h₁.trans (Nat.mul_le_mul_right _ hlen)
    rw [length_bitEncode_prod]
    generalize (bitEncode i).length = y at hn ⊢
    have h₄ : (i.1 + 1) ^ 3 ≤ (y + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    nlinarith

/-! ### Membership -/

/-- **STRONG CONNECTIVITY AUGMENTATION with weights 1 or 2 and no arcs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem strongConnectivityAugmentationWeightsOneTwo_mem_NP :
    strongConnectivityAugmentationWeightsOneTwoDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ StrongConnectivityAugmentationFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cp (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list cn)) cn)))
    (polyDecodable_prod dn (polyDecodable_prod dp (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list dn)) dn)))
    (polyCanonical_prod cp cp) (polyDecodable_prod dp dp) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) (Polynomial.C 12 * (Polynomial.X + 1) ^ 3) (fun i hi => ?_)
  · unfold strongConnectivityAugmentationWeightsOneTwoDec
    cases bitDecode (α := StrongConnectivityAugmentationInstance) x <;> simp
  · simpa using exists_certificate hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.StrongConnectivityAugmentationWeightsOneTwo
