/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DomaticNumberDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DOMATIC NUMBER belongs to NP

For a well-formed instance `(n, E, K)`, the domatic number is at least `K ≥ 1` exactly when some
map `c : Fin n → Fin K` has every block `c⁻¹(j)` dominating: merging the blocks `c⁻¹(j)` with
`j ≥ K - 1` into one keeps every block dominating (`feasible_iff`).

The verifier checks the edge list and `0 < K ≤ n` directly. For a well-formed instance with
`K = 1`, the empty list suffices: the whole vertex set dominates. For `K ≥ 2` the verifier requires
one color per vertex. For each vertex and color, it searches the list for a vertex of that color
equal or adjacent to the given vertex. It ranges over positions in the list, not up to the binary
input `n`.

For `K ≥ 2` every vertex of a yes-instance has a neighbour, so `n ≤ 2 |E|`. Thus a yes-instance
with canonical encoding of length `m` has an accepted certificate of encoded length at most
`m (2m + 1)`. The shared typed verifier theorem handles decoding the instance and certificate.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DomaticNumber

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Exactly `K` dominating blocks -/

-- Merging the blocks `c⁻¹(j)` with `j ≥ K - 1` into one keeps every block dominating, so for
-- `K ≥ 1` the domatic number is at least `K` exactly when some map into `Fin K` has dominating
-- blocks.
private theorem feasible_iff {i : DomaticNumberInstance} (hK : 0 < i.2.2) :
    DomaticNumberFeasible i ↔
      ∃ c : Fin i.1 → Fin i.2.2, ∀ j, (Graph i).IsDominating {v | c v = j} := by
  constructor
  · rintro ⟨k, hk, c, hc⟩
    refine ⟨fun v => ⟨min (c v) (i.2.2 - 1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩,
      fun j v => ?_⟩
    have hj : (j : ℕ) < k := lt_of_lt_of_le j.isLt hk
    have hmin : ∀ u, c u = ⟨j, hj⟩ →
        (⟨min (c u) (i.2.2 - 1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩ : Fin i.2.2) =
          j := by
      intro u hu
      ext
      simp only [hu]
      exact Nat.min_eq_left (by have := j.isLt; omega)
    rcases hc ⟨j, hj⟩ v with h | ⟨u, hu, hadj⟩
    · exact Or.inl (hmin v h)
    · exact Or.inr ⟨u, hmin u hu, hadj⟩
  · rintro ⟨c, hc⟩
    exact ⟨i.2.2, le_rfl, c, hc⟩

-- With at least two dominating blocks every vertex has a neighbour: a block that misses the
-- vertex contains one.
private theorem exists_adj_of_two_le {n K : ℕ} {G : SimpleGraph (Fin n)} (hK : 2 ≤ K)
    {c : Fin n → Fin K} (hc : ∀ j, G.IsDominating {v | c v = j}) (v : Fin n) :
    ∃ u, G.Adj u v := by
  have hj : ∃ j : Fin K, c v ≠ j := by
    by_cases h : (c v : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun he => by simp [he] at h⟩
    · exact ⟨⟨0, by omega⟩, fun he => h (by rw [he])⟩
  obtain ⟨j, hj⟩ := hj
  rcases hc j v with h | ⟨u, -, hadj⟩
  · exact absurd h hj
  · exact ⟨u, hadj⟩

-- When every vertex has a neighbour, every vertex is an endpoint of a listed edge, so
-- `n ≤ 2 |E|`.
private theorem le_two_mul_length {n : ℕ} {E : List (ℕ × ℕ)}
    (h : ∀ v, ∃ u, (Cslib.Complexity.Karp.edgeGraph n E).Adj u v) : n ≤ 2 * E.length := by
  classical
  have hsub : Finset.range n ⊆ (E.flatMap fun e => [e.1, e.2]).toFinset := by
    intro v hv
    obtain ⟨u, hu⟩ := h ⟨v, Finset.mem_range.mp hv⟩
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hu
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rcases hu.2 with he | he
    · exact ⟨_, he, Or.inr rfl⟩
    · exact ⟨_, he, Or.inl rfl⟩
  calc n = (Finset.range n).card := (Finset.card_range n).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (E.flatMap fun e => [e.1, e.2]).length := List.toFinset_card_le _
    _ = 2 * E.length := by simp [List.length_flatMap, List.map_const', Nat.mul_comm]

/-! ### The check on decoded instances -/

/-- Check well-formedness and, unless `K = 1`, check that `C` lists `n` colors below `K` and
that each vertex sees every color in its closed neighbourhood. -/
private def check (i : DomaticNumberInstance) (C : List ℕ) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  let vs := List.range C.length
  decide (WellFormed i ∧ (i.2.2 = 1 ∨
    C.length = i.1 ∧ (∀ j ∈ C, j < i.2.2) ∧
    ∀ v ∈ vs, ∀ j ∈ vs.take i.2.2, ∃ u ∈ vs, C.getD u 0 = j ∧
      (u = v ∨ (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1)))

private theorem polyCheck : PolyRaw (fun z : DomaticNumberInstance × List ℕ => check z.1 z.2) := by
  simp only [check, WellFormed, ← List.dedup_eq_self, List.decide_forall_mem,
    List.decide_exists_mem, ne_eq, decide_not, ← Nat.not_lt, Bool.decide_and, Bool.decide_or]
  fun_prop

/-- **Soundness.** If the list passes the check, the instance is well formed and has a
partition into at least `K` dominating blocks. -/
private theorem check_sound (i : DomaticNumberInstance) (C : List ℕ) (h : check i C = true) :
    WellFormed i ∧ DomaticNumberFeasible i := by
  obtain ⟨n, E, K⟩ := i
  simp only [check, decide_eq_true_eq, List.take_range, List.mem_range] at h
  obtain ⟨hw, h⟩ := h
  refine ⟨hw, (feasible_iff hw.2.1).mpr ?_⟩
  rcases h with rfl | ⟨hlen, hC, hdom⟩
  · exact ⟨fun _ => 0, fun _ _ => Or.inl (Subsingleton.elim _ _)⟩
  · rw [hlen, min_eq_left hw.2.2] at hdom
    have hcol (v : Fin n) : C.getD v 0 < K := by
      rw [List.getD_eq_getElem _ _ (hlen ▸ v.isLt)]
      exact hC _ (List.getElem_mem _)
    refine ⟨fun v => ⟨C.getD v 0, hcol v⟩, fun j v => ?_⟩
    obtain ⟨u, hu, hcu, hadj⟩ := hdom v v.isLt j j.isLt
    by_cases huv : u = v
    · subst u
      exact Or.inl (Fin.ext hcu)
    · refine Or.inr ⟨⟨u, hu⟩, Fin.ext hcu, ?_⟩
      rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun he => huv (congrArg Fin.val he), hadj.resolve_left huv⟩

/-- **Completeness.** A well-formed, feasible instance with canonical encoding of length `m`
has a passing color list of encoded length at most `m (2m + 1)`. -/
private theorem exists_check (i : DomaticNumberInstance)
    (h : WellFormed i ∧ DomaticNumberFeasible i) :
    ∃ C, check i C = true ∧
      (bitEncode C).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hf⟩ := h
  by_cases hK : K = 1
  · refine ⟨[], ?_, Nat.zero_le _⟩
    simp only [check, decide_eq_true_eq]
    exact ⟨hw, Or.inl hK⟩
  obtain ⟨c, hc⟩ := (feasible_iff hw.2.1).mp hf
  have hKn : K ≤ n := hw.2.2
  let C := List.ofFn fun v => (c v : ℕ)
  have hlen : C.length = n := List.length_ofFn
  have hC : ∀ j ∈ C, j < K := by
    intro j hj
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hj
    exact (c v).isLt
  refine ⟨C, ?_, ?_⟩
  · have hget (v : Fin n) : C.getD v 0 = c v := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact v.isLt)]
      exact List.getElem_ofFn _
    simp only [check, decide_eq_true_eq, List.take_range, List.mem_range, hlen, min_eq_left hKn,
      true_and]
    refine ⟨hw, Or.inr ⟨hC, ?_⟩⟩
    intro v hv j hj
    rcases hc ⟨j, hj⟩ ⟨v, hv⟩ with h | ⟨u, hu, hadj⟩
    · exact ⟨v, hv, (hget ⟨v, hv⟩).trans (congrArg Fin.val h), Or.inl rfl⟩
    · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
      exact ⟨u, u.isLt, (hget u).trans (congrArg Fin.val hu), Or.inr hadj.2⟩
  · have hK0 : 0 < K := hw.2.1
    have hK2 : 2 ≤ K := by omega
    have hnE : n ≤ 2 * E.length := le_two_mul_length (exists_adj_of_two_le hK2 hc)
    have hn : n ≤ (bitEncode (n, E, K)).length := by
      simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
      have := PolyRaw.length_le_encode_list E
      omega
    exact bounded_nat_list_encode_length_le C _ (hlen.le.trans hn)
      fun x hx => (hC x hx).trans_le (hKn.trans hn)

/-- **DOMATIC NUMBER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem domaticNumber_mem_NP :
    domaticNumberDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DomaticNumberFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyCheck check_sound (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases h : bitDecode (α := DomaticNumberInstance) x <;> simp [domaticNumberDec, h]
  · intro i hi
    simpa using exists_check i hi

end MetaMathlibExt.Complexity.NPComplete.DomaticNumber
