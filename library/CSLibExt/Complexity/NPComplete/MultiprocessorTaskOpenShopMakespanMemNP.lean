/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MPT open shop with a makespan bound belongs to NP

A certificate supplies a table of binary start and finish times and a list of indices.
Checking that the list contains both dimensions and is closed under predecessors lets
`eachIndex` quantify over the indices of either input list. Only listed processors are
compared, and the verifier never loops up to the processor count or the time bound.

The time table merely supplies two numbers per lookup. Even on a malformed table the
lookups are total, and the verifier checks their values for every task and every pair of
conflicting tasks. For completeness a rectangular table and all indices up to the input
length suffice.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespan

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open MultiprocessorTaskOpenShopThreeMachines (MultiprocessorTaskOpenShopThreeMachinesFeasible)

private abbrev Input := MultipurposeFlowShopThreeJobsInstance
private abbrev Cert := List ℕ × List (List (ℕ × ℕ))

/-! ### Loops over job and stage indices -/

private def indicesOk (i : Input) (l : List ℕ) :=
  l.all (fun n => decide (n - 1 ∈ l)) && decide (i.2.1.length ∈ l) && decide (i.2.2.1.length ∈ l)

private def eachIndex (l : List ℕ) (n : ℕ) (P : ℕ → Bool) :=
  l.all fun k => !decide (k < n) || P k

private def tasks (i : Input) (l : List ℕ) (P : ℕ → ℕ → Bool) :=
  eachIndex l i.2.2.1.length fun j => eachIndex l i.2.1.length (P j)

private theorem eachIndex_iff {l : List ℕ} {n : ℕ} (hd : ∀ k ∈ l, k - 1 ∈ l) (hn : n ∈ l)
    (P : ℕ → Bool) : eachIndex l n P = true ↔ ∀ k : Fin n, P k = true := by
  simp only [eachIndex, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, or_iff_not_imp_left, not_not]
  constructor
  · intro h k
    have hk : k.val ∈ l := Nat.decreasingInduction (motive := fun j _ => j ∈ l)
      (fun j _ hj => hd (j + 1) hj) hn k.isLt.le
    exact h k hk k.isLt
  · exact fun h k _ hk => h ⟨k, hk⟩

private theorem tasks_iff {i : Input} {l : List ℕ} (hi : indicesOk i l = true) (P : ℕ → ℕ → Bool) :
    tasks i l P = true ↔ ∀ j : Job i, ∀ s : Stage i, P j s = true := by
  simp only [indicesOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hi
  obtain ⟨⟨hd, hs⟩, hj⟩ := hi
  simp only [tasks, eachIndex_iff hd hj, eachIndex_iff hd hs]

/-! ### Well-formedness -/

private def different (xs ys : List ℕ) :=
  !(xs.all (fun k => decide (k ∈ ys)) && ys.all (fun k => decide (k ∈ xs)))

private def shape (i : Input) :=
  decide (0 < i.1) && decide (0 < i.2.1.length) &&
    i.2.1.all (fun row => row.all fun k => decide (k < i.1)) &&
    decide (i.2.1.Pairwise fun xs ys => different xs ys = true) &&
    i.2.2.1.all (fun row => decide (row.length = i.2.1.length))

private theorem shape_iff (i : Input) : shape i = true ↔ WellFormed i := by
  have diff (xs ys : List ℕ) : different xs ys = true ↔ xs.toFinset ≠ ys.toFinset := by
    simp only [different, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq, ne_eq, Finset.Subset.antisymm_iff,
      Finset.subset_iff, List.mem_toFinset]
  simp only [shape, WellFormed, StagesWellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.length_pos_iff, List.Nodup, List.pairwise_map, diff, and_assoc]

/-! ### Reading a schedule from the certificate -/

private def cell (w : Cert) (j s : ℕ) := (w.2.getD j []).getD s (0, 0)

private def taskOk (i : Input) (w : Cert) (j s : ℕ) :=
  let p := cell w j s
  decide (p.2 = p.1 + (i.2.2.1.getD j []).getD s 0) && decide (p.2 ≤ i.2.2.2)

private def pairOk (i : Input) (w : Cert) (j s k t : ℕ) :=
  let p := cell w j s
  let q := cell w k t
  let shared := (i.2.1.getD s []).any fun a => decide (a ∈ i.2.1.getD t [])
  (decide (j = k) && decide (s = t)) || !(decide (j = k) || shared) ||
    decide (p.1 = p.2) || decide (q.1 = q.2) || decide (p.2 ≤ q.1) || decide (q.2 ≤ p.1)

private def compatible (i : Input) (w : Cert) :=
  tasks i w.1 fun j s => tasks i w.1 (pairOk i w j s)

private def check (i : Input) (w : Cert) :=
  indicesOk i w.1 && shape i && tasks i w.1 (taskOk i w) && compatible i w

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun z : Input × Cert => check z.1 z.2) := by
  have hshape : PolyRaw (fun z : Input × Cert => shape z.1) := by
    unfold shape
    refine PolyRaw.and_comp (PolyRaw.and_comp (by fun_prop) ?_) (by fun_prop)
    exact PolyRaw.listPairwise (R := fun _ => different) (by fun_prop)
      (by unfold different; fun_prop)
  unfold check indicesOk compatible tasks eachIndex taskOk pairOk cell
  fun_prop

private def begins (i : Input) (w : Cert) (j : Job i) (s : Stage i) := (cell w j s).1
private def ends (i : Input) (w : Cert) (j : Job i) (s : Stage i) := (cell w j s).2

private theorem separated_iff (a b c e : ℕ) :
    (a = a + b ∨ c = c + e ∨ a + b ≤ c ∨ c + e ≤ a) ↔
      Disjoint (Finset.Ico a (a + b)) (Finset.Ico c (c + e)) := by
  simp only [Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h k h₁ h₂
    omega
  · intro h
    by_contra! hbad
    exact h (a := max a c) (by omega) (by omega)

private theorem compatible_iff {i : Input} {w : Cert} (hi : indicesOk i w.1 = true)
    (he : ∀ j s, ends i w j s = begins i w j s + processingTime i j s) :
    compatible i w = true ↔ IsMPTOpenShopSchedule i.2.1 (processingTime i) (begins i w) := by
  have hp (j : Job i) (s : Stage i) (k : Job i) (t : Stage i) :
      pairOk i w j s k t = true ↔
        ((j = k ∧ s = t) ∨ ¬(j = k ∨ ∃ a, a ∈ i.2.1.get s ∧ a ∈ i.2.1.get t)) ∨
        Disjoint (Finset.Ico (begins i w j s) (begins i w j s + processingTime i j s))
          (Finset.Ico (begins i w k t) (begins i w k t + processingTime i k t)) := by
    unfold ends begins at he
    simp only [pairOk, he, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, ← separated_iff, begins, or_assoc, Fin.val_inj,
      List.getD_eq_get, List.any_eq_true]
  simp only [compatible, tasks_iff hi, hp]
  constructor
  · intro h
    constructor
    · intro j s t hst
      exact (h j s j t).resolve_left (by simp [hst])
    · intro j s k t hne hshare
      exact (h j s k t).resolve_left (by
        rintro (⟨rfl, rfl⟩ | hn)
        · exact hne rfl
        · exact hn (.inr hshare))
  · rintro ⟨hjob, hshared⟩ j s k t
    by_cases h : j = k
    · subst k
      by_cases heq : s = t
      · exact .inl (.inl ⟨rfl, heq⟩)
      · exact .inr (hjob j s t heq)
    · by_cases hst : ∃ a, a ∈ i.2.1.get s ∧ a ∈ i.2.1.get t
      · exact .inr (hshared j s k t (by simp [h]) hst)
      · exact .inl (.inr (fun h' => h'.elim h hst))

private theorem check_iff (i : Input) (w : Cert) :
    check i w = true ↔ indicesOk i w.1 = true ∧ WellFormed i ∧
      (∀ j s, ends i w j s = begins i w j s + processingTime i j s) ∧
      IsMPTOpenShopSchedule i.2.1 (processingTime i) (begins i w) ∧
      ∀ j, completionTime (processingTime i) (begins i w) j ≤ i.2.2.2 := by
  simp only [check, Bool.and_eq_true, and_assoc, shape_iff]
  refine and_congr_right fun hi => and_congr_right fun _ => ?_
  rw [tasks_iff hi]
  simp only [taskOk, Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_get, processingTime,
    completionTime, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨ht, hc⟩
    have h : ∀ j s, ends i w j s = begins i w j s + processingTime i j s := fun j s => (ht j s).1
    exact ⟨h, (compatible_iff hi h).mp hc, fun j s => (h j s).symm.le.trans (ht j s).2⟩
  · rintro ⟨h, hc, ht⟩
    exact ⟨fun j s => ⟨h j s, (h j s).le.trans (ht j s)⟩, (compatible_iff hi h).mpr hc⟩

/-! ### A short certificate for every feasible schedule -/

private def witness (i : Input) (σ : Job i → Stage i → ℕ) : Cert :=
  (List.range ((bitEncode i).length + 1), List.ofFn fun j : Job i =>
    List.ofFn fun s : Stage i => (σ j s, σ j s + processingTime i j s))

private theorem inputBounds (i : Input) :
    i.2.1.length ≤ (bitEncode i).length ∧ i.2.2.1.length ≤ (bitEncode i).length ∧
      i.2.2.2.size ≤ (bitEncode i).length := by
  have hs := PolyRaw.length_le_encode_list i.2.1
  have hj := PolyRaw.length_le_encode_list i.2.2.1
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem short_witness {i : Input} {σ : Job i → Stage i → ℕ}
    (ht : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    (bitEncode (witness i σ)).length ≤ 26 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨hs, hj, hk⟩ := inputBounds i
  let N := (bitEncode i).length + 1
  have hL := bounded_nat_list_encode_length_le (List.range N) N (by simp)
    (fun _ h => List.mem_range.mp h)
  let row (j : Job i) := List.ofFn fun s : Stage i => (σ j s, σ j s + processingTime i j s)
  have hrow (j : Job i) : (bitEncode (row j)).length ≤ N * (2 * (3 * N + 1) + 1) := by
    refine (PolyRaw.length_encode_list_le _ (3 * N + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by simp only [row, List.length_ofFn]; omega))
    intro p hp
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp
    have he : σ j s + processingTime i j s ≤ i.2.2.2 :=
      (Finset.sup_le_iff.mp (ht j)) s (Finset.mem_univ _)
    have hend := (Nat.size_le_size he).trans hk
    have hstart := (Nat.size_le_size (Nat.le_add_right (σ j s) (processingTime i j s))).trans hend
    simp only [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have htable : (bitEncode (List.ofFn row)).length ≤ N * (2 * (N * (2 * (3 * N + 1) + 1)) + 1) := by
    refine (PolyRaw.length_encode_list_le _ _ ?_).trans
      (Nat.mul_le_mul_right _ (by rw [List.length_ofFn]; omega))
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact hrow j
  rw [PolyRaw.length_encode_prod]
  change 2 * (bitEncode (List.range N)).length + 1 + (bitEncode (List.ofFn row)).length ≤ 26 * N ^ 3
  have hN : 1 ≤ N := Nat.succ_pos _
  have h₂ := Nat.le_mul_of_pos_right N hN
  have h₃ := Nat.le_mul_of_pos_right (N * N) hN
  nlinarith

private theorem complete {i : Input} (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    (hs : IsMPTOpenShopSchedule i.2.1 (processingTime i) σ)
    (ht : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    check i (witness i σ) = true := by
  have hi : indicesOk i (witness i σ).1 = true := by
    obtain ⟨h₁, h₂, -⟩ := inputBounds i
    simp only [indicesOk, witness, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.mem_range]
    exact ⟨⟨fun n hn => by omega, by omega⟩, by omega⟩
  have cell_eq (j : Job i) (s : Stage i) :
      cell (witness i σ) j s = (σ j s, σ j s + processingTime i j s) := by
    simp [cell, witness, List.getD_eq_getElem?_getD]
  have hstart : begins i (witness i σ) = σ := by
    funext j s
    simp only [begins, cell_eq]
  apply (check_iff i _).mpr
  rw [hstart]
  exact ⟨hi, hw, fun j s => by simp only [ends, cell_eq], hs, ht⟩

/-- **`OMPT||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopMakespan_mem_NP :
    multiprocessorTaskOpenShopMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hc := polyCanonical_list (polyCanonical_list cn)
  have hd := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopThreeMachinesFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod hc (polyCanonical_prod hc cn)))
    (polyDecodable_prod dn (polyDecodable_prod hd (polyDecodable_prod hd dn)))
    (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cn))))
    (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn))))
    ?_ polyCheck ?_ (Polynomial.C 26 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [multiprocessorTaskOpenShopMakespanDec, hx]
  · intro i w h
    obtain ⟨-, hw, -, hs, ht⟩ := (check_iff i w).mp h
    exact ⟨hw, begins i w, hs, ht⟩
  · rintro i ⟨hw, σ, hs, ht⟩
    exact ⟨witness i σ, complete hw hs ht, by simpa using short_witness ht⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopMakespan
