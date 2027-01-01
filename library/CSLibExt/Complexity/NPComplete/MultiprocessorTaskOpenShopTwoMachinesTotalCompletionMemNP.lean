/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Two-processor MPT open shop with total completion time belongs to NP

A certificate for an instance `i` lists a completion bound for every job and the start times of
the operations, one row for each job. The check `check i w` asks that `i` is well formed, that the
completion bounds of the jobs of `i` add up to at most the bound of `i`, that every operation
finishes by the completion bound of its job, and that any two different operations of one job, or
of stages with a common processor, occupy disjoint time intervals. An entry that `w` leaves out
counts as `0`, so the check asks nothing about the shape of `w`.

* `check_iff`: the check passes exactly when `i` is well formed, the completion bounds of its jobs
  add up to at most its bound, every operation finishes by the completion bound of its job, and
  the start times form a schedule.
* `check_complete`: a well-formed instance `i` with a schedule within the bound has a passing
  certificate, the completion times and the start times of the schedule, whose encoding has at
  most `(2 |e(i)| + 1) ^ 3` bits, where `e(i)` is the encoding of `i`.
* `multiprocessorTaskOpenShopTwoMachinesTotalCompletion_mem_NP`: the problem belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion

open MetaMathlibExt BitstringEncoding
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := MultipurposeFlowShopThreeJobsInstance

/-- The completion bounds of the jobs, and for each job the list of its start times by stage. -/
private abbrev Certificate := List ℕ × List (List ℕ)

/-- The entry of the table `T` in row `j` and column `s`, or `0` when there is none. -/
private def entry (T : List (List ℕ)) (j s : ℕ) : ℕ := (T.getD j []).getD s 0

/-- The test that two lists have the same elements. -/
private def sameSet (a b : List ℕ) : Bool :=
  a.all (fun k => decide (k ∈ b)) && b.all fun k => decide (k ∈ a)

/-- The test that an instance is well formed. -/
private def shape (i : Input) : Bool :=
  decide (i.1 = 2) && !i.2.1.isEmpty && i.2.1.all (fun M => M.all fun k => decide (k < i.1)) &&
    decide (i.2.1.Pairwise fun a b => (!sameSet a b) = true) &&
    i.2.2.1.all (fun l => decide (l.length = i.2.1.length)) && decide (0 < i.2.2.1.length)

/-- The test that the time intervals `[a, a + p)` and `[b, b + q)` are disjoint. -/
private def apart (a p b q : ℕ) : Bool :=
  decide (p = 0) || decide (q = 0) || decide (a + p ≤ b) || decide (b + q ≤ a)

/-- The check of completion bounds `w.1` and start times `w.2` against a decoded instance `i`. It
asks that `i` is well formed, that the bounds of its jobs add up to at most the bound of `i`, that
every operation finishes by the bound of its job, and that any two different operations of one job,
or of stages with a common processor, occupy disjoint time intervals. -/
private def check (i : Input) (w : Certificate) : Bool :=
  shape i && decide (((List.range i.2.2.1.length).map fun j => w.1.getD j 0).sum ≤ i.2.2.2) &&
    (List.range i.2.2.1.length).all fun j => (List.range i.2.1.length).all fun s =>
      decide (entry w.2 j s + entry i.2.2.1 j s ≤ w.1.getD j 0) &&
        (List.range i.2.2.1.length).all fun k => (List.range i.2.1.length).all fun t =>
          decide (j = k ∧ s = t) ||
            !(decide (j = k) || (i.2.1.getD s []).any fun m => decide (m ∈ i.2.1.getD t [])) ||
            apart (entry w.2 j s) (entry i.2.2.1 j s) (entry w.2 k t) (entry i.2.2.1 k t)

private theorem shape_iff {i : Input} : shape i = true ↔ WellFormed i := by
  have h (a b : List ℕ) : sameSet a b = true ↔ a.toFinset = b.toFinset := by
    simp [sameSet, Finset.Subset.antisymm_iff, Finset.subset_iff]
  simp [shape, WellFormed, StagesWellFormed, List.Nodup, List.pairwise_map, ← h, and_assoc]

private theorem apart_iff {a p b q : ℕ} : apart a p b q = true ↔
    Disjoint (Finset.Ico a (a + p)) (Finset.Ico b (b + q)) := by
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h x hx hy
    omega
  · intro h
    have := @h (max a b)
    omega

private theorem schedule_iff {n : ℕ} {μ : List (List ℕ)} {p σ : Fin n → Fin μ.length → ℕ} :
    IsMPTOpenShopSchedule μ p σ ↔ ∀ j s k t, (j = k ∧ s = t) ∨
      ¬ (j = k ∨ ∃ m ∈ μ.get s, m ∈ μ.get t) ∨
        Disjoint (Finset.Ico (σ j s) (σ j s + p j s)) (Finset.Ico (σ k t) (σ k t + p k t)) := by
  constructor
  · rintro ⟨h₁, h₂⟩ j s k t
    by_cases hj : j = k
    · subst hj
      by_cases hs : s = t
      · exact .inl ⟨rfl, hs⟩
      · exact .inr (.inr (h₁ j s t hs))
    · by_cases hm : ∃ m ∈ μ.get s, m ∈ μ.get t
      · exact .inr (.inr (h₂ j s k t (by simp [hj]) hm))
      · exact .inr (.inl (not_or.2 ⟨hj, hm⟩))
  · intro h
    refine ⟨fun j s t hs => ?_, fun j s k t hne hm => ?_⟩
    · simpa [hs] using h j s j t
    · exact ((h j s k t).resolve_left fun e => hne (Prod.ext e.1 e.2)).resolve_left
        fun hn => hn (.inr hm)

private theorem check_iff {i : Input} {w : Certificate} : check i w = true ↔ WellFormed i ∧
    ∑ j : Job i, w.1.getD j 0 ≤ i.2.2.2 ∧
      (∀ (j : Job i) (s : Stage i), entry w.2 j s + processingTime i j s ≤ w.1.getD j 0) ∧
      IsMPTOpenShopSchedule i.2.1 (processingTime i) fun j s => entry w.2 j s := by
  have hp (j : Job i) (s : Stage i) : processingTime i j s = entry i.2.2.1 j s := by
    simp [processingTime, entry]
  have hμ (s : Stage i) : i.2.1.get s = i.2.1.getD s [] := by simp
  have hs : ((List.range i.2.2.1.length).map fun j => w.1.getD j 0).sum =
      ∑ j : Job i, w.1.getD j 0 := (Fin.sum_univ_eq_sum_range (fun j => w.1.getD j 0) _).symm
  simp only [check, hs, schedule_iff, hp, hμ, apart_iff, shape_iff, Fin.ext_iff, Fin.forall_iff,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_range, decide_eq_true_eq, forall_and, and_assoc, or_assoc]

/-- **Completeness.** A well-formed instance `i` with a schedule within the bound has a passing
certificate, the completion times and the start times of the schedule, whose encoding has at most
`(2 |e(i)| + 1) ^ 3` bits, where `e(i)` is the encoding of `i`. -/
private theorem check_complete {i : Input} (hw : WellFormed i)
    (hf : MultiprocessorTaskOpenShopTwoMachinesTotalCompletionFeasible i) :
    ∃ w : Certificate, check i w = true ∧
      (bitEncode w).length ≤ (2 * (bitEncode i).length + 1) ^ 3 := by
  obtain ⟨σ, hs, hK⟩ := hf
  have hc (j : Job i) : completionTime (processingTime i) σ j ≤ i.2.2.2 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
  have ht (j : Job i) (s : Stage i) :
      σ j s + processingTime i j s ≤ completionTime (processingTime i) σ j :=
    Finset.le_sup (f := fun s => σ j s + processingTime i j s) (Finset.mem_univ s)
  have hj := (PolyRaw.length_le_encode_list i.2.2.1).trans ((PolyRaw.length_encode_fst_le _).trans
    ((PolyRaw.length_encode_snd_le _).trans (PolyRaw.length_encode_snd_le i)))
  have hr := (PolyRaw.length_le_encode_list i.2.1).trans ((PolyRaw.length_encode_fst_le _).trans
    (PolyRaw.length_encode_snd_le i))
  have hn {a : ℕ} (h : a ≤ i.2.2.2) : (bitEncode a).length ≤ (bitEncode i).length :=
    (PolyRaw.length_encode_nat_mono h).trans ((PolyRaw.length_encode_snd_le _).trans
      ((PolyRaw.length_encode_snd_le _).trans (PolyRaw.length_encode_snd_le i)))
  have hl {α : Type} [BitstringEncoding α] {n B : ℕ} (f : Fin n → α)
      (h : n ≤ (bitEncode i).length) (hf : ∀ j, (bitEncode (f j)).length ≤ B) :
      (bitEncode (List.ofFn f)).length ≤ (bitEncode i).length * (2 * B + 1) :=
    (PolyRaw.length_encode_list_le _ B (by simpa using hf)).trans
      (Nat.mul_le_mul_right _ (by simpa using h))
  refine ⟨(List.ofFn (completionTime (processingTime i) σ), List.ofFn fun j => List.ofFn (σ j)),
    check_iff.2 ⟨hw, ?_⟩, ?_⟩
  · simpa [entry] using ⟨hK, ht, hs⟩
  · have h₁ := hl _ hj fun j => hn (hc j)
    have h₂ := hl _ hj fun j => hl (σ j) hr fun s =>
      hn ((Nat.le_add_right _ _).trans ((ht j s).trans (hc j)))
    rw [PolyRaw.length_encode_prod]
    nlinarith

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw fun z : Input × Certificate => check z.1 z.2 := by
  have h : PolyRaw fun z : Input × Certificate =>
      decide (z.1.2.1.Pairwise fun a b => (!sameSet a b) = true) :=
    PolyRaw.listPairwise (by fun_prop) (by unfold sameSet; fun_prop)
  unfold check shape apart entry
  fun_prop

/-- **`OMPT2||ΣC_i` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopTwoMachinesTotalCompletion_mem_NP :
    multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cm := polyCanonical_list (polyCanonical_list cn)
  have dn := polyDecodable_nat
  have dm := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod cm (polyCanonical_prod cm cn)))
    (polyDecodable_prod dn (polyDecodable_prod dm (polyDecodable_prod dm dn)))
    (polyCanonical_prod (polyCanonical_list cn) cm) (polyDecodable_prod (polyDecodable_list dn) dm)
    (P := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopTwoMachinesTotalCompletionFeasible i)
    (fun x => ?_) polyRaw_check (fun i w h => ?_) ((2 * Polynomial.X + 1) ^ 3)
    fun i hi => by simpa using check_complete hi.1 hi.2
  · cases hx : bitDecode (α := Input) x <;>
      simp [multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec, hx]
  · obtain ⟨hw, hK, ht, hs⟩ := check_iff.1 h
    exact ⟨hw, _, hs, (Finset.sum_le_sum fun j _ => Finset.sup_le fun s _ => ht j s).trans hK⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion
