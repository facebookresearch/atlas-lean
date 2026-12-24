/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Partition
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimesDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# PARTITION reduces to preemptive weighted completion time with release times

A long separator job released halfway through the ordinary workload forces a partition.
Its weight forces immediate processing, and its length makes any shortfall in the weight
completed before its release exceed the cost budget. The encoding uses binary arithmetic
and bounded scans, including validation of malformed inputs and removal of zero entries.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes

open WeightedCompletionTimeWithReleaseTimes Partition BitstringEncoding

private def spanLength (b : ℕ) := 4 * b * b + 1
private def allowance (b : ℕ) := b * spanLength b + 4 * b * b
private def separatorWeight (b : ℕ) := allowance b + 1
private def bound (b : ℕ) := separatorWeight b * (b + spanLength b) + allowance b
private def instanceOf (b : ℕ) (ds : List ℕ) :
    WeightedCompletionTimeWithReleaseTimesInstance :=
  ((spanLength b, b, separatorWeight b) :: ds.map (fun d => (d, 0, d)), bound b)

private theorem slots_lt {n : ℕ} (S : Fin n → Finset ℕ) (t : Fin n) {u : ℕ}
    (hu : u ∈ S t) : u < completionTime S t := by
  have := Finset.le_sup (f := id) hu
  simp only [id_eq] at this
  exact Nat.lt_succ_of_le this

private theorem end_le {n : ℕ} (S : Fin n → Finset ℕ) (t : Fin n) {c : ℕ}
    (hc : 0 < c) (h : ∀ u ∈ S t, u < c) : completionTime S t ≤ c := by
  have : (S t).sup id ≤ c - 1 := Finset.sup_le fun u hu => by
    have := h u hu
    simp only [id_eq]
    omega
  unfold completionTime
  omega

private theorem pack {us ds : List ℕ} (hu : us.Sublist ds)
    (hp : ∀ d ∈ ds, 0 < d) (l r e f : ℕ) (her : e ≤ r)
    (hl : l + us.sum ≤ e) (hr : r + ds.sum ≤ f + us.sum) :
    ∃ S : Fin ds.length → Finset ℕ,
      IsPreemptiveOneProcessorSchedule ds.get S ∧
      (∀ t u, u ∈ S t → (l ≤ u ∧ u < e) ∨ (r ≤ u ∧ u < f)) ∧
      ∑ t, ds.get t * completionTime S t ≤ us.sum * e + (ds.sum - us.sum) * f := by
  induction hu generalizing l r with
  | slnil =>
    exact ⟨Fin.elim0, ⟨by intro t; exact t.elim0, by intro t; exact t.elim0⟩,
      by intro t; exact t.elim0, by simp⟩
  | @cons us ds d hu ih =>
    simp only [List.length_cons] at *
    have hd := hp d (by simp)
    have hsum := hu.sum_le_sum (fun _ _ => Nat.zero_le _)
    have hp' : ∀ a ∈ ds, 0 < a := fun a ha => hp a (by simp [ha])
    obtain ⟨S, hs, hw, hc⟩ := ih hp' l (r + d) (by omega) hl (by
      simp only [List.sum_cons] at hr; omega)
    let T : Fin (d :: ds).length → Finset ℕ := Fin.cons (Finset.Ico r (r + d)) S
    have hT : completionTime T 0 ≤ f := end_le T 0 (by
      simp only [List.sum_cons] at hr
      omega) (by
      intro u hu
      change u ∈ Finset.Ico r (r + d) at hu
      simp only [Finset.mem_Ico] at hu
      simp only [List.sum_cons] at hr
      omega)
    refine ⟨T, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ (fun j => ?_) t
      · simp [T]
      · simpa [T] using hs.1 j
    · intro t t'
      refine Fin.cases ?_ (fun i => ?_) t
      · intro hne
        refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) t' hne
        apply Finset.disjoint_left.mpr
        intro u hu hv
        have hh := hw j u hv
        simp only [T, Fin.cons_zero, Finset.mem_Ico] at hu
        omega
      · intro hne
        refine Fin.cases (fun _ => ?_) (fun j h => ?_) t' hne
        · apply Disjoint.symm
          apply Finset.disjoint_left.mpr
          intro u hu hv
          have hh := hw i u hv
          simp only [T, Fin.cons_zero, Finset.mem_Ico] at hu
          omega
        · exact hs.2 (fun h' => h (congrArg Fin.succ h'))
    · intro t u
      refine Fin.cases ?_ (fun j hu => ?_) t
      · intro hu
        right
        simp only [T, Fin.cons_zero, Finset.mem_Ico] at hu
        simp only [List.sum_cons] at hr
        omega
      · have hh := hw j u hu
        omega
    · rw [Fin.sum_univ_succ]
      change d * completionTime T 0 + ∑ j, ds.get j * completionTime S j ≤ _
      have hmul := Nat.mul_le_mul_left d hT
      simp only [List.sum_cons]
      have he : d + ds.sum - us.sum = d + (ds.sum - us.sum) := by omega
      rw [he, Nat.add_mul]
      omega
  | @cons_cons us ds d hu ih =>
    simp only [List.length_cons] at *
    have hd := hp d (by simp)
    have hsum := hu.sum_le_sum (fun _ _ => Nat.zero_le _)
    have hp' : ∀ a ∈ ds, 0 < a := fun a ha => hp a (by simp [ha])
    simp only [List.sum_cons] at hl hr ⊢
    obtain ⟨S, hs, hw, hc⟩ := ih hp' (l + d) r her (by omega) (by omega)
    let T : Fin (d :: ds).length → Finset ℕ := Fin.cons (Finset.Ico l (l + d)) S
    have hT : completionTime T 0 ≤ e := end_le T 0 (by omega) (by
      intro u hu
      change u ∈ Finset.Ico l (l + d) at hu
      simp only [Finset.mem_Ico] at hu
      omega)
    refine ⟨T, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro t
      refine Fin.cases ?_ (fun j => ?_) t
      · simp [T]
      · simpa [T] using hs.1 j
    · intro t t'
      refine Fin.cases ?_ (fun i => ?_) t
      · intro hne
        refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) t' hne
        apply Finset.disjoint_left.mpr
        intro u hu hv
        have hh := hw j u hv
        simp only [T, Fin.cons_zero, Finset.mem_Ico] at hu
        omega
      · intro hne
        refine Fin.cases (fun _ => ?_) (fun j h => ?_) t' hne
        · apply Disjoint.symm
          apply Finset.disjoint_left.mpr
          intro u hu hv
          have hh := hw i u hv
          simp only [T, Fin.cons_zero, Finset.mem_Ico] at hu
          omega
        · exact hs.2 (fun h' => h (congrArg Fin.succ h'))
    · intro t u
      refine Fin.cases ?_ (fun j hu => ?_) t
      · intro hu
        left
        simp only [T, Fin.cons_zero, Finset.mem_Ico] at hu
        omega
      · have hh := hw j u hu
        omega
    · rw [Fin.sum_univ_succ]
      change d * completionTime T 0 + ∑ j, ds.get j * completionTime S j ≤ _
      have hmul := Nat.mul_le_mul_left d hT
      rw [Nat.add_mul, Nat.add_sub_add_left]
      omega

private theorem extract (ds : List ℕ) (S : Fin ds.length → Finset ℕ)
    (hs : IsPreemptiveOneProcessorSchedule ds.get S) (A : Finset ℕ) (c : ℕ)
    (hc : ∀ t, S t ⊆ A ∨ c ≤ completionTime S t) :
    ∃ us : List ℕ, us.Sublist ds ∧ us.sum ≤ A.card ∧
      (ds.sum - us.sum) * c ≤ ∑ t, ds.get t * completionTime S t := by
  classical
  induction ds generalizing A with
  | nil => exact ⟨[], .slnil, by simp, by simp⟩
  | cons d ds ih =>
    simp only [List.length_cons] at *
    let T : Fin ds.length → Finset ℕ := fun t => S t.succ
    have ht : IsPreemptiveOneProcessorSchedule ds.get T :=
      ⟨fun t => hs.1 t.succ, fun i j hij => hs.2 (fun h => hij (Fin.succ_injective _ h))⟩
    have hcard : (S 0).card = d := hs.1 0
    have hdis (t : Fin ds.length) : Disjoint (T t) (S 0) :=
      hs.2 (by simp)
    by_cases h0 : S 0 ⊆ A
    · obtain ⟨us, hu, ha, hb⟩ := ih T ht (A \ S 0) (by
        intro t
        rcases hc t.succ with h | h
        · left
          exact fun u hu => Finset.mem_sdiff.mpr
            ⟨h hu, fun hv => Finset.disjoint_left.mp (hdis t) hu hv⟩
        · exact Or.inr h)
      have hsize := Finset.card_sdiff_add_card_eq_card h0
      refine ⟨d :: us, hu.cons_cons d, ?_, ?_⟩
      · simp only [List.sum_cons]
        omega
      · rw [List.sum_cons, List.sum_cons, Nat.add_sub_add_left, Fin.sum_univ_succ]
        exact hb.trans (Nat.le_add_left _ _)
    · obtain ⟨us, hu, ha, hb⟩ := ih T ht A (fun t => hc t.succ)
      have hlate : c ≤ completionTime S 0 := (hc 0).resolve_left h0
      have hsum := hu.sum_le_sum (fun _ _ => Nat.zero_le _)
      refine ⟨us, hu.cons d, ha, ?_⟩
      rw [List.sum_cons, Fin.sum_univ_succ]
      have he : d + ds.sum - us.sum = d + (ds.sum - us.sum) := by omega
      rw [he, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left d hlate) hb

private theorem instance_wellFormed (b : ℕ) (ds : List ℕ)
    (hp : ∀ d ∈ ds, 0 < d) : WellFormed (instanceOf b ds) := by
  constructor
  · intro x hx
    simp only [instanceOf, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨d, hd, rfl⟩
    · simp [spanLength, separatorWeight]
    · exact ⟨hp d hd, hp d hd⟩
  · dsimp [instanceOf, bound, separatorWeight, spanLength, allowance]
    positivity

private theorem feasible_slots (b : ℕ) (ds : List ℕ) :
    PreemptiveWeightedCompletionTimeWithReleaseTimesFeasible (instanceOf b ds) ↔
      ∃ S : Fin (ds.length + 1) → Finset ℕ,
        (S 0).card = spanLength b ∧
        (∀ t, (S t.succ).card = ds.get t) ∧
        (Pairwise fun t t' => Disjoint (S t) (S t')) ∧
        (∀ u ∈ S 0, b ≤ u) ∧
        separatorWeight b * completionTime S 0 +
          ∑ t : Fin ds.length, ds.get t * completionTime S t.succ ≤ bound b := by
  let e : Fin (ds.length + 1) ≃ WeightedCompletionTimeWithReleaseTimes.Task (instanceOf b ds) :=
    finCongr (by simp [instanceOf])
  have hlength (t) : taskLength (instanceOf b ds) (e t) =
      (Fin.cons (spanLength b) ds.get : Fin (ds.length + 1) → ℕ) t := by
    refine Fin.cases ?_ (fun j => ?_) t
    · rfl
    · change ((ds.map (fun d : ℕ => (d, (0 : ℕ), d)))[j.val]).1 = ds.get j
      simp only [List.getElem_map, List.get_eq_getElem]
  have hrelease (t) : releaseTime (instanceOf b ds) (e t) =
      (Fin.cons b (fun _ => 0) : Fin (ds.length + 1) → ℕ) t := by
    refine Fin.cases ?_ (fun j => ?_) t
    · rfl
    · change ((ds.map (fun d : ℕ => (d, (0 : ℕ), d)))[j.val]).2.1 = 0
      simp only [List.getElem_map]
  have hweight (t) : weight (instanceOf b ds) (e t) =
      (Fin.cons (separatorWeight b) ds.get : Fin (ds.length + 1) → ℕ) t := by
    refine Fin.cases ?_ (fun j => ?_) t
    · rfl
    · change ((ds.map (fun d : ℕ => (d, (0 : ℕ), d)))[j.val]).2.2 = ds.get j
      simp only [List.getElem_map, List.get_eq_getElem]
  have hall (p : WeightedCompletionTimeWithReleaseTimes.Task (instanceOf b ds) → Prop) :
      (∀ t, p t) ↔ ∀ t, p (e t) := by
    constructor
    · exact fun h t => h (e t)
    · intro h t
      simpa using h (e.symm t)
  unfold PreemptiveWeightedCompletionTimeWithReleaseTimesFeasible
  apply (e.symm.arrowCongr (Equiv.refl (Finset ℕ))).exists_congr
  intro S
  have hp : (Pairwise fun t t' => Disjoint (S t) (S t')) ↔
      Pairwise fun t t' => Disjoint (S (e t)) (S (e t')) := by
    constructor
    · exact fun h _ _ hne => h (fun he => hne (e.injective he))
    · intro h i j hij
      have hh := h (show e.symm i ≠ e.symm j from fun he => hij (e.symm.injective he))
      simpa using hh
  have hsum : (∑ t, weight (instanceOf b ds) t * completionTime S t) =
      ∑ t, weight (instanceOf b ds) (e t) * completionTime S (e t) :=
    (e.sum_comp _).symm
  rw [IsPreemptiveOneProcessorSchedule, hall, hp, hall, hsum]
  simp only [hlength, hrelease, hweight]
  change _ ↔ (S (e 0)).card = spanLength b ∧
    (∀ t, (S (e t.succ)).card = ds.get t) ∧
    (Pairwise fun t t' => Disjoint (S (e t)) (S (e t'))) ∧
    (∀ u ∈ S (e 0), b ≤ u) ∧
    separatorWeight b * completionTime S (e 0) +
      ∑ t, ds.get t * completionTime S (e t.succ) ≤ bound b
  simp [Fin.forall_fin_succ, Fin.sum_univ_succ, and_assoc,
    show (instanceOf b ds).2 = bound b from rfl]

private theorem instance_feasible (b : ℕ) (ds : List ℕ)
    (hp : ∀ d ∈ ds, 0 < d) (hsum : ds.sum = 2 * b) :
    PreemptiveWeightedCompletionTimeWithReleaseTimesFeasible (instanceOf b ds) ↔
      ∃ us : List ℕ, us.Sublist ds ∧ us.sum = b := by
  rw [feasible_slots]
  constructor
  · rintro ⟨S, h0, hcards, hdis, hrel, hcost⟩
    let c := completionTime S 0
    have hsub : S 0 ⊆ Finset.Ico b c := by
      intro u hu
      exact Finset.mem_Ico.mpr ⟨hrel u hu, slots_lt S 0 hu⟩
    have hlen : spanLength b ≤ c - b := by
      have := Finset.card_le_card hsub
      simpa [h0] using this
    have hpos : 0 < spanLength b := by simp [spanLength]
    have hmin : b + spanLength b ≤ c := by omega
    have hmax : c ≤ b + spanLength b := by
      have hh : separatorWeight b * c ≤ bound b := (Nat.le_add_right _ _).trans hcost
      dsimp [bound, separatorWeight] at hh
      nlinarith
    have heq : c = b + spanLength b := by omega
    have hfull : S 0 = Finset.Ico b (b + spanLength b) := by
      apply Finset.eq_of_subset_of_card_le
      · simpa [heq] using hsub
      · simp [h0]
    let T : Fin ds.length → Finset ℕ := fun t => S t.succ
    have ht : IsPreemptiveOneProcessorSchedule ds.get T :=
      ⟨hcards, fun i j hij => hdis (fun h => hij (Fin.succ_injective _ h))⟩
    have hc : ∀ t, T t ⊆ Finset.range b ∨ spanLength b ≤ completionTime T t := by
      intro t
      by_cases h : T t ⊆ Finset.range b
      · exact Or.inl h
      · right
        obtain ⟨u, hu, hub⟩ := Finset.not_subset.mp h
        have hnot : u ∉ S 0 := fun hv => Finset.disjoint_left.mp
          (hdis (show t.succ ≠ 0 by simp)) hu hv
        rw [hfull] at hnot
        have hlt := slots_lt T t hu
        simp only [Finset.mem_range, Finset.mem_Ico] at hub hnot
        omega
    obtain ⟨us, hu, hb, hlow⟩ := extract ds T ht (Finset.range b) (spanLength b) hc
    simp only [Finset.card_range] at hb
    have hbudget : (ds.sum - us.sum) * spanLength b ≤ allowance b := by
      have hc0 : completionTime S 0 = b + spanLength b := heq
      rw [hc0] at hcost
      dsimp [bound] at hcost
      exact hlow.trans (by dsimp [T, completionTime] at *; omega)
    refine ⟨us, hu, ?_⟩
    by_contra hne
    have hgap : b + 1 ≤ ds.sum - us.sum := by omega
    have hh := (Nat.mul_le_mul_right (spanLength b) hgap).trans hbudget
    rw [Nat.add_mul, Nat.one_mul] at hh
    unfold allowance spanLength at hh
    omega
  · rintro ⟨us, hu, he⟩
    obtain ⟨S, hs, hw, hc⟩ := pack hu hp 0 (b + spanLength b) b (2 * b + spanLength b)
      (by omega) (by omega) (by omega)
    let T : Fin (ds.length + 1) → Finset ℕ :=
      Fin.cons (Finset.Ico b (b + spanLength b)) S
    have ht : completionTime T 0 ≤ b + spanLength b := end_le T 0
      (by dsimp [spanLength]; omega) (by
        intro u hu
        change u ∈ Finset.Ico b (b + spanLength b) at hu
        exact (Finset.mem_Ico.mp hu).2)
    refine ⟨T, by simp [T], fun t => hs.1 t, ?_, ?_, ?_⟩
    · intro t t'
      refine Fin.cases ?_ (fun i => ?_) t
      · intro hne
        refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) t' hne
        apply Finset.disjoint_left.mpr
        intro u hu hv
        have hh := hw j u hv
        simp only [T, Fin.cons_zero, Finset.mem_Ico] at hu
        omega
      · intro hne
        refine Fin.cases (fun _ => ?_) (fun j h => ?_) t' hne
        · apply Disjoint.symm
          apply Finset.disjoint_left.mpr
          intro u hu hv
          have hh := hw i u hv
          simp only [T, Fin.cons_zero, Finset.mem_Ico] at hu
          omega
        · exact hs.2 (fun h' => h (congrArg Fin.succ h'))
    · intro u hu
      exact (Finset.mem_Ico.mp hu).1
    · have hh := Nat.mul_le_mul_left (separatorWeight b) ht
      have hc' : ∑ t, ds.get t * completionTime S t ≤ allowance b := by
        rw [hsum, he] at hc
        change ∑ t, ds.get t * completionTime S t ≤ b * spanLength b + 4 * b * b
        have hsub : 2 * b - b = b := by omega
        rw [hsub] at hc
        nlinarith
      exact (Nat.add_le_add hh hc').trans (by rfl)

open Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.Karp

private theorem code_cons {α : Type} [BitstringEncoding α] (a : α) (as : List α) :
    bitEncode (a :: as) = delimit (bitEncode a) ++ bitEncode as := rfl

private def emit (p : List Bool) : List Bool :=
  if p.isEmpty then [] else delimit (delimit p ++ (delimit [] ++ p))

private def state (r out : List Bool) : List Bool :=
  delimit r ++ (delimit (List.replicate (4 * r.length) false) ++ out)

private def advance (s : List Bool) :=
  state (afterFrame (firstFrame s))
    ((afterFrame ∘ afterFrame) s ++ emit (firstFrame (firstFrame s)))

private def step (s : List Bool) := if (advance s).length ≤ s.length then advance s else s

private theorem polyState {r out : List Bool → List Bool}
    (hr : IsPolyTime r) (ho : IsPolyTime out) :
    IsPolyTime fun x => state (r x) (out x) := by
  have hp : IsPolyTime fun x : List Bool => List.replicate (4 * x.length) false := by
    convert polySize (Polynomial.C 4 * Polynomial.X) using 2 with x
    simp
  exact polyPack hr (polyPack (hr.comp hp) ho)

private theorem step_state (p r out : List Bool) :
    step (state (delimit p ++ r) out) = state r (out ++ emit p) := by
  have he : (emit p).length ≤ 6 * p.length + 5 := by
    unfold emit
    split
    · simp
    · simp only [length_delimit, List.length_append, List.length_nil]
      omega
  have ha : advance (state (delimit p ++ r) out) = state r (out ++ emit p) := by
    simp [advance, state]
  have hh : (state r (out ++ emit p)).length ≤ (state (delimit p ++ r) out).length := by
    simp only [state, List.length_append, length_delimit, List.length_replicate]
    omega
  simp [step, ha, hh]

private theorem step_empty (out : List Bool) : step (state [] out) = state [] out := by
  simp [step, advance, state, emit]

private theorem emit_code (d : ℕ) :
    emit (bitEncode d) = if d = 0 then [] else delimit (bitEncode (d, 0, d)) := by
  have h : (bitEncode d).isEmpty = true ↔ d = 0 := by
    change (encodeNat d).isEmpty = true ↔ d = 0
    rw [List.isEmpty_iff]
    constructor
    · intro he
      have hh := decode_encodeNat d
      rw [he] at hh
      exact hh.symm
    · rintro rfl
      rfl
  unfold emit
  split <;> simp_all
  rfl

private theorem run (ds : List ℕ) (out : List Bool) (k : ℕ) (hk : ds.length ≤ k) :
    (afterFrame ∘ afterFrame) (step^[k] (state (bitEncode ds) out)) =
      out ++ bitEncode ((ds.filter (· != 0)).map fun d => (d, 0, d)) := by
  induction ds generalizing k out with
  | nil =>
    change (afterFrame ∘ afterFrame) (step^[k] (state [] out)) = out ++ []
    rw [Function.iterate_fixed (step_empty out)]
    simp [state]
  | cons d ds ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, code_cons, step_state, ih _ _ (by simpa using hk),
        List.append_assoc, emit_code]
      by_cases hd : d = 0
      · simp [hd]
      · simp [hd, code_cons]

private def mapJobs (s : List Bool) :=
  (afterFrame ∘ afterFrame) (step^[(bitEncode (state s [])).length + 1] (state s []))

private theorem polyMapJobs : IsPolyTime mapJobs := by
  have hstep : IsPolyTime step := by
    have hp := polyFirstFrame.comp polyFirstFrame
    have he : IsPolyTime fun s => emit (firstFrame (firstFrame s)) :=
      polyIte (hp.comp polyIsEmpty) (polyConst [])
        ((polyPack hp (polyPack (polyConst []) hp)).comp polyDelimit)
    have ha : IsPolyTime advance := polyState (polyFirstFrame.comp polyAfterFrame)
      (polyAppend (polyAfterFrame.comp polyAfterFrame) he)
    unfold step
    simpa only [Function.comp_def, decide_eq_true_eq] using
      polyIte ((polyPair (polyDecode polyEncode) ha).comp polyLengthLe) ha (polyDecode polyEncode)
  have hi := polyState (polyDecode polyEncode) (polyConst [])
  have hs := IsPolyTime.iterate hstep 0 (by
    intro s
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split <;> simp_all)
  exact (hi.comp hs).comp (polyAfterFrame.comp polyAfterFrame)

private theorem mapJobs_code (ds : List ℕ) :
    mapJobs (bitEncode ds) = bitEncode ((ds.filter (· != 0)).map fun d => (d, 0, d)) := by
  have hlen : ds.length ≤ (bitEncode ds).length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le (bitDecode_bitEncode ds)
  unfold mapJobs
  rw [run, List.nil_append]
  rw [length_bitEncode_bits]
  simp only [state, List.length_append, length_delimit, List.length_replicate, List.length_nil]
  omega

private def reframe (y : List Bool) : List Bool :=
  let b := decodeNat (firstFrame y)
  delimit (delimit (bitEncode (spanLength b, b, separatorWeight b)) ++
    mapJobs (afterFrame y)) ++ bitEncode (bound b)

private theorem reframe_code (ds : List ℕ) (b : ℕ) :
    reframe (encodeSS ds b) = bitEncode (instanceOf b (ds.filter (· != 0))) := by
  have he : encodeSS ds b = delimit (encodeNat b) ++ bitEncode ds := by
    simp only [encodeSS]
    congr 1
    change ds.flatMap (fun d => delimit (encodeNat d)) =
      ((ds.map encodeNat).map delimit).flatten
    simp [List.flatMap_def, List.map_map, Function.comp_def]
  rw [he]
  simp only [reframe, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, mapJobs_code]
  rfl

/-- **PARTITION reduces to PREEMPTIVE SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH RELEASE
TIMES.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS4], comment; Labetoulle,
Lawler, Lenstra, and Rinnooy Kan (1984), Section 4. -/
public theorem partitionDec_polyManyOneRed_preemptiveWeightedCompletionTimeWithReleaseTimes :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec
      preemptiveWeightedCompletionTimeWithReleaseTimesDec
    := by
  have hreframe : IsPolyTime reframe := by
    have hb : IsPolyTime fun y => encodeNat (decodeNat (firstFrame y)) := by
      simpa using polyEncodeAdd polyFirstFrame (polyConst (encodeNat 0))
    have hfour := polyConst (encodeNat 4)
    have hone := polyConst (encodeNat 1)
    have hsquare := polyEncodeMul (polyEncodeMul hfour hb) hb
    have hspan := polyEncodeAdd hsquare hone
    have hallow := polyEncodeAdd (polyEncodeMul hb hspan) hsquare
    have hweight := polyEncodeAdd hallow hone
    have hbound := polyEncodeAdd (polyEncodeMul hweight (polyEncodeAdd hb hspan)) hallow
    have h := polyPack
      (polyAppend ((polyPack hspan (polyPack hb hweight)).comp polyDelimit)
        (polyAfterFrame.comp polyMapJobs)) hbound
    convert h using 2 with y
    simp only [Function.comp_apply, decode_encodeNat]
    rfl
  let reduce : List Bool → List Bool := fun x =>
    if (bitDecode (α := List ℕ) x).isSome then reframe (reduceToSubsetSum x) else [true]
  refine ⟨reduce, ?_, fun x => ?_⟩
  · exact polyIte (polyDecodable_list polyDecodable_nat _ (polyDecode polyEncode))
      (MembershipMachine.isPolyTime_reduceToSubsetSum.comp hreframe) (polyConst [true])
  · cases hx : bitDecode (α := List ℕ) x with
    | none =>
      have hbad : bitDecode (α := WeightedCompletionTimeWithReleaseTimesInstance) [true] = none :=
        rfl
      simp [partitionDec, reduce, hx, preemptiveWeightedCompletionTimeWithReleaseTimesDec, hbad]
    | some ds =>
      let ps := (ds.map (· * 2)).filter (· != 0)
      have hp : ∀ d ∈ ps, 0 < d := by
        intro d hd
        have := bne_iff_ne.mp (List.mem_filter.mp hd).2
        omega
      have hsum : ps.sum = 2 * ds.sum := by
        unfold ps
        rw [List.sum_filter_bne_zero]
        simpa [Nat.mul_comm] using List.sum_map_mul_right ds id 2
      have he : reduce x = bitEncode (instanceOf ds.sum ps) := by
        simp [reduce, hx, reduceToSubsetSum, reframe_code, ps]
      apply Bool.eq_iff_iff.mpr
      simp only [partitionDec, hx, he, preemptiveWeightedCompletionTimeWithReleaseTimesDec,
        bitDecode_bitEncode, decide_eq_true_eq, instance_wellFormed _ _ hp, true_and,
        instance_feasible _ _ hp hsum, feasible_iff_doubled_sublist]
      constructor
      · rintro ⟨us, hu, hs⟩
        exact ⟨us.filter (· != 0), hu.filter _, by rw [List.sum_filter_bne_zero, hs]⟩
      · rintro ⟨us, hu, hs⟩
        exact ⟨us, hu.trans List.filter_sublist, hs⟩

end MetaMathlibExt.Complexity.NPComplete.PreemptiveWeightedCompletionTimeWithReleaseTimes
