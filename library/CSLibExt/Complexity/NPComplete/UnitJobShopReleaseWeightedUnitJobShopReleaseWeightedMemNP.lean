/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitJobShopReleaseWeightedDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Nat.Count

/-!
# Two-machine unit-time job shop with release dates belongs to NP

This module proves `unitJobShopReleaseWeighted_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted

open BitstringEncoding JobShopScheduling
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The task `(length, processor)` at position `k` of job `j` of `i`, or `(0, 0)` when there is
none. -/
private def task (i : UnitJobShopReleaseWeightedInstance) (j k : ℕ) : ℕ × ℕ :=
  (i.1.2.1.getD j []).getD k (0, 0)

/-- The start time that `T` lists for the task at position `k` of job `j`, or `0` when there is
none. -/
private def start (T : List (List ℕ)) (j k : ℕ) : ℕ := (T.getD j []).getD k 0

/-- The check of a certificate `z.2`, which lists the start times of the tasks of each job in order,
against the instance `z.1`. It asks that `z.1` has two machines, one pair of a release date and a
weight per job, and only nonempty jobs of tasks of length `1` on processors `1` and `2`; that the
total weighted completion time is at most the bound; and that no job starts before its release date.
For every two tasks it asks that they are the same task if they share their processor and their
start time, and that, if the second comes right after the first in their job, they run on different
processors and the first starts earlier. A start time that `z.2` leaves out counts as `0`, and start
times that belong to no task are ignored. -/
private def check (z : UnitJobShopReleaseWeightedInstance × List (List ℕ)) : Bool :=
  decide (z.1.1.1 = 2) && decide (z.1.2.length = z.1.1.2.1.length) &&
    z.1.1.2.1.all (fun ts => !ts.isEmpty &&
      ts.all fun t => decide (t.1 = 1) && decide (1 ≤ t.2) && decide (t.2 ≤ 2)) &&
    decide (((List.range z.1.1.2.1.length).map fun j => (z.1.2.getD j (0, 0)).2 *
      (start z.2 j ((z.1.1.2.1.getD j []).length - 1) + 1)).sum ≤ z.1.1.2.2) &&
    (List.range z.1.1.2.1.length).all fun j => decide ((z.1.2.getD j (0, 0)).1 ≤ start z.2 j 0) &&
      (List.range (z.1.1.2.1.getD j []).length).all fun k =>
        (List.range z.1.1.2.1.length).all fun j' =>
          (List.range (z.1.1.2.1.getD j' []).length).all fun k' =>
            (!decide ((task z.1 j k).2 = (task z.1 j' k').2) ||
              (!decide (start z.2 j k = start z.2 j' k') || decide (j = j' ∧ k = k'))) &&
            (!decide (j = j' ∧ k + 1 = k') || !decide ((task z.1 j k).2 = (task z.1 j' k').2) &&
              decide (start z.2 j k < start z.2 j' k'))

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check task start
  fun_prop

/-- The check of `T` against `i` passes exactly when its conditions hold for the jobs and tasks of
`i`. -/
private theorem check_iff {i : UnitJobShopReleaseWeightedInstance} {T : List (List ℕ)} :
    check (i, T) = true ↔ i.1.1 = 2 ∧ i.2.length = i.1.2.1.length ∧
      (∀ ts ∈ i.1.2.1, ts ≠ [] ∧ ∀ t ∈ ts, t.1 = 1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 2) ∧
      ∑ j : Fin i.1.2.1.length,
        (i.2.getD j (0, 0)).2 * (start T j ((i.1.2.1.get j).length - 1) + 1) ≤ i.1.2.2 ∧
      ∀ j : Fin i.1.2.1.length, (i.2.getD j (0, 0)).1 ≤ start T j 0 ∧
        ∀ (k : Fin (i.1.2.1.get j).length) (t : Task i.1),
          (taskProcessor i.1 ⟨j, k⟩ = taskProcessor i.1 t →
            start T j k = start T t.1 t.2 → ⟨j, k⟩ = t) ∧
          (j = t.1 ∧ k.1 + 1 = t.2 → taskProcessor i.1 ⟨j, k⟩ ≠ taskProcessor i.1 t ∧
            start T j k < start T t.1 t.2) := by
  have hj (j : Fin i.1.2.1.length) : i.1.2.1.get j = i.1.2.1.getD j [] := by simp
  have ht (t t' : Task i.1) : t = t' ↔ t.1.1 = t'.1.1 ∧ t.2.1 = t'.2.1 :=
    ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Sigma.ext (Fin.ext h.1)
      ((Fin.heq_ext_iff (by rw [Fin.ext h.1])).2 h.2)⟩
  have hp (t : Task i.1) : taskProcessor i.1 t = (task i t.1 t.2).2 := by
    simp [task, taskProcessor]
  have hs (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ j : Fin n, f j :=
    (Fin.sum_univ_eq_sum_range f n).symm
  simp only [check, hs, hp, ht, hj, Sigma.forall, Fin.forall_iff, Fin.mk.injEq,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq, and_assoc, ← imp_iff_not_or, ne_eq, List.isEmpty_iff]

/-- **Soundness.** An instance with an accepted certificate is well formed and feasible. -/
private theorem check_sound {i : UnitJobShopReleaseWeightedInstance} {T : List (List ℕ)}
    (h : check (i, T) = true) : WellFormed i ∧ UnitJobShopReleaseWeightedFeasible i := by
  obtain ⟨hm, hl, hts, hsum, ht⟩ := check_iff.1 h
  have hone (t : Task i.1) : taskLength i.1 t = 1 :=
    ((hts _ (List.get_mem _ _)).2 _ (List.get_mem _ _)).1
  refine ⟨⟨hm, fun ts h => (hts ts h).1, fun ts h => (hts ts h).2, fun ts h => ?_, hl⟩,
    fun t => start T t.1 t.2, fun t t' => (((ht t.1).2 t.2) t').1, fun t t' _ hlt => ?_,
    fun j k k' hk => ?_, fun j k hk => ?_, _, fun j k hk => ?_, hsum⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem h
    exact List.isChain_iff_getElem.2 fun k hk =>
      (((ht j).2 ⟨k, by omega⟩ ⟨j, ⟨k + 1, hk⟩⟩).2 ⟨rfl, rfl⟩).1
  · rw [hone]
    exact hlt
  · rw [hone]
    exact (((ht j).2 k ⟨j, k'⟩).2 ⟨rfl, hk.symm⟩).2
  · exact hk ▸ (ht j).1
  · rw [hone, ← hk, Nat.add_sub_cancel]

/-- Let `σ a` be the time of an event `a` in a finite type `ι`, and let `B` be a natural number.
Some `f` on the natural numbers has `f u ≤ u` and `f u ≤ B + |ι|` for every `u`, keeps the strict
order of the times `σ a`, and has `r ≤ f u` whenever `r ≤ B` and `r ≤ u`. -/
private theorem exists_compress {ι : Type} [Fintype ι] (σ : ι → ℕ) (B : ℕ) :
    ∃ f : ℕ → ℕ, (∀ u, f u ≤ u ∧ f u ≤ B + Fintype.card ι) ∧
      (∀ a b, σ a < σ b → f (σ a) < f (σ b)) ∧ ∀ r u, r ≤ B → r ≤ u → r ≤ f u := by
  classical
  -- `f u` counts the times before `u` that are below `B` or the time of an event.
  refine ⟨Nat.count fun v => v < B ∨ ∃ a, σ a = v, fun u => ⟨Nat.count_le _, ?_⟩,
    fun a b => Nat.count_strict_mono (.inr ⟨a, rfl⟩), fun r u hr hu => ?_⟩
  · rw [Nat.count_eq_card_filter_range]
    refine (Finset.card_le_card (t := Finset.range B ∪ Finset.univ.image σ) fun v hv => ?_).trans
      ((Finset.card_union_le _ _).trans ?_)
    · simpa using (Finset.mem_filter.1 hv).2
    · rw [Finset.card_range]
      exact Nat.add_le_add_left Finset.card_image_le _
  · exact (Nat.count_of_forall fun v hv => .inl (hv.trans_le hr)).symm.trans_le
      (Nat.count_monotone _ hu)

/-- **Completeness.** A well-formed feasible instance whose encoding has `X` bits has an accepted
certificate whose encoding has at most `X (2 X (4 X + 3) + 1)` bits. It lists the start times of a
schedule after `exists_compress` has made them small. -/
private theorem check_complete {i : UnitJobShopReleaseWeightedInstance} (hw : WellFormed i)
    (hf : UnitJobShopReleaseWeightedFeasible i) : ∃ T, check (i, T) = true ∧
      (bitEncode T).length ≤ (bitEncode i).length *
        (2 * ((bitEncode i).length * (4 * (bitEncode i).length + 3)) + 1) := by
  obtain ⟨hm, hne, hts, hpc, hl⟩ := hw
  obtain ⟨σ, hinj, -, hstep, hrel, C, hC, hsum⟩ := hf
  generalize hX : (bitEncode i).length = X
  obtain ⟨f, hf, hlt, hge⟩ := exists_compress σ (2 ^ X)
  let T : List (List ℕ) := List.ofFn fun j => List.ofFn fun k => f (σ ⟨j, k⟩)
  have hT (t : Task i.1) : start T t.1 t.2 = f (σ t) := by simp [start, T]
  have hone (t : Task i.1) : taskLength i.1 t = 1 :=
    (hts _ (List.get_mem _ _) _ (List.get_mem _ _)).1
  have hpos (j : Fin i.1.2.1.length) : 0 < (i.1.2.1.get j).length :=
    List.length_pos_iff.2 (hne _ (List.get_mem _ j))
  have hlast (j : Fin i.1.2.1.length) := Nat.sub_one_lt (hpos j).ne'
  have hr (j : ℕ) : (i.2.getD j (0, 0)).1 ≤ 2 ^ X := by
    refine (Nat.size_le.1 ?_).le
    have h₁ := PolyRaw.length_encode_getD_le i.2 j (0, 0)
    have h₂ := PolyRaw.length_encode_snd_le i
    have h₃ : (bitEncode ((0, 0) : ℕ × ℕ)).length = 1 := rfl
    rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode] at h₁
    omega
  refine ⟨T, check_iff.2 ⟨hm, hl, fun ts h => ⟨hne ts h, hts ts h⟩,
    (Finset.sum_le_sum fun j _ => ?_).trans hsum,
    fun j => ⟨?_, fun k t => ⟨fun hp he => ?_, ?_⟩⟩⟩, ?_⟩
  · rw [hC j ⟨_, hlast j⟩ (Nat.sub_add_cancel (hpos j)), hone]
    exact Nat.mul_le_mul_left _
      (Nat.add_le_add_right ((hT ⟨j, _, hlast j⟩).trans_le (hf _).1) 1)
  · exact (hge _ _ (hr j) (hrel j ⟨0, hpos j⟩ rfl)).trans_eq (hT ⟨j, 0, hpos j⟩).symm
  · have he : f (σ ⟨j, k⟩) = f (σ t) := by rw [← hT, ← hT, he]
    exact hinj _ _ hp (((lt_trichotomy _ _).resolve_left fun h => (hlt _ _ h).ne he).resolve_right
      fun h => (hlt _ _ h).ne' he)
  · obtain ⟨j', k', hk'⟩ := t
    rintro ⟨rfl : j = j', rfl : k.1 + 1 = k'⟩
    rw [hT ⟨j, k⟩, hT]
    have h := hstep j k ⟨k + 1, hk'⟩ rfl
    rw [hone] at h
    exact ⟨List.isChain_iff_getElem.1 (hpc _ (List.get_mem _ j)) _ _, hlt _ _ h⟩
  · have hJ : (bitEncode i.1.2.1).length ≤ X := (PolyRaw.length_encode_fst_le i.1.2).trans
      ((PolyRaw.length_encode_snd_le i.1).trans ((PolyRaw.length_encode_fst_le i).trans hX.le))
    have hn := (PolyRaw.length_le_encode_list i.1.2.1).trans hJ
    have hk (j : Fin i.1.2.1.length) : (i.1.2.1.get j).length ≤ X :=
      (PolyRaw.length_le_encode_list _).trans
        ((PolyRaw.length_encode_mem_le (List.get_mem _ j)).trans hJ)
    have hc : Fintype.card (Task i.1) ≤ X * X := by
      have h := Finset.sum_le_card_nsmul Finset.univ _ X fun j _ => hk j
      simpa [Fintype.card_sigma] using h.trans (Nat.mul_le_mul_right X (by simpa using hn))
    have hs (u : ℕ) : (f u).size ≤ 2 * X + 1 := by
      have hX : X < 2 ^ X := Nat.lt_two_pow_self
      rw [Nat.size_le, pow_succ, two_mul, pow_add]
      nlinarith [(hf u).2]
    refine (PolyRaw.length_encode_list_le T (X * (4 * X + 3)) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [T] using hn))
    refine List.forall_mem_ofFn_iff.2 fun j => (PolyRaw.length_encode_list_le _ (2 * X + 1)
      (List.forall_mem_ofFn_iff.2 fun k => ?_)).trans ?_
    · simpa using hs _
    · simpa using Nat.mul_le_mul (hk j) (by omega)

/-- **J2|p_ij=1;r_j|Σw_jC_j belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unitJobShopReleaseWeighted_mem_NP :
    unitJobShopReleaseWeightedDec ∈ Cslib.Complexity.NP
    := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cj := polyCanonical_list (polyCanonical_prod c c)
  have dj := polyDecodable_list (polyDecodable_prod d d)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list cj) c)) cj)
    (polyDecodable_prod (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list dj) d)) dj)
    (polyCanonical_list (polyCanonical_list c)) (polyDecodable_list (polyDecodable_list d))
    (P := fun i => WellFormed i ∧ UnitJobShopReleaseWeightedFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound)
    (Polynomial.X * (2 * (Polynomial.X * (4 * Polynomial.X + 3)) + 1))
    fun i h => by simpa using check_complete h.1 h.2
  unfold unitJobShopReleaseWeightedDec
  cases bitDecode (α := UnitJobShopReleaseWeightedInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopReleaseWeighted
