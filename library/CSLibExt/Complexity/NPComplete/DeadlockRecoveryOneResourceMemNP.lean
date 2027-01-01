/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeadlockRecoveryOneResourceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Enum

/-!
# DEADLOCK RECOVERY with a single resource type belongs to NP

For a process with request `a`, write `d = B - a`. It can finish when the allocation
still held is at most `d`. For each surviving process the verifier checks that the survivors
with threshold at most its own hold at most that threshold in total. This is necessary by
considering the first of them to finish, and sufficient by always taking a largest threshold.

A certificate is a list of Booleans, read in process order as abort flags; a process without an
entry is not flagged. The verifier checks that the instance is well-formed with one resource type,
that the flagged processes cost at most `K` in total, and the test above for every process that
is not flagged. No loop runs up to the numerical value of a resource or cost bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockRecoveryOneResource

open MetaMathlibExt BitstringEncoding
open DeadlockRecovery (DeadlockRecoveryInstance numResources bound alloc cost request state free
  DeadlockRecoveryFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Idx (i : DeadlockRecoveryInstance) := Fin i.2.1.length

private def held (i : DeadlockRecoveryInstance) (p : Idx i) := alloc i p 0

private def limitOf (i : DeadlockRecoveryInstance) (p : Idx i) := bound i 0 - request i p 0

private def initial (i : DeadlockRecoveryInstance) := ∑ p, held i p

private def groupAt (i : DeadlockRecoveryInstance) (A : Finset (Idx i)) (d : ℕ) :=
  Finset.univ.filter fun q : Idx i => q ∉ A ∧ limitOf i q ≤ d

private theorem onlyIndex {i : DeadlockRecoveryInstance} (hm : numResources i = 1)
    (j : Fin (numResources i)) : j.val = 0 := by omega

private theorem fits {i : DeadlockRecoveryInstance} (hw : WellFormed i) (p : Idx i) :
    held i p ≤ limitOf i p ∧ limitOf i p + request i p 0 = bound i 0 ∧
      limitOf i p < initial i := by
  have ha := hw.1.2.2.1 p 0 (by rw [hw.2]; decide)
  obtain ⟨j, hj, hb⟩ := hw.1.2.2.2 p
  rw [hw.2] at hj
  have : j = 0 := by omega
  subst j
  change bound i 0 < request i p 0 + initial i at hb
  unfold held limitOf
  omega

-- Follow the sequence up to the first member of a specified nonempty group.
private theorem first_in_group {i : DeadlockRecoveryInstance} (hw : WellFormed i)
    {G : Finset (Idx i)} (hg : G.Nonempty) {d : ℕ} (hd : ∀ p ∈ G, limitOf i p ≤ d)
    {L : List (Idx i)} {w : Fin (numResources i) → ℕ} (hn : L.Nodup)
    (hsub : G ⊆ L.toFinset) (hr : (state i).Reduces w L)
    (he : w ⟨0, by rw [hw.2]; decide⟩ + ∑ p ∈ L.toFinset, held i p = bound i 0) :
    ∑ p ∈ G, held i p ≤ d := by
  induction L generalizing w with
  | nil =>
    obtain ⟨p, hp⟩ := hg
    simpa using hsub hp
  | cons p L ih =>
    by_cases hp : p ∈ G
    · have hle := Finset.sum_le_sum_of_subset (f := held i) hsub
      have hreq : request i p 0 ≤ w ⟨0, by rw [hw.2]; decide⟩ :=
        hr.1 ⟨0, by rw [hw.2]; decide⟩
      have := hd p hp
      have := (fits hw p).2.1
      omega
    obtain ⟨hnp, hL⟩ := List.nodup_cons.mp hn
    refine ih hL (fun q hq => ?_) hr.2 ?_
    · have h := List.mem_cons.mp (List.mem_toFinset.mp (hsub hq))
      exact List.mem_toFinset.mpr (h.resolve_left fun hqp => hp (hqp ▸ hq))
    · rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnp), ← add_assoc] at he
      exact he

private theorem order_of_groups {i : DeadlockRecoveryInstance} (hw : WellFormed i)
    {A : Finset (Idx i)} (h : ∀ p ∉ A, ∑ q ∈ groupAt i A (limitOf i p), held i q ≤ limitOf i p)
    (S : Finset (Idx i)) (hs : S ⊆ Aᶜ) (w : Fin (numResources i) → ℕ)
    (he : w ⟨0, by rw [hw.2]; decide⟩ + ∑ q ∈ S, held i q = bound i 0) :
    ∃ L : List (Idx i), L.Nodup ∧ L.toFinset = S ∧ (state i).Reduces w L := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp, hmax⟩ := S.exists_max_image (limitOf i) hS
      have hsub : S ⊆ groupAt i A (limitOf i p) := fun q hq =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp (hs hq), hmax q hq⟩
      have hsum := (Finset.sum_le_sum_of_subset (f := held i) hsub).trans
        (h p (Finset.mem_compl.mp (hs hp)))
      have hreq : (state i).request p ≤ w := by
        intro j
        have hj : j = ⟨0, by rw [hw.2]; decide⟩ := Fin.ext (onlyIndex hw.2 j)
        rw [hj]
        change request i p 0 ≤ _
        have := (fits hw p).2.1
        omega
      obtain ⟨L, hn, hL, hr⟩ := ih _ (Finset.erase_ssubset hp) ((Finset.erase_subset p S).trans hs)
        (w + (state i).alloc p) (by rw [← S.add_sum_erase (held i) hp, ← add_assoc] at he; exact he)
      exact ⟨p :: L, List.nodup_cons.mpr ⟨by simp [← List.mem_toFinset, hL], hn⟩,
        by rw [List.toFinset_cons, hL, Finset.insert_erase hp], hreq, hr⟩
    · exact ⟨[], by simp, by simp [Finset.not_nonempty_iff_eq_empty.mp hS], trivial⟩

private theorem feasible_iff_groups {i : DeadlockRecoveryInstance} (hw : WellFormed i) :
    DeadlockRecoveryFeasible i ↔ ∃ A : Finset (Idx i), ∑ p ∈ A, cost i p ≤ i.2.2 ∧
      ∀ p ∉ A, ∑ q ∈ groupAt i A (limitOf i p), held i q ≤ limitOf i p := by
  have balance (A : Finset (Idx i)) :
      free i A ⟨0, by rw [hw.2]; decide⟩ + ∑ q ∈ Aᶜ, held i q = bound i 0 :=
    Nat.sub_add_cancel ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
      (hw.1.2.1 0 (by rw [hw.2]; decide)))
  constructor
  · rintro ⟨A, hc, L, hn, hm, hr⟩
    have hl : L.toFinset = Aᶜ := by ext q; simp [hm]
    refine ⟨A, hc, fun p hp => first_in_group hw ⟨p, ?_⟩ (fun q hq => ?_) hn ?_ hr ?_⟩
    · simp [groupAt, hp]
    · exact (Finset.mem_filter.mp hq).2.2
    · rw [hl]
      exact fun q hq => Finset.mem_compl.mpr (Finset.mem_filter.mp hq).2.1
    · rw [hl]; exact balance A
  · rintro ⟨A, hc, hg⟩
    obtain ⟨L, hn, hl, hr⟩ := order_of_groups hw hg Aᶜ (by rfl) (free i A) (balance A)
    exact ⟨A, hc, L, hn, fun q => by rw [← List.mem_toFinset, hl, Finset.mem_compl], hr⟩

/-! ### The verifier -/

-- A process `(c(p), r(p), a(p))` with its position in the process list.
private abbrev Entry := (ℕ × List ℕ × List ℕ) × ℕ

-- The sum of `g` over the processes of `i`.
private abbrev total (i : DeadlockRecoveryInstance) (g : Entry → ℕ) : ℕ := (i.2.1.zipIdx.map g).sum

-- The certificate `b` marks the aborted processes; positions past its end count as not aborted.
private abbrev Valid (i : DeadlockRecoveryInstance) (b : List Bool) : Prop :=
  i.1.length = 1 ∧ total i (fun e => e.1.2.1.getD 0 0) ≤ i.1.getD 0 0 ∧
  total i (fun e => if b.getD e.2 false = true then e.1.1 else 0) ≤ i.2.2 ∧
  ∀ e ∈ i.2.1.zipIdx, (e.1.2.1.length = 1 ∧ e.1.2.2.length = 1) ∧
    e.1.2.1.getD 0 0 + e.1.2.2.getD 0 0 ≤ i.1.getD 0 0 ∧
    i.1.getD 0 0 < e.1.2.2.getD 0 0 + total i (fun e => e.1.2.1.getD 0 0) ∧
    (b.getD e.2 false = true ∨ total i (fun f => if b.getD f.2 false = false ∧
      i.1.getD 0 0 - f.1.2.2.getD 0 0 ≤ i.1.getD 0 0 - e.1.2.2.getD 0 0
        then f.1.2.1.getD 0 0 else 0) ≤ i.1.getD 0 0 - e.1.2.2.getD 0 0)

private theorem total_eq (i : DeadlockRecoveryInstance) (g : Entry → ℕ) :
    total i g = ∑ p : Idx i, g (i.2.1[p], p) := by
  rw [← List.sum_ofFn, total]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

private theorem valid_iff {i : DeadlockRecoveryInstance} {b : List Bool} {A : Finset (Idx i)}
    (hA : ∀ p, b.getD p.val false = true ↔ p ∈ A) :
    Valid i b ↔ WellFormed i ∧ ∑ p ∈ A, cost i p ≤ i.2.2 ∧
      ∀ p ∉ A, ∑ q ∈ groupAt i A (limitOf i p), held i q ≤ limitOf i p := by
  have hA' (p) : b.getD p.val false = false ↔ p ∉ A := by rw [← hA, Bool.not_eq_true]
  have hz (Q : Entry → Prop) : (∀ e ∈ i.2.1.zipIdx, Q e) ↔ ∀ p : Idx i, Q (i.2.1[p], p) :=
    List.forall_mem_zipIdx'.trans (Fin.forall_iff (p := fun p => Q (i.2.1[p], p))).symm
  have hc : ∑ p ∈ A, cost i p = ∑ p : Idx i, if p ∈ A then cost i p else 0 := by simp
  have hw : WellFormed i ↔ i.1.length = 1 ∧ initial i ≤ bound i 0 ∧ ∀ p : Idx i,
      (i.2.1[p].2.1.length = 1 ∧ i.2.1[p].2.2.length = 1) ∧
        held i p + request i p 0 ≤ bound i 0 ∧ bound i 0 < request i p 0 + initial i := by
    unfold WellFormed DeadlockRecovery.WellFormed
    rw [and_comm]
    refine and_congr_right fun hm => ?_
    simp only [hm, Nat.lt_one_iff, forall_eq, exists_eq_left, forall_and, List.forall_mem_iff_get]
    exact and_left_comm
  rw [hw, hc]
  simp only [Valid, total_eq, hz, hA, hA', groupAt, Finset.sum_filter, forall_and,
    ← or_iff_not_imp_left]
  tauto

private theorem sound {i : DeadlockRecoveryInstance} {b : List Bool} (h : Valid i b) :
    WellFormed i ∧ DeadlockRecoveryFeasible i := by
  obtain ⟨hw, h⟩ := (valid_iff (A := Finset.univ.filter fun p => b.getD p.val false = true)
    (by simp)).mp h
  exact ⟨hw, (feasible_iff_groups hw).mpr ⟨_, h⟩⟩

private theorem complete {i : DeadlockRecoveryInstance} (hw : WellFormed i)
    (hf : DeadlockRecoveryFeasible i) :
    ∃ b, Valid i b ∧ (bitEncode b).length ≤ 3 * (bitEncode i).length := by
  obtain ⟨A, h⟩ := (feasible_iff_groups hw).mp hf
  refine ⟨List.ofFn fun p => decide (p ∈ A), (valid_iff (A := A) (by simp)).mpr ⟨hw, h⟩, ?_⟩
  have hb := PolyRaw.length_encode_list_le (List.ofFn fun p => decide (p ∈ A)) 1
    (by simp [PolyRaw.encode_bool])
  have hn := PolyRaw.length_le_encode_list i.2.1
  have h₁ := PolyRaw.length_encode_fst_le i.2
  have h₂ := PolyRaw.length_encode_snd_le i
  rw [List.length_ofFn] at hb
  omega

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- **DEADLOCK RECOVERY with a single resource type belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem deadlockRecoveryOneResource_mem_NP :
    deadlockRecoveryOneResourceDec ∈ Cslib.Complexity.NP := by
  have hV : PolyRaw fun z : DeadlockRecoveryInstance × List Bool => decide (Valid z.1 z.2) := by
    simp only [Valid, total, ↓List.decide_forall_mem, Bool.decide_and, Bool.decide_or]
    fun_prop
  have hl := polyCanonical_list polyCanonical_nat
  have hl' := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DeadlockRecoveryFeasible i)
    (polyCanonical_prod hl (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hl hl))) polyCanonical_nat))
    (polyDecodable_prod hl' (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl' hl'))) polyDecodable_nat))
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    (fun x => ?_) hV (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.C 3 * Polynomial.X) fun i ⟨hw, hf⟩ => ?_
  · unfold deadlockRecoveryOneResourceDec
    cases bitDecode (α := DeadlockRecoveryInstance) x <;> simp
  · obtain ⟨b, hb, hlen⟩ := complete hw hf
    exact ⟨b, decide_eq_true hb, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.DeadlockRecoveryOneResource
