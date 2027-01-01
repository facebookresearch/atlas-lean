/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasksDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.EquivFin

/-!
# SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP

A certificate lists task indices with their start times, finish times and tickets. Late tasks
need distinct tickets below the bound. A final dummy entry lets the verifier check coverage
by looking for zero and then a successor of every in-range index. The verifier need not sort
the entries or rely on their uniqueness. Removing idle time gives short certificates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasks

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

private abbrev Input := SequencingToMinimizeTardyTasksInstance
private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Rows := List Row
private abbrev Bits := List Bool

/-! ### The certificate test -/

private def edgesOK (i : Input) : Prop :=
  ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length ∧
    ∀ d ∈ i.2.1, e.2 = d.1 → (e.1, d.2) ∈ i.2.1

private def localOK (i : Input) (r : Row) : Prop :=
  let job := i.1.getD r.1 (0, 0)
  0 < job.1 ∧ 0 < job.2 ∧ r.2.1 + job.1 = r.2.2.1 ∧ (job.2 < r.2.2.1 → r.2.2.2 < i.2.2)

private def pairOK (i : Input) (r t : Row) : Prop :=
  ((r.1, t.1) ∈ i.2.1 → r.2.2.1 ≤ t.2.1) ∧
    (r.1 ≠ t.1 → (r.2.2.1 ≤ t.2.1 ∨ t.2.2.1 ≤ r.2.1) ∧
      (r.2.2.2 < i.2.2 → r.2.2.2 ≠ t.2.2.2))

private def accepts (i : Input) (w : Rows) : Prop :=
  0 < i.2.2 ∧ (i.2.2 < i.1.length ∨ i.1.length = i.2.2) ∧ edgesOK i ∧
    (∃ r ∈ w, r.1 = 0) ∧ ∀ r ∈ w, r.1 < i.1.length →
      (∃ t ∈ w, r.1 + 1 = t.1) ∧ localOK i r ∧ ∀ t ∈ w, t.1 < i.1.length → pairOK i r t

private abbrev Env := Input × Rows
private abbrev Edge := ℕ × ℕ

private theorem testEdges : Checks (fun a : Env => edgesOK a.1) := by
  have i := (Reads.self (α := Env)).fst
  have n := Decoded.Readable.len i.fst
  unfold edgesOK
  apply Checks.all i.snd.fst
  have e := (Reads.self (α := Env × Edge)).snd
  refine (Checks.lt e.fst n.lift).and ((Checks.lt e.snd n.lift).and ?_)
  apply Checks.all i.snd.fst.lift
  exact (Checks.eq e.snd.lift Reads.self.snd.fst).imp
    (Checks.edge i.snd.fst.lift.lift e.fst.lift Reads.self.snd.snd)

private theorem testLocal : Checks (fun a : Env × Row => localOK a.1.1 a.2) := by
  have a := Reads.self (α := Env × Row)
  have r := a.snd
  have job : Reads (fun z : Env × Row => z.1.1.1.getD z.2.1 (0, 0)) :=
    Decoded.Readable.get a.fst.fst.fst r.fst (0, 0)
  exact (Checks.lt (.const 0) job.fst).and ((Checks.lt (.const 0) job.snd).and
    ((Checks.eq (Decoded.Readable.add r.snd.fst job.fst) r.snd.snd.fst).and
      ((Checks.lt job.snd r.snd.snd.fst).imp (Checks.lt r.snd.snd.snd a.fst.fst.snd.snd))))

private theorem testPairs : Checks (fun z : (Env × Row) × Row => pairOK z.1.1.1 z.1.2 z.2) := by
  have a := Reads.self (α := (Env × Row) × Row)
  have r := a.fst.snd
  have t := a.snd
  have i := a.fst.fst.fst
  have h := Decoded.Test.le r.snd.snd.fst t.snd.fst
  exact ((Checks.edge i.snd.fst r.fst t.fst).imp h).and
    ((Checks.eq r.fst t.fst).not.imp ((Checks.or h (Decoded.Test.le t.snd.snd.fst r.snd.fst)).and
      ((Checks.lt r.snd.snd.snd i.snd.snd).imp (Checks.eq r.snd.snd.snd t.snd.snd.snd).not)))

private theorem testAccepts : Checks (fun a : Env => accepts a.1 a.2) := by
  have a := Reads.self (α := Env)
  have k := a.fst.snd.snd
  have n : Reads (fun z : Env => z.1.1.length) := Decoded.Readable.len a.fst.fst
  have r := (Reads.self (α := Env × Row)).snd
  unfold accepts
  refine (Checks.lt (.const 0) k).and (((Checks.lt k n).or (Checks.lengthEq a.fst.fst k)).and
    (testEdges.and (Checks.and ?_ ?_)))
  · exact Checks.any a.snd (Checks.eq r.fst (.const 0))
  · apply Checks.all a.snd
    refine (Checks.lt r.fst n.lift).imp (Checks.and ?_ (testLocal.and ?_))
    · apply Checks.any a.snd.lift
      exact Checks.eq (Decoded.Readable.add r.fst.lift (.const 1)) Reads.self.snd.fst
    · apply Checks.all a.snd.lift
      exact (Checks.lt Reads.self.snd.fst n.lift.lift).imp testPairs

private theorem decodable : PolyDecodable Input ∧ PolyDecodable Rows := by
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hl := polyDecodable_list hp
  exact ⟨polyDecodable_prod hl (polyDecodable_prod hl hn),
    polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hp))⟩

-- Expose the bit-level specification to the truncated-certificate test.
private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔
      ∃ i rows, bitDecode x = some i ∧ bitDecode w = some rows ∧ accepts i rows :=
  Decoded.Test.verifier testAccepts decodable.1 decodable.2

/-! ### Soundness -/

private theorem sound {i : Input} {w : Rows} (h : accepts i w) :
    WellFormed i ∧ SequencingToMinimizeTardyTasksFeasible i := by
  rcases h with ⟨hk, hn, he, hz, hr⟩
  have cover : ∀ j : ℕ, j ≤ i.1.length → ∃ r ∈ w, r.1 = j := by
    intro j hj
    induction j with
    | zero => exact hz
    | succ j ih =>
      obtain ⟨r, hw, hidx⟩ := ih (by omega)
      obtain ⟨t, ht, hs⟩ := (hr r hw (by omega)).1
      exact ⟨t, ht, by omega⟩
  have rows : ∀ t : Task i, ∃ s f k : ℕ, (t.val, s, f, k) ∈ w := by
    intro t
    obtain ⟨⟨j, s, f, k⟩, hw, hj⟩ := cover t t.isLt.le
    change j = t.val at hj
    subst j
    exact ⟨s, f, k, hw⟩
  choose σ finish ticket hrow using rows
  have hl (t : Task i) : 0 < length i t ∧ 0 < deadline i t ∧ σ t + length i t = finish t ∧
      (deadline i t < finish t → ticket t < i.2.2) := by
    simpa only [localOK, List.getD_eq_getElem _ _ t.isLt, length, deadline, List.get_eq_getElem]
      using (hr _ (hrow t) t.isLt).2.1
  have hf (t : Task i) : σ t < finish t := by
    rw [← (hl t).2.2.1]
    exact Nat.lt_add_of_pos_right (hl t).1
  have hp (t u : Task i) : Prec i t u → finish t ≤ σ u :=
    ((hr _ (hrow t) t.isLt).2.2 _ (hrow u) u.isLt).1
  have hd (t u : Task i) (hne : t ≠ u) : (finish t ≤ σ u ∨ finish u ≤ σ t) ∧
      (ticket t < i.2.2 → ticket t ≠ ticket u) :=
    ((hr _ (hrow t) t.isLt).2.2 _ (hrow u) u.isLt).2 (fun e => hne (Fin.ext e))
  refine ⟨⟨?_, hk, by omega, fun e h' => ⟨(he e h').1, (he e h').2.1⟩, ?_⟩,
    σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨(hl t).1, (hl t).2.1⟩
  · exact @IsStrictOrder.mk _ _ ⟨fun t h' => (hf t).not_ge (hp t t h')⟩
      ⟨fun t u v h₁ h₂ => (he (t.val, u.val) h₁).2.2 (u.val, v.val) h₂ rfl⟩
  · intro t u e
    by_contra hne
    have := (hd t u hne).1
    have := hf t
    have := hf u
    omega
  · intro t u hlt
    rw [(hl u).2.2.1]
    exact (hd u t (fun e => hlt.ne (congrArg σ e))).1.resolve_right
      (not_le.mpr (hlt.trans (hf t)))
  · intro t u htu
    rw [(hl t).2.2.1]
    exact hp t u htu
  · let late := Finset.univ.filter fun t => deadline i t < σ t + length i t
    have ht : ∀ t ∈ late, ticket t < i.2.2 := by
      intro t hlate
      apply (hl t).2.2.2
      rw [← (hl t).2.2.1]
      exact (Finset.mem_filter.mp hlate).2
    have hc : late.card ≤ (Finset.range i.2.2).card :=
      Finset.card_le_card_of_injOn ticket (fun t h' => Finset.mem_range.mpr (ht t h'))
        (fun t ht' u _ e => by_contra fun hne => (hd t u hne).2 (ht t ht') e)
    simpa using hc

/-! ### Removing idle time -/

private def before (i : Input) (σ : Task i → ℕ) (t : Task i) :=
  Finset.univ.filter fun u => σ u < σ t

private def packed (i : Input) (σ : Task i → ℕ) (t : Task i) : ℕ :=
  ∑ u ∈ before i σ t, length i u

private theorem packed_sep {i : Input} {σ : Task i → ℕ} {t u : Task i} (h : σ t < σ u) :
    packed i σ t + length i t ≤ packed i σ u := by
  have hmem : t ∈ before i σ u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  unfold packed
  rw [← Finset.sum_erase_add _ _ hmem]
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum_of_subset
  intro v hv
  have hv' := (Finset.mem_filter.mp hv).2
  exact Finset.mem_erase.mpr ⟨fun e => hv'.ne (congrArg σ e),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.trans h⟩⟩

private theorem packed_le {i : Input} {σ : Task i → ℕ} (hs : IsOneProcessorSchedule (length i) σ)
    (t : Task i) : packed i σ t ≤ σ t := by
  suffices ∀ (s : Finset (Task i)) (u : Task i), s ⊆ before i σ u →
      ∑ v ∈ s, length i v ≤ σ u from this _ t (Finset.Subset.refl _)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro u hu
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨v, hv, hm⟩ := s.exists_max_image σ h
    rw [← Finset.sum_erase_add _ _ hv]
    refine (Nat.add_le_add_right (ih _ (Finset.erase_ssubset hv) v ?_) _).trans
      (hs.2 u v (Finset.mem_filter.mp (hu hv)).2)
    intro a ha
    obtain ⟨hne, ha'⟩ := Finset.mem_erase.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hm a ha')
      (fun e => hne (hs.1 e))⟩

/-! ### Constructing a certificate -/

private def entry (i : Input) (σ ticket : Task i → ℕ) (t : Task i) : Row :=
  (t.val, packed i σ t, packed i σ t + length i t, ticket t)

private def certificate (i : Input) (σ ticket : Task i → ℕ) : Rows :=
  (i.1.length, 0, 0, 0) :: List.ofFn (entry i σ ticket)

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : SequencingToMinimizeTardyTasksFeasible i) :
    ∃ σ ticket : Task i → ℕ, (∀ t, ticket t ≤ i.2.2) ∧ accepts i (certificate i σ ticket) := by
  obtain ⟨σ, hs, hp, hc⟩ := hf
  let late := Finset.univ.filter fun t => deadline i t < σ t + length i t
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥late) (β := Fin i.2.2)
    (by rw [Fintype.card_coe, Fintype.card_fin]; exact hc)
  let ticket := fun t : Task i => if h : t ∈ late then (e ⟨t, h⟩).val else i.2.2
  have ht (t : Task i) : ticket t ≤ i.2.2 := by
    unfold ticket
    split
    · exact (Fin.isLt _).le
    · exact le_rfl
  have existsRow (j : ℕ) (hj : j ≤ i.1.length) : ∃ r ∈ certificate i σ ticket, r.1 = j := by
    rcases hj.eq_or_lt with h | h
    · exact ⟨_, List.mem_cons_self, h.symm⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨⟨j, h⟩, rfl⟩), rfl⟩
  have actual (r : Row) (hr : r ∈ certificate i σ ticket) (h : r.1 < i.1.length) :
      ∃ t, entry i σ ticket t = r := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact False.elim (lt_irrefl _ h)
    · exact List.mem_ofFn.mp hr
  obtain ⟨hj, hk, hn, hb, ho⟩ := hw
  refine ⟨σ, ticket, ht, hk, hn.lt_or_eq.imp_right Eq.symm, ?_, existsRow 0 (Nat.zero_le _), ?_⟩
  · intro a ha
    refine ⟨(hb a ha).1, (hb a ha).2, ?_⟩
    intro b h' he
    have ha' : Prec i ⟨a.1, (hb a ha).1⟩ ⟨a.2, (hb a ha).2⟩ := ha
    have h'' : Prec i ⟨a.2, (hb a ha).2⟩ ⟨b.2, (hb b h').2⟩ := by
      change (a.2, b.2) ∈ i.2.1
      rw [he]
      exact h'
    exact ho.toIsTrans.trans _ _ _ ha' h''
  · intro r hr h
    obtain ⟨t, rfl⟩ := actual r hr h
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨u, hu, hidx⟩ := existsRow (t.val + 1) t.isLt
      exact ⟨u, hu, hidx.symm⟩
    · have hjob := hj _ (i.1.get_mem t)
      simp only [localOK, entry, List.getD_eq_getElem _ _ t.isLt]
      refine ⟨hjob.1, hjob.2, rfl, fun hlate => ?_⟩
      have hmem : t ∈ late := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le hlate (Nat.add_le_add_right (packed_le hs t) _)⟩
      rw [show ticket t = (e ⟨t, hmem⟩).val by simp [ticket, hmem]]
      exact Fin.isLt _
    · intro s hs' h'
      obtain ⟨u, rfl⟩ := actual s hs' h'
      simp only [pairOK, entry]
      refine ⟨fun htu => packed_sep (lt_of_lt_of_le (Nat.lt_add_of_pos_right
        (show 0 < length i t from (hj _ (i.1.get_mem t)).1)) (hp t u htu)), ?_⟩
      intro hne
      have htu : t ≠ u := fun he => hne (congrArg Fin.val he)
      refine ⟨(lt_or_gt_of_ne (hs.1.ne htu)).imp packed_sep packed_sep, ?_⟩
      intro hlt heq
      have hm (a : Task i) (ha : ticket a < i.2.2) : a ∈ late := by
        by_contra hnot
        simp [ticket, hnot] at ha
      have h₁ := hm t hlt
      have h₂ := hm u (heq ▸ hlt)
      simp only [ticket, dite_eq_left h₁, dite_eq_left h₂] at heq
      exact htu (congrArg Subtype.val (e.injective (Fin.ext heq)))

/-! ### Certificate length in terms of the original bit string -/

private theorem length_bound {x : Bits} {i : Input} (hx : bitDecode x = some i) (t : Task i) :
    length i t ≤ 2 ^ x.length := by
  obtain ⟨p, q, he, hp, _⟩ := decoded_pair_parts hx
  have h := ListNatPair.projection_length_le hp
  have hm := length_bitEncode_le_of_mem (List.mem_map_of_mem (f := Prod.fst) (i.1.get_mem t))
  rw [BinaryNatEncoding.length_bitEncode] at hm
  apply le_of_lt
  apply Nat.size_le.mp
  rw [he, List.length_append, length_delimit]
  unfold length
  omega

private theorem rows_length (w : Rows) (m : ℕ) (hw : ∀ r ∈ w, r.1.size ≤ m ∧
    r.2.1.size ≤ m ∧ r.2.2.1.size ≤ m ∧ r.2.2.2.size ≤ m) :
    (bitEncode w).length ≤ w.length * (14 * m + 7) := by
  rw [show 14 * m + 7 = 2 * (7 * m + 3) + 1 by omega]
  apply length_bitEncode_list_le
  intro r hr
  have h := hw r hr
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem short {x : Bits} {i : Input} (hx : bitDecode x = some i) (hw : WellFormed i)
    (σ ticket : Task i → ℕ) (ht : ∀ t, ticket t ≤ i.2.2) :
    (bitEncode (certificate i σ ticket)).length ≤ 28 * (x.length + 1) ^ 2 := by
  have hn := decoded_fst_list_length_le hx
  have small (a : ℕ) (ha : a ≤ i.1.length) : a.size ≤ 2 * x.length + 1 := by
    have : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have finish (t : Task i) : (packed i σ t + length i t).size ≤ 2 * x.length + 1 := by
    have h := Finset.sum_le_card_nsmul (before i σ t) (length i) (2 ^ x.length)
      (fun u _ => length_bound hx u)
    rw [smul_eq_mul] at h
    have hc : (before i σ t).card ≤ x.length := by
      apply le_trans _ hn
      simpa [Task] using Finset.card_le_univ (before i σ t)
    apply Nat.size_le.mpr
    calc
      packed i σ t + length i t ≤ x.length * 2 ^ x.length + 2 ^ x.length :=
        Nat.add_le_add (h.trans (Nat.mul_le_mul_right _ hc)) (length_bound hx t)
      _ = (x.length + 1) * 2 ^ x.length := by rw [Nat.succ_mul]
      _ < 2 ^ (x.length + 1) * 2 ^ x.length :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ = 2 ^ (2 * x.length + 1) := by rw [← pow_add]; congr 1; omega
  refine (rows_length _ (2 * x.length + 1) ?_).trans ?_
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨small _ le_rfl, small 0 (Nat.zero_le _), small 0 (Nat.zero_le _),
        small 0 (Nat.zero_le _)⟩
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
      exact ⟨small _ t.isLt.le, (Nat.size_le_size (Nat.le_add_right _ _)).trans (finish t),
        finish t, small _ ((ht t).trans hw.2.2.1)⟩
  · simp only [certificate, List.length_cons, List.length_ofFn]
    calc
      _ ≤ (x.length + 1) * (14 * (2 * x.length + 1) + 7) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ hn)
      _ ≤ 28 * (x.length + 1) ^ 2 := by nlinarith

/-- **SEQUENCING TO MINIMIZE TARDY TASKS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem sequencingToMinimizeTardyTasks_mem_NP :
    sequencingToMinimizeTardyTasksDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ SequencingToMinimizeTardyTasksFeasible i)
    decodable.1 decodable.2 (Polynomial.C 28 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    testAccepts (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Input) x <;> simp [sequencingToMinimizeTardyTasksDec, hx]
  · obtain ⟨σ, ticket, ht, ha⟩ := complete hg.1 hg.2
    exact ⟨certificate i σ ticket, ha, by simpa using short hx hg.1 σ ticket ht⟩

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasks
