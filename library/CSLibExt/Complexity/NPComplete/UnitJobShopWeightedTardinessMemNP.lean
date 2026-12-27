/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitJobShopWeightedTardinessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain

/-!
# NP membership for two-machine unit job shops with weighted tardiness

Delete idle time by counting distinct occupied slots before each start and completion.
The certificate gives each job a positive label, a completion upper bound, a half-open
interval of cumulative expenditure and a list of (machine, start) pairs. Disjoint intervals
let the verifier check the budget with local binary arithmetic, including for zero weights.
It suffices to bound every start strictly by the reported completion: the last operation
then finishes by that time, and replacing the bound by the actual finish cannot increase cost.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitJobShopWeightedTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open JobShopScheduling (Task taskLength taskProcessor)

private abbrev Input := UnitJobShopWeightedTardinessInstance
private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ)
private abbrev Bits := List Bool

private def Follows (a b : ℕ × ℕ) : Prop :=
  a.1 = 0 ∨ b.1 = 0 ∨ a.1 ≠ b.1 ∧ a.2 < b.2

private def Ordered (a b : Row) : Prop :=
  a.1.1 = 0 ∨ b.1.1 = 0 ∨ a.1.1 < b.1.1 ∧ a.2.1.2 ≤ b.2.1.1

private def Align (job : List (ℕ × ℕ)) (r : Row) : Prop :=
  0 < r.1.1 ∧ job ≠ [] ∧ r.2.2.IsChain Follows ∧
    List.Forall₂ (fun t s => t.1 = 1 ∧ t.2 = s.1 ∧ 0 < s.1 ∧ s.1 ≤ 2 ∧ s.2 < r.1.2) job r.2.2

private def Charge (K : ℕ) (dw : ℕ × ℕ) (r : Row) : Prop :=
  r.2.1.1 + dw.2 * (r.1.2 - dw.1) ≤ r.2.1.2 ∧ r.2.1.2 ≤ K

private def Valid (i : Input) (rs : List Row) : Prop :=
  i.1.1 = 2 ∧ List.Forall₂ Align i.1.2.1 rs ∧ List.Forall₂ (Charge i.1.2.2) i.2 rs ∧
    rs.IsChain Ordered ∧ ∀ a ∈ rs, ∀ b ∈ rs, a.1.1 = b.1.1 ∨ ∀ s ∈ a.2.2, s ∉ b.2.2

private theorem monoSteps {n : ℕ} {f : Fin n → ℕ}
    (h : ∀ a b, b.val = a.val + 1 → f a < f b) : StrictMono f := by
  cases n with
  | zero => exact fun a => Fin.elim0 a
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr fun a => h _ _ rfl

private theorem lastTask {i : Input} (hw : WellFormed i) (j : Fin i.1.2.1.length) :
    ∃ k : Fin (i.1.2.1.get j).length, k.val + 1 = (i.1.2.1.get j).length := by
  have := List.length_pos_of_ne_nil (hw.2.1 _ (List.get_mem _ j))
  exact ⟨⟨_, Nat.sub_lt this Nat.one_pos⟩, Nat.sub_add_cancel this⟩

/-- Ranking the occupied slots preserves strict comparisons from a task start, even
when the right endpoint is an unoccupied time. In particular no job finishes later. -/
private theorem compress {i : Input} (hw : WellFormed i)
    (hf : UnitJobShopWeightedTardinessFeasible i) :
    ∃ (τ : Task i.1 → ℕ) (u : Fin i.1.2.1.length → ℕ),
      (∀ a b, taskProcessor i.1 a = taskProcessor i.1 b → τ a = τ b → a = b) ∧
      (∀ j, StrictMono fun k => τ ⟨j, k⟩) ∧ (∀ a, τ a < u a.1) ∧
      (∀ j, u j ≤ Fintype.card (Task i.1)) ∧
      ∑ j, (i.2.getD j.val (0, 0)).2 * (u j - (i.2.getD j.val (0, 0)).1) ≤ i.1.2.2 := by
  obtain ⟨σ, hinj, -, hjob, C, hend, hcost⟩ := hf
  let busy := Finset.univ.image σ
  let rank (v : ℕ) := (busy ∩ Finset.range v).card
  have earlier (a) (v) (h : σ a < v) : rank (σ a) < rank v := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset
      (Finset.inter_subset_inter (Finset.Subset.refl busy) (Finset.range_mono h.le))).mpr ?_
    exact ⟨σ a, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a),
      Finset.mem_range.mpr h⟩, fun he => lt_irrefl _ (Finset.mem_range.mp
        (Finset.mem_inter.mp he).2)⟩
  have unit (a : Task i.1) : taskLength i.1 a = 1 :=
    (hw.2.2.1 _ (List.get_mem _ a.1) _ (List.get_mem _ a.2)).1
  have inc (j) : StrictMono fun k => σ ⟨j, k⟩ := by
    apply monoSteps
    intro a b h
    have hs := hjob j a b h
    rwa [unit] at hs
  refine ⟨rank ∘ σ, rank ∘ C, fun a b hp he => hinj a b hp ?_,
    fun j _ _ h => earlier _ _ (inc j h), ?_, ?_, ?_⟩
  · exact le_antisymm (le_of_not_gt fun h => (earlier _ _ h).ne he.symm)
      (le_of_not_gt fun h => (earlier _ _ h).ne he)
  · rintro ⟨j, k⟩
    obtain ⟨l, hl⟩ := lastTask hw j
    apply earlier
    change σ ⟨j, k⟩ < C j
    rw [hend _ _ hl, unit]
    exact Nat.lt_succ_of_le ((inc j).monotone (by omega))
  · exact fun _ => (Finset.card_le_card Finset.inter_subset_left).trans
      (Finset.card_image_le.trans (Finset.card_le_univ _))
  · refine le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right ?_ _)) hcost
    exact (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_range _).le

/-- A budget interval pays for each term. Its right endpoint bounds the whole prefix. -/
private theorem total {n K : ℕ} (cost lo hi : Fin n → ℕ)
    (pay : ∀ j, lo j + cost j ≤ hi j) (cap : ∀ j, hi j ≤ K)
    (link : ∀ j k, k.val = j.val + 1 → hi j ≤ lo k) : ∑ j, cost j ≤ K := by
  rw [Finset.sum_fin_eq_sum_range]
  let f (j : ℕ) := if h : j < n then cost ⟨j, h⟩ else 0
  have partialSum (k : ℕ) (hk : k < n) : ∑ j ∈ Finset.range (k + 1), f j ≤ hi ⟨k, hk⟩ := by
    rw [Finset.sum_range_succ, show f k = cost ⟨k, hk⟩ from dite_eq_left hk]
    refine le_trans (Nat.add_le_add_right ?_ _) (pay ⟨k, hk⟩)
    induction k with
    | zero => simp
    | succ k ih =>
      have h : k < n := by omega
      rw [Finset.sum_range_succ, show f k = cost ⟨k, h⟩ from dite_eq_left h]
      exact (Nat.add_le_add_right (ih h) _).trans ((pay _).trans (link _ _ rfl))
  by_cases h : n = 0
  · simp [h]
  · have e : n - 1 + 1 = n := by omega
    have bound := (partialSum (n - 1) (by omega)).trans (cap _)
    rw [e] at bound
    exact bound

private theorem nextAt {α : Type} {R : α → α → Prop} {l : List α} (h : l.IsChain R)
    (a b : Fin l.length) (hab : b.val = a.val + 1) : R (l.get a) (l.get b) := by
  obtain ⟨b, hb⟩ := b
  change b = _ at hab
  subst b
  exact List.isChain_iff_getElem.mp h _ hb

private theorem sound {i : Input} {rs : List Row} (hv : Valid i rs) :
    WellFormed i ∧ UnitJobShopWeightedTardinessFeasible i := by
  obtain ⟨hm, hj, hd, ho, hsep⟩ := hv
  have he := hd.length_eq.trans hj.length_eq.symm
  let row (j : Fin i.1.2.1.length) := rs.get (j.cast hj.length_eq)
  have aligned (j) : Align (i.1.2.1.get j) (row j) :=
    hj.get j.isLt (j.cast hj.length_eq).isLt
  have paid (j) : Charge i.1.2.2 (i.2.getD j.val (0, 0)) (row j) := by
    have hj' : j.val < i.2.length := he.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj']
    exact hd.get hj' (j.cast hj.length_eq).isLt
  have link (j k) (h : k.val = j.val + 1) :
      (row j).1.1 < (row k).1.1 ∧ (row j).2.1.2 ≤ (row k).2.1.1 :=
    ((nextAt ho (j.cast hj.length_eq) (k.cast hj.length_eq) h).resolve_left
      (aligned j).1.ne').resolve_left (aligned k).1.ne'
  let index (t : Task i.1) := t.2.cast (aligned t.1).2.2.2.length_eq
  let slot (t : Task i.1) := (row t.1).2.2.get (index t)
  have cell (t : Task i.1) : taskLength i.1 t = 1 ∧ taskProcessor i.1 t = (slot t).1 ∧
      0 < (slot t).1 ∧ (slot t).1 ≤ 2 ∧ (slot t).2 < (row t.1).1.2 :=
    (aligned t.1).2.2.2.get t.2.isLt (index t).isLt
  have step (j) (k l : Fin (i.1.2.1.get j).length) (h : l.val = k.val + 1) :
      taskProcessor i.1 ⟨j, k⟩ ≠ taskProcessor i.1 ⟨j, l⟩ ∧
      (slot ⟨j, k⟩).2 < (slot ⟨j, l⟩).2 := by
    rw [(cell _).2.1, (cell _).2.1]
    exact ((nextAt (aligned j).2.2.1 (index ⟨j, k⟩) (index ⟨j, l⟩) h).resolve_left
      (cell ⟨j, k⟩).2.2.1.ne').resolve_left (cell ⟨j, l⟩).2.2.1.ne'
  have hw : WellFormed i := by
    refine ⟨hm, ?_, ?_, ?_, he⟩
    · intro job h
      obtain ⟨j, rfl⟩ := List.get_of_mem h
      exact (aligned j).2.1
    · intro job h t ht
      obtain ⟨j, rfl⟩ := List.get_of_mem h
      obtain ⟨k, rfl⟩ := List.get_of_mem ht
      obtain ⟨hu, hp, hl, hh, -⟩ := cell ⟨j, k⟩
      exact ⟨hu, le_trans hl hp.ge, hp.le.trans hh⟩
    · intro job h
      obtain ⟨j, rfl⟩ := List.get_of_mem h
      exact List.isChain_iff_getElem.mpr fun k hk => (step j ⟨k, by omega⟩ ⟨k+1, hk⟩ rfl).1
  choose last hlast using lastTask hw
  let finish (j) := (slot ⟨j, last j⟩).2 + 1
  refine ⟨hw, fun t => (slot t).2, ?_, ?_, ?_, finish, ?_, ?_⟩
  · have labels : StrictMono (fun j => (row j).1.1) := monoSteps fun j k h => (link j k h).1
    rintro ⟨j, k⟩ ⟨j', k'⟩ hp ht
    have hs : slot ⟨j, k⟩ = slot ⟨j', k'⟩ :=
      Prod.ext ((cell _).2.1.symm.trans (hp.trans (cell _).2.1)) ht
    have eq : j = j' := labels.injective ((hsep (row j) (List.get_mem _ _)
      (row j') (List.get_mem _ _)).resolve_right fun h =>
        h (slot ⟨j, k⟩) (List.get_mem _ _) (hs.symm ▸ List.get_mem _ (index ⟨j', k'⟩)))
    subst j'
    have inc : StrictMono fun k => (slot ⟨j, k⟩).2 := monoSteps fun k l h => (step j k l h).2
    exact congrArg (Sigma.mk j) (inc.injective ht)
  · intro a b _ h
    rwa [(cell b).1]
  · intro j k l h
    rw [(cell _).1]
    exact (step j k l h).2
  · intro j k hk
    have e : k = last j := Fin.ext (Nat.add_right_cancel (hk.trans (hlast j).symm))
    rw [(cell _).1, e]
  · refine total _ (fun j => (row j).2.1.1) (fun j => (row j).2.1.2)
      (fun j => ?_) (fun j => (paid j).2) (fun j k h => (link j k h).2)
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (cell ⟨j, last j⟩).2.2.2.2 _)) _) (paid j).1

private theorem ofFnBound {α : Type} [BitstringEncoding α] {n B : ℕ} (f : Fin n → α)
    (h : ∀ j, (bitEncode (f j)).length ≤ B) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * B + 1) := by
  change (((List.ofFn f).map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten, List.map_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  apply le_trans (b := ∑ _j : Fin n, (2 * B + 1))
  · refine Finset.sum_le_sum fun j _ => ?_
    simp only [Function.comp_apply, length_delimit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (h j)) _
  · simp

private theorem complete {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : UnitJobShopWeightedTardinessFeasible i) :
    ∃ rs, Valid i rs ∧ (bitEncode rs).length ≤ 60 * (x.length + 1) ^ 3 := by
  obtain ⟨τ, u, hinj, hinc, hu, hb, hcost⟩ := compress hw hf
  let cost (j : Fin i.1.2.1.length) :=
    (i.2.getD j.val (0, 0)).2 * (u j - (i.2.getD j.val (0, 0)).1)
  let f (j : ℕ) := if h : j < i.1.2.1.length then cost ⟨j, h⟩ else 0
  let spent (n : ℕ) := ∑ k ∈ Finset.range n, f k
  have budget (m) (hm : m ≤ i.1.2.1.length) : spent m ≤ i.1.2.2 := by
    rw [Finset.sum_fin_eq_sum_range] at hcost
    exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hm)) hcost
  let slots (j : Fin i.1.2.1.length) := List.ofFn fun k =>
    (taskProcessor i.1 ⟨j, k⟩, τ ⟨j, k⟩)
  let entry (j : Fin i.1.2.1.length) : Row :=
    ((j.val + 1, u j), (spent j.val, spent (j.val + 1)), slots j)
  have proc (a : Task i.1) : taskLength i.1 a = 1 ∧ 1 ≤ taskProcessor i.1 a ∧
      taskProcessor i.1 a ≤ 2 := hw.2.2.1 _ (List.get_mem _ a.1) _ (List.get_mem _ a.2)
  refine ⟨List.ofFn entry, ⟨hw.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply List.forall₂_of_length_eq_of_get List.length_ofFn.symm
    intro j hj hj'
    rw [List.get_ofFn]
    let a : Fin i.1.2.1.length := ⟨j, hj⟩
    refine ⟨Nat.succ_pos _, hw.2.1 _ (List.get_mem _ a), ?_, ?_⟩
    · change (slots a).IsChain Follows
      rw [List.isChain_iff_getElem]
      intro k hk
      simp only [slots, List.length_ofFn] at hk
      simp only [slots, List.getElem_ofFn]
      refine Or.inr (Or.inr ⟨?_, hinc a (show (⟨k, by omega⟩ : Fin (i.1.2.1.get a).length) <
        ⟨k + 1, hk⟩ from Nat.lt_succ_self _)⟩)
      exact List.isChain_iff_getElem.mp (hw.2.2.2.1 _ (List.get_mem _ a)) k hk
    · apply List.forall₂_of_length_eq_of_get List.length_ofFn.symm
      intro k hk hk'
      simp only [entry, slots, List.get_ofFn]
      exact ⟨(proc ⟨a, ⟨k, hk⟩⟩).1, rfl, (proc ⟨a, ⟨k, hk⟩⟩).2.1,
        (proc ⟨a, ⟨k, hk⟩⟩).2.2, hu ⟨a, ⟨k, hk⟩⟩⟩
  · apply List.forall₂_of_length_eq_of_get (hw.2.2.2.2.trans List.length_ofFn.symm)
    intro j hj hj'
    have hjobs : j < i.1.2.1.length := by simpa using hj'
    rw [List.get_ofFn]
    refine ⟨?_, budget _ hjobs⟩
    have h : spent (j + 1) = spent j + cost ⟨j, hjobs⟩ := by
      unfold spent
      rw [Finset.sum_range_succ, show f j = cost ⟨j, hjobs⟩ from dite_eq_left hjobs]
    simp only [cost, List.getD_eq_getElem _ _ hj] at h
    exact h.ge
  · rw [List.isChain_iff_getElem]
    intro j hj
    simp only [List.getElem_ofFn]
    exact Or.inr (Or.inr ⟨Nat.lt_succ_self _, le_rfl⟩)
  · intro a ha b hbr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hbr
    by_cases h : j = l
    · exact Or.inl (by rw [h])
    right
    intro s hs hs'
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨m, he⟩ := List.mem_ofFn.mp hs'
    exact h (congrArg Sigma.fst (hinj ⟨l, m⟩ ⟨j, k⟩ (congrArg Prod.fst he)
      (congrArg Prod.snd he))).symm
  · -- Counts and compressed times are at most `n`. For cumulative costs it is their
    -- binary length, not their value, that is bounded by `n` via the encoding of `K`.
    let n := x.length + 1
    obtain ⟨p, d, hx', hp, -⟩ := decoded_pair_parts hx
    obtain ⟨m, q, hp', -, hq⟩ := decoded_pair_parts hp
    obtain ⟨jobs, K, hq', hjobs, hK⟩ := decoded_pair_parts hq
    have raw : jobs.length + K.length + 1 ≤ n := by
      simp only [n, hx', hp', hq', List.length_append, length_delimit]
      omega
    have hbits : i.1.2.2.size ≤ n := by
      have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le K
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        show decodeNat K = i.1.2.2 from Option.some.inj hK, BinaryNatEncoding.length_encodeNat] at h
      omega
    have count : i.1.2.1.length ≤ n := (decoded_list_length_le hjobs).trans (by omega)
    have hsum : (i.1.2.1.map List.length).sum ≤ n := (sum_le_of_decode List.length
      (fun _ _ h => decoded_list_length_le h) hjobs).trans (by omega)
    have tasks : Fintype.card (Task i.1) ≤ n := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rwa [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
    have small {v : ℕ} (hv : v ≤ n) : v.size ≤ n :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans hv
    have rowSize (j) : (bitEncode (entry j)).length ≤ 12 * n + 6 + n * (6 * n + 3) := by
      have hlen : (i.1.2.1.get j).length ≤ n := (List.le_sum_of_mem (List.mem_map_of_mem
        (f := List.length) (List.get_mem _ j))).trans hsum
      have hs : (bitEncode (slots j)).length ≤ n * (6 * n + 3) := by
        refine le_trans (ofFnBound (B := 3 * n + 1) _ (fun k => ?_))
          (Nat.mul_le_mul hlen (by omega))
        simp only [BinaryNatEncoding.bitEncode_pair_nat_length]
        have ht := small ((hu ⟨j, k⟩).le.trans ((hb j).trans tasks))
        have hjlen : 0 < jobs.length :=
          lt_of_lt_of_le (Nat.zero_lt_of_lt j.isLt) (decoded_list_length_le hjobs)
        have hm := small ((proc ⟨j, k⟩).2.2.trans (show 2 ≤ n by omega))
        omega
      change (delimit (bitEncode (j.val + 1, u j)) ++
        (delimit (bitEncode (spent j.val, spent (j.val + 1))) ++ bitEncode (slots j))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
      have h1 := small (v := j.val + 1) (j.isLt.trans_le count)
      have h2 := small ((hb j).trans tasks)
      have h3 := (Nat.size_le_size (budget _ j.isLt.le)).trans hbits
      have h4 := (Nat.size_le_size (budget (j.val + 1) j.isLt)).trans hbits
      omega
    refine le_trans (ofFnBound entry rowSize) (le_trans (Nat.mul_le_mul_right _ count) ?_)
    change _ ≤ 60 * n ^ 3
    have hn : 1 ≤ n := Nat.succ_pos _
    have hn' : n ≤ n * n := Nat.le_mul_of_pos_right _ hn
    have hn'' : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hn
    nlinarith

/-! ### Verifying the certificate on the given (possibly noncanonical) encodings -/

private def pair (p : Bits) := (decodeNat (firstFrame p), decodeNat (afterFrame p))
private def header (p : Bits) := pair (firstFrame p)
private def interval (p : Bits) := pair (firstFrame (afterFrame p))
private def table (p : Bits) := afterFrame (afterFrame p)

private theorem readPair {p : Bits} {a : ℕ × ℕ} (hp : bitDecode p = some a) : pair p = a :=
  Prod.ext (Option.some.inj (decode_pair_fields hp).1) (Option.some.inj (decode_pair_fields hp).2)

private theorem readRow {p : Bits} {r : Row} (h : bitDecode p = some r) :
    header p = r.1 ∧ interval p = r.2.1 ∧ bitDecode (table p) = some r.2.2 := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  obtain ⟨hc, hd⟩ := decode_pair_fields hb
  exact ⟨readPair ha, readPair hc, hd⟩

/-- Insert a real, decoded boundary record at each end. Machine zero and label zero
are reserved for this record; the alignment check rules both out on actual entries. -/
private def links (z : Bits) (P : Bits → Bits → Bits → Bool) (w : Bits) :=
  all2 P [] (delimit z ++ w) (w ++ delimit z)

private theorem links_correct {α : Type} [BitstringEncoding α] {w : Bits} {l : List α}
    (h : bitDecode w = some l) (z : α) (R : α → α → Prop)
    (hz : ∀ a, R z a) (hz' : ∀ a, R a z) {P : Bits → Bits → Bits → Bool}
    (step : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → (P [] x y ↔ R a b)) :
    links (bitEncode z) P w = true ↔ l.IsChain R := by
  classical
  have left : bitDecode (delimit (bitEncode z) ++ w) = some (z :: l) := by
    rw [decode_list_delimit, bitDecode_bitEncode, h]
    rfl
  have right : bitDecode (w ++ delimit (bitEncode z)) = some (l ++ [z]) := by
    change (undelimitBlocks w).bind (List.mapM bitDecode) = some l at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have he : undelimitBlocks (w ++ delimit (bitEncode z)) = some (bs ++ [bitEncode z]) := by
      simpa only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
        ← blocks_decode_sound hb] using undelimitBlocks_flatten_delimit (bs ++ [bitEncode z])
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    simp [he, List.mapM_append, hm]
  have both : links (bitEncode z) P w = true ↔ (z :: l ++ [z]).IsChain R := by
    rw [links, all2_decode (Q := fun a b => decide (R a b)) left right
      (fun x y a b hx hy => Bool.eq_iff_iff.mpr (by simpa using step x y a b hx hy)),
      List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]
  rw [both, List.isChain_append, List.isChain_cons]
  simp [hz, hz']

private def slotLink (_ x y : Bits) :=
  decide ((pair x).1 = 0) || decide ((pair y).1 = 0) ||
    (!decide ((pair x).1 = (pair y).1) && decide ((pair x).2 < (pair y).2))

private def rowLink (_ x y : Bits) :=
  decide ((header x).1 = 0) || decide ((header y).1 = 0) ||
    (decide ((header x).1 < (header y).1) && !decide ((interval y).1 < (interval x).2))

private def matchSlot (r t s : Bits) :=
  decide ((pair t).1 = 1) && decide ((pair t).2 = (pair s).1) && decide (0 < (pair s).1) &&
    decide ((pair s).1 < 3) && decide ((pair s).2 < (header r).2)

private def matchJob (_ job r : Bits) :=
  decide (0 < (header r).1) && frameLt [] job &&
    links (bitEncode ((0, 0) : ℕ × ℕ)) slotLink (table r) && all2 matchSlot r job (table r)

/-- Two inequalities avoid subtraction: expenditure is nonnegative and covers the
weighted finish minus the weighted due date. -/
private def covers (k p r : Bits) :=
  !decide ((interval r).2 < (interval r).1) &&
    !decide ((interval r).2 + (pair p).2 * (pair p).1 <
      (interval r).1 + (pair p).2 * (header r).2) && !decide (decodeNat k < (interval r).2)

private def distinct (s t : Bits) :=
  !(decide ((pair s).1 = (pair t).1) && decide ((pair s).2 = (pair t).2))

private def disjoint (a b : Bits) :=
  decide ((header a).1 = (header b).1) ||
    allF (fun ts s => allF distinct s ts) (table b) (table a)

private def border : Row := ((0, 0), (0, 0), [])

private def inspectRows (x w : Bits) :=
  let data := afterFrame (firstFrame x)
  decide (decodeNat (firstFrame (firstFrame x)) = 2) && all2 matchJob [] (firstFrame data) w &&
    all2 covers (afterFrame data) (afterFrame x) w && links (bitEncode border) rowLink w &&
    allF (fun rs a => allF disjoint a rs) w w

private theorem job_correct {p q : Bits} {job : List (ℕ × ℕ)} {r : Row}
    (hp : bitDecode p = some job) (hq : bitDecode q = some r) :
    matchJob [] p q = true ↔ Align job r := by
  obtain ⟨hh, -, hs⟩ := readRow hq
  have chain := links_correct hs (0, 0) Follows (fun _ => Or.inl rfl)
    (fun _ => Or.inr (Or.inl rfl)) (P := slotLink) (fun _ _ _ _ ha hb => by
      simp [slotLink, readPair ha, readPair hb, Follows, or_assoc])
  let ok (t s : ℕ × ℕ) := decide (t.1 = 1 ∧ t.2 = s.1 ∧ 0 < s.1 ∧ s.1 ≤ 2 ∧ s.2 < r.1.2)
  rw [matchJob, hh, frameLt_decode hp, show decodeNat [] = 0 from rfl,
    all2_decode (Q := ok) hp hs (fun _ _ _ _ ht hu => Bool.eq_iff_iff.mpr (by
      simp [matchSlot, ok, readPair ht, readPair hu, hh, and_assoc, Nat.lt_succ_iff])),
    Align, List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, chain, List.all_eq_true, Prod.forall, ok, decide_eq_true_eq,
    List.length_pos_iff, and_assoc]

private theorem charge_correct {k p q : Bits} {K : ℕ} {dw : ℕ × ℕ} {r : Row}
    (hk : bitDecode k = some K) (hp : bitDecode p = some dw) (hq : bitDecode q = some r) :
    covers k p q = true ↔ Charge K dw r := by
  obtain ⟨hh, hi, -⟩ := readRow hq
  simp only [covers, Charge, readPair hp, hh, hi, show decodeNat k = K from Option.some.inj hk,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.mul_sub]
  omega

private theorem disjoint_correct {x y : Bits} {a b : Row}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    disjoint x y = true ↔ a.1.1 = b.1.1 ∨ ∀ s ∈ a.2.2, s ∉ b.2.2 := by
  obtain ⟨ha, -, hs⟩ := readRow hx
  obtain ⟨hb, -, ht⟩ := readRow hy
  rw [disjoint, ha, hb, allF_decode (Q := fun s => decide (s ∉ b.2.2)) hs]
  · simp
  intro p s hp
  rw [allF_decode (Q := fun t => decide (s ≠ t)) ht]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h hs => h s hs rfl, fun h t ht he => h (he.symm ▸ ht)⟩
  · intro q t hq
    simp [distinct, readPair hp, readPair hq, Prod.ext_iff]

private theorem inspect_correct {x w : Bits} {i : Input} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    inspectRows x w = true ↔ Valid i rs := by
  classical
  obtain ⟨hp, hd⟩ := decode_pair_fields hx
  obtain ⟨hm, hq⟩ := decode_pair_fields hp
  obtain ⟨hj, hk⟩ := decode_pair_fields hq
  have chain := links_correct hw border Ordered (fun _ => Or.inl rfl)
    (fun _ => Or.inr (Or.inl rfl)) (P := rowLink) (fun _ _ _ _ ha hb => by
      simp [rowLink, Ordered, (readRow ha).1, (readRow hb).1, (readRow ha).2.1,
        (readRow hb).2.1, or_assoc])
  let sep (a b : Row) := a.1.1 = b.1.1 ∨ ∀ s ∈ a.2.2, s ∉ b.2.2
  simp only [inspectRows]
  rw [all2_decode (Q := fun j r => decide (Align j r)) hj hw (fun _ _ _ _ h h' =>
        Bool.eq_iff_iff.mpr (by simpa using job_correct h h')),
      all2_decode (Q := fun d r => decide (Charge i.1.2.2 d r)) hd hw (fun _ _ _ _ h h' =>
        Bool.eq_iff_iff.mpr (by simpa using charge_correct hk h h')),
      allF_decode (Q := fun a => decide (∀ b ∈ rs, sep a b)) hw]
  · simp only [Valid, show decodeNat (firstFrame (firstFrame x)) = i.1.1 from Option.some.inj hm,
      Bool.and_eq_true, List.forall₂_iff_zip, List.all_eq_true, Prod.forall, decide_eq_true_eq,
      chain, sep, and_assoc]
  intro p a ha
  rw [allF_decode (Q := fun b => decide (sep a b)) hw (fun _ _ hb =>
    Bool.eq_iff_iff.mpr (by simpa [sep] using disjoint_correct ha hb))]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]

/-! ### Running time and NP membership -/

private theorem polyLinks (z : Bits) {P : Bits → Bits → Bits → Bool} {w : Bits → Bits}
    (hp : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) (hw : IsPolyTime w) :
    IsPolyTime fun s => links z P (w s) :=
  polyAll2 hp (polyConst []) (polyPack (polyConst z) hw)
    (StreamScan.polyAppend hw (polyConst (delimit z)))

private theorem polyJob : IsPolyTime fun s => matchJob (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := a.comp f
  have y := a.comp a
  have z := polyConst ([] : Bits)
  have step : IsPolyTime fun s => slotLink (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or (polyNatEq (x.comp f) z) (polyNatEq (y.comp f) z))
      (combine Bool.and (polyNotB (polyNatEq (x.comp f) (y.comp f)))
        (polyNatLt (x.comp a) (y.comp a)))
  have cell : IsPolyTime fun s => matchSlot (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatEq (x.comp f) (polyConst [true])) (polyNatEq (x.comp a) (y.comp f)))
      (polyNatLt z (y.comp f))) (polyNatLt (y.comp f) (polyConst [true, true])))
      (polyNatLt (y.comp a) ((f.comp f).comp a))
  have t := y.comp y
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt z (y.comp (f.comp f)))
    (polyFrameLt z x)) (polyLinks _ step t)) (polyAll2 cell y x t)

private theorem polyCovers : IsPolyTime fun s => covers (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have p := a.comp f
  have r := a.comp a
  have lo := (r.comp p).comp f
  have hi := (r.comp p).comp a
  have due := polyEncodeMul (p.comp a) (p.comp f)
  have finish := polyEncodeMul (p.comp a) ((r.comp f).comp a)
  have cost := polyNatLt (polyEncodeAdd hi due) (polyEncodeAdd lo finish)
  simp only [decode_encodeNat] at cost
  exact combine Bool.and (combine Bool.and (polyNotB (polyNatLt hi lo)) (polyNotB cost))
    (polyNotB (polyNatLt f hi))

private theorem polyInspect {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => inspectRows (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have ff := f.comp f
  have af := a.comp f
  have aa := a.comp a
  have z := polyConst ([] : Bits)
  have step : IsPolyTime fun s => rowLink (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (combine Bool.or (polyNatEq (af.comp ff) z) (polyNatEq (aa.comp ff) z))
      (combine Bool.and (polyNatLt (af.comp ff) (aa.comp ff))
        (polyNotB (polyNatLt ((aa.comp af).comp f) ((af.comp af).comp a))))
  have diff : IsPolyTime fun s => distinct (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyNatEq ff af) (polyNatEq (f.comp a) aa))
  have sep : IsPolyTime fun s => disjoint (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (f.comp ff) (a.comp ff))
      (polyAllF (P := fun ts s => allF distinct s ts) (polyAllF diff a f) (a.comp aa) (f.comp aa))
  have data := (hx.comp f).comp a
  have base := combine Bool.and (polyNatEq (hx.comp ff) (polyConst [false, true]))
    (polyAll2 polyJob z (data.comp f) hw)
  exact combine Bool.and (combine Bool.and (combine Bool.and base
    (polyAll2 polyCovers (data.comp a) (hx.comp a) hw)) (polyLinks _ step hw))
    (polyAllF (P := fun rs r => allF disjoint r rs) (polyAllF sep a f) hw hw)

private def verify (q : Bits × Bits) :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := List Row) q.2).isSome &&
    inspectRows q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  open StreamScan in
    have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
    have x := polyFirstFrame.comp unframe
    have w := polyAfterFrame.comp unframe
    have nat := polyDecodable_nat
    have pr := polyDecodable_prod nat nat
    have ps := polyDecodable_list pr
    have input : PolyDecodable Input := polyDecodable_prod
      (polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list ps) nat)) ps
    have cert : PolyDecodable (List Row) :=
      polyDecodable_list (polyDecodable_prod pr (polyDecodable_prod pr ps))
    refine polyFromRaw (combine Bool.and (combine Bool.and (input _ x) (cert _ w))
      (polyInspect x w)) ?_
    rintro ⟨u, v⟩
    simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **J2|p_ij=1|Σw_jT_j belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unitJobShopWeightedTardiness_mem_NP :
    unitJobShopWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [unitJobShopWeightedTardinessDec, hx, verify]
  | some i =>
    simp only [unitJobShopWeightedTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hv, hs⟩ := complete hx hw hf
      refine ⟨bitEncode rs, by simpa using hs, ?_⟩
      simp [verify, hx, (inspect_correct hx (bitDecode_bitEncode rs)).mpr hv]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at hv
      obtain ⟨rs, hr⟩ := hv.1.2
      exact sound ((inspect_correct hx hr).mp hv.2)

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopWeightedTardiness
