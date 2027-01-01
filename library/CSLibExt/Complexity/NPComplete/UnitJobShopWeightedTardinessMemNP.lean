/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitJobShopWeightedTardinessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open JobShopScheduling (Task taskLength taskProcessor)

private abbrev Input := UnitJobShopWeightedTardinessInstance
private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ)

private abbrev Follows (a b : ℕ × ℕ) : Prop :=
  a.1 ≠ b.1 ∧ a.2 < b.2

private abbrev Ordered (a b : Row) : Prop :=
  a.1.1 < b.1.1 ∧ a.2.1.2 ≤ b.2.1.1

private abbrev Fits (finish : ℕ) (t s : ℕ × ℕ) : Prop :=
  t.1 = 1 ∧ t.2 = s.1 ∧ 0 < s.1 ∧ s.1 ≤ 2 ∧ s.2 < finish

private def Align (job : List (ℕ × ℕ)) (r : Row) : Prop :=
  0 < r.1.1 ∧ job ≠ [] ∧ r.2.2.IsChain Follows ∧ List.Forall₂ (Fits r.1.2) job r.2.2

private abbrev Charge (K : ℕ) (dw : ℕ × ℕ) (r : Row) : Prop :=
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
  have link (j k) (h : k.val = j.val + 1) : Ordered (row j) (row k) :=
    nextAt ho (j.cast hj.length_eq) (k.cast hj.length_eq) h
  let index (t : Task i.1) := t.2.cast (aligned t.1).2.2.2.length_eq
  let slot (t : Task i.1) := (row t.1).2.2.get (index t)
  have cell (t : Task i.1) : taskLength i.1 t = 1 ∧ taskProcessor i.1 t = (slot t).1 ∧
      0 < (slot t).1 ∧ (slot t).1 ≤ 2 ∧ (slot t).2 < (row t.1).1.2 :=
    (aligned t.1).2.2.2.get t.2.isLt (index t).isLt
  have step (j) (k l : Fin (i.1.2.1.get j).length) (h : l.val = k.val + 1) :
      taskProcessor i.1 ⟨j, k⟩ ≠ taskProcessor i.1 ⟨j, l⟩ ∧
      (slot ⟨j, k⟩).2 < (slot ⟨j, l⟩).2 := by
    rw [(cell _).2.1, (cell _).2.1]
    exact nextAt (aligned j).2.2.1 (index ⟨j, k⟩) (index ⟨j, l⟩) h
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

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : UnitJobShopWeightedTardinessFeasible i) :
    ∃ rs, Valid i rs ∧ (bitEncode rs).length ≤ 55 * (bitEncode i).length ^ 2 := by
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
      refine ⟨?_, hinc a (show (⟨k, by omega⟩ : Fin (i.1.2.1.get a).length) <
        ⟨k + 1, hk⟩ from Nat.lt_succ_self _)⟩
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
    exact ⟨Nat.lt_succ_self _, le_rfl⟩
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
  · -- Count the slots across all constructed rows, not the longest job once per row.
    let n := (bitEncode i).length
    have inputSize : (bitEncode i.1.2.1).length + i.1.2.2.size + 2 ≤ n := by
      simp only [n, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have count : i.1.2.1.length ≤ n := (PolyRaw.length_le_encode_list _).trans (by omega)
    have hsum : ∑ j : Fin i.1.2.1.length, (i.1.2.1.get j).length ≤ n := by
      rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
      exact (sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
        (bitDecode_bitEncode i.1.2.1)).trans (by omega)
    have tasks : Fintype.card (Task i.1) ≤ n := by
      rw [Fintype.card_sigma]
      simpa only [Fintype.card_fin] using hsum
    have small {v : ℕ} (hv : v ≤ n) : v.size ≤ n :=
      (Cslib.Complexity.PolyTimeKit.size_le_self v).trans hv
    have slotSize (j) (s) (hs : s ∈ slots j) : (bitEncode s).length ≤ 3 * n + 1 := by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
      simp only [BinaryNatEncoding.bitEncode_pair_nat_length]
      have ht := small ((hu ⟨j, k⟩).le.trans ((hb j).trans tasks))
      have hm := small ((proc ⟨j, k⟩).2.2.trans (show 2 ≤ n by omega))
      omega
    change (((List.ofFn entry).map bitEncode).map delimit).flatten.length ≤ 55 * n ^ 2
    rw [List.length_flatten, List.map_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    -- Each row starts with two delimited pairs. For the amounts spent, the budget
    -- bounds their binary lengths via its own, even when its value exceeds n.
    let slotBits := 2 * (3 * n + 1) + 1
    refine le_trans (b := ∑ j : Fin i.1.2.1.length,
      (2 * (12 * n + 6 + (i.1.2.1.get j).length * slotBits) + 1)) ?_ ?_
    · refine Finset.sum_le_sum fun j _ => ?_
      simp only [Function.comp_apply, length_delimit, entry, slotBits, PolyRaw.length_encode_prod,
        BinaryNatEncoding.length_bitEncode]
      have hs := PolyRaw.length_encode_list_le (slots j) _ (slotSize j)
      rw [show (slots j).length = (i.1.2.1.get j).length from List.length_ofFn] at hs
      have h1 := small (v := j.val + 1) (j.isLt.trans_le count)
      have h2 := small ((hb j).trans tasks)
      have h3 := Nat.size_le_size (budget _ j.isLt.le)
      have h4 := Nat.size_le_size (budget (j.val + 1) j.isLt)
      omega
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have slotTotal := Nat.mul_le_mul_right slotBits hsum
      unfold slotBits at slotTotal ⊢
      nlinarith [Nat.mul_le_mul_right (12 * n + 6) count]

private def paired {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool) : Bool :=
  decide (xs.length = ys.length) && (xs.zip ys).all fun x => p x.1 x.2

private def check (i : Input) (rs : List Row) : Bool :=
  decide (i.1.1 = 2) &&
  (paired i.1.2.1 rs fun job r =>
    decide (0 < r.1.1) && !decide (job = []) &&
    ((r.2.2.dropLast.zip r.2.2.tail).all fun p => decide (Follows p.1 p.2)) &&
    paired job r.2.2 fun t s => decide (Fits r.1.2 t s)) &&
  (paired i.2 rs fun dw r => decide (Charge i.1.2.2 dw r)) &&
  ((rs.dropLast.zip rs.tail).all fun p => decide (Ordered p.1 p.2)) &&
  rs.all fun a => rs.all fun b => decide (a.1.1 = b.1.1) || a.2.2.all fun s => !decide (s ∈ b.2.2)

private theorem check_iff (i : Input) (rs : List Row) : check i rs = true ↔ Valid i rs := by
  simp only [check, paired, Valid, Align, List.isChain_iff_forall₂, List.forall₂_iff_zip,
    List.length_dropLast, List.length_tail, true_and, List.all_eq_true, Prod.forall,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.tail

private theorem polyCheck : PolyRaw (fun z : Input × List Row => check z.1 z.2) := by
  unfold check paired Follows Ordered Fits Charge
  simp only [List.dropLast_eq_take, Bool.decide_and, ne_eq, decide_not]
  fun_prop

/-- **J2|p_ij=1|Σw_jT_j belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem unitJobShopWeightedTardiness_mem_NP :
    unitJobShopWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  have pc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have pd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have lc := polyCanonical_list pc
  have ld := polyDecodable_list pd
  refine mem_NP_of_polyRaw
    (P := fun i : Input => WellFormed i ∧ UnitJobShopWeightedTardinessFeasible i)
    (polyCanonical_prod (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list lc) polyCanonical_nat)) lc)
    (polyDecodable_prod (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list ld) polyDecodable_nat)) ld)
    (polyCanonical_list (polyCanonical_prod pc (polyCanonical_prod pc lc)))
    (polyDecodable_list (polyDecodable_prod pd (polyDecodable_prod pd ld)))
    ?_ polyCheck (fun i rs h => sound ((check_iff i rs).mp h))
    (Polynomial.C 55 * Polynomial.X ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [unitJobShopWeightedTardinessDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨rs, hv, hs⟩ := complete hw hf
    exact ⟨rs, (check_iff i rs).mpr hv, by simpa using hs⟩

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopWeightedTardiness
