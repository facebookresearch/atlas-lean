/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobsDefs

import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Data.List.SplitLengths
/-!
# SAT reduces to two-machine MPT flow-shop scheduling with unit jobs in chains

The reduction passes through CLIQUE. Each vertex supplies a chain of jobs on one machine.
For each nonedge, its two endpoints require an extra time slot to reach their deadlines.
The late-job bound can be met exactly when a clique of the requested size exists.
-/


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobs

open MPMOpenShopTwoMachinesUnitChainsLateJobs (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance)
open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule)

/-! ### Reduction from CLIQUE

Use one stage with machine set `{0}`. Each vertex contributes one chain. Its initial jobs
all have due date zero. After that prefix, each nonedge has a two-job block with one reward
job. The reward job has the block's deadline and moves to the second position when the
vertex is an endpoint of the nonedge. A dummy block guarantees at least one reward per chain.

The common prefix is long enough that at most `k` chains can finish any reward jobs on time.
The late-job bound then forces all rewards on those `k` chains to finish on time. At each block's
deadline, the machine can accommodate the prefix from all selected chains and one extra job,
so at most one endpoint of the corresponding nonedge can be selected.
-/

open Finset

private def padding (n m : ℕ) : ℕ := 2 * n * m + 2

private def chainLength (n m : ℕ) : ℕ := padding n m + 2 * m

private abbrev ChainJob (n m : ℕ) := Fin n × Fin (chainLength n m)

private def cutoff (n m e : ℕ) : ℕ := padding n m + 2 * e

private def rewardTime (n m k e : ℕ) : ℕ := k * (cutoff n m e + 1) + 1

private def rewardSlot (hit : ℕ → ℕ → Bool) (n m v e : ℕ) : ℕ :=
  cutoff n m e + if hit v e then 1 else 0

private theorem rewardSlot_lt (hit : ℕ → ℕ → Bool) (n m v : ℕ) (e : Fin m) :
    rewardSlot hit n m v e < chainLength n m := by
  have := e.isLt
  unfold rewardSlot cutoff chainLength
  split <;> omega

private def reward (n m : ℕ) (hit : ℕ → ℕ → Bool) :
    Fin n × Fin m ↪ ChainJob n m where
  toFun j := (j.1, ⟨rewardSlot hit n m j.1 j.2, rewardSlot_lt hit n m j.1 j.2⟩)
  inj' := by
    rintro ⟨v, e⟩ ⟨w, f⟩ h
    have hv : v = w := congrArg Prod.fst h
    subst w
    have ht := congrArg (fun j : ChainJob n m => j.2.val) h
    change rewardSlot hit n m v e = rewardSlot hit n m v f at ht
    have hef : e = f := by
      apply Fin.ext
      unfold rewardSlot cutoff at ht
      split at ht <;> split at ht <;> omega
    simp [hef]

private def due (hit : ℕ → ℕ → Bool) (n m k v t : ℕ) : ℕ :=
  if t < padding n m then 0
  else
    let e := (t - padding n m) / 2
    if t = rewardSlot hit n m v e then rewardTime n m k e else 0

private theorem due_block (hit : ℕ → ℕ → Bool) (n m k v e b : ℕ) (hb : b < 2) :
    due hit n m k v (cutoff n m e + b) =
      if b = (if hit v e then 1 else 0) then rewardTime n m k e else 0 := by
  have he : (cutoff n m e + b - padding n m) / 2 = e := by unfold cutoff; omega
  have hs : ¬ cutoff n m e + b < padding n m := by unfold cutoff; omega
  simp [due, hs, he, rewardSlot]

private theorem due_reward (n m k : ℕ) (hit : ℕ → ℕ → Bool) (j : Fin n × Fin m) :
    due hit n m k (reward n m hit j).1 (reward n m hit j).2 =
      rewardTime n m k j.2 := by
  change due hit n m k j.1 (rewardSlot hit n m j.1 j.2) = _
  unfold rewardSlot
  rw [due_block _ _ _ _ _ _ _ (by split <;> omega), ite_eq_left rfl]

private theorem reward_of_due_pos {n m k : ℕ} {hit : ℕ → ℕ → Bool} {j : ChainJob n m}
    (h : 0 < due hit n m k j.1 j.2) : ∃ a, reward n m hit a = j := by
  by_cases hpad : j.2.val < padding n m
  · simp [due, hpad] at h
  let e := (j.2.val - padding n m) / 2
  have he : e < m := by
    have ht := j.2.isLt
    unfold chainLength at ht
    dsimp [e]
    omega
  have ht : j.2.val = rewardSlot hit n m j.1 e := by
    by_contra hne
    rw [due, ite_eq_right hpad] at h
    change 0 < (if j.2.val = rewardSlot hit n m j.1 e then rewardTime n m k e else 0) at h
    simp [hne] at h
  exact ⟨(j.1, ⟨e, he⟩), Prod.ext rfl (Fin.ext ht.symm)⟩

private def chainPrefix {L : ℕ} (b : ℕ) : Finset (Fin L) :=
  univ.filter fun (t : Fin L) => t.val < b

private theorem card_prefix {L b : ℕ} (h : b ≤ L) : (chainPrefix (L := L) b).card = b := by
  let f : Fin b ↪ Fin L := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hmap : (univ : Finset (Fin b)).map f = chainPrefix b := by
    ext t
    simp only [mem_map, mem_univ, true_and, chainPrefix, mem_filter]
    constructor
    · rintro ⟨u, rfl⟩
      exact u.isLt
    · exact fun ht => ⟨⟨t.val, ht⟩, Fin.ext rfl⟩
  rw [← hmap, card_map, card_univ, Fintype.card_fin]

private def beforeReward (n m : ℕ) (hit : ℕ → ℕ → Bool) (S : Finset (Fin n)) (e : Fin m) :
    Finset (ChainJob n m) :=
  S ×ˢ chainPrefix (cutoff n m e + 1) ∪
    (S.filter fun (v : Fin n) => hit v e).map
      ⟨fun v => (v, ⟨cutoff n m e + 1, by
        have := e.isLt
        unfold cutoff chainLength
        omega⟩), fun _ _ h => congrArg Prod.fst h⟩

private theorem mem_beforeReward {n m : ℕ} {hit : ℕ → ℕ → Bool} {S : Finset (Fin n)}
    {e : Fin m} {j : ChainJob n m} :
    j ∈ beforeReward n m hit S e ↔ j.1 ∈ S ∧ j.2.val ≤ rewardSlot hit n m j.1 e := by
  rcases j with ⟨v, t⟩
  have h :
      (∃ w, (w ∈ S ∧ hit w e = true) ∧ w = v ∧ cutoff n m e + 1 = t.val) ↔
        (v ∈ S ∧ hit v e = true) ∧ cutoff n m e + 1 = t.val := by
    constructor
    · rintro ⟨_, hw, rfl, ht⟩
      exact ⟨hw, ht⟩
    · rintro ⟨hw, ht⟩
      exact ⟨v, hw, rfl, ht⟩
  simp only [beforeReward, mem_union, mem_product, chainPrefix, mem_filter, mem_univ, true_and,
    mem_map, rewardSlot]
  change (_ ∨ ∃ w, (w ∈ S ∧ hit w e = true) ∧
    (w, (⟨cutoff n m e + 1, _⟩ : Fin (chainLength n m))) = (v, t)) ↔ _
  simp only [Prod.mk.injEq, Fin.ext_iff] at *
  rw [h]
  by_cases hv : v ∈ S <;> cases hit v e <;> simp [hv]
  omega

private theorem card_beforeReward (n m : ℕ) (hit : ℕ → ℕ → Bool) (S : Finset (Fin n))
    (e : Fin m) :
    (beforeReward n m hit S e).card =
      S.card * (cutoff n m e + 1) + (S.filter fun (v : Fin n) => hit v e).card := by
  unfold beforeReward
  rw [card_union_of_disjoint, card_product, card_map, card_prefix]
  · have := e.isLt
    unfold chainLength cutoff
    omega
  · rw [disjoint_left]
    intro j hj hj'
    obtain ⟨v, _, rfl⟩ := mem_map.mp hj'
    exact (lt_irrefl (cutoff n m e + 1)) (mem_filter.mp (mem_product.mp hj).2).2

private def selectedRewards (n m k : ℕ) (hit : ℕ → ℕ → Bool) (σ : ChainJob n m → ℕ) :
    Finset (Fin n × Fin m) :=
  univ.filter fun j => σ (reward n m hit j) + 1 ≤ rewardTime n m k j.2

private theorem good_jobs (n m k : ℕ) (hit : ℕ → ℕ → Bool) (σ : ChainJob n m → ℕ) :
    (univ.filter fun j : ChainJob n m => σ j + 1 ≤ due hit n m k j.1 j.2) =
      (selectedRewards n m k hit σ).map (reward n m hit) := by
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_map, selectedRewards]
  constructor
  · intro hj
    obtain ⟨a, rfl⟩ := reward_of_due_pos (by omega : 0 < due hit n m k j.1 j.2)
    exact ⟨a, by simpa only [due_reward] using hj, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    simpa only [due_reward] using ha

private theorem capacity {α : Type} (σ : α → ℕ) (hinj : Function.Injective σ)
    (A : Finset α) (D : ℕ) (hA : ∀ j ∈ A, σ j < D) : A.card ≤ D := by
  classical
  rw [← card_image_of_injective A hinj, ← card_range D]
  apply card_le_card
  intro t ht
  obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
  exact mem_range.mpr (hA j hj)

private theorem extract_vertices {n m k : ℕ} (hk : k ≤ n) (hm : 0 < m)
    (hit : ℕ → ℕ → Bool) (σ : ChainJob n m → ℕ) (hinj : Function.Injective σ)
    (hmono : ∀ (v : Fin n), StrictMono fun t : Fin (chainLength n m) => σ (v, t))
    (hgood : k * m ≤ (selectedRewards n m k hit σ).card) :
    ∃ S : Finset (Fin n), S.card = k ∧
        ∀ e : Fin m, (S.filter fun (v : Fin n) => hit v e).card ≤ 1 := by
  let U := selectedRewards n m k hit σ
  let S := U.image Prod.fst
  have hsub : U ⊆ S ×ˢ (univ : Finset (Fin m)) :=
    fun j hj => mem_product.mpr ⟨mem_image_of_mem Prod.fst hj, mem_univ _⟩
  have hcard : U.card ≤ S.card * m := by
    simpa using card_le_card hsub
  have startup : S.card * padding n m ≤ k * chainLength n m + 1 := by
    let A := S ×ˢ chainPrefix (L := chainLength n m) (padding n m)
    have hc : A.card = S.card * padding n m := by
      rw [card_product, card_prefix (by simp [chainLength])]
    rw [← hc]
    apply capacity σ hinj
    intro ⟨v, t⟩ hj
    obtain ⟨hv, ht⟩ := mem_product.mp hj
    obtain ⟨⟨w, e⟩, he, rfl⟩ := mem_image.mp hv
    have ht' : t.val < padding n m := (mem_filter.mp ht).2
    have hp : t < (reward n m hit (w, e)).2 := by
      change t.val < rewardSlot hit n m w e
      unfold rewardSlot cutoff
      omega
    have he' := (mem_filter.mp he).2
    have hd : rewardTime n m k e ≤ k * chainLength n m + 1 := by
      unfold rewardTime
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_left
      have := e.isLt
      unfold cutoff chainLength
      omega
    exact (hmono w hp).trans_le ((Nat.lt_of_succ_le he').le.trans hd)
  have hupper : S.card ≤ k := by
    by_contra! h
    have hgt : k + 1 ≤ S.card := h
    have h₁ := Nat.mul_le_mul_right (padding n m) hgt
    have h₂ := Nat.mul_le_mul_right (2 * m) hk
    rw [Nat.add_mul, one_mul] at h₁
    rw [chainLength, Nat.mul_add] at startup
    have hp : padding n m = n * (2 * m) + 2 := by
      simp only [padding, Nat.mul_assoc, Nat.mul_left_comm]
    omega
  have hlower : k ≤ S.card := Nat.le_of_mul_le_mul_right (hgood.trans hcard) hm
  have hS : S.card = k := hupper.antisymm hlower
  have hU : U = S ×ˢ (univ : Finset (Fin m)) := by
    apply eq_of_subset_of_card_le hsub
    simpa [hS] using hgood
  refine ⟨S, hS, fun e => ?_⟩
  have hc := capacity σ hinj (beforeReward n m hit S e) (rewardTime n m k e) ?_
  · rw [card_beforeReward, hS, rewardTime] at hc
    omega
  · intro j hj
    obtain ⟨hv, ht⟩ := mem_beforeReward.mp hj
    have hu : (j.1, e) ∈ U := by rw [hU]; simp [hv]
    have he := (mem_filter.mp hu).2
    have hle : σ j ≤ σ (reward n m hit (j.1, e)) := (hmono j.1).monotone ht
    exact hle.trans_lt (Nat.lt_of_succ_le he)

private def phase (hit : ℕ → ℕ → Bool) (n m v t : ℕ) :=
  if padding n m ≤ t ∧ (t - padding n m) % 2 = 1 ∧
      hit v ((t - padding n m) / 2) then t - 1 else t

private theorem phase_bounds (hit : ℕ → ℕ → Bool) (n m v t : ℕ) :
    t - 1 ≤ phase hit n m v t ∧ phase hit n m v t ≤ t := by
  unfold phase
  split <;> omega

private theorem phase_deadline (hit : ℕ → ℕ → Bool) (n m v t e : ℕ) :
    phase hit n m v t ≤ cutoff n m e ↔ t ≤ rewardSlot hit n m v e := by
  have hb := phase_bounds hit n m v t
  have he : padding n m ≤ cutoff n m e + 1 := by unfold cutoff; omega
  have hr : (cutoff n m e + 1 - padding n m) % 2 = 1 := by unfold cutoff; omega
  have hd : (cutoff n m e + 1 - padding n m) / 2 = e := by unfold cutoff; omega
  by_cases ht : t = cutoff n m e + 1
  · subst t
    unfold phase rewardSlot
    rw [hr, hd]
    cases hit v e <;> simp [he]
  · unfold rewardSlot
    cases hit v e <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

open scoped Classical in
private def priority {n m : ℕ} (hit : ℕ → ℕ → Bool) (S : Finset (Fin n)) (j : ChainJob n m) :
    ℕ ×ₗ (Fin (chainLength n m) ×ₗ Fin n) :=
  toLex (if j.1 ∈ S then phase hit n m j.1 j.2 else chainLength n m + j.2.val,
    toLex (j.2, j.1))

private theorem priority_inj {n m : ℕ} (hit : ℕ → ℕ → Bool) (S : Finset (Fin n)) :
    Function.Injective (priority (m := m) hit S) := by
  intro a b h
  have he := congrArg (fun u : ℕ ×ₗ (Fin (chainLength n m) ×ₗ Fin n) =>
    ofLex (ofLex u).2) h
  exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)

private theorem priority_mono {n m : ℕ} (hit : ℕ → ℕ → Bool) (S : Finset (Fin n)) (v : Fin n) :
    StrictMono fun t : Fin (chainLength n m) => priority hit S (v, t) := by
  intro a b hab
  have h₁ := phase_bounds hit n m v a
  have h₂ := phase_bounds hit n m v b
  have hlt : a.val < b.val := hab
  simp only [priority, Prod.Lex.toLex_lt_toLex]
  by_cases hv : v ∈ S <;> simp only [hv, ite_true, ite_false]
  · rcases lt_or_eq_of_le (by omega : phase hit n m v a ≤ phase hit n m v b) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl hab⟩
  · exact Or.inl (by omega)

open scoped Classical in
private theorem schedule_vertices {n m k : ℕ} (hit : ℕ → ℕ → Bool) (S : Finset (Fin n))
    (hS : S.card = k) (hcap : ∀ e : Fin m, (S.filter fun (v : Fin n) => hit v e).card ≤ 1) :
    ∃ σ : ChainJob n m → ℕ, Function.Injective σ ∧
      (∀ (v : Fin n), StrictMono fun t : Fin (chainLength n m) => σ (v, t)) ∧
      k * m ≤ (selectedRewards n m k hit σ).card := by
  let p := priority (m := m) hit S
  let earlier (j : ChainJob n m) := univ.filter fun a => p a < p j
  let σ (j : ChainJob n m) := (earlier j).card
  have hlt {a b : ChainJob n m} (h : p a < p b) : σ a < σ b := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans h⟩
    · intro he
      have ha : a ∈ earlier b := by simp [earlier, h]
      rw [← he] at ha
      simp [earlier] at ha
  have hinj : Function.Injective σ := by
    intro a b h
    apply priority_inj hit S
    rcases lt_trichotomy (p a) (p b) with hp | hp | hp
    · exact ((hlt hp).ne h).elim
    · exact hp
    · exact ((hlt hp).ne h.symm).elim
  refine ⟨σ, hinj, fun v _ _ h => hlt (priority_mono hit S v h), ?_⟩
  have all : S ×ˢ (univ : Finset (Fin m)) ⊆ selectedRewards n m k hit σ := by
    intro ⟨v, e⟩ hj
    have hv := (mem_product.mp hj).1
    let r := reward n m hit (v, e)
    have hr : phase hit n m v r.2 = cutoff n m e := by
      change phase hit n m v (rewardSlot hit n m v e) = _
      unfold rewardSlot phase
      have he : (cutoff n m e - padding n m) % 2 = 0 := by unfold cutoff; omega
      have hm : (cutoff n m e + 1 - padding n m) % 2 = 1 := by unfold cutoff; omega
      have hd : (cutoff n m e + 1 - padding n m) / 2 = e := by unfold cutoff; omega
      have hp : padding n m ≤ cutoff n m e + 1 := by unfold cutoff; omega
      cases hh : hit v e <;> simp [hh, he, hm, hd, hp]
    have hsub : insert r (earlier r) ⊆ beforeReward n m hit S e := by
      intro a ha
      apply mem_beforeReward.mpr
      rcases mem_insert.mp ha with rfl | ha'
      · exact ⟨hv, le_rfl⟩
      have lePhase := (Prod.Lex.toLex_lt_toLex.mp ((mem_filter.mp ha').2)).elim
        (fun h => h.le) (fun h => h.1.le)
      change (if a.1 ∈ S then phase hit n m a.1 a.2 else chainLength n m + a.2.val) ≤
        (if v ∈ S then phase hit n m v r.2 else chainLength n m + r.2.val) at lePhase
      rw [ite_eq_left hv, hr] at lePhase
      by_cases haS : a.1 ∈ S
      · rw [ite_eq_left haS] at lePhase
        exact ⟨haS, (phase_deadline hit n m _ _ _).mp lePhase⟩
      · rw [ite_eq_right haS] at lePhase
        have := e.isLt
        unfold cutoff chainLength at lePhase
        omega
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (by simp [earlier]), card_beforeReward, hS] at hcard
    exact mem_filter.mpr ⟨mem_univ _, hcard.trans (Nat.add_le_add_left (hcap e) _)⟩
  simpa [hS] using card_le_card all

private def row (hit : ℕ → ℕ → Bool) (n m k v : ℕ) : List ℕ :=
  List.replicate (padding n m) 0 ++ (List.range m).flatMap fun e =>
    if hit v e then [0, rewardTime n m k e] else [rewardTime n m k e, 0]

private theorem rect_length {α : Type} (n L : ℕ) (f : ℕ → List α)
    (h : ∀ i, (f i).length = L) : ((List.range n).flatMap f).length = n * L := by
  exact List.length_flatMap_range n L f (fun i _ => h i)

private theorem rect_get {α : Type} {n L : ℕ} (f : ℕ → List α) (h : ∀ i, (f i).length = L)
    {i j : ℕ} (hi : i < n) (hj : j < L) :
    ((List.range n).flatMap f)[i * L + j]'(by
      rw [rect_length n L f h]
      have hh := Nat.mul_le_mul_right L hi
      rw [Nat.succ_mul] at hh
      omega) = (f i)[j]'(by rw [h]; exact hj) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hin : i < n
    · rw [List.getElem_append_left]
      exact ih hin
    · have he : i = n := by omega
      subst i
      rw [List.getElem_append_right (by rw [rect_length n L f h]; omega)]
      simp [rect_length n L f h]

private theorem row_length (hit : ℕ → ℕ → Bool) (n m k v : ℕ) :
    (row hit n m k v).length = chainLength n m := by
  unfold row chainLength
  rw [List.length_append, List.length_replicate, rect_length m 2 _ (by intro; split <;> rfl)]
  omega

private theorem row_get (hit : ℕ → ℕ → Bool) (n m k v : ℕ) (t : Fin (chainLength n m)) :
    (row hit n m k v)[t.val]'(by rw [row_length]; exact t.isLt) =
      due hit n m k v t := by
  by_cases ht : t.val < padding n m
  · simp only [due, ht, ite_true, row]
    rw [List.getElem_append_left (by simpa using ht), List.getElem_replicate]
  · let e := (t.val - padding n m) / 2
    let b := (t.val - padding n m) % 2
    have he : e < m := by
      have h := t.isLt
      unfold chainLength at h
      dsimp [e]
      omega
    have hb : b < 2 := by dsimp [b]; omega
    have ht' : t.val = cutoff n m e + b := by dsimp [cutoff, e, b]; omega
    have hidx : t.val - padding n m = e * 2 + b := by unfold cutoff at ht'; omega
    have hg := rect_get (fun e => if hit v e then [0, rewardTime n m k e]
        else [rewardTime n m k e, 0]) (by intro; split <;> rfl) he hb
    calc
      _ = (if hit v e then [0, rewardTime n m k e] else [rewardTime n m k e, 0])[b]'(by
            split <;> exact hb) := by
        unfold row
        rw [List.getElem_append_right (by simp; omega)]
        simpa only [List.length_replicate, hidx] using hg
      _ = _ := by
        conv_rhs => rw [ht', due_block _ _ _ _ _ _ _ hb]
        have hb' : b = 0 ∨ b = 1 := by omega
        rcases hb' with hb' | hb' <;> cases hit v e <;> simp [hb']

private def chainArcs (n L : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => (List.range (L - 1)).map fun t => (v * L + t, v * L + (t + 1))

private def instanceOf (hit : ℕ → ℕ → Bool) (n m k : ℕ) :
    MPMOpenShopTwoMachinesUnitChainsLateJobsInstance :=
  ([[0]], (List.range n).flatMap (row hit n m k), chainArcs n (chainLength n m),
    n * chainLength n m - k * m)

private theorem index_bound {n L v t : ℕ} (hv : v < n) (ht : t < L) :
    v * L + t < n * L := by
  have h := Nat.mul_le_mul_right L hv
  rw [Nat.succ_mul] at h
  omega

private theorem index_inj {L v w t u : ℕ} (ht : t < L) (hu : u < L)
    (h : v * L + t = w * L + u) : v = w ∧ t = u := by
  have hL : 0 < L := by omega
  have quotient (a b : ℕ) (hb : b < L) : (a * L + b) / L = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hb, zero_add]
  have hv := congrArg (· / L) h
  rw [quotient v t ht, quotient w u hu] at hv
  exact ⟨hv, by simpa [hv] using h⟩

private theorem arc_iff {n L i j : ℕ} :
    (i, j) ∈ chainArcs n L ↔
      ∃ v < n, ∃ t, t + 1 < L ∧ i = v * L + t ∧ j = v * L + (t + 1) := by
  simp only [chainArcs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, t, ht, rfl, rfl⟩
    exact ⟨v, hv, t, by omega, rfl, rfl⟩
  · rintro ⟨v, hv, t, ht, rfl, rfl⟩
    exact ⟨v, hv, t, by omega, rfl, rfl⟩

private theorem arc_lt {n L i j : ℕ} (h : (i, j) ∈ chainArcs n L) : i < j := by
  obtain ⟨_, _, _, _, rfl, rfl⟩ := arc_iff.mp h
  omega

private theorem arcs_wellFormed (n L : ℕ) :
    ChainsWellFormed (n * L) (chainArcs n L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold chainArcs
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => List.Nodup.map (fun a b h => by
      have he := congrArg Prod.fst h
      dsimp at he
      omega) List.nodup_range, ?_⟩
    refine List.nodup_range.imp fun {v w} hne p hv hw => hne ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hw
    have ht' := List.mem_range.mp ht
    have hu' := List.mem_range.mp hu
    exact (index_inj (by omega) (by omega) (congrArg Prod.fst he)).1.symm
  · rintro ⟨i, j⟩ h
    obtain ⟨v, hv, t, ht, rfl, rfl⟩ := arc_iff.mp h
    exact ⟨index_bound hv (by omega), index_bound hv ht⟩
  · rintro ⟨i, j⟩ h ⟨a, b⟩ h' he
    obtain ⟨v, hv, t, ht, rfl, rfl⟩ := arc_iff.mp h
    obtain ⟨w, hw, u, hu, rfl, rfl⟩ := arc_iff.mp h'
    obtain ⟨rfl, rfl⟩ := index_inj (by omega) (by omega) he
    rfl
  · rintro ⟨i, j⟩ h ⟨a, b⟩ h' he
    obtain ⟨v, hv, t, ht, rfl, rfl⟩ := arc_iff.mp h
    obtain ⟨w, hw, u, hu, rfl, rfl⟩ := arc_iff.mp h'
    obtain ⟨rfl, htu⟩ := index_inj ht hu he
    have : t = u := by omega
    subst u
    rfl
  · intro i hi
    have ht {a b : ℕ} (h : Relation.TransGen (fun a b => (a, b) ∈ chainArcs n L) a b) :
        a < b := by
      induction h with
      | single h => exact arc_lt h
      | tail _ h ih => exact ih.trans (arc_lt h)
    exact (ht hi).false

private theorem instanceOf_wellFormed (hit : ℕ → ℕ → Bool) (n m k : ℕ) :
    WellFormed (instanceOf hit n m k) := by
  refine ⟨by simp [StagesWellFormed, instanceOf], ?_⟩
  change ChainsWellFormed ((List.range n).flatMap (row hit n m k)).length _
  rw [rect_length n _ _ (row_length hit n m k)]
  exact arcs_wellFormed n _

private def jobIndex (hit : ℕ → ℕ → Bool) (n m k : ℕ) :
    ChainJob n m ≃ Fin (instanceOf hit n m k).2.1.length :=
  finProdFinEquiv.trans (finCongr (rect_length n _ _ (row_length hit n m k)).symm)

private theorem jobIndex_val (hit : ℕ → ℕ → Bool) (n m k : ℕ) (j : ChainJob n m) :
    (jobIndex hit n m k j).val = j.1.val * chainLength n m + j.2.val := by
  change (finProdFinEquiv j).val = _
  rw [finProdFinEquiv_apply_val]
  ac_rfl

private theorem jobIndex_due (hit : ℕ → ℕ → Bool) (n m k : ℕ) (j : ChainJob n m) :
    (instanceOf hit n m k).2.1.get (jobIndex hit n m k j) = due hit n m k j.1 j.2 := by
  change ((List.range n).flatMap (row hit n m k))[(jobIndex hit n m k j).val] = _
  simpa only [jobIndex_val, row_get] using
    (rect_get (row hit n m k) (row_length hit n m k) j.1.isLt j.2.isLt)

private theorem jobIndex_arc {hit : ℕ → ℕ → Bool} {n m k : ℕ} (a b : ChainJob n m) :
    ((jobIndex hit n m k a).val, (jobIndex hit n m k b).val) ∈
      chainArcs n (chainLength n m) ↔ a.1 = b.1 ∧ a.2.val + 1 = b.2.val := by
  rw [jobIndex_val, jobIndex_val, arc_iff]
  constructor
  · rintro ⟨v, hv, t, ht, hi, hj⟩
    obtain ⟨ha, ha'⟩ := index_inj a.2.isLt (by omega) hi
    obtain ⟨hb, hb'⟩ := index_inj b.2.isLt ht hj
    exact ⟨Fin.ext (ha.trans hb.symm), by omega⟩
  · rintro ⟨he, ht⟩
    refine ⟨a.1, a.1.isLt, a.2, ?_, rfl, ?_⟩
    · rw [ht]; exact b.2.isLt
    · rw [he, ht]

private theorem strictMono_chain {L : ℕ} {f : Fin L → ℕ}
    (h : ∀ i j, i.val + 1 = j.val → f i < f j) : StrictMono f := by
  intro i j hij
  have H (b : ℕ) (hb : b < L) (hi : i.val < b) : f i < f ⟨b, hb⟩ := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases he : i.val = b
      · exact h _ _ (by simp [he])
      · have hprev : b < L := by omega
        exact (ih hprev (by omega)).trans (h ⟨b, hprev⟩ _ rfl)
  exact H j.val j.isLt hij

private theorem one_stage_completion {n : ℕ} (f : Fin n → Fin 1 → ℕ) (j : Fin n) :
    completionTime (fun _ _ => 1) f j = f j 0 + 1 := by
  simp [completionTime, Finset.univ_unique]

private theorem oneslot_disjoint (a b : ℕ) :
    Disjoint (Ico a (a + 1)) (Ico b (b + 1)) ↔ a ≠ b := by
  rw [disjoint_left]
  simp only [mem_Ico]
  constructor
  · intro h he
    subst b
    exact h (a := a) (by omega) (by omega)
  · intro h x hx hy
    exact h (by omega)

private theorem gadget_correct {n m k : ℕ} (hk : k ≤ n) (hm : 0 < m)
    (hit : ℕ → ℕ → Bool) :
    MPTFlowShopTwoMachinesUnitChainsLateJobsFeasible (instanceOf hit n m k) ↔
      ∃ S : Finset (Fin n), S.card = k ∧
        ∀ e : Fin m, (S.filter fun (v : Fin n) => hit v e).card ≤ 1 := by
  classical
  let i := instanceOf hit n m k
  let E := jobIndex hit n m k
  have hn : k * m ≤ n * chainLength n m := by
    exact (Nat.mul_le_mul_right m hk).trans (Nat.mul_le_mul_left n (by
      unfold chainLength; omega))
  have late (f : Fin i.2.1.length → Fin 1 → ℕ) :
      (univ.filter fun u => i.2.1.get u < completionTime (fun _ _ => 1) f u).card ≤
          n * chainLength n m - k * m ↔
        k * m ≤ (selectedRewards n m k hit (fun j => f (E j) 0)).card := by
    let M : Finset (ChainJob n m) := univ.filter fun j =>
      f (E j) 0 + 1 ≤ due hit n m k j.1 j.2
    have hmap : M.map E.toEmbedding =
        univ.filter (fun u => ¬ i.2.1.get u < completionTime (fun _ _ => 1) f u) := by
      ext u
      obtain ⟨j, rfl⟩ := E.surjective u
      have hd := jobIndex_due hit n m k j
      simp only [List.get_eq_getElem] at hd
      simp [M, E, i, hd, one_stage_completion]
    have hc : M.card = (selectedRewards n m k hit (fun j => f (E j) 0)).card := by
      dsimp only [M]
      rw [good_jobs, card_map]
    have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin i.2.1.length)))
      (fun u => i.2.1.get u < completionTime (fun _ _ => 1) f u)
    rw [← hmap, card_map, hc, card_univ, Fintype.card_fin] at hs
    change _ = ((List.range n).flatMap (row hit n m k)).length at hs
    rw [rect_length n _ _ (row_length hit n m k)] at hs
    omega
  change (∃ f : Fin i.2.1.length → Fin 1 → ℕ,
    IsMPTPrecedenceSchedule [[0]] (chainArcs n (chainLength n m)) f ∧
    (univ.filter fun u => i.2.1.get u < completionTime (fun _ _ => 1) f u).card ≤
      n * chainLength n m - k * m) ↔ _
  constructor
  · rintro ⟨f, ⟨⟨_, hsep⟩, hprec⟩, hf⟩
    let σ : ChainJob n m → ℕ := fun j => f (E j) 0
    have hinj : Function.Injective σ := by
      intro a b hab
      by_contra hne
      have hne' : (E a, (0 : Fin 1)) ≠ (E b, 0) :=
        fun he => hne (E.injective (congrArg Prod.fst he))
      exact (oneslot_disjoint _ _).mp (hsep (E a) 0 (E b) 0 hne' ⟨0, by simp⟩) hab
    have hmono (v : Fin n) : StrictMono fun t : Fin (chainLength n m) => σ (v, t) := by
      apply strictMono_chain
      intro a b h
      have he := (jobIndex_arc (hit := hit) (k := k) (v, a) (v, b)).mpr ⟨rfl, h⟩
      have hle := hprec (E (v, a)) (E (v, b)) he 0
      change completionTime (fun _ _ => 1) f (E (v, a)) ≤ f (E (v, b)) (0 : Fin 1) at hle
      rw [one_stage_completion] at hle
      exact hle
    exact extract_vertices hk hm hit σ hinj hmono ((late f).mp hf)
  · rintro ⟨S, hS, hcap⟩
    obtain ⟨σ, hσ, hmono, hgood⟩ := schedule_vertices hit S hS hcap
    let f : Fin i.2.1.length → Fin 1 → ℕ := fun u _ => σ (E.symm u)
    refine ⟨f, ⟨⟨?_, ?_⟩, ?_⟩, (late f).mpr ?_⟩
    · intro _ s hs
      change s.val + 1 < 1 at hs
      omega
    · intro u s v t hne _
      apply (oneslot_disjoint _ _).mpr
      intro he
      have huv := E.symm.injective (hσ he)
      exact hne (Prod.ext huv (Subsingleton.elim (α := Fin 1) s t))
    · intro u v h s
      obtain ⟨a, rfl⟩ := E.surjective u
      obtain ⟨b, rfl⟩ := E.surjective v
      obtain ⟨hv, ht⟩ := (jobIndex_arc (hit := hit) (k := k) a b).mp h
      change completionTime (fun _ _ => 1) f (E a) ≤ f (E b) s
      rw [one_stage_completion]
      simp only [f, Equiv.symm_apply_apply]
      rcases a with ⟨u, a⟩
      rcases b with ⟨v, b⟩
      dsimp at hv ht
      subst v
      exact hmono u (by change a.val < b.val; omega)
    · simpa [f] using hgood

/-! ### Polynomial-time encoding -/

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks marksStep frameMarks_frames)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyLengthLe polySize)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

-- A count is available in unary when some polynomial-time word has that length.
private def Count (n : Bits → ℕ) : Prop :=
  ∃ w : Bits → Bits, IsPolyTime w ∧ ∀ s, (w s).length = n s

private theorem Count.ofWord {w : Bits → Bits} (hw : IsPolyTime w) :
    Count (fun s => (w s).length) := ⟨w, hw, fun _ => rfl⟩

private theorem Count.zeros {n : Bits → ℕ} (hn : Count n) :
    IsPolyTime fun s => List.replicate (n s) false := by
  obtain ⟨w, hw, h⟩ := hn
  simpa [Function.comp_def, h] using hw.comp (polySize Polynomial.X)

-- Zipping with a word of zeros preserves the payload bits up to the shorter length.
private theorem polyPrefix {w limit : Bits → Bits} (hw : IsPolyTime w)
    (hl : IsPolyTime limit) : IsPolyTime fun s => (w s).take (limit s).length := by
  have zip (n : ℕ) (v : Bits) :
      List.zipWith xor v (List.replicate n false) = v.take n := by
    induction n generalizing v with
    | zero => simp
    | succ n ih => cases v <;> simp [List.replicate_succ, ih]
  simpa only [Function.comp_def, zip] using
    (polyPair hw (Count.ofWord hl).zeros).comp ZipXor.isPolyTime_zipWith_xor

-- Overwrite a fixed-width field. The old field supplies filler after the new frame.
private def overwrite (payload field : Bits) : Bits :=
  (delimit payload ++ field).take field.length

private theorem width_overwrite (payload field : Bits) :
    (overwrite payload field).length = field.length := by
  simp [overwrite]

private theorem read_overwrite {payload field : Bits}
    (h : (delimit payload).length ≤ field.length) :
    firstFrame (overwrite payload field) = payload := by
  simp [overwrite, List.take_append, List.take_of_length_le h]

private def collectStep (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let counter := firstFrame s
  let input := firstFrame (afterFrame s)
  let field := afterFrame (afterFrame s)
  if counter.isEmpty then s else
    delimit counter.tail ++ (delimit input ++
      overwrite (f input counter.tail.length ++ firstFrame field) field)

private theorem collectStep_poly {f : Bits → ℕ → Bits}
    (h : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime (collectStep f) := by
  have count := polyFirstFrame.comp polyTail
  have input := polyAfterFrame.comp polyFirstFrame
  have field := polyAfterFrame.comp polyAfterFrame
  have block := (polyPack count input).comp h
  have payload := polyAppend block (field.comp polyFirstFrame)
  have replace := polyPrefix (polyPack payload field) field
  apply polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id
  simpa only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, overwrite] using
    polyPack count (polyPack input replace)

private theorem collectStep_width (f : Bits → ℕ → Bits) (s : Bits) :
    (bitEncode (collectStep f s)).length ≤ (bitEncode s).length + 6 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  simp only [length_bitEncode_bits, collectStep]
  split
  · omega
  · simp only [List.length_append, length_delimit, width_overwrite, List.length_tail]
    omega

-- The field keeps its initial width while the counter shrinks. Reading it after the last
-- iteration gives all blocks in increasing index order, followed by the original payload.
private theorem collect_from (f : Bits → ℕ → Bits) (x : Bits) (i : ℕ) (field : Bits)
    (room : (delimit ((List.range i).flatMap (f x) ++ firstFrame field)).length ≤ field.length)
    (steps : ℕ) (enough : i ≤ steps) :
    let initial := delimit (List.replicate i false) ++ (delimit x ++ field)
    firstFrame (afterFrame (afterFrame ((collectStep f)^[steps] initial))) =
      (List.range i).flatMap (f x) ++ firstFrame field := by
  dsimp only
  induction i generalizing field steps with
  | zero =>
    have fixed : collectStep f (delimit [] ++ (delimit x ++ field)) =
        delimit [] ++ (delimit x ++ field) := by simp [collectStep]
    simp [Function.iterate_fixed fixed]
  | succ i ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0)
    let newField := overwrite (f x i ++ firstFrame field) field
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      at room ⊢
    have fits : (delimit (f x i ++ firstFrame field)).length ≤ field.length := by
      simp only [length_delimit, List.length_append] at room ⊢
      omega
    have read : firstFrame newField = f x i ++ firstFrame field := read_overwrite fits
    have next := ih newField (by simpa only [read, newField, width_overwrite] using room) t
      (by omega)
    have step : collectStep f (delimit (List.replicate (i + 1) false) ++ (delimit x ++ field)) =
        delimit (List.replicate i false) ++ (delimit x ++ newField) := by
      simp [collectStep, List.replicate_succ, newField]
    rw [Function.iterate_succ_apply, step]
    simpa only [read] using next

private theorem collect_range {n : Bits → ℕ} {f : Bits → ℕ → Bits} (hn : Count n)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (n x)).flatMap (f x) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let addr (x : Bits) := delimit (List.replicate (n x) false) ++ x
  let budget := Polynomial.C 2 * Polynomial.X * p
  let field (x : Bits) := false :: List.replicate (budget.eval (addr x).length) false
  let start (x : Bits) := delimit (List.replicate (n x) false) ++ (delimit x ++ field x)
  have haddr : IsPolyTime addr := polyPack hn.zeros isPolyTime_id
  have hstart : IsPolyTime start := polyPack hn.zeros (polyPack isPolyTime_id
    (polyAppend (polyConst [false]) (haddr.comp (polySize budget))))
  have loop := (collectStep_poly hf).iterate 6 (collectStep_width f)
  have out := (hstart.comp loop).comp ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  convert out using 2 with x
  have bound (js : List ℕ) (valid : ∀ j ∈ js, j ≤ n x) :
      (js.flatMap (f x)).length ≤ js.length * p.eval (addr x).length := by
    induction js with
    | nil => simp
    | cons j js ih =>
      have tail := ih (fun k hk => valid k (List.mem_cons_of_mem _ hk))
      have hj := valid j List.mem_cons_self
      have raw := hp (delimit (List.replicate j false) ++ x)
      simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at raw
      have mono := TM2Composition.eval_mono p (show
          (delimit (List.replicate j false) ++ x).length ≤ (addr x).length by
        simp only [addr, List.length_append, length_delimit, List.length_replicate]; omega)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
  have size := bound (List.range (n x)) (fun _ hj => (List.mem_range.mp hj).le)
  rw [List.length_range] at size
  have nle : n x ≤ (addr x).length := by
    simp [addr, length_delimit]; omega
  have width := Nat.mul_le_mul_left 2 (size.trans (Nat.mul_le_mul_right _ nle))
  have read : firstFrame (field x) = [] := firstFrame_delimit [] _
  have room : (delimit ((List.range (n x)).flatMap (f x) ++ firstFrame (field x))).length ≤
      (field x).length := by
    rw [read, List.append_nil]
    simp only [length_delimit, field, List.length_cons,
      List.length_replicate, budget, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Nat.mul_assoc]
    omega
  have htime : n x ≤ (bitEncode (start x)).length + 1 := by
    simp only [start, length_bitEncode_bits, List.length_append, length_delimit,
      List.length_replicate]
    omega
  simpa only [Function.comp_apply, start, read, List.append_nil] using
    (collect_from f x (n x) (field x) room _ htime).symm

namespace Count

private theorem constant (k : ℕ) : Count fun _ => k :=
  ⟨fun _ => List.replicate k true, polyConst _, fun _ => List.length_replicate⟩

private theorem shift {a : Bits → ℕ} (ha : Count a) : Count fun s => a (afterFrame s) := by
  obtain ⟨w, h, hw⟩ := ha
  exact ⟨w ∘ afterFrame, polyAfterFrame.comp h, fun s => hw (afterFrame s)⟩

private theorem add {a b : Bits → ℕ} (ha : Count a) (hb : Count b) :
    Count fun s => a s + b s := by
  obtain ⟨u, hu, eu⟩ := ha
  obtain ⟨v, hv, ev⟩ := hb
  exact ⟨_, polyAppend hu hv, fun s => by simp [eu, ev]⟩

private theorem mul {a b : Bits → ℕ} (ha : Count a) (hb : Count b) :
    Count fun s => a s * b s := by
  obtain ⟨w, hw, eq⟩ := hb
  refine ⟨_, collect_range (f := fun x _ => w x) ha (polyAfterFrame.comp hw), fun s => ?_⟩
  simp [List.length_flatMap, eq, List.map_const']

private theorem sub {a b : Bits → ℕ} (ha : Count a) (hb : Count b) :
    Count fun s => a s - b s := by
  let mark (x : Bits) (i : ℕ) : Bits := if b x ≤ i then [false] else []
  have cmp := (polyPair polyFirstFrame (polyAfterFrame.comp hb.zeros)).comp polyLengthLe
  have hm : IsPolyTime fun s => mark (afterFrame s) (firstFrame s).length := by
    simpa [mark, Function.comp_def] using polyIte cmp (polyConst [false]) (polyConst [])
  refine ⟨_, collect_range ha hm, fun s => ?_⟩
  suffices ∀ k, ((List.range k).flatMap (mark s)).length = k - b s from this _
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
    by_cases h : b s ≤ k <;> simp [mark, h] <;> omega

private theorem binary {a : Bits → ℕ} (ha : Count a) : IsPolyTime fun s => bitEncode (a s) := by
  have hp : IsPolyTime (fun x : Bits => encodeNat x.length) := by
    apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
      (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
      (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
    intro x
    let init := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) EmitSS.K.A
      (x.map fun _ => EmitSS.U)
    obtain ⟨w, S, run, output, _⟩ := UnaryNat.run_raw x.length [] false init
      (by simp [init, TM2Program.cnt]) (by simp [init]) (by simp [init]) (by simp [init])
      (by simp [init])
    refine ⟨w, S, ?_, ?_⟩
    · simpa [UnaryNat.component, init] using run
    · change S .O = List.map id _
      simpa using output
  simpa only [Function.comp_def, List.length_replicate, BinaryNatEncoding.bitEncode_nat]
    using IsPolyTime.comp ha.zeros hp

end Count

-- Framing the leading unary number leaves the rest of the graph header available to the
-- same parser. In the suffix state every bit is copied unchanged.
private def frameHeaderStep : Bool → Bool → Bool × Bits
  | true, true => (true, [true, true])
  | true, false => (false, [false])
  | false, b => (false, [b])

private def frameHeader := scan frameHeaderStep (fun _ => []) true

private theorem frameHeader_eq (n : ℕ) (rest : Bits) :
    frameHeader (List.replicate n true ++ false :: rest) =
      delimit (List.replicate n true) ++ rest := by
  have copy (w : Bits) : scan frameHeaderStep (fun _ => []) false w = w := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [scan, frameHeaderStep, ih]
  induction n with
  | zero => simpa [frameHeader, scan, frameHeaderStep, delimit] using copy rest
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (fun w => true :: true :: w) ih

private def vertexCount (s : Bits) := (firstFrame s).length
private def cliqueSize (s : Bits) := (firstFrame (afterFrame s)).length
private def testCount (s : Bits) := (frameMarks (afterFrame (afterFrame s))).length

private theorem unary_vertices : Count vertexCount := Count.ofWord polyFirstFrame

private theorem unary_size : Count cliqueSize := unary_vertices.shift

private theorem polyTests : IsPolyTime (fun s => afterFrame (afterFrame s)) :=
  polyAfterFrame.comp polyAfterFrame

private theorem unary_tests : Count testCount :=
  Count.ofWord (polyTests.comp (polyScan marksStep (fun _ => []) false))

private theorem unary_padding {n m : Bits → ℕ} (hn : Count n) (hm : Count m) :
    Count fun s => padding (n s) (m s) :=
  ((Count.constant 2).mul hn |>.mul hm).add (Count.constant 2)

private theorem unary_chain {n m : Bits → ℕ} (hn : Count n) (hm : Count m) :
    Count fun s => chainLength (n s) (m s) := (unary_padding hn hm).add ((Count.constant 2).mul hm)

private def isEndpoint (s : Bits) (v e : ℕ) : Bool :=
  let p := frameAt (encodeNat e) (afterFrame (afterFrame s))
  decide (v = decodeNat (firstFrame p) ∨ v = decodeNat (afterFrame p))

private theorem polyEndpoint {f : Bits → Bits} {v e : Bits → ℕ} (hf : IsPolyTime f)
    (hv : Count v) (he : Count e) : IsPolyTime fun s => isEndpoint (f s) (v s) (e s) := by
  have hp : IsPolyTime (fun s => frameAt (bitEncode (e s)) (afterFrame (afterFrame (f s)))) :=
    polyFrameAt (Count.binary he) (hf.comp polyTests)
  have h₁ := polyNatEq (Count.binary hv) (hp.comp polyFirstFrame)
  have h₂ := polyNatEq (Count.binary hv) (hp.comp polyAfterFrame)
  simpa [isEndpoint, Function.comp_def, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
    using IsPolyTime.combine Bool.or h₁ h₂

private def emitBlock (s : Bits) (v e : ℕ) : Bits :=
  let date := delimit (bitEncode (rewardTime (vertexCount s) (testCount s) (cliqueSize s) e))
  if isEndpoint s v e then false :: date else date ++ [false]

private theorem polyBlock :
    IsPolyTime fun z =>
      emitBlock (afterFrame (afterFrame z)) (firstFrame (afterFrame z)).length
        (firstFrame z).length := by
  have hidx := (Count.ofWord polyFirstFrame)
  have hpad := unary_padding (unary_vertices.shift.shift) (unary_tests.shift.shift)
  have hcut := hpad.add ((Count.constant 2).mul hidx)
  have htime := ((unary_size.shift.shift).mul (hcut.add (Count.constant 1))).add (Count.constant 1)
  have hdate := htime.binary.comp polyDelimit
  exact polyIte (polyEndpoint (polyAfterFrame.comp polyAfterFrame) hidx.shift hidx)
    (polyAppend (polyConst [false]) hdate) (polyAppend hdate (polyConst [false]))

private def emitRow (s : Bits) (v : ℕ) : Bits :=
  List.replicate (padding (vertexCount s) (testCount s)) false ++
    (List.range (testCount s)).flatMap (emitBlock s v)

private theorem polyRow :
    IsPolyTime fun z => emitRow (afterFrame z) (firstFrame z).length := by
  exact polyAppend (unary_padding unary_vertices.shift unary_tests.shift).zeros
    (collect_range unary_tests.shift (by
      simpa only using polyBlock))

private def emitArc (s : Bits) (v t : ℕ) : Bits :=
  let a := v * chainLength (vertexCount s) (testCount s) + t
  delimit (bitEncode (a, a + 1))

private theorem polyArc :
    IsPolyTime fun z =>
      emitArc (afterFrame (afterFrame z)) (firstFrame (afterFrame z)).length
        (firstFrame z).length := by
  have hL := unary_chain unary_vertices.shift.shift unary_tests.shift.shift
  have ha := ((Count.ofWord polyFirstFrame).shift.mul hL).add (Count.ofWord polyFirstFrame)
  exact (polyPack ha.binary (ha.add (Count.constant 1)).binary).comp polyDelimit

private def emitArcs (s : Bits) (v : ℕ) : Bits :=
  (List.range (chainLength (vertexCount s) (testCount s) - 1)).flatMap (emitArc s v)

private theorem polyArcs :
    IsPolyTime fun z => emitArcs (afterFrame z) (firstFrame z).length :=
  collect_range ((unary_chain unary_vertices.shift unary_tests.shift).sub (Count.constant 1))
    polyArc

private def encodeGadget (s : Bits) : Bits :=
  bitEncode (instanceOf (isEndpoint s) (vertexCount s) (testCount s) (cliqueSize s))

private def inputWords (n k : Bits) (es : Bits) : Bits :=
  delimit n ++ (delimit k ++ (delimit (bitEncode (n.length, n.length)) ++ es))

private theorem polyInputWords {n k es : Bits → Bits} (hn : IsPolyTime n)
    (hk : IsPolyTime k) (he : IsPolyTime es) :
    IsPolyTime fun s => inputWords (n s) (k s) (es s) := by
  have hb := (Count.ofWord hn).binary
  exact polyPack hn (polyPack hk (polyPack (polyPack hb hb) he))

private theorem encode_concat {α β : Type} [BitstringEncoding β] (xs : List α) (f : α → List β) :
    bitEncode (xs.flatMap f) = xs.flatMap fun a => bitEncode (f a) := by
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc]

private theorem emitRow_eq (s : Bits) (v : ℕ) :
    emitRow s v =
      bitEncode (row (isEndpoint s) (vertexCount s) (testCount s) (cliqueSize s) v) := by
  have hz (p : ℕ) : bitEncode (List.replicate p (0 : ℕ)) = List.replicate p false := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [List.replicate_succ, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, ih]
      rfl
  have append_code (a b : List ℕ) : bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
    simp [bitEncode_eq_flatMap]
  unfold emitRow row
  rw [append_code, hz, encode_concat]
  congr 1
  apply List.flatMap_congr
  intro e _
  unfold emitBlock
  have hz' : delimit (encodeNat 0) = [false] := rfl
  cases isEndpoint s v e <;>
    simp [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, hz',
      show bitEncode ([] : List ℕ) = [] from rfl]

private theorem polyGadget : IsPolyTime encodeGadget := by
  have poly := polyPack (polyConst (bitEncode ([[0]] : List (List ℕ))))
    (polyPack (collect_range unary_vertices polyRow)
    (polyPack (collect_range unary_vertices polyArcs)
      ((unary_vertices.mul (unary_chain unary_vertices unary_tests)).sub
        (unary_size.mul unary_tests)).binary))
  convert poly using 2 with s
  have hd : ((List.range (vertexCount s)).flatMap (emitRow s)) =
      bitEncode ((List.range (vertexCount s)).flatMap
        (row (isEndpoint s) (vertexCount s) (testCount s) (cliqueSize s))) := by
    rw [encode_concat]
    exact List.flatMap_congr fun v _ => emitRow_eq s v
  have ha : ((List.range (vertexCount s)).flatMap (emitArcs s)) =
      bitEncode (chainArcs (vertexCount s) (chainLength (vertexCount s) (testCount s))) := by
    unfold chainArcs
    rw [encode_concat]
    apply List.flatMap_congr
    intro v _
    simp only [emitArcs, bitEncode_eq_flatMap, List.flatMap_map]
    apply List.flatMap_congr
    intro t _
    simp [emitArc, Nat.add_assoc]
  rw [hd, ha]
  rfl

private def fromClique (x : Bits) : Bits :=
  match decodeKG x with
  | none => []
  | some (k, n, adjacency) =>
    if adjacency.length = (pairs n).length ∧ k ≤ n then
      encodeGadget (inputWords (List.replicate n true) (List.replicate k true)
        (bitEncode (edgesOfBits n (adjacency.map not))))
    else []

private theorem polyFromClique : IsPolyTime fromClique := by
  let header := frameHeader ∘ flipKG
  let k := firstFrame ∘ header
  let n := firstFrame ∘ frameHeader ∘ afterFrame ∘ header
  let graph := cliqueToDensest ∘ flipKG
  have parser : IsPolyTime frameHeader := polyScan frameHeaderStep _ true
  have hhead : IsPolyTime header := isPolyTime_flipKG.comp parser
  have hk : IsPolyTime k := hhead.comp polyFirstFrame
  have hn : IsPolyTime n := ((hhead.comp polyAfterFrame).comp parser).comp polyFirstFrame
  have hg : IsPolyTime graph := isPolyTime_flipKG.comp isPolyTime_cliqueToDensest
  have houtput := (polyInputWords hn hk ((hg.comp polyAfterFrame).comp polyFirstFrame)).comp
    polyGadget
  have hm := polyIte (hg.comp polyIsEmpty) (polyConst [])
    (polyIte ((polyPair hn hk).comp polyLengthLe) houtput (polyConst []))
  convert hm using 2 with x
  cases hx : decodeKG x with
  | none =>
    have flipped : flipKG x = noKG := by simp [flipKG, hx]
    have bad : ¬ (k x).length ≤ (n x).length := by
      simp only [k, n, header, Function.comp_apply, flipped]
      decide
    simp [fromClique, hx, Function.comp_apply, bad]
  | some data =>
    obtain ⟨c, v, bs⟩ := data
    rw [decodeKG_eq_some_iff] at hx
    subst x
    have flipped : flipKG (encodeKG c v bs) = encodeKG c v (bs.map not) := by simp [flipKG]
    have head_eq : header (encodeKG c v bs) =
        delimit (List.replicate c true) ++ (List.replicate v true ++ false :: bs.map not) := by
      simp only [header, Function.comp_apply, flipped]
      exact frameHeader_eq _ _
    have sizes : n (encodeKG c v bs) = List.replicate v true := by
      simp [n, head_eq, frameHeader_eq]
    have target : k (encodeKG c v bs) = List.replicate c true := by simp [k, head_eq]
    by_cases len : bs.length = (pairs v).length
    · let es := edgesOfBits v (bs.map not)
      have ge : graph (encodeKG c v bs) = bitEncode (v, es, c, c.choose 2) := by
        simp [graph, flipped, cliqueToDensest, len, es]
      have nonempty : (bitEncode (v, es, c, c.choose 2)).isEmpty = false := by
        change (delimit (bitEncode v) ++ bitEncode (es, c, c.choose 2)).isEmpty = false
        cases (bitEncode v : Bits) <;> rfl
      have getEdges : firstFrame (afterFrame (bitEncode (v, es, c, c.choose 2))) =
          bitEncode es := by
        change firstFrame (afterFrame (delimit (bitEncode v) ++
          (delimit (bitEncode es) ++ bitEncode (c, c.choose 2)))) = _
        simp
      simp [fromClique, len, Function.comp_apply, ge, nonempty, sizes, target, getEdges, es]
    · have ge : graph (encodeKG c v bs) = [] := by
        simp [graph, flipped, cliqueToDensest, len]
      simp [fromClique, len, Function.comp_apply, ge]

private theorem input_fields (n k : Bits) (es : List (ℕ × ℕ)) :
    let s := inputWords n k (bitEncode es)
    vertexCount s = n.length ∧ cliqueSize s = k.length ∧ afterFrame (afterFrame s) =
      bitEncode ((n.length, n.length) :: es) ∧ testCount s = es.length + 1 := by
  dsimp only
  have hmark : frameMarks (bitEncode ((n.length, n.length) :: es)) =
      List.replicate (es.length + 1) true := by
    change frameMarks (((((n.length, n.length) :: es).map bitEncode).map delimit).flatten) = _
    rw [frameMarks_frames, List.length_map, List.length_cons]
  simp only [inputWords, vertexCount, cliqueSize, testCount, firstFrame_delimit,
    afterFrame_delimit]
  refine ⟨trivial, trivial, rfl, ?_⟩
  change (frameMarks (bitEncode ((n.length, n.length) :: es))).length = _
  rw [hmark, List.length_replicate]

private theorem endpoint_of_input (n k : Bits) (es : List (ℕ × ℕ)) (v e : ℕ)
    (he : e < (((n.length, n.length) :: es) : List (ℕ × ℕ)).length) :
    isEndpoint (inputWords n k (bitEncode es)) v e = true ↔
      v = (((n.length, n.length) :: es)[e]).1 ∨ v = (((n.length, n.length) :: es)[e]).2 := by
  let ps := (n.length, n.length) :: es
  have ht := (input_fields n k es).2.2.1
  have hp : frameAt (encodeNat e) (bitEncode ps) = bitEncode ps[e] := by
    unfold frameAt
    change (match undelimitBlocks ((ps.map bitEncode).map delimit).flatten with
      | some bs => bs.getD (decodeNat (encodeNat e)) []
      | none => []) = bitEncode ps[e]
    rw [undelimitBlocks_flatten_delimit, decode_encodeNat]
    have hmap : e < (ps.map bitEncode).length := by rw [List.length_map]; exact he
    change (ps.map bitEncode).getD e [] = _
    rw [List.getD_eq_getElem _ _ hmap, List.getElem_map]
  unfold isEndpoint
  rw [ht, hp]
  change (decide (v = decodeNat (firstFrame (delimit (bitEncode ps[e].1) ++
    bitEncode ps[e].2)) ∨ v = decodeNat (afterFrame (delimit (bitEncode ps[e].1) ++
    bitEncode ps[e].2))) = true) ↔ _
  simp [BinaryNatEncoding.bitEncode_nat, ps]

private theorem member_edge_bit {n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    {p : ℕ × ℕ} {b : Bool} (h : (p, b) ∈ (pairs n).zip bits) :
    p.1 < p.2 ∧ p.2 < n ∧ adjBits n bits p.1 p.2 = b := by
  have hkeys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip hb.ge
  have hnd : (((pairs n).zip bits).map Prod.fst).Nodup := by rw [hkeys]; exact pairs_nodup n
  obtain ⟨hp, hpn⟩ := mem_pairs.mp (List.of_mem_zip h).1
  refine ⟨hp, hpn, ?_⟩
  simp [adjBits, min_eq_left hp.le, max_eq_right hp.le, KGVerify.lookup_of_mem hnd h]

private theorem conflict_test {n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    {S : Finset (Fin n)} :
    (∀ p ∈ edgesOfBits n (bits.map not),
      ¬ ∃ u ∈ S, ∃ v ∈ S, u.val = p.1 ∧ v.val = p.2) ↔
      (toGraph n bits).IsClique (S : Set (Fin n)) := by
  have hbm : (bits.map not).length = (pairs n).length := by simpa using hb
  constructor
  · intro h u hu v hv hne
    have forward {a b : Fin n} (ha : a ∈ S) (hb' : b ∈ S) (hab : a.val < b.val) :
        adjBits n bits a b = true := by
      have hkeys : ((pairs n).zip (bits.map not)).map Prod.fst = pairs n := List.map_fst_zip hbm.ge
      have hmem : (a.val, b.val) ∈ ((pairs n).zip (bits.map not)).map Prod.fst := by
        rw [hkeys]
        exact mem_pairs.mpr ⟨hab, b.isLt⟩
      obtain ⟨⟨p, c⟩, hp, rfl : p = (a.val, b.val)⟩ := List.mem_map.mp hmem
      have hc := (member_edge_bit hbm hp).2.2
      rw [adjBits_map_not hb hab.ne a.isLt b.isLt] at hc
      cases c
      · simpa using hc
      · exfalso
        have he : (a.val, b.val) ∈ edgesOfBits n (bits.map not) :=
          List.mem_filterMap.mpr ⟨_, hp, rfl⟩
        exact h _ he ⟨a, ha, b, hb', rfl, rfl⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hv' | hv'
    · exact forward hu hv hv'
    · rw [adjBits_comm]
      exact forward hv hu hv'
  · intro h p hp
    rcases List.mem_filterMap.mp hp with ⟨⟨q, b⟩, hq, hb'⟩
    cases b
    · cases hb'
    obtain rfl : q = p := Option.some.inj hb'
    obtain ⟨h₁, _, h₂⟩ := member_edge_bit hbm hq
    rintro ⟨u, hu, v, hv, eu, ev⟩
    have hn : u.val ≠ v.val := by omega
    have hg := (h hu hv (fun he => hn (congrArg Fin.val he))).2
    rw [← eu, ← ev, adjBits_map_not hb hn u.isLt v.isLt, hg] at h₂
    cases h₂

private theorem conflict_caps (n k : Bits) (es : List (ℕ × ℕ)) {N : ℕ} (hN : n.length = N)
    (hes : ∀ p ∈ es, p.1 < p.2) (S : Finset (Fin N)) :
    (∀ e : Fin (es.length + 1),
      (S.filter fun (v : Fin N) => isEndpoint (inputWords n k (bitEncode es)) v e).card ≤ 1) ↔
      ∀ p ∈ es, ¬ ∃ u ∈ S, ∃ v ∈ S, u.val = p.1 ∧ v.val = p.2 := by
  subst N
  let ps := (n.length, n.length) :: es
  have hs (e : Fin (es.length + 1)) (v : Fin n.length) :
      v ∈ S.filter (fun (v : Fin n.length) => isEndpoint (inputWords n k (bitEncode es)) v e) ↔
        v ∈ S ∧ (v.val = ps[e.val].1 ∨ v.val = ps[e.val].2) := by
    rw [mem_filter, endpoint_of_input n k es v e (by simpa using e.isLt)]
  constructor
  · intro h p hp
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hp
    let e : Fin (es.length + 1) := ⟨j + 1, by omega⟩
    have hp' : ps[e.val] = p := he
    rintro ⟨u, hu, v, hv, eu, ev⟩
    have huv := card_le_one.mp (h e)
      u ((hs e u).mpr ⟨hu, Or.inl (eu.trans (congrArg Prod.fst hp').symm)⟩)
      v ((hs e v).mpr ⟨hv, Or.inr (ev.trans (congrArg Prod.snd hp').symm)⟩)
    exact (hes p hp).ne (eu.symm.trans ((congrArg Fin.val huv).trans ev))
  · intro h e
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu', hu₁⟩ := (hs e u).mp hu
    obtain ⟨hv', hv₁⟩ := (hs e v).mp hv
    cases he : e.val with
    | zero =>
      have hp : ps[e.val] = (n.length, n.length) := by simp [ps, he]
      rw [hp] at hu₁
      have := u.isLt
      omega
    | succ j =>
      have hj : j < es.length := by have := e.isLt; omega
      have hp : ps[e.val] = es[j] := by simp [ps, he]
      rw [hp] at hu₁ hv₁
      have hno := h es[j] (List.getElem_mem hj)
      apply Fin.ext
      rcases hu₁ with hu₁ | hu₁ <;> rcases hv₁ with hv₁ | hv₁
      · exact hu₁.trans hv₁.symm
      · exact (hno ⟨u, hu', v, hv', hu₁, hv₁⟩).elim
      · exact (hno ⟨v, hv', u, hu', hv₁, hu₁⟩).elim
      · exact hu₁.trans hv₁.symm

private theorem fromClique_correct (x : Bits) :
    cliqueDec x = mptFlowShopTwoMachinesUnitChainsLateJobsDec (fromClique x) := by
  have reject : mptFlowShopTwoMachinesUnitChainsLateJobsDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [cliqueDec, kgDec_of_decodeKG_eq_none hx, fromClique, hx]
    rfl
  | some data =>
    obtain ⟨k, n, bits⟩ := data
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [cliqueDec, kgDec_encodeKG_eq_true, fromClique, decodeKG_encodeKG]
    by_cases hb : bits.length = (pairs n).length
    · by_cases hk : k ≤ n
      · simp only [hb, hk, true_and, and_self, ite_true, encodeGadget,
          mptFlowShopTwoMachinesUnitChainsLateJobsDec, bitDecode_bitEncode, decide_eq_true_eq,
          instanceOf_wellFormed]
        let es := edgesOfBits n (bits.map not)
        let s := inputWords (List.replicate n true) (List.replicate k true) (bitEncode es)
        change (∃ S, (toGraph n bits).IsNClique k S) ↔
          MPTFlowShopTwoMachinesUnitChainsLateJobsFeasible
            (instanceOf (isEndpoint s) (vertexCount s) (testCount s) (cliqueSize s))
        obtain ⟨hn, hk', _, hm⟩ := input_fields (List.replicate n true) (List.replicate k true) es
        simp only [List.length_replicate] at hn hk'
        rw [gadget_correct (by rw [hn, hk']; exact hk) (by rw [hm]; omega), hn, hk', hm]
        have he (p : ℕ × ℕ) (hp : p ∈ es) : p.1 < p.2 := by
          obtain ⟨⟨q, b⟩, hq, hb'⟩ := List.mem_filterMap.mp hp
          cases b
          · cases hb'
          obtain rfl : q = p := Option.some.inj hb'
          exact (member_edge_bit (by simpa using hb) hq).1
        have hcaps := conflict_caps (List.replicate n true) (List.replicate k true) es
          (N := n) (by simp) he
        simp only [SimpleGraph.isNClique_iff]
        constructor
        · rintro ⟨S, hC, hcard⟩
          exact ⟨S, hcard, (hcaps S).mpr ((conflict_test hb).mpr hC)⟩
        · rintro ⟨S, hcard, hcap⟩
          exact ⟨S, (conflict_test hb).mp ((hcaps S).mp hcap), hcard⟩
      · simp only [hk, and_false, ite_false, reject, hb, true_and, Bool.false_eq_true, iff_false]
        rintro ⟨S, hS⟩
        apply hk
        simpa only [Fintype.card_fin, hS.card_eq] using card_le_univ S
    · simp [hb, reject]

/-- **SAT reduces to MPT FLOW SHOP FMPT2|chains;p_ij=1|ΣU_i.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification ("Single-machine
problem": Lenstra and Rinnooy Kan (1980), `1|chains;p_i=1|ΣU_i`); Brucker (2007), Chapter 11
(model). -/
public theorem satDec_polyManyOneRed_mptFlowShopTwoMachinesUnitChainsLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mptFlowShopTwoMachinesUnitChainsLateJobsDec
    := by
  exact satDec_polyManyOneRed_cliqueDec.trans ⟨fromClique, polyFromClique, fromClique_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsLateJobs
