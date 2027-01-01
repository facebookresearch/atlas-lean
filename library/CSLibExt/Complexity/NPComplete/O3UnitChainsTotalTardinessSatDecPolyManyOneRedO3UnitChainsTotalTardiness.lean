/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O3UnitChainsTotalTardinessDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.O3UnitChainsLateJobsSatDecPolyManyOneRedO3UnitChainsLateJobs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to three-machine unit open shop with chains and total tardiness

The theorem `satDec_polyManyOneRed_o3UnitChainsTotalTardiness` composes Karp's SAT-to-clique and
clique-to-independent-set maps with a scheduling construction.

The graph gets five more disjoint edges on new vertices, and the target grows by five. For a
target `k`, the scheduling instance has the chains and the checkpoint due dates of
`O3UnitChainsLateJobs.instanceOf`. Every other job is due at the time by which the three machines
can complete `k` chains, and a bound on the total tardiness replaces the bound on the number of
late jobs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsTotalTardiness

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed ChainsWellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open O3UnitChainsLateJobs
open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

/-! ### The instance -/

-- The time by which the three machines can complete `k` chains.
private def horizon (k m : ℕ) : ℕ := k * width k m

-- `bound_eq` splits the bound into the least total overrun of the horizon and the tardiness of the
-- checkpoints of `n - k` chains at the horizon.
private def bound (n k m : ℕ) : ℕ :=
  let r := (n - k) * width k m
  r * (r + 3) / 2 + (n - k) * (3 * m * (k * m + 2 * k - 1))

private def tardyInstance (n k : ℕ) (es : Edges) : F3UnitChainsLateJobsInstance :=
  ((instanceOf n k es).1.map (min · (horizon k es.length)), (instanceOf n k es).2.1,
    bound n k es.length)

private theorem tardy_wellFormed (n k : ℕ) (es : Edges) : WellFormed (tardyInstance n k es) := by
  have h := instance_wellFormed n k es
  change ChainsWellFormed _ _ at h ⊢
  rwa [tardyInstance, List.length_map]

variable {n k : ℕ} {es : Edges} {σ : Schedule n k es}

private def tardiness (σ : Schedule n k es) : ℕ :=
  ∑ i, (finish σ i - min ((instanceOf n k es).1.get i) (horizon k es.length))

private theorem tardy_feasible_iff :
    O3UnitChainsTotalTardinessFeasible (tardyInstance n k es) ↔
      ∃ σ : Schedule n k es, IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ ∧
        tardiness σ ≤ bound n k es.length := by
  have key {l : ℕ} {d : List ℕ} {g : Fin l → ℕ} {A : Edges} {K : ℕ} (h : d.length = l)
      (hg : ∀ i, d.get (i.cast h.symm) = g i) :
      O3UnitChainsTotalTardinessFeasible (d, A, K) ↔
        ∃ σ : Fin 3 → Fin l → ℕ, IsUnitOpenShopSchedule 3 l A σ ∧
          ∑ i, (completionTime (fun _ _ => 1) (fun j a => σ a j) i - g i) ≤ K := by
    subst h
    obtain rfl : d.get = g := funext hg
    rfl
  exact key (List.length_map _) fun i => by simp

/-! ### Tardiness before and after the horizon -/

private theorem checkpointDue_lt {m r : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (hr : r ≤ m) :
    checkpointDue k m r < horizon k m := by
  unfold checkpointDue horizon width
  split
  · exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  · have h := Nat.mul_le_mul_left k (show initialLength k m + 6 * (r - 1) + 3 + 3 ≤
      initialLength k m + 6 * m by omega)
    rw [Nat.mul_add k _ 3] at h
    omega

-- A job is a checkpoint, or due long after all `n` chains could be completed.
private theorem due_cases (i : Fin (instanceOf n k es).1.length) :
    (∃ v r, corner n k es v r = i) ∨
      (instanceOf n k es).1.get i = horizon k es.length + 3 * (n * width k es.length) := by
  obtain ⟨v, j, rfl⟩ := job_surj i
  by_cases h : ∃ r ≤ es.length, j.val + 1 = boundary k es v r
  · obtain ⟨r, hr, he⟩ := h
    exact .inl ⟨v, ⟨r, by omega⟩, congrArg (job n k es v) (Fin.ext (by dsimp; omega))⟩
  · push Not at h
    exact .inr ((job_deadline v j).trans (deadline_other n k es v j j.isLt h))

private theorem tardiness_eq (hk : 1 ≤ k) (σ : Schedule n k es) :
    tardiness σ = ∑ i, (finish σ i - horizon k es.length) +
      ∑ p : Fin n × Fin (es.length + 1),
        (min (finish σ (corner n k es p.1 p.2)) (horizon k es.length) -
          checkpointDue k es.length p.2) := by
  let h := horizon k es.length
  rw [Fintype.sum_of_injective (fun p : Fin n × Fin (es.length + 1) => corner n k es p.1 p.2)
    (fun p q hpq => Prod.ext (corner_inj hpq).1 (corner_inj hpq).2) _
    (fun i => min (finish σ i) h - min ((instanceOf n k es).1.get i) h), tardiness,
    ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun i _ => by omega
  · intro i hi
    rcases due_cases i with ⟨v, r, hr⟩ | hd
    · exact (hi ⟨(v, r), hr⟩).elim
    · omega
  · intro p
    have hd := checkpointDue_le k es.length p.2 hk (by omega)
    rw [corner_due, min_eq_left (show checkpointDue k es.length p.2 ≤ h from hd)]

/-! ### The least overrun of the horizon -/

-- For a job that starts at time `h` or later and is not interrupted, the costs of its three start
-- times add up to three times the time by which it finishes after `h`.
private def cost (h t : ℕ) : ℕ := if t < h then 0 else t - h + 2

-- The total time by which the jobs finish after the horizon when no machine is ever idle and no
-- job is interrupted.
private def leastOverrun (n k m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (n * width k m), cost (horizon k m) t

private theorem sum_cost (h r : ℕ) :
    ∑ t ∈ Finset.range (h + r), cost h t = r * (r + 3) / 2 := by
  have key : 2 * ∑ t ∈ Finset.range (h + r), cost h t = r * (r + 3) := by
    induction r with
    | zero => simp +contextual [cost]
    | succ r ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, Nat.mul_add, ih]
      simp only [cost, Nat.not_lt.mpr (Nat.le_add_right h r), ↓reduceIte, Nat.add_sub_cancel_left]
      ring
  omega

private theorem sum_slack {m : ℕ} (hk : 1 ≤ k) :
    ∑ r : Fin (m + 1), (horizon k m - checkpointDue k m r) = 3 * m * (k * m + 2 * k - 1) := by
  have key (l j : ℕ) : ∑ q ∈ Finset.range j, (k * (l + 6 * q + 3) + 3) =
      j * (k * l) + 3 * k * j ^ 2 + 3 * j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [Finset.sum_tsub_distrib _ (f := fun _ => horizon k m)
      fun (r : Fin (m + 1)) _ => checkpointDue_le k m r hk (by omega),
    Fin.sum_univ_eq_sum_range (checkpointDue k m), Finset.sum_range_succ']
  simp only [checkpointDue, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  apply Nat.sub_eq_of_eq_add
  rw [show (c + 1) * m + 2 * (c + 1) - 1 = (c + 1) * m + 2 * c + 1 by omega, horizon, width]
  ring

private theorem bound_eq {m : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    bound n k m = leastOverrun n k m +
      (n - k) * ∑ r : Fin (m + 1), (horizon k m - checkpointDue k m r) := by
  rw [sum_slack hk, leastOverrun, show n * width k m = horizon k m + (n - k) * width k m by
    rw [horizon, ← Nat.add_mul, Nat.add_sub_cancel' hkn], sum_cost]
  rfl

-- Distinct start times cost least when they are the first ones.
private theorem sum_cost_range_le {h : ℕ} (s : Finset ℕ) :
    ∑ t ∈ Finset.range s.card, cost h t ≤ ∑ t ∈ s, cost h t ∧
      (h ≤ s.card → ∑ t ∈ s, cost h t ≤ ∑ t ∈ Finset.range s.card, cost h t →
        ∀ t ∈ s, t < s.card) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have ha : a ∉ s := fun hm => (hs a hm).false
    have hc : s.card ≤ a := by
      simpa using Finset.card_le_card fun t ht => Finset.mem_range.mpr (hs t ht)
    have hle : cost h s.card ≤ cost h a := by
      unfold cost
      split <;> split <;> omega
    rw [Finset.card_insert_of_notMem ha, Finset.sum_range_succ, Finset.sum_insert ha]
    refine ⟨by omega, fun hh hsum t ht => ?_⟩
    have hta : t ≤ a := (Finset.mem_insert.mp ht).elim le_of_eq fun hm => (hs t hm).le
    have := ih.1
    have hcost : cost h a ≤ cost h s.card := by omega
    unfold cost at hcost
    split at hcost <;> split at hcost <;> omega

private theorem sum_cost_ge (hkn : k ≤ n)
    (hs : IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ) (a : Fin 3) :
    leastOverrun n k es.length ≤ ∑ i, cost (horizon k es.length) (σ a i) ∧
      (∑ i, cost (horizon k es.length) (σ a i) ≤ leastOverrun n k es.length →
        ∀ i, σ a i < n * width k es.length) := by
  have hcard : (Finset.univ.image (σ a)).card = n * width k es.length := by
    rw [Finset.card_image_of_injective _ (hs.1 a), Finset.card_univ, Fintype.card_fin,
      instance_length]
  have h := sum_cost_range_le (h := horizon k es.length) (Finset.univ.image (σ a))
  rw [hcard, Finset.sum_image (hs.1 a).injOn] at h
  exact ⟨h.1, fun hc i => h.2 (Nat.mul_le_mul_right _ hkn) hc _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

private theorem overrun_ge (hkn : k ≤ n)
    (hs : IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ) :
    leastOverrun n k es.length ≤ ∑ i, (finish σ i - horizon k es.length) ∧
      (∑ i, (finish σ i - horizon k es.length) ≤ leastOverrun n k es.length →
        ∀ i, finish σ i ≤ n * width k es.length) := by
  have hsum : ∑ a, ∑ i, cost (horizon k es.length) (σ a i) ≤
      3 * ∑ i, (finish σ i - horizon k es.length) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hf := finish_le.mp (le_refl (finish σ i))
    have h₀ := hf 0
    have h₁ := hf 1
    have h₂ := hf 2
    have h₀₁ : σ 0 i ≠ σ 1 i := (hs.2.1 i).ne (by decide)
    have h₀₂ : σ 0 i ≠ σ 2 i := (hs.2.1 i).ne (by decide)
    have h₁₂ : σ 1 i ≠ σ 2 i := (hs.2.1 i).ne (by decide)
    rw [Fin.sum_univ_three]
    unfold cost
    split <;> split <;> split <;> omega
  rw [Fin.sum_univ_three] at hsum
  have h₀ := sum_cost_ge hkn hs 0
  have h₁ := sum_cost_ge hkn hs 1
  have h₂ := sum_cost_ge hkn hs 2
  refine ⟨by omega, fun hle i => finish_le.mpr fun a => ?_⟩
  fin_cases a
  exacts [h₀.2 (by omega) i, h₁.2 (by omega) i, h₂.2 (by omega) i]

/-! ### Schedules within the bound -/

-- At most `k` chains reach a checkpoint by the horizon.
private theorem le_card_missed (hs : IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ)
    (r : Fin (es.length + 1)) :
    n - k ≤ (Finset.univ.filter fun v =>
      horizon k es.length < finish σ (corner n k es v r)).card := by
  let S := Finset.univ.filter fun v => finish σ (corner n k es v r) ≤ horizon k es.length
  have h := prefixCapacity hs S (fun _ => initialLength k es.length) (horizon k es.length)
    (fun _ _ => Nat.le_add_right ..) fun v hv j hj => by
      have hb : initialLength k es.length ≤ boundary k es v r := by
        unfold boundary
        split <;> omega
      have hf := finish_le.mp (Finset.mem_filter.mp hv).2 0
      exact (start_mono hs v 0 (by simp only [Fin.le_def]; omega)).trans_lt hf
  rw [Finset.sum_const, smul_eq_mul] at h
  have hS : S.card ≤ k := by
    by_contra! hn
    have := (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hn)).trans h
    simp only [horizon, width, initialLength] at this
    linarith
  have hn := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun v => finish σ (corner n k es v r) ≤ horizon k es.length
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hn
  change S.card + _ = n at hn
  omega

private theorem independent_of_tardy (hk : 2 ≤ k) (hkn : k ≤ n) (hm : 0 < es.length)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hs : IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ)
    (hc : tardiness σ ≤ bound n k es.length) :
    ∃ S : Finset (Fin n), S.card = k ∧ Independent es S := by
  let h := horizon k es.length
  let d (r : Fin (es.length + 1)) := checkpointDue k es.length r
  let c (v : Fin n) (r : Fin (es.length + 1)) := finish σ (corner n k es v r)
  let late (r : Fin (es.length + 1)) := Finset.univ.filter fun v => d r < c v r
  let missed (r : Fin (es.length + 1)) := Finset.univ.filter fun v => h < c v r
  have hd (r) : d r < h := checkpointDue_lt hk hm (by omega)
  have hmissed (r) : n - k ≤ (missed r).card := le_card_missed hs r
  have hlate (r) : n - k ≤ (late r).card := (hmissed r).trans
    (Finset.card_le_card (Finset.monotone_filter_right _ fun v _ => (hd r).trans))
  have hrow (r) : (late r).card + (n - k) * (h - d r) ≤
      ∑ v, (min (c v r) h - d r) + (n - k) := by
    have hle : ∑ v, ((if d r < c v r then 1 else 0) +
        (if h < c v r then 1 else 0) * (h - d r - 1)) ≤ ∑ v, (min (c v r) h - d r) :=
      Finset.sum_le_sum fun v _ => by
        have := hd r
        split <;> split <;> omega
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.card_filter, ← Finset.card_filter] at hle
    have hx : (n - k) * (h - d r) = (n - k) * (h - d r - 1) + (n - k) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.sub_pos_of_lt (hd r))]
    rw [hx, ← Nat.add_assoc]
    exact Nat.add_le_add_right
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (hmissed r)) _).trans hle) _
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hrow r
  have hmin := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hlate r
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum hmin
  have hsplit : ∑ i, (finish σ i - h) + ∑ r, ∑ v, (min (c v r) h - d r) ≤
      leastOverrun n k es.length + (n - k) * ∑ r, (h - d r) := by
    rwa [tardiness_eq (by omega), bound_eq (by omega) hkn, Fintype.sum_prod_type_right] at hc
  have hge : leastOverrun n k es.length ≤ ∑ i, (finish σ i - h) := (overrun_ge hkn hs).1
  have hend := (overrun_ge hkn hs).2 (show ∑ i, (finish σ i - h) ≤ _ by omega)
  refine independent_of_feasible (by omega) hkn he ⟨σ, hs, ?_⟩
  have hsub : (Finset.univ.filter fun i => (instanceOf n k es).1.get i < finish σ i) ⊆
      (Finset.univ.sigma late).image fun p => corner n k es p.2 p.1 := by
    intro i hi
    have hi := (Finset.mem_filter.mp hi).2
    rcases due_cases i with ⟨v, r, rfl⟩ | hd
    · rw [corner_due] at hi
      exact Finset.mem_image.mpr ⟨⟨r, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hi⟩⟩, rfl⟩
    · have := hend i
      omega
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_sigma] at hcard
  exact hcard.trans ((by omega : _ ≤ (es.length + 1) * (n - k)).trans_eq (Nat.mul_comm ..))

/-! ### Schedules for independent sets -/

-- The selected chains fill the batches before the horizon, and the other chains those after it.
private theorem exists_placement (hk : 5 ≤ k) (hkn : k + 3 ≤ n) {S : Finset (Fin n)}
    (hcard : S.card = k) (hi : Independent es S) :
    ∃ b, 3 * b = n * width k es.length ∧
      ∃ P : Placement n (fun _ => width k es.length) b, ∀ v ∈ S, ∀ r : Fin (es.length + 1),
        3 * ((P.slot v (boundary k es v r - 1)).1 + 1) ≤ checkpointDue k es.length r := by
  let w := width k es.length
  let e := (Finset.equivFinOfCardEq hcard).symm
  obtain ⟨P, hP⟩ := chosenPlacement hi e hk
  let a (v : Fin n) := if v ∈ S then w else 0
  let c (v : Fin n) := if v ∈ S then 0 else w
  let g (v : Fin n) : Fin k := if hv : v ∈ S then e.symm ⟨v, hv⟩ else ⟨0, by omega⟩
  have hg {v} (hv : v ∈ S) : (e (g v)).val = v := by simp [g, hv]
  have ha {v j} (hj : j < a v) : v ∈ S ∧ j < w := by
    by_cases hv : v ∈ S <;> simp_all [a]
  let p : Placement n a (batchCount k es.length) :=
    { slot := fun v => P.slot (g v)
      bound := fun _ _ hj => P.bound _ _ (ha hj).2
      ordered := fun _ _ _ hji hi => P.ordered _ hji (ha hi).2
      unique := fun hj hi he => by
        obtain ⟨hvu, hji⟩ := P.unique (ha hj).2 (ha hi).2 he
        exact ⟨by rw [← hg (ha hj).1, hvu, hg (ha hi).1], hji⟩ }
  let t := 2 * (k * es.length) + 2 + 2 * es.length
  have hw : w = 3 * t := by
    simp only [w, width, initialLength, t]
    ring
  have hc : ∑ v, c v = (n - k) * w := by
    simp [c, Finset.sum_ite, Finset.filter_not, Finset.card_sdiff, hcard]
  have hle := Nat.mul_le_mul_right t (show 3 ≤ n - k by omega)
  obtain ⟨q⟩ := placement (b := (n - k) * t) (by omega) c
    (fun v => by dsimp only [c]; split <;> omega) (by rw [hc, hw]; exact (Nat.mul_left_comm ..).le)
  refine ⟨batchCount k es.length + (n - k) * t, ?_,
    p.append q (fun v => by dsimp only [a, c]; split <;> simp [w]), fun v hv r => ?_⟩
  · rw [Nat.mul_add, batchCount_time, Nat.mul_left_comm, ← hw, ← Nat.add_mul,
      Nat.add_sub_cancel' (by omega)]
  · have h := hP (g v) r
    have hb : boundary k es v r - 1 < a v := by
      have := boundary_le k es v r (by omega)
      simp only [a, hv, ↓reduceIte]
      omega
    rw [hg hv] at h
    simpa only [Placement.append, hb, ↓reduceIte, p] using h

-- A job in batch `q` of the placement occupies the times `3 * q`, `3 * q + 1` and `3 * q + 2`.
private theorem exists_schedule {b : ℕ} (hb : 3 * b = n * width k es.length)
    (P : Placement n (fun _ => width k es.length) b) :
    ∃ σ : Schedule n k es, IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ ∧
      (∀ v (j : Fin (width k es.length)),
        finish σ (job n k es v j) ≤ 3 * ((P.slot v j).1 + 1)) ∧
      ∑ i, (finish σ i - horizon k es.length) ≤ leastOverrun n k es.length := by
  choose v j hj using job_surj (n := n) (k := k) (es := es)
  let slot (i) := P.slot (v i) (j i)
  let σ : Schedule n k es := fun a i => 3 * (slot i).1 + (a.val + (slot i).2.val) % 3
  have start (a i) : σ a i = 3 * (slot i).1 + (a.val + (slot i).2.val) % 3 := rfl
  have hs : IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ := by
    refine ⟨fun a i₁ i₂ h => ?_, fun i a b h => ?_, fun i₁ i₂ h a b => ?_⟩
    · rw [start, start] at h
      have h₁ := (slot i₁).2.isLt
      have h₂ := (slot i₂).2.isLt
      obtain ⟨hv, hl⟩ := P.unique (j i₁).isLt (j i₂).isLt
        (show slot i₁ = slot i₂ from Prod.ext (by omega) (Fin.ext (by omega)))
      rw [← hj i₁, ← hj i₂, hv, Fin.ext hl]
    · change σ a i = σ b i at h
      rw [start, start] at h
      exact Fin.ext (by omega)
    · rw [← hj i₁, ← hj i₂, job_arc] at h
      have := P.ordered (v i₁) (show (j i₁).val < j i₂ by omega) (j i₂).isLt
      rw [start, start]
      dsimp only [slot]
      rw [← h.1]
      omega
  have hfinish (i) : finish σ i ≤ 3 * ((slot i).1 + 1) :=
    finish_le.mpr fun a => by rw [start]; omega
  refine ⟨σ, hs, fun u l => ?_, Nat.le_of_mul_le_mul_left (c := 3) ?_ (by decide)⟩
  · have h := hfinish (job n k es u l)
    obtain ⟨hv, hl⟩ := job_inj (hj (job n k es u l))
    dsimp only [slot] at h
    rwa [hv, hl] at h
  · calc
      _ ≤ ∑ i, ∑ a, cost (horizon k es.length) (σ a i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hf := hfinish i
        have hl := (slot i).2.isLt
        have hh : horizon k es.length = 3 * batchCount k es.length := (batchCount_time ..).symm
        rw [Fin.sum_univ_three, start, start, start]
        unfold cost
        split <;> split <;> split <;> omega
      _ = ∑ a, ∑ i, cost (horizon k es.length) (σ a i) := Finset.sum_comm
      _ ≤ ∑ _a : Fin 3, leastOverrun n k es.length := Finset.sum_le_sum fun a _ => by
        rw [← Finset.sum_image (hs.1 a).injOn]
        refine Finset.sum_le_sum_of_subset fun t ht => ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
        have : (slot i).1 < b := P.bound (v i) (j i) (j i).isLt
        rw [Finset.mem_range, start]
        omega
      _ = _ := by simp

private theorem tardy_of_independent (hk : 5 ≤ k) (hkn : k + 3 ≤ n) {S : Finset (Fin n)}
    (hcard : S.card = k) (hi : Independent es S) :
    ∃ σ : Schedule n k es, IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ ∧
      tardiness σ ≤ bound n k es.length := by
  obtain ⟨b, hb, P, hP⟩ := exists_placement hk hkn hcard hi
  obtain ⟨σ, hs, hfinish, hle⟩ := exists_schedule hb P
  refine ⟨σ, hs, ?_⟩
  rw [tardiness_eq (by omega), bound_eq (by omega) (by omega)]
  refine Nat.add_le_add hle ?_
  calc
    _ ≤ ∑ v, if v ∈ S then 0 else
        ∑ r : Fin (es.length + 1), (horizon k es.length - checkpointDue k es.length r) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun v _ => ?_
      split
      · rename_i hv
        refine (Finset.sum_eq_zero fun r _ => ?_).le
        have hc : finish σ (corner n k es v r) ≤ checkpointDue k es.length r :=
          (hfinish v _).trans (hP v hv r)
        exact Nat.sub_eq_zero_of_le ((min_le_left ..).trans hc)
      · exact Finset.sum_le_sum fun r _ => Nat.sub_le_sub_right (min_le_right ..) _
    _ = _ := by simp [Finset.sum_ite, Finset.filter_not, Finset.card_sdiff, hcard]

/-! ### Padding the graph -/

-- Five disjoint edges on ten new vertices.
private def matching (n : ℕ) : Edges := (List.range 5).map fun i => (n + 2 * i, n + 2 * i + 1)

private theorem mem_matching {u v : ℕ} :
    (u, v) ∈ matching n ↔ ∃ i < 5, u = n + 2 * i ∧ v = n + 2 * i + 1 := by
  simp [matching, eq_comm]

private theorem padded (he : ∀ a ∈ es, a.1 < a.2 ∧ a.2 < n) :
    (∃ S : Finset (Fin (n + 10)), S.card = k + 5 ∧ Independent (es ++ matching n) S) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ Independent es S := by
  constructor
  · rintro ⟨S, hc, hi⟩
    let T := S.map finSumFinEquiv.symm.toEmbedding
    have mem {x} (hx : x ∈ T) : finSumFinEquiv x ∈ S := by simpa [T] using hx
    have hcard : T.toLeft.card + T.toRight.card = k + 5 := by
      rw [Finset.card_toLeft_add_card_toRight, Finset.card_map, hc]
    have edge {i j : Fin 10} (hi' : i ∈ T.toRight) (hj : j ∈ T.toRight)
        (h : i.val % 2 = 0 ∧ j.val = i.val + 1) : False :=
      hi _ (mem (Finset.mem_toRight.mp hi')) _ (mem (Finset.mem_toRight.mp hj))
        (List.mem_append_right _ (mem_matching.mpr ⟨i.val / 2, by omega, by simp; omega,
          by simp; omega⟩))
    have hright : T.toRight.card ≤ 5 := by
      rw [← Finset.card_range 5]
      refine Finset.card_le_card_of_injOn (fun i => i.val / 2) (fun i _ => ?_)
        fun i hi' j hj hij => ?_
      · simp only [Finset.coe_range, Set.mem_Iio]
        omega
      · by_contra hne
        have hne : i.val ≠ j.val := fun h => hne (Fin.ext h)
        dsimp only at hij
        rcases (by omega : (i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
          (j.val % 2 = 0 ∧ i.val = j.val + 1)) with h | h
        exacts [edge hi' hj h, edge hj hi' h]
    obtain ⟨Z, hZ, hZc⟩ := Finset.exists_subset_card_eq (show k ≤ T.toLeft.card by omega)
    exact ⟨Z, hZc, fun v hv u hu h => hi _ (mem (Finset.mem_toLeft.mp (hZ hv))) _
      (mem (Finset.mem_toLeft.mp (hZ hu))) (List.mem_append_left _ h)⟩
  · rintro ⟨S, hc, hi⟩
    let E : Finset (Fin 10) := Finset.univ.filter fun i => i.val % 2 = 0
    refine ⟨(S.disjSum E).map finSumFinEquiv.toEmbedding, by
      rw [Finset.card_map, Finset.card_disjSum, hc]; rfl, fun v hv u hu h => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
    rcases List.mem_append.mp h with h | h
    · obtain ⟨hvu, hun⟩ := he _ h
      have old {z : Fin n ⊕ Fin 10} (hz : (finSumFinEquiv z).val < n) : ∃ w, z = .inl w := by
        rcases z with w | w
        · exact ⟨w, rfl⟩
        · simp at hz
      obtain ⟨x, rfl⟩ := old (hvu.trans hun)
      obtain ⟨y, rfl⟩ := old hun
      exact hi x (by simpa using hx) y (by simpa using hy) (by simpa using h)
    · obtain ⟨i, -, -, h₂⟩ := mem_matching.mp h
      rcases y with y | y <;> simp [E] at hy h₂ <;> omega

/-! ### The reduction -/

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits edge_increasing
  cliqueToDensest)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith (natLe_raw)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack polyIte polyIsEmpty)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private theorem rawMatching {α : Type} [BitstringEncoding α] {n : α → ℕ} (hn : PolyRaw n) :
    PolyRaw (fun a => matching (n a)) := by
  have h : PolyRaw (fun p : α × ℕ => n p.1 + 2 * p.2) :=
    (PolyRaw.fst.comp hn).natAdd ((PolyRaw.const 2).natMul .snd)
  exact PolyRaw.listMap (f := fun a i => (n a + 2 * i, n a + 2 * i + 1)) (.const (List.range 5))
    (h.pair (h.natAdd (.const 1)))

private theorem rawTardy {α : Type} [BitstringEncoding α] {n k : α → ℕ} {es : α → Edges}
    (hn : PolyRaw n) (hk : PolyRaw k) (hes : PolyRaw es) (p : Polynomial ℕ)
    (hp : ∀ a, n a * width (k a) (es a).length ≤ p.eval (bitEncode a).length) :
    PolyRaw (fun a => tardyInstance (n a) (k a) (es a)) := by
  have hi := rawInstance hn hk hes p hp
  have hm := hes.comp PolyRaw.length
  have hw := rawWidth hk hm
  have hg := hn.natSub hk
  have hr := hg.natMul hw
  have hdates := PolyRaw.listMap (f := fun a d => min d (horizon (k a) (es a).length))
    (hi.comp .fst) (rawMin .snd (PolyRaw.fst.comp (hk.natMul hw)))
  have hslack := ((PolyRaw.const 3).natMul hm).natMul
    (((hk.natMul hm).natAdd ((PolyRaw.const 2).natMul hk)).natSub (.const 1))
  exact hdates.pair ((hi.comp (PolyRaw.snd.comp .fst)).pair
    (((hr.natMul (hr.natAdd (.const 3))).natDiv (.const 2)).natAdd (hg.natMul hslack)))

-- A graph code, its vertex count, edges and target, and an unused number. The length of the code
-- bounds the vertex count and the target.
private abbrev Input := List Bool × ℕ × Edges × ℕ × ℕ

private def vertices (u : Input) : ℕ := min u.2.1 u.1.length

private def target (u : Input) : ℕ := min u.2.2.2.1 u.1.length

private def build (u : Input) : F3UnitChainsLateJobsInstance :=
  if target u ≤ vertices u then
    tardyInstance (vertices u + 10) (target u + 5) (u.2.2.1 ++ matching (vertices u))
  else ([], [(0, 0)], 0)

private theorem rawBuild : PolyRaw build := by
  have hx : PolyRaw (fun u : Input => u.1.length) := PolyRaw.fst.comp .length
  have hn : PolyRaw vertices := rawMin (PolyRaw.snd.comp .fst) hx
  have hk : PolyRaw target :=
    rawMin (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp .fst))) hx
  have hes : PolyRaw (fun u : Input => u.2.2.1 ++ matching (vertices u)) :=
    (PolyRaw.snd.comp (PolyRaw.snd.comp .fst)).append (rawMatching hn)
  have hsize (u : Input) : (vertices u + 10) * width (target u + 5)
      (u.2.2.1 ++ matching (vertices u)).length ≤
        (Polynomial.C 6 * (Polynomial.X + 10) ^ 3).eval (bitEncode u).length := by
    let l := (bitEncode u).length
    have h₁ : u.1.length ≤ l := by
      have := PolyRaw.length_le_encode_list u.1
      simp only [l, PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    have h₂ : u.2.2.1.length ≤ l := by
      have := PolyRaw.length_le_encode_list u.2.2.1
      simp only [l, PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    have hn : vertices u ≤ l := (min_le_right ..).trans h₁
    have hk : target u ≤ l := (min_le_right ..).trans h₁
    have hm : (u.2.2.1 ++ matching (vertices u)).length ≤ l + 5 := by simpa [matching] using h₂
    have hw : width (target u + 5) (u.2.2.1 ++ matching (vertices u)).length ≤
        6 * (l + 10) ^ 2 := by
      have := Nat.mul_le_mul (Nat.add_le_add_right hk 5) hm
      unfold width initialLength
      linarith
    calc
      _ ≤ (l + 10) * (6 * (l + 10) ^ 2) := Nat.mul_le_mul (by omega) hw
      _ = 6 * (l + 10) ^ 3 := by ring
      _ = _ := by simp [l]
  exact (PolyRaw.ite ((hk.pair hn).comp natLe_raw)
    (rawTardy (hn.natAdd (.const 10)) (hk.natAdd (.const 5)) hes _ hsize)
    (.const ([], [(0, 0)], 0))).congr fun u => by simp [build]

private theorem build_iff {bits : List Bool} (hb : bits.length = (pairs n).length) :
    o3UnitChainsTotalTardinessDec (bitEncode
        (build (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2))) = true ↔
      ∃ S, (toGraph n bits).IsNIndepSet k S := by
  have hn : min n (encodeKG k n bits).length = n := min_eq_left (by simp [encodeKG]; omega)
  have hk : min k (encodeKG k n bits).length = k := min_eq_left (by simp [encodeKG])
  have he : ∀ a ∈ edgesOfBits n bits, a.1 < a.2 ∧ a.2 < n := fun _ ha => edge_increasing ha
  rw [← independent_iff_graph hb]
  simp only [build, vertices, target, hn, hk, o3UnitChainsTotalTardinessDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, and_iff_right (tardy_wellFormed ..), tardy_feasible_iff, ← padded he]
    constructor
    · rintro ⟨σ, hs, hc⟩
      refine independent_of_tardy (by omega) (by omega) (by simp [matching]) (fun e h => ?_) hs hc
      rcases List.mem_append.mp h with h | h
      · have := he e h
        omega
      · obtain ⟨i, hi, h₁, h₂⟩ := mem_matching.mp h
        omega
    · rintro ⟨S, hS, hi⟩
      exact tardy_of_independent (by omega) (by omega) hS hi
  · rw [ite_eq_right hkn]
    constructor
    · intro h
      exact absurd (h.1.2.1 (0, 0) (by simp)).1 (Nat.not_lt_zero _)
    · rintro ⟨S, hS, -⟩
      exact absurd (hS ▸ S.card_le_univ) (by simpa using hkn)

private theorem graphReduction :
    Cslib.Complexity.PolyManyOneRed indSetDec o3UnitChainsTotalTardinessDec := by
  obtain ⟨F, hF, hFe⟩ := rawBuild
  have hp := isPolyTime_cliqueToDensest
  refine ⟨fun x => if (cliqueToDensest x).isEmpty then [] else
      F (delimit (bitEncode x) ++ cliqueToDensest x),
    polyIte (hp.comp polyIsEmpty) (polyConst []) ((polyPack polyEncode hp).comp hF), fun x => ?_⟩
  have hno : o3UnitChainsTotalTardinessDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [indSetDec, kgDec_of_decodeKG_eq_none hx]
    simp [cliqueToDensest, hx, hno]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · have hc : cliqueToDensest (encodeKG k n bits) =
          bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
        simp [cliqueToDensest, decodeKG_encodeKG, hb]
      have hne : (bitEncode (n, edgesOfBits n bits, k, k.choose 2)).isEmpty = false := by
        rw [PolyRaw.encode_pair]
        cases bitEncode n <;> rfl
      rw [and_iff_right hb, ← build_iff hb, ← hFe]
      beta_reduce
      rw [hc, hne]
      rfl
    · simp [cliqueToDensest, decodeKG_encodeKG, hb, hno]

/-- **SAT reduces to OPEN SHOP `O3|p_ij=1;chains|ΣT_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (strongly NP-hard),
citing Timkovsky (2003). -/
public theorem satDec_polyManyOneRed_o3UnitChainsTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec o3UnitChainsTotalTardinessDec :=
  satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans graphReduction)

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsTotalTardiness
