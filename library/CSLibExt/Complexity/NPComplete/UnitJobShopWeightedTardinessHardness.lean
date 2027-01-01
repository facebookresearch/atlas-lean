/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitJobShopWeightedTardinessDefs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Hardness
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.PolyComponents
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to J2|p_ij=1|Σw_jT_j

This module proves `satDec_polyManyOneRed_unitJobShopWeightedTardiness`. The reduction goes
through the repository's reduction from loopless 3-COLOR to exact 4-bin packing; the
construction of the scheduling instance from a packing instance is formalized here.

Source of the NP-hardness result:
V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?",
Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8;
recorded in P. Brucker and S. Knust, "Complexity results for scheduling problems", table
"Job-shop problems without preemption" (minimal NP-hard in the strong sense).
The proof here was written without consulting these works.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitJobShopWeightedTardiness

open Finset
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
  (ExactFourBin binTarget colorItems colorTriples fourBinItems xItems freeTriples
    colorable_iff_threeDM threeDM_iff_exactFourBin colorTriples_bounds colorTriples_mults
    length_colorTriples)

/-! ### The scheduling instance of a packing instance -/

-- `ℓ` unit tasks alternating between the machines, the first on machine `1` exactly when `top`.
private def altJob (top : Bool) (ℓ : ℕ) : List (ℕ × ℕ) :=
  (List.range ℓ).map fun k => (1, if (k % 2 == 0) == top then 1 else 2)

-- The amount added to every item: more than the bin target and more than all items together.
private def pad (p B : ℕ) (as : List ℕ) : ℕ := p * B + as.sum + 1

-- The length of one bin together with the separator that closes it.
private def period (p B : ℕ) (as : List ℕ) : ℕ := 2 * (B + 4 * pad p B as) + 2

-- The total length of the separators and the items.
private def work (p B : ℕ) (as : List ℕ) : ℕ := 2 * (as.sum + as.length * pad p B as) + 2 * p

-- The tardiness bound.
private def bound (p B : ℕ) (as : List ℕ) : ℕ :=
  min (work p B as) (p * period p B as) * min (work p B as) (p * period p B as) / 2 + 2 * p -
    period p B as * (p * (p + 1))

-- The frame job, then `p` separators, then one job per item.
private def jobsOf (p B : ℕ) (as : List ℕ) : List (List (ℕ × ℕ)) :=
  altJob true (work p B as) :: (List.replicate p (altJob false 2) ++
    as.map fun a => altJob false (2 * (a + pad p B as)))

-- Due dates and weights, in the order of `jobsOf`.
private def pairsOf (p B : ℕ) (as : List ℕ) : List (ℕ × ℕ) :=
  (work p B as, bound p B as + 1) :: ((List.range p).map (fun r =>
    ((r + 1) * period p B as, bound p B as + 1)) ++
      as.map fun a => (a + pad p B as, 2 * (a + pad p B as)))

private def inst (p B : ℕ) (as : List ℕ) : UnitJobShopWeightedTardinessInstance :=
  ((2, jobsOf p B as, bound p B as), pairsOf p B as)

/-! ### Counting facts -/

-- Summing, for each element, its length times twice the lengths before it plus its own length,
-- in the order of an injective key, gives the square of the total length.
private theorem sum_mul_prefix {ι : Type*} (key : ι → ℕ)
    (hkey : Function.Injective key) (ℓ : ι → ℕ) (s : Finset ι) :
    ∑ i ∈ s, ℓ i * (2 * ∑ j ∈ s.filter (fun j => key j < key i), ℓ j + ℓ i) =
      (∑ i ∈ s, ℓ i) ^ 2 := by
  classical
  induction s using Finset.induction_on_max_value key with
  | empty => simp
  | insert a s ha hmax ih =>
    have hlt : ∀ x ∈ s, key x < key a := fun x hx =>
      lt_of_le_of_ne (hmax x hx) fun h => ha (hkey h ▸ hx)
    have h1 : (insert a s).filter (fun j => key j < key a) = s := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, h⟩
        · exact absurd h (lt_irrefl _)
        · exact hx
      · exact fun hx => ⟨Or.inr hx, hlt x hx⟩
    have h2 : ∀ i ∈ s, (insert a s).filter (fun j => key j < key i) =
        s.filter (fun j => key j < key i) := by
      intro i hi
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, h⟩
        · exact absurd (h.trans (hlt i hi)) (lt_irrefl _)
        · exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩
        exact ⟨Or.inr hx, h⟩
    have h3 : ∑ i ∈ s, ℓ i * (2 * ∑ j ∈ (insert a s).filter (fun j => key j < key i), ℓ j + ℓ i) =
        ∑ i ∈ s, ℓ i * (2 * ∑ j ∈ s.filter (fun j => key j < key i), ℓ j + ℓ i) :=
      sum_congr rfl fun i hi => by rw [h2 i hi]
    rw [sum_insert ha, sum_insert ha, h1, h3, ih]
    ring

-- Padded items filling a bin exactly are four, and their unpadded sizes sum to the target.
private theorem card_eq_four {ι : Type*} (s t : Finset ι) (hst : s ⊆ t) (a : ι → ℕ) (B P : ℕ)
    (hB : B < P) (ht : ∑ i ∈ t, a i < P) (h : ∑ i ∈ s, (a i + P) = B + 4 * P) :
    s.card = 4 ∧ ∑ i ∈ s, a i = B := by
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h
  have hs : ∑ i ∈ s, a i ≤ ∑ i ∈ t, a i := sum_le_sum_of_subset hst
  have hc : s.card = 4 := by
    rcases lt_trichotomy s.card 4 with hlt | heq | hgt
    · have : s.card * P ≤ 3 * P := Nat.mul_le_mul_right _ (by omega)
      generalize s.card * P = X at h this
      omega
    · exact heq
    · have : 5 * P ≤ s.card * P := Nat.mul_le_mul_right _ (by omega)
      generalize s.card * P = X at h this
      omega
  refine ⟨hc, ?_⟩
  rw [hc] at h
  omega

private theorem sum_range_getD (as : List ℕ) : ∑ x ∈ range as.length, as.getD x 0 = as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

-- Sums over the indices `1, …, t` of `Fin N`.
private theorem sum_fin_low (N t : ℕ) (htN : t < N) (f : ℕ → ℕ) :
    ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j.val ≠ 0 ∧ j.val ≤ t), f j.val =
      ∑ v ∈ range t, f (v + 1) := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun v => if v ≠ 0 ∧ v ≤ t then f v else 0) N]
  obtain ⟨r, rfl⟩ : ∃ r, N = t + 1 + r := ⟨N - (t + 1), by omega⟩
  rw [sum_range_add, sum_range_succ']
  have h1 : ∑ x ∈ range r, (if t + 1 + x ≠ 0 ∧ t + 1 + x ≤ t then f (t + 1 + x) else 0) = 0 :=
    sum_eq_zero fun x _ => ite_eq_right (by omega)
  have h2 : ∀ v ∈ range t, (if v + 1 ≠ 0 ∧ v + 1 ≤ t then f (v + 1) else 0) = f (v + 1) :=
    fun v hv => ite_eq_left ⟨by omega, by simp only [mem_range] at hv; omega⟩
  rw [h1, sum_congr rfl h2]
  simp

-- Sums over the indices `t + 1, …, t + n` of `Fin (t + n + 1)`.
private theorem sum_fin_high (N t n : ℕ) (hN : N = t + n + 1) (f : ℕ → ℕ) :
    ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j.val ≠ 0 ∧ t < j.val), f j.val =
      ∑ x ∈ range n, f (t + 1 + x) := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun v => if v ≠ 0 ∧ t < v then f v else 0) N, hN,
    show t + n + 1 = t + 1 + n by ring, sum_range_add]
  have h1 : ∑ x ∈ range (t + 1), (if x ≠ 0 ∧ t < x then f x else 0) = 0 :=
    sum_eq_zero fun x hx => ite_eq_right (by simp only [mem_range] at hx; omega)
  have h2 : ∀ x ∈ range n, (if t + 1 + x ≠ 0 ∧ t < t + 1 + x then f (t + 1 + x) else 0) =
      f (t + 1 + x) := fun x _ => ite_eq_left ⟨by omega, by omega⟩
  rw [h1, sum_congr rfl h2, zero_add]

/-! ### Shape of the instance -/

private theorem length_altJob (top : Bool) (ℓ : ℕ) : (altJob top ℓ).length = ℓ := by
  simp [altJob]

private theorem getElem_altJob {l : List (ℕ × ℕ)} {top : Bool} {ℓ : ℕ} (h : l = altJob top ℓ)
    (k : ℕ) (hk : k < l.length) : l[k] = (1, if (k % 2 == 0) == top then 1 else 2) := by
  subst h
  simp [altJob]

-- The length of the job of index `v ≥ 1`: a separator for `v ≤ p`, an item otherwise.
private def lenB (p B : ℕ) (as : List ℕ) (v : ℕ) : ℕ :=
  if v ≤ p then 2 else 2 * (as.getD (v - p - 1) 0 + pad p B as)

private theorem length_jobsOf (p B : ℕ) (as : List ℕ) :
    (jobsOf p B as).length = p + as.length + 1 := by
  simp [jobsOf]

private theorem jobsOf_getElem (p B : ℕ) (as : List ℕ) (v : ℕ) (hv : v < (jobsOf p B as).length) :
    (jobsOf p B as)[v] =
      if v = 0 then altJob true (work p B as) else altJob false (lenB p B as v) := by
  rcases v with _ | v
  · rfl
  · have hv' : v < p + as.length := by rw [length_jobsOf] at hv; omega
    simp only [jobsOf, List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte, lenB]
    by_cases h : v < p
    · rw [List.getElem_append_left (by simpa using h)]
      simp [show v + 1 ≤ p by omega]
    · rw [List.getElem_append_right (by simpa using h)]
      have hlt : v - p < as.length := by omega
      simp only [List.getElem_map, List.length_replicate, show ¬v + 1 ≤ p by omega, ↓reduceIte,
        show v + 1 - p - 1 = v - p by omega, List.getD_eq_getElem _ _ hlt]

private theorem pairsOf_getD (p B : ℕ) (as : List ℕ) (v : ℕ) (hv : v < p + as.length + 1) :
    (pairsOf p B as).getD v (0, 0) =
      if v = 0 then (work p B as, bound p B as + 1)
      else if v ≤ p then (v * period p B as, bound p B as + 1)
      else (as.getD (v - p - 1) 0 + pad p B as, 2 * (as.getD (v - p - 1) 0 + pad p B as)) := by
  rcases v with _ | v
  · rfl
  · simp only [pairsOf, List.getD_cons_succ, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h : v < p
    · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
      simp [show v + 1 ≤ p by omega]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      have hlt : v - p < as.length := by omega
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, show ¬v + 1 ≤ p by omega,
        ↓reduceIte, show v + 1 - p - 1 = v - p by omega, List.getD_eq_getElem _ _ hlt]

private theorem inst_task (p B : ℕ) (as : List ℕ) (t : JobShopScheduling.Task (inst p B as).1) :
    ((inst p B as).1.2.1.get t.1).get t.2 =
      (1, if (t.2.val % 2 == 0) == (t.1.val == 0) then 1 else 2) := by
  obtain ⟨j, k⟩ := t
  change (jobsOf p B as)[j.val][k.val] = _
  by_cases hj : j.val = 0
  · have h : (jobsOf p B as)[j.val] = altJob true (work p B as) := by
      rw [jobsOf_getElem]
      simp [hj]
    rw [getElem_altJob h]
    simp [hj]
  · have h : (jobsOf p B as)[j.val] = altJob false (lenB p B as j.val) := by
      rw [jobsOf_getElem]
      simp [hj]
    rw [getElem_altJob h]
    simp [hj]

private theorem length_get_inst (p B : ℕ) (as : List ℕ) (j : Fin (inst p B as).1.2.1.length) :
    ((inst p B as).1.2.1.get j).length = if j.val = 0 then work p B as else lenB p B as j.val := by
  change ((jobsOf p B as)[j.val]).length = _
  rw [jobsOf_getElem]
  split_ifs <;> simp [length_altJob]

private theorem inst_wellFormed (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p) :
    WellFormed (inst p B as) := by
  have hmem : ∀ job ∈ jobsOf p B as, ∃ top ℓ, 1 ≤ ℓ ∧ job = altJob top ℓ := by
    intro job hjob
    simp only [jobsOf, List.mem_cons, List.mem_append, List.mem_replicate, List.mem_map] at hjob
    rcases hjob with rfl | ⟨-, rfl⟩ | ⟨a, -, rfl⟩
    · exact ⟨true, _, by simp only [work]; omega, rfl⟩
    · exact ⟨false, 2, by omega, rfl⟩
    · exact ⟨false, _, by simp only [pad]; omega, rfl⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro job hjob
    obtain ⟨top, ℓ, hℓ, rfl⟩ := hmem job hjob
    rw [← List.length_pos_iff, length_altJob]
    omega
  · intro job hjob t ht
    obtain ⟨top, ℓ, -, rfl⟩ := hmem job hjob
    simp only [altJob, List.mem_map, List.mem_range] at ht
    obtain ⟨k, -, rfl⟩ := ht
    refine ⟨rfl, ?_, ?_⟩ <;> split <;> omega
  · intro job hjob
    obtain ⟨top, ℓ, -, rfl⟩ := hmem job hjob
    unfold altJob
    rw [List.isChain_map, List.isChain_range]
    intro m _
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
      have h' : (m + 1) % 2 = 1 - m % 2 := by omega
    all_goals cases top <;> simp_all
  · simp [inst, jobsOf, pairsOf]

-- The total length of the separators and items.
private theorem sum_lenB (p B : ℕ) (as : List ℕ) (N : ℕ) (hN : N = p + as.length + 1) :
    ∑ j ∈ (univ : Finset (Fin N)).filter (fun j => j.val ≠ 0), lenB p B as j.val =
      work p B as := by
  rw [← sum_filter_add_sum_filter_not _ (fun j : Fin N => j.val ≤ p), filter_filter,
    filter_filter]
  simp only [not_le]
  rw [sum_fin_low N p (by omega), sum_fin_high N p as.length hN]
  have e2 : ∑ v ∈ range p, lenB p B as (v + 1) = 2 * p := by
    rw [sum_congr rfl fun v hv => (show lenB p B as (v + 1) = 2 by
      simp only [mem_range] at hv
      simp [lenB, show v + 1 ≤ p by omega])]
    simp [mul_comm]
  have e3 : ∑ x ∈ range as.length, lenB p B as (p + 1 + x) =
      2 * (as.sum + as.length * pad p B as) := by
    rw [sum_congr rfl fun x _ => (show lenB p B as (p + 1 + x) = 2 * (as.getD x 0 + pad p B as) by
      simp [lenB, show ¬p + 1 + x ≤ p by omega, show p + 1 + x - p - 1 = x by omega])]
    rw [← mul_sum, sum_add_distrib, sum_range_getD]
    simp
  rw [e2, e3]
  unfold work
  ring

-- What a feasible schedule gives: completion times such that the separators and items that
-- end by any time `c` have total length at most `c`, within the tardiness bound.
private theorem schedule_facts (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p)
    (h : UnitJobShopWeightedTardinessFeasible (inst p B as)) :
    ∃ C : Fin (inst p B as).1.2.1.length → ℕ,
      (∀ c, ∑ j ∈ univ.filter (fun j : Fin (inst p B as).1.2.1.length => j.val ≠ 0 ∧ C j ≤ c),
        lenB p B as j.val ≤ c) ∧
      ∑ j : Fin (inst p B as).1.2.1.length, ((pairsOf p B as).getD j.val (0, 0)).2 *
        (C j - ((pairsOf p B as).getD j.val (0, 0)).1) ≤ bound p B as := by
  classical
  obtain ⟨σ, hinj, -, hchain, C, hlast, hcost⟩ := h
  refine ⟨C, ?_, hcost⟩
  have hNval : (inst p B as).1.2.1.length = p + as.length + 1 := length_jobsOf p B as
  have htl : ∀ t, JobShopScheduling.taskLength (inst p B as).1 t = 1 :=
    fun t => congrArg Prod.fst (inst_task p B as t)
  have hproc : ∀ t, JobShopScheduling.taskProcessor (inst p B as).1 t =
      if (t.2.val % 2 == 0) == (t.1.val == 0) then 1 else 2 :=
    fun t => congrArg Prod.snd (inst_task p B as t)
  simp only [htl] at hchain hlast
  have hlen := length_get_inst p B as
  have hpr : ∀ j : Fin (inst p B as).1.2.1.length, (pairsOf p B as).getD j.val (0, 0) =
      if j.val = 0 then (work p B as, bound p B as + 1)
      else if j.val ≤ p then (j.val * period p B as, bound p B as + 1)
      else (as.getD (j.val - p - 1) 0 + pad p B as, 2 * (as.getD (j.val - p - 1) 0 + pad p B as)) :=
    fun j => pairsOf_getD p B as j.val (hNval ▸ j.isLt)
  have hterm : ∀ j : Fin (inst p B as).1.2.1.length, ((pairsOf p B as).getD j.val (0, 0)).2 *
      (C j - ((pairsOf p B as).getD j.val (0, 0)).1) ≤ bound p B as := fun j =>
    (single_le_sum (f := fun j : Fin (inst p B as).1.2.1.length =>
      ((pairsOf p B as).getD j.val (0, 0)).2 * (C j - ((pairsOf p B as).getD j.val (0, 0)).1))
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hcost
  have hmono : ∀ j (k d : ℕ) (hk : k < ((inst p B as).1.2.1.get j).length)
      (hd : k + d < ((inst p B as).1.2.1.get j).length),
      σ ⟨j, ⟨k, hk⟩⟩ + d ≤ σ ⟨j, ⟨k + d, hd⟩⟩ := by
    intro j k d hk
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hchain j ⟨k + d, by omega⟩ ⟨k + (d + 1), hd⟩ rfl
      omega
  have hpos : ∀ j, 1 ≤ ((inst p B as).1.2.1.get j).length := by
    intro j
    rw [hlen]
    split_ifs
    · unfold work
      omega
    · unfold lenB pad
      split_ifs <;> omega
  have hCdef : ∀ j (k : ℕ) (hk : k < ((inst p B as).1.2.1.get j).length),
      k + 1 = ((inst p B as).1.2.1.get j).length → C j = σ ⟨j, ⟨k, hk⟩⟩ + 1 :=
    fun j k hk h => hlast j ⟨k, hk⟩ h
  have hlt : ∀ j (k : ℕ) (hk : k < ((inst p B as).1.2.1.get j).length), σ ⟨j, ⟨k, hk⟩⟩ < C j := by
    intro j k hk
    have h1 := hmono j k (((inst p B as).1.2.1.get j).length - 1 - k) hk (by omega)
    rw [hCdef j (k + (((inst p B as).1.2.1.get j).length - 1 - k)) (by omega) (by omega)]
    omega
  -- The frame job is on time, so it runs without waiting from time `0`.
  have hN0 : 0 < (inst p B as).1.2.1.length := by omega
  have hlen0 : ((inst p B as).1.2.1.get ⟨0, hN0⟩).length = work p B as := by
    rw [hlen]
    simp
  have hC0 : C ⟨0, hN0⟩ ≤ work p B as := by
    have h1 := hterm ⟨0, hN0⟩
    rw [hpr] at h1
    simp only [↓reduceIte] at h1
    by_contra hc
    exact absurd ((Nat.le_mul_of_pos_right _ (by omega)).trans h1) (by omega)
  have hframe : ∀ (k : ℕ) (hk : k < ((inst p B as).1.2.1.get ⟨0, hN0⟩).length),
      σ ⟨⟨0, hN0⟩, ⟨k, hk⟩⟩ = k := by
    intro k hk
    have h1 := hmono ⟨0, hN0⟩ 0 k (by omega) (by omega)
    have h3 := hmono ⟨0, hN0⟩ k (((inst p B as).1.2.1.get ⟨0, hN0⟩).length - 1 - k) hk (by omega)
    have h4 := hCdef ⟨0, hN0⟩ (k + (((inst p B as).1.2.1.get ⟨0, hN0⟩).length - 1 - k))
      (by omega) (by omega)
    simp only [Nat.zero_add] at h1
    omega
  -- Before the frame ends, the other tasks use the machine the frame leaves free.
  have hlane : ∀ t t' : JobShopScheduling.Task (inst p B as).1, t.1.val ≠ 0 → t'.1.val ≠ 0 →
      σ t = σ t' → σ t < work p B as → t = t' := by
    intro t t' ht ht' he hu
    have hu' : σ t < ((inst p B as).1.2.1.get ⟨0, hN0⟩).length := by
      rw [hlen0]
      exact hu
    have hf := hframe (σ t) hu'
    have hne : ∀ s : JobShopScheduling.Task (inst p B as).1, s.1.val ≠ 0 → σ s = σ t →
        JobShopScheduling.taskProcessor (inst p B as).1 s ≠
          JobShopScheduling.taskProcessor (inst p B as).1 ⟨⟨0, hN0⟩, ⟨σ t, hu'⟩⟩ := by
      intro s hs hse hpe
      have := hinj s ⟨⟨0, hN0⟩, ⟨σ t, hu'⟩⟩ hpe (hse.trans hf.symm)
      exact hs (by rw [this])
    have h12 : ∀ s : JobShopScheduling.Task (inst p B as).1,
        JobShopScheduling.taskProcessor (inst p B as).1 s = 1 ∨
          JobShopScheduling.taskProcessor (inst p B as).1 s = 2 := by
      intro s
      rw [hproc]
      split <;> simp
    have a1 := hne t ht rfl
    have a2 := hne t' ht' he.symm
    refine hinj t t' ?_ he
    rcases h12 t with h | h <;> rcases h12 t' with h' | h' <;>
      rcases h12 ⟨⟨0, hN0⟩, ⟨σ t, hu'⟩⟩ with h'' | h'' <;> omega
  have hsame : ∀ j : Fin (inst p B as).1.2.1.length, j.val ≠ 0 →
      lenB p B as j.val = ((inst p B as).1.2.1.get j).length := by
    intro j hj
    rw [hlen]
    simp [hj]
  intro c
  rw [sum_congr rfl fun j hj => hsame j (mem_filter.mp hj).2.1]
  by_cases hc : c ≤ work p B as
  · let S := (univ.filter (fun j : Fin (inst p B as).1.2.1.length => j.val ≠ 0 ∧ C j ≤ c)).sigma
      fun j => (univ : Finset (Fin ((inst p B as).1.2.1.get j).length))
    have hcard : S.card = ∑ j ∈ univ.filter (fun j : Fin (inst p B as).1.2.1.length =>
        j.val ≠ 0 ∧ C j ≤ c), ((inst p B as).1.2.1.get j).length := by
      simp [S, card_sigma]
    rw [← hcard]
    calc S.card ≤ (range c).card := by
          apply card_le_card_of_injOn (fun t => σ t)
          · intro t ht
            simp only [Finset.mem_coe, S, mem_sigma, mem_filter, mem_univ, true_and, and_true] at ht
            simp only [Finset.mem_coe, mem_range]
            exact lt_of_lt_of_le (hlt t.1 t.2.val t.2.isLt) ht.2
          · intro t ht t' ht' he
            simp only [Finset.mem_coe, S, mem_sigma, mem_filter, mem_univ, true_and,
              and_true] at ht ht'
            exact hlane t t' ht.1 ht'.1 he
              (lt_of_lt_of_le (lt_of_lt_of_le (hlt t.1 t.2.val t.2.isLt) ht.2) hc)
      _ = c := card_range c
  · push Not at hc
    have hsumT := sum_lenB p B as _ hNval
    rw [sum_congr rfl fun j hj => hsame j (mem_filter.mp hj).2] at hsumT
    calc _ ≤ ∑ j ∈ univ.filter (fun j : Fin (inst p B as).1.2.1.length => j.val ≠ 0),
          ((inst p B as).1.2.1.get j).length :=
          sum_le_sum_of_subset fun j hj => by
            simp only [mem_filter, mem_univ, true_and] at hj ⊢
            exact hj.1
      _ = work p B as := hsumT
      _ ≤ c := hc.le

-- Listing the jobs other than the frame by completion time, without idle time, gives
-- completion times that are no later, and that satisfy the counting identity.
private theorem compress (N : ℕ) (ℓ : ℕ → ℕ) (hℓ : ∀ v, 1 ≤ ℓ v) (C : Fin N → ℕ) (T : ℕ)
    (hT : ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0), ℓ j.val = T)
    (hpre : ∀ c, ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ C j ≤ c), ℓ j.val ≤ c) :
    ∃ C' : Fin N → ℕ, (∀ j, C' j ≤ C j) ∧ (∀ j, C' j ≤ T) ∧
      (∀ j : Fin N, j.val ≠ 0 → ℓ j.val ≤ C' j) ∧
      (∀ j : Fin N, j.val ≠ 0 →
        ∑ i ∈ univ.filter (fun i : Fin N => i.val ≠ 0 ∧ C' i ≤ C' j), ℓ i.val = C' j) ∧
      ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0), ℓ j.val * (2 * C' j - ℓ j.val) = T ^ 2 := by
  classical
  let s : Finset (Fin N) := univ.filter fun j => j.val ≠ 0
  let key : Fin N → ℕ := fun j => C j * N + j.val
  have hkey : Function.Injective key := by
    intro i j hij
    have h1 : (C i * N + i.val) % N = (C j * N + j.val) % N := congrArg (· % N) hij
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] at h1
    exact Fin.ext h1
  have hkeyC : ∀ i j : Fin N, key i ≤ key j → C i ≤ C j := by
    intro i j h
    by_contra hc
    push Not at hc
    have h1 : (C j + 1) * N ≤ C i * N := Nat.mul_le_mul_right _ hc
    have h2 := i.isLt
    have h3 := j.isLt
    simp only [key] at h
    nlinarith
  let C' : Fin N → ℕ := fun j => ∑ i ∈ s.filter (fun i => key i ≤ key j), ℓ i.val
  have hC'split : ∀ j ∈ s, C' j = ∑ i ∈ s.filter (fun i => key i < key j), ℓ i.val + ℓ j.val := by
    intro j hj
    have he : s.filter (fun i => key i ≤ key j) =
        insert j (s.filter (fun i => key i < key j)) := by
      ext i
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hi, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inr ⟨hi, hlt⟩
        · exact Or.inl (hkey heq)
      · rintro (rfl | ⟨hi, hlt⟩)
        · exact ⟨hj, le_rfl⟩
        · exact ⟨hi, hlt.le⟩
    change ∑ i ∈ s.filter (fun i => key i ≤ key j), ℓ i.val = _
    rw [he, sum_insert (by simp), add_comm]
  have hC'strict : ∀ i ∈ s, ∀ j ∈ s, key i < key j → C' i + ℓ j.val ≤ C' j := by
    intro i hi j hj h
    rw [hC'split j hj]
    have : C' i ≤ ∑ x ∈ s.filter (fun x => key x < key j), ℓ x.val :=
      sum_le_sum_of_subset fun x hx => by
        simp only [mem_filter] at hx ⊢
        exact ⟨hx.1, lt_of_le_of_lt hx.2 h⟩
    omega
  have hC'iff : ∀ i ∈ s, ∀ j ∈ s, C' i ≤ C' j ↔ key i ≤ key j := by
    intro i hi j hj
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have h1 := hC'strict j hj i hi hc
      have h2 := hℓ i.val
      omega
    · intro h
      exact sum_le_sum_of_subset fun x hx => by
        simp only [mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans h⟩
  refine ⟨C', fun j => ?_, fun j => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · refine (sum_le_sum_of_subset fun i hi => ?_).trans (hpre (C j))
    simp only [s, mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, hkeyC i j hi.2⟩
  · exact (sum_le_sum_of_subset (filter_subset _ _)).trans hT.le
  · have hjs : j ∈ s := by simp [s, hj]
    rw [hC'split j hjs]
    omega
  · have hjs : j ∈ s := by simp [s, hj]
    have hfeq : univ.filter (fun i : Fin N => i.val ≠ 0 ∧ C' i ≤ C' j) =
        s.filter (fun i => key i ≤ key j) := by
      ext i
      simp only [s, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hi, h⟩
        exact ⟨hi, (hC'iff i (by simp [s, hi]) j hjs).mp h⟩
      · rintro ⟨hi, h⟩
        exact ⟨hi, (hC'iff i (by simp [s, hi]) j hjs).mpr h⟩
    rw [hfeq]
  · have h1 := sum_mul_prefix key hkey (fun j => ℓ j.val) s
    beta_reduce at h1
    rw [hT] at h1
    rw [← h1]
    refine sum_congr rfl fun j hj => ?_
    rw [hC'split j hj]
    congr 1
    omega

-- The separators of the compressed listing end exactly at their due dates, and the frame
-- job is as long as `p` periods.
private theorem separators_exact (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p) (has : as ≠ [])
    (N : ℕ) (hN : N = p + as.length + 1) (C C' : Fin N → ℕ) (hC'le : ∀ j, C' j ≤ C j)
    (hC'T : ∀ j, C' j ≤ work p B as)
    (hC'self : ∀ j : Fin N, j.val ≠ 0 → lenB p B as j.val ≤ C' j)
    (hident : ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0),
      lenB p B as j.val * (2 * C' j - lenB p B as j.val) = work p B as ^ 2)
    (hcost : ∑ j : Fin N, ((pairsOf p B as).getD j.val (0, 0)).2 *
      (C j - ((pairsOf p B as).getD j.val (0, 0)).1) ≤ bound p B as) :
    (∀ j : Fin N, j.val ≠ 0 → j.val ≤ p → C' j = j.val * period p B as) ∧
      work p B as = p * period p B as := by
  classical
  have hpr : ∀ j : Fin N, (pairsOf p B as).getD j.val (0, 0) =
      if j.val = 0 then (work p B as, bound p B as + 1)
      else if j.val ≤ p then (j.val * period p B as, bound p B as + 1)
      else (as.getD (j.val - p - 1) 0 + pad p B as,
        2 * (as.getD (j.val - p - 1) 0 + pad p B as)) :=
    fun j => pairsOf_getD p B as j.val (hN ▸ j.isLt)
  have hterm : ∀ j : Fin N, ((pairsOf p B as).getD j.val (0, 0)).2 *
      (C j - ((pairsOf p B as).getD j.val (0, 0)).1) ≤ bound p B as := fun j =>
    (single_le_sum (f := fun j : Fin N => ((pairsOf p B as).getD j.val (0, 0)).2 *
      (C j - ((pairsOf p B as).getD j.val (0, 0)).1)) (fun _ _ => Nat.zero_le _)
      (mem_univ j)).trans hcost
  have hsepC : ∀ j : Fin N, j.val ≠ 0 → j.val ≤ p → C j ≤ j.val * period p B as := by
    intro j hj0 hjp
    have h1 := hterm j
    rw [hpr j] at h1
    simp only [hj0, hjp, ↓reduceIte] at h1
    by_contra hc
    exact absurd ((Nat.le_mul_of_pos_right _ (by omega)).trans h1) (by omega)
  have hlenpos : ∀ v, 2 ≤ lenB p B as v := by
    intro v
    unfold lenB pad
    split_ifs <;> omega
  have hsplit : ∀ f : Fin N → ℕ, ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0), f j =
      ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ p < j.val), f j +
        ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p), f j := by
    intro f
    rw [← sum_filter_add_sum_filter_not _ (fun j : Fin N => p < j.val)]
    simp only [filter_filter, not_lt]
  have hcardS : (univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p)).card = p := by
    rw [card_eq_sum_ones]
    have := sum_fin_low N p (by omega) (fun _ => 1)
    simpa using this
  have hDsum : 2 * ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p),
      j.val * period p B as = period p B as * (p * (p + 1)) := by
    have h1 := sum_fin_low N p (by omega) (fun v => v * period p B as)
    rw [h1]
    have hg : ∀ m, 2 * ∑ v ∈ range m, (v + 1) * period p B as =
        period p B as * (m * (m + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, mul_add, ih]
        ring
    exact hg p
  have hitem : ∀ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ p < j.val),
      lenB p B as j.val * (2 * C' j - lenB p B as j.val) ≤
        2 * (((pairsOf p B as).getD j.val (0, 0)).2 *
          (C j - ((pairsOf p B as).getD j.val (0, 0)).1)) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    rw [hpr j]
    simp only [hj.1, show ¬j.val ≤ p by omega, ↓reduceIte]
    have hl : lenB p B as j.val = 2 * (as.getD (j.val - p - 1) 0 + pad p B as) := by
      simp [lenB, show ¬j.val ≤ p by omega]
    rw [hl]
    have h1 := hC'le j
    have h2 : 2 * C' j - 2 * (as.getD (j.val - p - 1) 0 + pad p B as) ≤
        2 * (C j - (as.getD (j.val - p - 1) 0 + pad p B as)) := by omega
    calc 2 * (as.getD (j.val - p - 1) 0 + pad p B as) *
          (2 * C' j - 2 * (as.getD (j.val - p - 1) 0 + pad p B as))
        ≤ 2 * (as.getD (j.val - p - 1) 0 + pad p B as) *
          (2 * (C j - (as.getD (j.val - p - 1) 0 + pad p B as))) := Nat.mul_le_mul_left _ h2
      _ = 2 * (2 * (as.getD (j.val - p - 1) 0 + pad p B as) *
          (C j - (as.getD (j.val - p - 1) 0 + pad p B as))) := by ring
  have hItems : ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ p < j.val),
      lenB p B as j.val * (2 * C' j - lenB p B as j.val) ≤ 2 * bound p B as := by
    calc _ ≤ ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ p < j.val),
          2 * (((pairsOf p B as).getD j.val (0, 0)).2 *
            (C j - ((pairsOf p B as).getD j.val (0, 0)).1)) := sum_le_sum hitem
      _ = 2 * ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ p < j.val),
          ((pairsOf p B as).getD j.val (0, 0)).2 *
            (C j - ((pairsOf p B as).getD j.val (0, 0)).1) := by rw [mul_sum]
      _ ≤ 2 * ∑ j : Fin N, ((pairsOf p B as).getD j.val (0, 0)).2 *
            (C j - ((pairsOf p B as).getD j.val (0, 0)).1) :=
          Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
      _ ≤ 2 * bound p B as := Nat.mul_le_mul_left _ hcost
  have hSsum : ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p),
      lenB p B as j.val * (2 * C' j - lenB p B as j.val) + 4 * p =
        4 * ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p), C' j := by
    have h1 : ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p),
        (lenB p B as j.val * (2 * C' j - lenB p B as j.val) + 4) =
          ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p), 4 * C' j := by
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_filter, mem_univ, true_and] at hj
      have hl : lenB p B as j.val = 2 := by simp [lenB, hj.2]
      have h2 := hC'self j hj.1
      rw [hl] at h2 ⊢
      omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, hcardS, ← mul_sum] at h1
    omega
  have hCS : ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p), C' j ≤
      ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p), j.val * period p B as :=
    sum_le_sum fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj
      exact (hC'le j).trans (hsepC j hj.1 hj.2)
  have hmain : work p B as ^ 2 + 4 * p ≤ 2 * bound p B as +
      4 * ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p), C' j := by
    have h1 := hident
    rw [hsplit (fun j => lenB p B as j.val * (2 * C' j - lenB p B as j.val))] at h1
    omega
  obtain ⟨m, hm⟩ : ∃ m, m = min (work p B as) (p * period p B as) := ⟨_, rfl⟩
  have hbound : bound p B as = m * m / 2 + 2 * p - period p B as * (p * (p + 1)) := by
    rw [hm]
    rfl
  have hmeven : m * m / 2 * 2 = m * m := by
    have h2 : m % 2 = 0 := by
      rcases min_choice (work p B as) (p * period p B as) with h | h <;> rw [hm, h]
      · unfold work
        omega
      · rw [show period p B as = 2 * (B + 4 * pad p B as + 1) by unfold period; ring,
          mul_left_comm]
        exact Nat.mul_mod_right 2 _
    exact Nat.div_mul_cancel (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h2) _)
  have hIpos : 1 ≤ ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ p < j.val),
      lenB p B as j.val * (2 * C' j - lenB p B as j.val) := by
    have hlen1 : 0 < as.length := List.length_pos_iff.mpr has
    have hj1 : (⟨p + 1, by omega⟩ : Fin N) ∈
        univ.filter (fun j : Fin N => j.val ≠ 0 ∧ p < j.val) := by simp
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hj1)
    have h1 := hC'self ⟨p + 1, by omega⟩ (by simp)
    have h2 := hlenpos (⟨p + 1, by omega⟩ : Fin N).val
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  by_cases hcase : m * m / 2 + 2 * p < period p B as * (p * (p + 1))
  · have hK0 : bound p B as = 0 := by
      rw [hbound]
      exact Nat.sub_eq_zero_of_le hcase.le
    omega
  push Not at hcase
  have h2K : 2 * bound p B as + 2 * (period p B as * (p * (p + 1))) = m * m + 4 * p := by
    rw [hbound]
    generalize m * m = M at hmeven hcase ⊢
    generalize period p B as * (p * (p + 1)) = Q at hcase ⊢
    omega
  have hmT : m ≤ work p B as := hm ▸ min_le_left _ _
  have hmP : m ≤ p * period p B as := hm ▸ min_le_right _ _
  have hT2 : work p B as * work p B as ≤ m * m := by nlinarith
  have hTm : work p B as = m := le_antisymm (by nlinarith) hmT
  have hCSeq : ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p), C' j =
      ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p), j.val * period p B as := by
    rw [hTm] at hmain
    nlinarith
  have hsepEq : ∀ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ p),
      C' j = j.val * period p B as :=
    (sum_eq_sum_iff_of_le fun j hj => by
      simp only [mem_filter, mem_univ, true_and] at hj
      exact (hC'le j).trans (hsepC j hj.1 hj.2)).mp hCSeq
  refine ⟨fun j hj0 hjp => hsepEq j (by simp [hj0, hjp]), ?_⟩
  have h1 := hsepEq ⟨p, by omega⟩ (by simp; omega)
  have h2 := hC'T ⟨p, by omega⟩
  simp only at h1
  omega

-- With the separators at their due dates, each period before a separator holds four items whose
-- unpadded sizes sum to the bin target.
private theorem bins_of_compressed (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p) (has : as ≠ [])
    (N : ℕ) (hN : N = p + as.length + 1) (C' : Fin N → ℕ)
    (hC'T : ∀ j, C' j ≤ work p B as)
    (hC'self : ∀ j : Fin N, j.val ≠ 0 → lenB p B as j.val ≤ C' j)
    (hC'pref : ∀ j : Fin N, j.val ≠ 0 →
      ∑ i ∈ univ.filter (fun i : Fin N => i.val ≠ 0 ∧ C' i ≤ C' j), lenB p B as i.val = C' j)
    (hsepEq : ∀ j : Fin N, j.val ≠ 0 → j.val ≤ p → C' j = j.val * period p B as)
    (hTeq : work p B as = p * period p B as) :
    ExactFourBin p B as := by
  classical
  have hlenpos : ∀ v, 2 ≤ lenB p B as v := by
    intro v
    unfold lenB pad
    split_ifs <;> omega
  have hGpos : 2 ≤ period p B as := by
    unfold period
    omega
  have hprefS : ∀ t, t ≤ p → ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧
      C' j ≤ t * period p B as), lenB p B as j.val = t * period p B as := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have he : univ.filter (fun j : Fin N => j.val ≠ 0 ∧ C' j ≤ 0 * period p B as) = ∅ :=
        filter_eq_empty_iff.mpr fun j _ h => by
          have h1 := hC'self j h.1
          have h2 := hlenpos j.val
          have h3 := h.2
          simp only [zero_mul] at h3
          omega
      rw [he, sum_empty, zero_mul]
    · have hC'jt : C' ⟨t, by omega⟩ = t * period p B as := hsepEq _ (by simp; omega) ht
      have := hC'pref ⟨t, by omega⟩ (by simp; omega)
      rw [hC'jt] at this
      exact this
  have hprefSep : ∀ t, t ≤ p → ∑ j ∈ univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ j.val ≤ p) ∧
      C' j ≤ t * period p B as), lenB p B as j.val = 2 * t := by
    intro t ht
    have hfeq : univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ j.val ≤ p) ∧
        C' j ≤ t * period p B as) = univ.filter (fun j : Fin N => j.val ≠ 0 ∧ j.val ≤ t) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h0, hjp⟩, h⟩
        refine ⟨h0, ?_⟩
        rw [hsepEq j h0 hjp] at h
        exact Nat.le_of_mul_le_mul_right h (by omega)
      · rintro ⟨h0, h⟩
        refine ⟨⟨h0, h.trans ht⟩, ?_⟩
        rw [hsepEq j h0 (h.trans ht)]
        exact Nat.mul_le_mul_right _ h
    rw [hfeq, sum_fin_low N t (by omega) (lenB p B as)]
    rw [sum_congr rfl fun v hv => (show lenB p B as (v + 1) = 2 by
      simp only [mem_range] at hv
      simp [lenB, show v + 1 ≤ p by omega])]
    simp [mul_comm]
  have hprefI : ∀ t, t ≤ p → ∑ j ∈ univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ p < j.val) ∧
      C' j ≤ t * period p B as), lenB p B as j.val = t * period p B as - 2 * t := by
    intro t ht
    have h1 := hprefS t ht
    have h2 := hprefSep t ht
    have e := sum_filter_add_sum_filter_not
      (univ.filter (fun j : Fin N => j.val ≠ 0 ∧ C' j ≤ t * period p B as))
      (fun j : Fin N => p < j.val) (lenB p B as ∘ Fin.val)
    simp only [filter_filter, Function.comp_apply, not_lt] at e
    have ea : univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ C' j ≤ t * period p B as) ∧ p < j.val) =
        univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ p < j.val) ∧ C' j ≤ t * period p B as) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      tauto
    have eb : univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ C' j ≤ t * period p B as) ∧ j.val ≤ p) =
        univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ j.val ≤ p) ∧ C' j ≤ t * period p B as) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      tauto
    rw [ea, eb, h1, h2] at e
    omega
  have hbin : ∀ r, r < p → ∑ j ∈ univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ p < j.val) ∧
      (r * period p B as < C' j ∧ C' j ≤ (r + 1) * period p B as)),
        lenB p B as j.val = period p B as - 2 := by
    intro r hr
    have h1 := hprefI (r + 1) hr
    have h2 := hprefI r hr.le
    have hsub : univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ p < j.val) ∧
        C' j ≤ r * period p B as) ⊆ univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ p < j.val) ∧
          C' j ≤ (r + 1) * period p B as) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact ⟨hj.1, hj.2.trans (Nat.mul_le_mul_right _ (by omega))⟩
    have hdiff : univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ p < j.val) ∧
        (r * period p B as < C' j ∧ C' j ≤ (r + 1) * period p B as)) =
        univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ p < j.val) ∧
          C' j ≤ (r + 1) * period p B as) \ univ.filter (fun j : Fin N =>
            (j.val ≠ 0 ∧ p < j.val) ∧ C' j ≤ r * period p B as) := by
      ext j
      simp only [mem_filter, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro ⟨hj, h3, h4⟩
        exact ⟨⟨hj, h4⟩, fun h => by omega⟩
      · rintro ⟨⟨hj, h4⟩, h3⟩
        exact ⟨hj, by by_contra h; exact h3 ⟨hj, by omega⟩, h4⟩
    have e := sum_sdiff hsub (f := lenB p B as ∘ Fin.val)
    simp only [Function.comp_apply] at e
    rw [← hdiff, h1, h2] at e
    have h5 : 2 * r ≤ r * period p B as := by nlinarith
    have h6 : (r + 1) * period p B as = r * period p B as + period p B as := by ring
    omega
  have hn : 0 < as.length := List.length_pos_iff.mpr has
  let item : Fin as.length → Fin N := fun x => ⟨p + 1 + x.val, by omega⟩
  have hitem_inj : Function.Injective item := fun x y h => by
    simp only [item, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  have hitem0 : ∀ x, (item x).val ≠ 0 := fun x => by simp [item]
  have hbinlt : ∀ x, (C' (item x) - 1) / period p B as < p := by
    intro x
    have h1 := hC'T (item x)
    have h2 := hC'self (item x) (hitem0 x)
    have h3 := hlenpos (item x).val
    rw [hTeq] at h1
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega
  let bin : Fin as.length → Fin p := fun x => ⟨(C' (item x) - 1) / period p B as, hbinlt x⟩
  have hq : ∀ q : Fin p, (univ.filter fun x => bin x = q).card = 4 ∧
      ∑ x ∈ univ.filter (fun x => bin x = q), as.get x = B := by
    intro q
    have hmap : (univ.filter fun x => bin x = q).map ⟨item, hitem_inj⟩ =
        univ.filter (fun j : Fin N => (j.val ≠ 0 ∧ p < j.val) ∧
          (q.val * period p B as < C' j ∧ C' j ≤ (q.val + 1) * period p B as)) := by
      ext j
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hb : (C' (item x) - 1) / period p B as = q.val := congrArg Fin.val hx
        have h1 := Nat.div_mul_le_self (C' (item x) - 1) (period p B as)
        have h2 := Nat.lt_div_mul_add (a := C' (item x) - 1) (b := period p B as) (by omega)
        have h3 := hC'self (item x) (hitem0 x)
        have h4 := hlenpos (item x).val
        rw [hb] at h1 h2
        refine ⟨⟨hitem0 x, by simp only [item]; omega⟩, by omega, ?_⟩
        rw [add_mul, one_mul]
        omega
      · rintro ⟨⟨h0, hpj⟩, h1, h2⟩
        have hj : item ⟨j.val - p - 1, by have := j.isLt; omega⟩ = j :=
          Fin.ext (by simp only [item]; omega)
        refine ⟨⟨j.val - p - 1, by have := j.isLt; omega⟩, ?_, hj⟩
        apply Fin.ext
        simp only [bin, hj]
        apply Nat.div_eq_of_lt_le
        · omega
        · rw [add_mul, one_mul] at h2 ⊢
          omega
    have hsum := hbin q.val q.isLt
    rw [← hmap, sum_map] at hsum
    have hlx : ∀ x : Fin as.length, lenB p B as (item x).val = 2 * (as.get x + pad p B as) := by
      intro x
      simp only [item, lenB, show ¬p + 1 + x.val ≤ p by omega, ↓reduceIte,
        show p + 1 + x.val - p - 1 = x.val by omega, List.getD_eq_getElem _ _ x.isLt,
        List.get_eq_getElem]
    simp only [Function.Embedding.coeFn_mk, hlx] at hsum
    rw [← mul_sum] at hsum
    have hsum' : ∑ x ∈ univ.filter (fun x => bin x = q), (as.get x + pad p B as) =
        B + 4 * pad p B as := by
      unfold period at hsum
      omega
    refine card_eq_four _ univ (subset_univ _) (fun x => as.get x) B (pad p B as) ?_ ?_ hsum'
    · have := Nat.mul_le_mul_right B hp
      unfold pad
      omega
    · rw [← List.sum_ofFn, List.ofFn_get]
      unfold pad
      omega
  exact ⟨bin, fun q => (hq q).1, fun q => (hq q).2⟩

private theorem exactFourBin_of_facts (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p) (has : as ≠ [])
    (N : ℕ) (hN : N = p + as.length + 1) (C : Fin N → ℕ)
    (hpre : ∀ c, ∑ j ∈ univ.filter (fun j : Fin N => j.val ≠ 0 ∧ C j ≤ c), lenB p B as j.val ≤ c)
    (hcost : ∑ j : Fin N, ((pairsOf p B as).getD j.val (0, 0)).2 *
      (C j - ((pairsOf p B as).getD j.val (0, 0)).1) ≤ bound p B as) :
    ExactFourBin p B as := by
  have hlen1 : ∀ v, 1 ≤ lenB p B as v := by
    intro v
    unfold lenB pad
    split_ifs <;> omega
  obtain ⟨C', hC'le, hC'T, hC'self, hC'pref, hident⟩ :=
    compress N (lenB p B as) hlen1 C (work p B as) (sum_lenB p B as N hN) hpre
  obtain ⟨hsepEq, hTeq⟩ := separators_exact p B as hp has N hN C C' hC'le hC'T hC'self hident hcost
  exact bins_of_compressed p B as hp has N hN C' hC'T hC'self hC'pref hsepEq hTeq

private theorem exactFourBin_of_feasible (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p) (has : as ≠ [])
    (h : UnitJobShopWeightedTardinessFeasible (inst p B as)) : ExactFourBin p B as := by
  obtain ⟨C, hpre, hcost⟩ := schedule_facts p B as hp h
  exact exactFourBin_of_facts p B as hp has _ (length_jobsOf p B as) C hpre hcost

/-! ### A schedule from a packing -/

-- The space taken by the items of the bin of `x` that come before `x`.
private def preOf (p B : ℕ) (as : List ℕ) (bin : Fin as.length → Fin p) (x : Fin as.length) : ℕ :=
  ∑ y ∈ univ.filter (fun y => bin y = bin x ∧ y < x), 2 * (as.get y + pad p B as)

-- The start time of the job of index `v`.
private def startOf (p B : ℕ) (as : List ℕ) (bin : Fin as.length → Fin p) (v : ℕ) : ℕ :=
  if v = 0 then 0 else if v ≤ p then v * period p B as - 2
  else if hv : v - p - 1 < as.length then
    (bin ⟨v - p - 1, hv⟩).val * period p B as + preOf p B as bin ⟨v - p - 1, hv⟩ else 0

private theorem startOf_item (p B : ℕ) (as : List ℕ) (bin : Fin as.length → Fin p)
    (x : Fin as.length) :
    startOf p B as bin (p + 1 + x.val) = (bin x).val * period p B as + preOf p B as bin x := by
  have hx : p + 1 + x.val - p - 1 = x.val := by omega
  simp only [startOf, show p + 1 + x.val ≠ 0 by omega, show ¬p + 1 + x.val ≤ p by omega,
    ↓reduceIte, hx, x.isLt, ↓reduceDIte, Fin.eta]

private theorem lenB_item (p B : ℕ) (as : List ℕ) (x : Fin as.length) :
    lenB p B as (p + 1 + x.val) = 2 * (as.get x + pad p B as) := by
  simp only [lenB, show ¬p + 1 + x.val ≤ p by omega, ↓reduceIte,
    show p + 1 + x.val - p - 1 = x.val by omega, List.getD_eq_getElem _ _ x.isLt,
    List.get_eq_getElem]

-- Facts on a packing used by the schedule.
private theorem packing_facts (p B : ℕ) (as : List ℕ) (bin : Fin as.length → Fin p)
    (hcard : ∀ q : Fin p, (univ.filter fun x => bin x = q).card = 4)
    (hsum : ∀ q : Fin p, ∑ x ∈ univ.filter (fun x => bin x = q), as.get x = B) :
    as.length = 4 * p ∧ as.sum = p * B ∧
      (∀ q : Fin p, ∑ y ∈ univ.filter (fun y => bin y = q), 2 * (as.get y + pad p B as) =
        2 * (B + 4 * pad p B as)) ∧
      (∀ x, preOf p B as bin x + 2 * (as.get x + pad p B as) ≤ 2 * (B + 4 * pad p B as)) ∧
      (∀ x y, bin x = bin y → x < y →
        preOf p B as bin x + 2 * (as.get x + pad p B as) ≤ preOf p B as bin y) := by
  have hbinsum : ∀ q : Fin p, ∑ y ∈ univ.filter (fun y => bin y = q),
      2 * (as.get y + pad p B as) = 2 * (B + 4 * pad p B as) := by
    intro q
    rw [← mul_sum, sum_add_distrib, hsum q, sum_const, hcard q, smul_eq_mul]
  refine ⟨?_, ?_, hbinsum, ?_, ?_⟩
  · have h1 := card_eq_sum_card_fiberwise (f := bin) (s := (univ : Finset (Fin as.length)))
      (t := (univ : Finset (Fin p))) (fun _ _ => mem_univ _)
    simp only [card_univ, Fintype.card_fin, hcard, sum_const, smul_eq_mul] at h1
    omega
  · have h1 := sum_fiberwise (univ : Finset (Fin as.length)) bin (fun x => as.get x)
    simp only [hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [← List.sum_ofFn, List.ofFn_get] at h1
    omega
  · intro x
    rw [← hbinsum (bin x)]
    have hsub : insert x (univ.filter (fun y => bin y = bin x ∧ y < x)) ⊆
        univ.filter (fun y => bin y = bin x) := by
      intro y hy
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hy ⊢
      rcases hy with rfl | hy
      · rfl
      · exact hy.1
    have hnot : x ∉ univ.filter (fun y => bin y = bin x ∧ y < x) := by simp
    have h1 := sum_le_sum_of_subset (f := fun y => 2 * (as.get y + pad p B as)) hsub
    rw [sum_insert hnot] at h1
    simp only [preOf]
    omega
  · intro x y hxy hlt
    have hsub : insert x (univ.filter (fun z => bin z = bin x ∧ z < x)) ⊆
        univ.filter (fun z => bin z = bin y ∧ z < y) := by
      intro z hz
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hz ⊢
      rcases hz with rfl | hz
      · exact ⟨hxy, hlt⟩
      · exact ⟨hz.1.trans hxy, hz.2.trans hlt⟩
    have hnot : x ∉ univ.filter (fun z => bin z = bin x ∧ z < x) := by simp
    have h1 := sum_le_sum_of_subset (f := fun z => 2 * (as.get z + pad p B as)) hsub
    rw [sum_insert hnot] at h1
    simp only [preOf]
    omega

private theorem startOf_even (p B : ℕ) (as : List ℕ) (bin : Fin as.length → Fin p) (v : ℕ) :
    startOf p B as bin v % 2 = 0 := by
  have hmulG : ∀ v, v * period p B as = 2 * (v * (B + 4 * pad p B as + 1)) := by
    intro v
    unfold period
    ring
  simp only [startOf]
  split_ifs with h1 h2 h3
  · rfl
  · rw [hmulG]
    omega
  · rw [hmulG]
    have : preOf p B as bin ⟨v - p - 1, h3⟩ % 2 = 0 := by
      simp only [preOf]
      rw [← mul_sum]
      exact Nat.mul_mod_right 2 _
    omega
  · rfl

-- Separators and items occupy disjoint intervals.
private theorem startOf_disjoint (p B : ℕ) (as : List ℕ) (bin : Fin as.length → Fin p)
    (hcard : ∀ q : Fin p, (univ.filter fun x => bin x = q).card = 4)
    (hsum : ∀ q : Fin p, ∑ x ∈ univ.filter (fun x => bin x = q), as.get x = B)
    (v w : ℕ) (hv1 : 1 ≤ v) (hv2 : v ≤ p + as.length) (hw2 : w ≤ p + as.length) (hvw : v < w) :
    startOf p B as bin v + lenB p B as v ≤ startOf p B as bin w ∨
      startOf p B as bin w + lenB p B as w ≤ startOf p B as bin v := by
  obtain ⟨-, -, -, hpre_le, hpre_mono⟩ := packing_facts p B as bin hcard hsum
  have hG : period p B as = 2 * (B + 4 * pad p B as) + 2 := rfl
  have hmono_mul : ∀ a b : ℕ, a ≤ b → a * period p B as ≤ b * period p B as :=
    fun a b h => Nat.mul_le_mul_right _ h
  have hsucc : ∀ a : ℕ, (a + 1) * period p B as = a * period p B as + period p B as := by
    intro a
    ring
  have hstart_sep : ∀ u, u ≠ 0 → u ≤ p → startOf p B as bin u = u * period p B as - 2 := by
    intro u hu0 hup
    simp only [startOf, hu0, hup, ↓reduceIte]
  have hlen_sep : ∀ u, u ≤ p → lenB p B as u = 2 := by
    intro u hu
    simp [lenB, hu]
  have hitemv : ∀ u, p < u → u ≤ p + as.length → ∃ x : Fin as.length, u = p + 1 + x.val :=
    fun u h1 h2 => ⟨⟨u - p - 1, by omega⟩, by simp only; omega⟩
  by_cases hwp : w ≤ p
  · left
    rw [hstart_sep v (by omega) (by omega), hstart_sep w (by omega) hwp, hlen_sep v (by omega)]
    have h1 := hmono_mul (v + 1) w (by omega)
    have h2 := hmono_mul 1 v hv1
    rw [hsucc] at h1
    rw [one_mul] at h2
    omega
  obtain ⟨y, rfl⟩ := hitemv w (by omega) hw2
  rw [startOf_item, lenB_item]
  have hy := hpre_le y
  have hby := hsucc (bin y).val
  by_cases hvp : v ≤ p
  · rw [hstart_sep v (by omega) hvp, hlen_sep v hvp]
    by_cases hb : v ≤ (bin y).val
    · left
      have h1 := hmono_mul v (bin y).val hb
      have h2 := hmono_mul 1 v hv1
      rw [one_mul] at h2
      omega
    · right
      have h1 := hmono_mul ((bin y).val + 1) v (by omega)
      omega
  · obtain ⟨x, rfl⟩ := hitemv v (by omega) hv2
    rw [startOf_item, lenB_item]
    have hx := hpre_le x
    have hxy : x < y := by
      rw [Fin.lt_def]
      omega
    by_cases hb : bin x = bin y
    · left
      have := hpre_mono x y hb hxy
      rw [hb] at *
      omega
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hb) with hlt | hgt
      · left
        have h1 := hmono_mul ((bin x).val + 1) (bin y).val hlt
        have hbx := hsucc (bin x).val
        omega
      · right
        have h1 := hmono_mul ((bin y).val + 1) (bin x).val hgt
        omega

-- The schedule satisfies the machine constraints.
private theorem startOf_injective (p B : ℕ) (as : List ℕ) (bin : Fin as.length → Fin p)
    (hcard : ∀ q : Fin p, (univ.filter fun x => bin x = q).card = 4)
    (hsum : ∀ q : Fin p, ∑ x ∈ univ.filter (fun x => bin x = q), as.get x = B)
    (t t' : JobShopScheduling.Task (inst p B as).1)
    (hpe : JobShopScheduling.taskProcessor (inst p B as).1 t =
      JobShopScheduling.taskProcessor (inst p B as).1 t')
    (hse : startOf p B as bin t.1.val + t.2.val = startOf p B as bin t'.1.val + t'.2.val) :
    t = t' := by
  obtain ⟨j, k⟩ := t
  obtain ⟨j', k'⟩ := t'
  have hNval : (inst p B as).1.2.1.length = p + as.length + 1 := length_jobsOf p B as
  have hproc : ∀ t, JobShopScheduling.taskProcessor (inst p B as).1 t =
      if (t.2.val % 2 == 0) == (t.1.val == 0) then 1 else 2 :=
    fun t => congrArg Prod.snd (inst_task p B as t)
  rw [hproc, hproc] at hpe
  simp only at hpe hse
  have hk := k.isLt
  have hk' := k'.isLt
  have hl := length_get_inst p B as j
  have hl' := length_get_inst p B as j'
  have hj2 : j.val < p + as.length + 1 := by have := j.isLt; omega
  have hj2' : j'.val < p + as.length + 1 := by have := j'.isLt; omega
  by_cases hj0 : j.val = 0 <;> by_cases hj0' : j'.val = 0
  · have hjj : j = j' := Fin.ext (by omega)
    subst hjj
    have hkk : k = k' := Fin.ext (by omega)
    subst hkk
    rfl
  · exfalso
    have h0 : startOf p B as bin j.val = 0 := by simp [startOf, hj0]
    rw [h0, zero_add] at hse
    have hev := startOf_even p B as bin j'.val
    have hb : (j'.val == 0) = false := by simp [hj0']
    rcases Nat.mod_two_eq_zero_or_one k.val with h | h <;>
      have h' : k'.val % 2 = k.val % 2 := by omega
    all_goals simp [h, h', hb, hj0] at hpe
  · exfalso
    have h0 : startOf p B as bin j'.val = 0 := by simp [startOf, hj0']
    rw [h0, zero_add] at hse
    have hev := startOf_even p B as bin j.val
    have hb : (j.val == 0) = false := by simp [hj0]
    rcases Nat.mod_two_eq_zero_or_one k'.val with h | h <;>
      have h' : k.val % 2 = k'.val % 2 := by omega
    all_goals simp [h, h', hb, hj0'] at hpe
  · simp only [hj0, hj0', ↓reduceIte] at hl hl'
    have hjj : j = j' := by
      by_contra hne
      have hv : j.val ≠ j'.val := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · rcases startOf_disjoint p B as bin hcard hsum j.val j'.val (by omega) (by omega)
          (by omega) hlt with h | h <;> omega
      · rcases startOf_disjoint p B as bin hcard hsum j'.val j.val (by omega) (by omega)
          (by omega) hgt with h | h <;> omega
    subst hjj
    have hkk : k = k' := Fin.ext (by omega)
    subst hkk
    rfl

private theorem startOf_cost (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p) (bin : Fin as.length → Fin p)
    (hcard : ∀ q : Fin p, (univ.filter fun x => bin x = q).card = 4)
    (hsum : ∀ q : Fin p, ∑ x ∈ univ.filter (fun x => bin x = q), as.get x = B) :
    ∑ j : Fin (inst p B as).1.2.1.length, ((inst p B as).2.getD j.val (0, 0)).2 *
      (startOf p B as bin j.val + ((inst p B as).1.2.1.get j).length -
        ((inst p B as).2.getD j.val (0, 0)).1) ≤ (inst p B as).1.2.2 := by
  classical
  obtain ⟨hlen, hsumas, hbinsum, -, -⟩ := packing_facts p B as bin hcard hsum
  obtain ⟨M, hM⟩ : ∃ M, M = B + 4 * pad p B as := ⟨_, rfl⟩
  have hG : period p B as = 2 * M + 2 := by
    unfold period
    omega
  have hW : work p B as = p * (2 * M + 2) := by
    unfold work
    rw [hlen, hsumas, hM]
    ring
  have hNval : (inst p B as).1.2.1.length = p + as.length + 1 := length_jobsOf p B as
  let F : ℕ → ℕ := fun v => ((pairsOf p B as).getD v (0, 0)).2 *
    (startOf p B as bin v + (if v = 0 then work p B as else lenB p B as v) -
      ((pairsOf p B as).getD v (0, 0)).1)
  have hsum1 : ∑ j : Fin (inst p B as).1.2.1.length, ((inst p B as).2.getD j.val (0, 0)).2 *
      (startOf p B as bin j.val + ((inst p B as).1.2.1.get j).length -
        ((inst p B as).2.getD j.val (0, 0)).1) = ∑ v ∈ range (p + as.length + 1), F v := by
    rw [← hNval, ← Fin.sum_univ_eq_sum_range F]
    refine sum_congr rfl fun j _ => ?_
    rw [length_get_inst]
    rfl
  have hF0 : F 0 = 0 := by
    simp only [F, pairsOf_getD p B as 0 (by omega), startOf, ↓reduceIte, zero_add,
      Nat.sub_self, mul_zero]
  have hFsep : ∀ v < p, F (v + 1) = 0 := by
    intro v hv
    have h1 := pairsOf_getD p B as (v + 1) (by omega)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, show v + 1 ≤ p by omega] at h1
    have h2 : 2 ≤ (v + 1) * period p B as := by
      rw [hG]
      nlinarith
    simp only [F, h1, startOf, Nat.add_one_ne_zero, ↓reduceIte, show v + 1 ≤ p by omega, lenB]
    rw [show (v + 1) * period p B as - 2 + 2 - (v + 1) * period p B as = 0 by omega, mul_zero]
  have hFitem : ∀ x : Fin as.length, F (p + 1 + x.val) = 2 * (as.get x + pad p B as) *
      ((bin x).val * period p B as + preOf p B as bin x + (as.get x + pad p B as)) := by
    intro x
    have h1 := pairsOf_getD p B as (p + 1 + x.val) (by omega)
    simp only [show p + 1 + x.val ≠ 0 by omega, show ¬p + 1 + x.val ≤ p by omega, ↓reduceIte,
      show p + 1 + x.val - p - 1 = x.val by omega, List.getD_eq_getElem _ _ x.isLt] at h1
    simp only [F, h1, startOf_item, show p + 1 + x.val ≠ 0 by omega, ↓reduceIte, lenB_item,
      List.get_eq_getElem]
    congr 1
    omega
  have hz : ∑ v ∈ range p, F (v + 1) = 0 := sum_eq_zero fun v hv => hFsep v (by simpa using hv)
  have hsplit : ∑ v ∈ range (p + as.length + 1), F v =
      ∑ x : Fin as.length, 2 * (as.get x + pad p B as) *
        ((bin x).val * period p B as + preOf p B as bin x + (as.get x + pad p B as)) := by
    rw [sum_range_succ', hF0, add_zero, sum_range_add, hz, zero_add,
      ← Fin.sum_univ_eq_sum_range (fun x => F (p + x + 1))]
    refine sum_congr rfl fun x _ => ?_
    rw [show p + x.val + 1 = p + 1 + x.val by ring]
    exact hFitem x
  have hbin2 : ∀ q : Fin p, 2 * ∑ x ∈ univ.filter (fun x => bin x = q),
      2 * (as.get x + pad p B as) *
        ((bin x).val * period p B as + preOf p B as bin x + (as.get x + pad p B as)) =
      2 * q.val * period p B as * (2 * M) + (2 * M) ^ 2 := by
    intro q
    have hpm := sum_mul_prefix (fun x : Fin as.length => x.val) Fin.val_injective
      (fun x => 2 * (as.get x + pad p B as)) (univ.filter (fun x => bin x = q))
    beta_reduce at hpm
    have h2 : ∀ x ∈ univ.filter (fun x => bin x = q), 2 * (2 * (as.get x + pad p B as) *
        ((bin x).val * period p B as + preOf p B as bin x + (as.get x + pad p B as))) =
        2 * q.val * period p B as * (2 * (as.get x + pad p B as)) +
          2 * (as.get x + pad p B as) * (2 * ∑ y ∈ (univ.filter (fun x => bin x = q)).filter
            (fun y => y.val < x.val), 2 * (as.get y + pad p B as) +
              2 * (as.get x + pad p B as)) := by
      intro x hx
      have hbx : bin x = q := by simpa using hx
      have hpre : preOf p B as bin x = ∑ y ∈ (univ.filter (fun x => bin x = q)).filter
          (fun y => y.val < x.val), 2 * (as.get y + pad p B as) := by
        simp only [preOf, filter_filter, hbx, Fin.lt_def]
      rw [← hpre, hbx]
      ring
    rw [mul_sum, sum_congr rfl h2, sum_add_distrib, ← mul_sum, hbinsum q, hpm, hbinsum q, ← hM]
  have hS : ∀ n, 2 * ∑ i ∈ range n, i + n = n * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      nlinarith [ih]
  have hSp := hS p
  rw [← Fin.sum_univ_eq_sum_range (fun i => i) p] at hSp
  have htotal : 2 * ∑ x : Fin as.length, 2 * (as.get x + pad p B as) *
      ((bin x).val * period p B as + preOf p B as bin x + (as.get x + pad p B as)) =
      2 * (2 * M) * period p B as * ∑ q : Fin p, q.val + p * (2 * M) ^ 2 := by
    rw [← sum_fiberwise univ bin, mul_sum, sum_congr rfl fun q _ => hbin2 q, sum_add_distrib,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    ring
  change ∑ j : Fin (inst p B as).1.2.1.length, ((inst p B as).2.getD j.val (0, 0)).2 *
      (startOf p B as bin j.val + ((inst p B as).1.2.1.get j).length -
        ((inst p B as).2.getD j.val (0, 0)).1) ≤ bound p B as
  rw [hsum1, hsplit]
  generalize ∑ x : Fin as.length, 2 * (as.get x + pad p B as) *
      ((bin x).val * period p B as + preOf p B as bin x + (as.get x + pad p B as)) = X at htotal ⊢
  generalize ∑ q : Fin p, q.val = S at htotal hSp
  rw [hG] at htotal
  have hA : 2 * X + 2 * ((2 * M + 2) * (p * (p + 1))) = (p * (2 * M + 2)) * (p * (2 * M + 2)) +
      4 * p := by
    nlinarith [congrArg (fun z => 2 * (2 * M + 2) * M * z) hSp]
  have hmin : min (work p B as) (p * period p B as) = p * (2 * M + 2) := by
    rw [hW, hG, min_self]
  have hbound : bound p B as = p * (2 * M + 2) * (p * (2 * M + 2)) / 2 + 2 * p -
      (2 * M + 2) * (p * (p + 1)) := by
    unfold bound
    rw [hmin, hG]
  have heven : p * (2 * M + 2) * (p * (2 * M + 2)) / 2 * 2 =
      p * (2 * M + 2) * (p * (2 * M + 2)) := by
    apply Nat.div_mul_cancel
    exact Dvd.intro (p * (M + 1) * (p * (2 * M + 2))) (by ring)
  rw [hbound]
  generalize p * (2 * M + 2) * (p * (2 * M + 2)) = W at hA heven ⊢
  generalize (2 * M + 2) * (p * (p + 1)) = Q at hA ⊢
  omega

private theorem feasible_of_exactFourBin (p B : ℕ) (as : List ℕ) (hp : 1 ≤ p)
    (h : ExactFourBin p B as) : UnitJobShopWeightedTardinessFeasible (inst p B as) := by
  obtain ⟨bin, hcard, hsum⟩ := h
  have htl : ∀ t, JobShopScheduling.taskLength (inst p B as).1 t = 1 :=
    fun t => congrArg Prod.fst (inst_task p B as t)
  refine ⟨fun t => startOf p B as bin t.1.val + t.2.val,
    fun t t' hpe hse => startOf_injective p B as bin hcard hsum t t' hpe hse, ?_, ?_,
    fun j => startOf p B as bin j.val + ((inst p B as).1.2.1.get j).length, ?_,
    startOf_cost p B as hp bin hcard hsum⟩
  · intro t t' _ hlt
    rw [htl]
    omega
  · intro j k k' hk
    simp only [htl]
    omega
  · intro j k hk
    simp only [htl] at hk ⊢
    omega

/-! ### From graphs -/

private def graphInst (n : ℕ) (es : List (ℕ × ℕ)) : UnitJobShopWeightedTardinessInstance :=
  inst (colorTriples n es).length (binTarget ((4 * n + 1) * es.length)) (colorItems n es)

/-! ### Writing the scheduling instance -/

section Encoder

open Computability
open MetaMathlibExt
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

/-! ### Unary item streams

A list of numbers is written in unary, each number closed by `false`. The graph encoding
`encodeE n es` is the stream of `n` and the endpoints of the edges, so one reader serves both the
graph and the items made from it.
-/

private def itemsStream (as : List ℕ) : List Bool :=
  as.flatMap fun a => List.replicate a true ++ [false]

private def run (a : ℕ) : List Bool := itemsStream [a]

private theorem itemsStream_append (as bs : List ℕ) :
    itemsStream (as ++ bs) = itemsStream as ++ itemsStream bs := List.flatMap_append

private theorem itemsStream_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    itemsStream (l.flatMap f) = l.flatMap fun a => itemsStream (f a) := List.flatMap_assoc

private theorem itemsStream_map {α : Type} (l : List α) (f : α → ℕ) :
    itemsStream (l.map f) = l.flatMap fun a => run (f a) := by
  simp [itemsStream, run, List.flatMap_map]

-- One output block per input bit, chosen by the bit.
private def bitMap (t f : List Bool) : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), if b then t else f)) (fun _ => []) ()

private theorem bitMap_cons (t f : List Bool) (a : ℕ) (as : List ℕ) :
    bitMap t f (itemsStream (a :: as)) = (List.replicate a t).flatten ++ (f ++
      bitMap t f (itemsStream as)) := by
  have hrep : ∀ (k : ℕ) (r : List Bool), bitMap t f (List.replicate k true ++ r) =
      (List.replicate k t).flatten ++ bitMap t f r := by
    intro k r
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, List.flatten_cons, List.append_assoc]
      rw [← ih]
      rfl
  simp only [itemsStream, List.flatMap_cons, List.append_assoc]
  rw [hrep]
  rfl

private theorem length_bitMap_units (as : List ℕ) :
    (bitMap [true] [] (itemsStream as)).length = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [bitMap_cons, List.length_append, List.length_append, ih, List.sum_cons]
    simp

private theorem length_bitMap_ends (as : List ℕ) :
    (bitMap [] [true] (itemsStream as)).length = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [bitMap_cons, List.length_append, List.length_append, ih, List.length_cons]
    simp
    omega

-- Drop the first item of a unary stream, and read the first item.
private def dropBlock : List Bool → List Bool :=
  scan (fun (done : Bool) b => (done || !b, if done then [b] else [])) (fun _ => []) false

private def firstBlock : List Bool → List Bool :=
  scan (fun (stop : Bool) b => (stop || !b, if stop || !b then [] else [true])) (fun _ => []) false

private theorem scan_done_copy (r : List Bool) :
    scan (fun (done : Bool) b => (done || !b, if done then [b] else [])) (fun _ => []) true r =
      r := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    simp only [scan, Bool.true_or, ↓reduceIte]
    rw [ih]
    rfl

private theorem scan_stop_nil (r : List Bool) :
    scan (fun (stop : Bool) b => (stop || !b, if stop || !b then [] else [true]))
      (fun _ => []) true r = [] := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    simp only [scan, Bool.true_or, ↓reduceIte, List.nil_append]
    exact ih

private theorem dropBlock_cons (a : ℕ) (as : List ℕ) :
    dropBlock (itemsStream (a :: as)) = itemsStream as := by
  have hrep : ∀ (k : ℕ) (r : List Bool), dropBlock (List.replicate k true ++ false :: r) = r := by
    intro k r
    induction k with
    | zero =>
      simp only [dropBlock, List.replicate_zero, List.nil_append, scan]
      simpa using scan_done_copy r
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append]
      simpa [dropBlock, scan] using ih
  simp only [itemsStream, List.flatMap_cons, List.append_assoc, List.singleton_append]
  exact hrep a _

private theorem firstBlock_cons (a : ℕ) (as : List ℕ) :
    firstBlock (itemsStream (a :: as)) = List.replicate a true := by
  have hrep : ∀ (k : ℕ) (r : List Bool),
      firstBlock (List.replicate k true ++ false :: r) = List.replicate k true := by
    intro k r
    induction k with
    | zero =>
      simp only [firstBlock, List.replicate_zero, List.nil_append, scan]
      simpa using scan_stop_nil r
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append]
      simpa [firstBlock, scan] using ih
  simp only [itemsStream, List.flatMap_cons, List.append_assoc, List.singleton_append]
  exact hrep a _

private theorem dropBlock_iterate (as : List ℕ) (i : ℕ) :
    dropBlock^[i] (itemsStream as) = itemsStream (as.drop i) := by
  induction i generalizing as with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases as with
    | nil =>
      have h0 : dropBlock (itemsStream ([] : List ℕ)) = itemsStream [] := rfl
      rw [h0, ih]
      simp
    | cons a as =>
      rw [dropBlock_cons, ih]
      rfl

private theorem length_dropBlock (u : List Bool) : (dropBlock u).length ≤ u.length := by
  have h : ∀ (q : Bool) (u : List Bool),
      (scan (fun (done : Bool) b => (done || !b, if done then [b] else [])) (fun _ => []) q
        u).length ≤ u.length := by
    intro q u
    induction u generalizing q with
    | nil => simp [scan]
    | cons b u ih =>
      simp only [scan, List.length_append, List.length_cons]
      have := ih (q || !b)
      split <;> simp <;> omega
  exact h false u

-- The `i`-th item of a stream, in unary.
private def itemAt (x : List Bool) (i : ℕ) : List Bool := firstBlock (dropBlock^[i] x)

private theorem itemAt_stream (as : List ℕ) (i : ℕ) :
    itemAt (itemsStream as) i = List.replicate (as.getD i 0) true := by
  rw [itemAt, dropBlock_iterate]
  rcases Nat.lt_or_ge i as.length with h | h
  · rw [List.drop_eq_getElem_cons h, firstBlock_cons, List.getD_eq_getElem _ _ h]
  · rw [List.drop_of_length_le h, List.getD_eq_default _ _ h]
    rfl

/-! ### Polynomial-time unary counts -/

private theorem polyDropU {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).drop (g x).length) := by
  have h := polyCountIterate polyTail (fun u => by simp) (PolyCount.length hg) hf
  simpa only [List.tail_iterate] using h

private theorem polyHalfU {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.replicate ((f x).length / 2) true) := by
  let st : Bool → Bool → Bool × List Bool := fun odd _ => (!odd, if odd then [true] else [])
  have hsc := polyScan st (fun _ => []) false
  have hgen : ∀ (q : Bool) (l : List Bool), scan st (fun _ => []) q l =
      List.replicate ((l.length + q.toNat) / 2) true := by
    intro q l
    induction l generalizing q with
    | nil => cases q <;> rfl
    | cons b l ih =>
      cases q
      · change [] ++ scan st (fun _ => []) true l = _
        rw [ih, List.nil_append, List.length_cons]
        simp only [Bool.toNat_true, Bool.toNat_false]
      · change [true] ++ scan st (fun _ => []) false l = _
        rw [ih, List.length_cons, List.singleton_append]
        simp only [Bool.toNat_true, Bool.toNat_false]
        rw [show (l.length + 1 + 1) / 2 = (l.length + 0) / 2 + 1 by omega, List.replicate_succ]
  refine MetaMathlibExt.ComplexityTheory.PolyTime.of_eq (hf.comp hsc) fun x => ?_
  simp only [Function.comp_apply, hgen, Bool.toNat_false, add_zero]

private theorem polyOnes {a : List Bool → ℕ} (ha : PolyCount a) :
    IsPolyTime (fun x => List.replicate (a x) true) := by
  simpa using polyUnaryMul ha (polyConst [true])

private theorem polyScale (k : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => List.replicate (k * (f x).length) true) :=
  polyOnes ((PolyCount.const k).mul (PolyCount.length hf))

private theorem polyRun {a : List Bool → ℕ} (ha : PolyCount a) :
    IsPolyTime (fun x => run (a x)) := by
  simpa [run, itemsStream] using polyAppend (polyOnes ha) (polyConst [false])

private theorem polyItemAt {f : List Bool → List Bool} {i : List Bool → ℕ} (hf : IsPolyTime f)
    (hi : PolyCount i) : IsPolyTime (fun s => itemAt (f s) (i s)) :=
  (polyCountIterate (g := dropBlock) (polyScan _ _ _) length_dropBlock hi hf).comp
    (polyScan (fun (stop : Bool) b => (stop || !b, if stop || !b then [] else [true]))
      (fun _ => []) false)

private theorem count_sub {a b : List Bool → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => a x - b x) := by
  simpa using PolyCount.length (polyDropU ha hb)

private theorem count_ite {c : List Bool → Prop} [DecidablePred c] {a b : List Bool → ℕ}
    (hc : IsPolyTime fun x => decide (c x)) (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun x => if c x then a x else b x) := by
  refine MetaMathlibExt.ComplexityTheory.PolyTime.of_eq (polyIte hc ha hb) fun x => ?_
  by_cases h : c x <;> simp [h]

private theorem count_binVal {q d4 d3 d2 d1 : List Bool → ℕ} (hq : PolyCount q)
    (h4 : PolyCount d4) (h3 : PolyCount d3) (h2 : PolyCount d2) (h1 : PolyCount d1) (d0 : ℕ) :
    PolyCount (fun s => binVal (q s) (d4 s) (d3 s) (d2 s) (d1 s) d0) := by
  have hr := (PolyCount.const 4).mul hq
  have hs := (PolyCount.const 9).mul hr
  have h := (((h4.mul ((hs.mul hr).mul hr)).add (h3.mul (hs.mul hr))).add (h2.mul hs)).add
    ((h1.mul (PolyCount.const 9)).add (PolyCount.const d0))
  convert h using 2 with s
  unfold binVal
  ring

/-! ### Reading the graph -/

-- The number of vertices, the number of edges, and the `i`-th entry of the list of endpoints.
private def gN (x : List Bool) : ℕ := (itemAt x 0).length
private def gM (x : List Bool) : ℕ := (bitMap [] [true] x).length / 2
private def gE (x : List Bool) (i : ℕ) : ℕ := (itemAt x (i + 1)).length

-- The parameters `q` and `cut` of the packing instance.
private def gQ (x : List Bool) : ℕ := (4 * gN x + 1) * gM x
private def gCut (x : List Bool) : ℕ := 3 * gN x * gM x

private theorem encodeE_stream (n : ℕ) (es : List (ℕ × ℕ)) :
    encodeE n es = itemsStream (n :: es.flatMap fun e => [e.1, e.2]) := by
  simp [encodeE, itemsStream, List.flatMap_assoc]

private theorem getD_endpoints (es : List (ℕ × ℕ)) (e : ℕ) :
    (es.flatMap fun e => [e.1, e.2]).getD (2 * e) 0 = (es.getD e (0, 0)).1 ∧
      (es.flatMap fun e => [e.1, e.2]).getD (2 * e + 1) 0 = (es.getD e (0, 0)).2 := by
  induction es generalizing e with
  | nil => simp
  | cons a es ih =>
    cases e with
    | zero => simp
    | succ e => simpa [Nat.mul_succ] using ih e

private theorem read_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    gN (encodeE n es) = n ∧ gM (encodeE n es) = es.length ∧ ∀ e,
      gE (encodeE n es) (2 * e) = (es.getD e (0, 0)).1 ∧
        gE (encodeE n es) (2 * e + 1) = (es.getD e (0, 0)).2 := by
  simp only [encodeE_stream, gN, gM, gE, itemAt_stream, length_bitMap_ends, List.length_replicate,
    List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_flatMap]
  refine ⟨trivial, ?_, getD_endpoints es⟩
  simp
  omega

private theorem count_gN {f : List Bool → List Bool} (hf : IsPolyTime f) :
    PolyCount (fun s => gN (f s)) := PolyCount.length (polyItemAt hf (PolyCount.const 0))

private theorem count_gM {f : List Bool → List Bool} (hf : IsPolyTime f) :
    PolyCount (fun s => gM (f s)) := by
  have h : IsPolyTime (fun s => bitMap [] [true] (f s)) := hf.comp (polyScan _ _ _)
  simpa [gM] using PolyCount.length (polyHalfU h)

private theorem count_gE {f : List Bool → List Bool} {i : List Bool → ℕ} (hf : IsPolyTime f)
    (hi : PolyCount i) : PolyCount (fun s => gE (f s) (i s)) :=
  PolyCount.length (polyItemAt hf (hi.add (PolyCount.const 1)))

private theorem count_gQ {f : List Bool → List Bool} (hf : IsPolyTime f) :
    PolyCount (fun s => gQ (f s)) :=
  (((PolyCount.const 4).mul (count_gN hf)).add (PolyCount.const 1)).mul (count_gM hf)

private theorem count_gCut {f : List Bool → List Bool} (hf : IsPolyTime f) :
    PolyCount (fun s => gCut (f s)) :=
  ((PolyCount.const 3).mul (count_gN hf)).mul (count_gM hf)

/-! ### Writing the packing instance -/

-- The items of one coordinate: `val q j d` is the item with digit `j` there and last digit `d`.
private def coordItems (val : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) (x : List Bool) : List Bool :=
  (List.range (gQ x)).flatMap fun i =>
    run (val (gQ x) (gQ x - 1 - i) a) ++ run (val (gQ x) (gQ x - 1 - i) b) ++
      if i < gCut x then [] else run (val (gQ x) (gQ x - 1 - i) b)

private theorem coordItems_eq (val : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) (x : List Bool) :
    coordItems val a b x = itemsStream ((List.range (gQ x)).flatMap fun i =>
      if i < gCut x then [val (gQ x) (gQ x - 1 - i) a, val (gQ x) (gQ x - 1 - i) b]
      else [val (gQ x) (gQ x - 1 - i) a, val (gQ x) (gQ x - 1 - i) b,
        val (gQ x) (gQ x - 1 - i) b]) := by
  rw [itemsStream_flatMap, coordItems]
  refine List.flatMap_congr fun i _ => ?_
  split_ifs <;> simp [run, itemsStream]

private theorem poly_coordItems {val : ℕ → ℕ → ℕ → ℕ} (a b : ℕ)
    (hval : ∀ {q j : List Bool → ℕ} (d : ℕ), PolyCount q → PolyCount j →
      PolyCount fun s => val (q s) (j s) d) : IsPolyTime (coordItems val a b) := by
  have hq := count_gQ polyAfterFrame
  have hi := PolyCount.length polyFirstFrame
  have hj := count_sub (count_sub hq (PolyCount.const 1)) hi
  have hlt := PolyCount.le (hi.add (PolyCount.const 1)) (count_gCut polyAfterFrame)
  exact polyFlatMapRange (count_gQ (polyDecode polyEncode))
    (polyAppend (polyAppend (polyRun (hval a hq hj)) (polyRun (hval b hq hj)))
      (by simpa only [Nat.add_one_le_iff, decide_eq_true_eq] using
        polyIte hlt (polyConst []) (polyRun (hval b hq hj))))

-- The items of a table of triples, one for each row `v` and each edge `e`.
private def tripleItems (rows : List Bool → ℕ) (t₁ t₂ t₃ : List Bool → ℕ → ℕ → ℕ)
    (x : List Bool) : List Bool :=
  (List.range (rows x)).flatMap fun v => (List.range (gM x)).flatMap fun e =>
    run (binVal (gQ x) 64 (t₃ x v e) (t₂ x v e) (t₁ x v e) 1)

private theorem tripleItems_eq (rows : List Bool → ℕ) (t₁ t₂ t₃ : List Bool → ℕ → ℕ → ℕ)
    (x : List Bool) (T : ℕ → ℕ → ℕ × ℕ × ℕ)
    (hT : ∀ v, ∀ e < gM x, T v e = (t₁ x v e, t₂ x v e, t₃ x v e)) :
    tripleItems rows t₁ t₂ t₃ x = itemsStream (tItems (gQ x)
      ((List.range (rows x)).flatMap fun v => (List.range (gM x)).map (T v))) := by
  simp only [tItems, List.map_flatMap, List.map_map, itemsStream_flatMap, itemsStream_map,
    tripleItems]
  refine List.flatMap_congr fun v _ => List.flatMap_congr fun e he => ?_
  simp only [Function.comp_apply, hT v e (List.mem_range.1 he)]

-- A number depending on the graph, the row and the edge, read from two nested frames.
private abbrev CellCount (t : List Bool → ℕ → ℕ → ℕ) : Prop :=
  PolyCount fun s => t (afterFrame (afterFrame s)) (firstFrame (afterFrame s)).length
    (firstFrame s).length

private theorem poly_tripleItems {rows : List Bool → ℕ} {t₁ t₂ t₃ : List Bool → ℕ → ℕ → ℕ}
    (hr : PolyCount rows) (h₁ : CellCount t₁) (h₂ : CellCount t₂) (h₃ : CellCount t₃) :
    IsPolyTime (tripleItems rows t₁ t₂ t₃) := by
  have hcell := polyRun (count_binVal (count_gQ (polyAfterFrame.comp polyAfterFrame))
    (PolyCount.const 64) h₃ h₂ h₁ 1)
  exact polyFlatMapRange hr (polyFlatMapRange (n := fun s => gM (afterFrame s))
    (f := fun s e => run (binVal (gQ (afterFrame s)) 64
      (t₃ (afterFrame s) (firstFrame s).length e) (t₂ (afterFrame s) (firstFrame s).length e)
      (t₁ (afterFrame s) (firstFrame s).length e) 1)) (count_gM polyAfterFrame) hcell)

-- The two kinds of coordinates in the triples, and the rank of `v` among the other vertices.
private def slot (x : List Bool) (e : ℕ) : ℕ := 3 * gN x * gM x + e * (gN x + 1)
private def cell (x : List Bool) (v e : ℕ) : ℕ := 3 * (e * gN x + v)
private def rank (x : List Bool) (v e : ℕ) : ℕ := dummyRank (gE x (2 * e)) (gE x (2 * e + 1)) v

private def sFree (c : ℕ) : List Bool → List Bool := tripleItems (fun _ => 1)
  (fun x _ e => slot x e + 2) (fun x _ e => slot x e + c) (fun x _ e => slot x e + gN x)
private def sPass (c : ℕ) : List Bool → List Bool := tripleItems gN
  (fun x v e => cell x v e + c) (fun x v e => cell x v e + c) (fun x v e => slot x e + v)
private def sAbsorb (c : ℕ) : List Bool → List Bool := tripleItems gN
  (fun x v e => cell x v e + c)
  (fun x v e => cell x v (if e + 1 = gM x then 0 else e + 1) + c) (fun x v e => cell x v e + c)
private def sPort (c : ℕ) : List Bool → List Bool := tripleItems gN
  (fun x v e => if v = gE x (2 * e) then slot x e
    else if v = gE x (2 * e + 1) then slot x e + 1 else slot x e + 3 + rank x v e)
  (fun x v e => if v = gE x (2 * e) then slot x e + c
    else if v = gE x (2 * e + 1) then slot x e + c else slot x e + 3 + rank x v e)
  (fun x v e => cell x v e + c)

-- The item stream of the graph's packing instance, and its sizes `p` and `B` in unary.
private def sItems (x : List Bool) : List Bool :=
  coordItems (fun q j d => binVal q 1 0 0 j d) 2 1 x ++
    coordItems (fun q j d => binVal q 4 0 j 0 d) 2 1 x ++
    coordItems (fun q j d => binVal q 16 j 0 0 d) 0 2 x ++
    ((sFree 0 x ++ sFree 1 x ++ sFree 2 x) ++ (sPass 0 x ++ sPass 1 x ++ sPass 2 x) ++
      (sAbsorb 0 x ++ sAbsorb 1 x ++ sAbsorb 2 x) ++ (sPort 0 x ++ sPort 1 x ++ sPort 2 x))
private def uP (x : List Bool) : List Bool := List.replicate ((9 * gN x + 3) * gM x) true
private def uB (x : List Bool) : List Bool := List.replicate (binTarget (gQ x)) true

private theorem poly_uP : IsPolyTime uP := by
  have hid : IsPolyTime (fun x : List Bool => x) := polyDecode polyEncode
  exact polyOnes ((((PolyCount.const 9).mul (count_gN hid)).add (PolyCount.const 3)).mul
    (count_gM hid))

private theorem poly_uB : IsPolyTime uB := by
  have hq := count_gQ (polyDecode polyEncode)
  have hj := count_sub hq (PolyCount.const 1)
  exact polyOnes (count_binVal hq (PolyCount.const 85) hj hj hj 5)

private theorem isPolyTime_sItems : IsPolyTime sItems := by
  have h0 := PolyCount.const 0
  have hx := polyAfterFrame.comp polyAfterFrame
  have hv := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have he := PolyCount.length polyFirstFrame
  have hn := count_gN hx
  have hm := count_gM hx
  have hrow := count_gN (polyDecode polyEncode)
  have he1 := he.add (PolyCount.const 1)
  have hslot : CellCount fun x _ e => slot x e :=
    (((PolyCount.const 3).mul hn).mul hm).add (he.mul (hn.add (PolyCount.const 1)))
  have hcell : CellCount cell := (PolyCount.const 3).mul ((he.mul hn).add hv)
  have hnext : CellCount fun x v e => cell x v (if e + 1 = gM x then 0 else e + 1) :=
    (PolyCount.const 3).mul (((count_ite (PolyCount.eq he1 hm) h0 he1).mul hn).add hv)
  have hu := count_gE hx ((PolyCount.const 2).mul he)
  have hw := count_gE hx (((PolyCount.const 2).mul he).add (PolyCount.const 1))
  have hbelow {a : List Bool → ℕ} (ha : PolyCount a) :=
    count_ite (PolyCount.le (ha.add (PolyCount.const 1)) hv) (PolyCount.const 1) h0
  have hrank : CellCount fun x v e => slot x e + 3 + rank x v e :=
    (hslot.add (PolyCount.const 3)).add (count_sub (count_sub hv (hbelow hu)) (hbelow hw))
  have hfree (c : ℕ) : IsPolyTime (sFree c) := poly_tripleItems (PolyCount.const 1)
    (hslot.add (PolyCount.const 2)) (hslot.add (PolyCount.const c)) (hslot.add hn)
  have hpass (c : ℕ) : IsPolyTime (sPass c) := poly_tripleItems hrow
    (hcell.add (PolyCount.const c)) (hcell.add (PolyCount.const c)) (hslot.add hv)
  have habsorb (c : ℕ) : IsPolyTime (sAbsorb c) := poly_tripleItems hrow
    (hcell.add (PolyCount.const c)) (hnext.add (PolyCount.const c))
    (hcell.add (PolyCount.const c))
  have hport (c : ℕ) : IsPolyTime (sPort c) := poly_tripleItems hrow
    (count_ite (PolyCount.eq hv hu) hslot
      (count_ite (PolyCount.eq hv hw) (hslot.add (PolyCount.const 1)) hrank))
    (count_ite (PolyCount.eq hv hu) (hslot.add (PolyCount.const c))
      (count_ite (PolyCount.eq hv hw) (hslot.add (PolyCount.const c)) hrank))
    (hcell.add (PolyCount.const c))
  have three {f : ℕ → List Bool → List Bool} (hf : ∀ c, IsPolyTime (f c)) :=
    polyAppend (polyAppend (hf 0) (hf 1)) (hf 2)
  exact polyAppend (polyAppend (polyAppend
    (poly_coordItems 2 1 fun d hq hj => count_binVal hq (PolyCount.const 1) h0 h0 hj d)
    (poly_coordItems 2 1 fun d hq hj => count_binVal hq (PolyCount.const 4) h0 hj h0 d))
    (poly_coordItems 0 2 fun d hq hj => count_binVal hq (PolyCount.const 16) hj h0 h0 d))
    (polyAppend (polyAppend (polyAppend (three hfree) (three hpass)) (three habsorb))
      (three hport))

private theorem stream_facts (n : ℕ) (es : List (ℕ × ℕ)) :
    sItems (encodeE n es) = itemsStream (colorItems n es) ∧
      (uP (encodeE n es)).length = (9 * n + 3) * es.length ∧
      (uB (encodeE n es)).length = binTarget ((4 * n + 1) * es.length) := by
  obtain ⟨hn, hm, hE⟩ := read_graph n es
  generalize encodeE n es = x at hn hm hE ⊢
  have hq : gQ x = (4 * n + 1) * es.length := by rw [gQ, hn, hm]
  have hcut : gCut x = 3 * n * es.length := by rw [gCut, hn, hm]
  refine ⟨?_, by simp [uP, hn, hm], by simp [uB, hq]⟩
  have hfree (c : ℕ) :
      sFree c x = itemsStream (tItems (gQ x) (freeTriples n es.length c)) := by
    rw [sFree, tripleItems_eq _ _ _ _ x (fun _ e => _) fun _ _ _ => rfl]
    simp [freeTriples, slot, hn, hm]
  have hpass (c : ℕ) :
      sPass c x = itemsStream (tItems (gQ x) (passTriples n es.length c)) := by
    rw [sPass, tripleItems_eq _ _ _ _ x (fun v e => _) fun _ _ _ => rfl]
    simp only [passTriples, slot, cell, hn, hm]
  have habsorb (c : ℕ) :
      sAbsorb c x = itemsStream (tItems (gQ x) (absorbTriples n es.length c)) := by
    rw [sAbsorb, tripleItems_eq _ _ _ _ x (fun v e => (3 * (e * n + v) + c,
      3 * (((e + 1) % es.length) * n + v) + c, 3 * (e * n + v) + c)), hn, hm]
    · rfl
    · intro v e he
      rw [hm] at he
      have hmod : (e + 1) % es.length = if e + 1 = es.length then 0 else e + 1 := by
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      simp only [cell, hn, hm, hmod]
  have hport (c : ℕ) :
      sPort c x = itemsStream (tItems (gQ x) (portTriples n es c)) := by
    rw [sPort, tripleItems_eq _ _ _ _ x (fun v e =>
      let uv := es.getD e (0, 0)
      if v = uv.1 then (3 * n * es.length + e * (n + 1), 3 * n * es.length + e * (n + 1) + c,
        3 * (e * n + v) + c)
      else if v = uv.2 then (3 * n * es.length + e * (n + 1) + 1,
        3 * n * es.length + e * (n + 1) + c, 3 * (e * n + v) + c)
      else (3 * n * es.length + e * (n + 1) + 3 + dummyRank uv.1 uv.2 v,
        3 * n * es.length + e * (n + 1) + 3 + dummyRank uv.1 uv.2 v, 3 * (e * n + v) + c)), hn, hm]
    · rfl
    · intro v e _
      simp only [slot, cell, rank, hn, hm, (hE e).1, (hE e).2]
      split_ifs <;> rfl
  simp only [sItems, coordItems_eq, hfree, hpass, habsorb, hport, ← itemsStream_append]
  simp only [tItems, ← List.map_append]
  rw [hq, hcut]
  rfl

/-! ### The unary sizes of the scheduling instance -/

private def itemU (x : List Bool) (i : ℕ) : List Bool := itemAt (sItems x) i

private theorem itemU_eq (x : List Bool) (as : List ℕ) (hx : sItems x = itemsStream as) (i : ℕ) :
    itemU x i = List.replicate (as.getD i 0) true := by
  rw [itemU, hx, itemAt_stream]

private theorem poly_itemU : IsPolyTime (fun s => itemU (afterFrame s) (firstFrame s).length) :=
  polyItemAt (polyAfterFrame.comp isPolyTime_sItems) (PolyCount.length polyFirstFrame)

private def uSumA (x : List Bool) : List Bool := bitMap [true] [] (sItems x)
private def uLen (x : List Bool) : List Bool := bitMap [] [true] (sItems x)
private def uPad (x : List Bool) : List Bool :=
  List.replicate ((uP x).length * (uB x).length) true ++ uSumA x ++ [true]
private def uHalf (x : List Bool) : List Bool :=
  uSumA x ++ List.replicate ((uLen x).length * (uPad x).length) true ++ uP x
private def uWork (x : List Bool) : List Bool := List.replicate (2 * (uHalf x).length) true
private def uG (x : List Bool) : List Bool :=
  List.replicate (2 * ((uB x).length + 4 * (uPad x).length) + 2) true
private def uPG (x : List Bool) : List Bool :=
  List.replicate ((uP x).length * (uG x).length) true
private def uMin (x : List Bool) : List Bool :=
  (uWork x).drop ((uWork x).drop (uPG x).length).length
private def uSq2 (x : List Bool) : List Bool :=
  List.replicate ((uMin x).length * (uMin x).length / 2) true
private def uSub (x : List Bool) : List Bool :=
  List.replicate ((uG x).length * ((uP x).length * ((uP x).length + 1))) true
private def uKb (x : List Bool) : List Bool :=
  (uSq2 x ++ List.replicate (2 * (uP x).length) true).drop (uSub x).length

private theorem poly_uSumA : IsPolyTime uSumA := isPolyTime_sItems.comp (polyScan _ _ _)
private theorem poly_uLen : IsPolyTime uLen := isPolyTime_sItems.comp (polyScan _ _ _)
private theorem poly_uPad : IsPolyTime uPad :=
  polyAppend (polyAppend (polyUnaryMul poly_uP poly_uB) poly_uSumA) (polyConst [true])
private theorem poly_uHalf : IsPolyTime uHalf :=
  polyAppend (polyAppend poly_uSumA (polyUnaryMul poly_uLen poly_uPad)) poly_uP
private theorem poly_uWork : IsPolyTime uWork := polyScale 2 poly_uHalf
private theorem poly_uG : IsPolyTime uG := by
  have h := polyAppend (polyScale 2 (polyAppend poly_uB (polyScale 4 poly_uPad)))
    (polyConst [true, true])
  refine MetaMathlibExt.ComplexityTheory.PolyTime.of_eq h fun x => ?_
  simp only [uG, List.length_append, List.length_replicate, List.replicate_add]
  rfl
private theorem poly_uPG : IsPolyTime uPG := polyUnaryMul poly_uP poly_uG
private theorem poly_uMin : IsPolyTime uMin := polyDropU poly_uWork (polyDropU poly_uWork poly_uPG)
private theorem poly_uSq2 : IsPolyTime uSq2 := by
  have h := polyHalfU (polyUnaryMul poly_uMin poly_uMin)
  refine MetaMathlibExt.ComplexityTheory.PolyTime.of_eq h fun x => ?_
  simp only [uSq2, List.length_replicate]
private theorem poly_uSub : IsPolyTime uSub := by
  refine MetaMathlibExt.ComplexityTheory.PolyTime.of_eq
    (polyUnaryMul poly_uG (polyUnaryMul poly_uP (polyAppend poly_uP (polyConst [true]))))
    fun x => ?_
  simp only [uSub, List.length_replicate, List.length_append, List.length_singleton]
private theorem poly_uKb : IsPolyTime uKb :=
  polyDropU (polyAppend poly_uSq2 (polyScale 2 poly_uP)) poly_uSub

-- The encodings of the two kinds of task.
private def taskOne : List Bool := delimit (bitEncode ((1, 1) : ℕ × ℕ))
private def taskTwo : List Bool := delimit (bitEncode ((1, 2) : ℕ × ℕ))

private theorem bitEncode_altJob (top : Bool) (k : ℕ) :
    bitEncode (altJob top (2 * k)) =
      (List.replicate k (if top then taskOne ++ taskTwo else taskTwo ++ taskOne)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : altJob top (2 * (k + 1)) = altJob top (2 * k) ++
        [(1, if top then 1 else 2), (1, if top then 2 else 1)] := by
      simp only [altJob, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.range_succ,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
      cases top <;> simp [Nat.mul_mod_right, Nat.add_mod]
    rw [h, PolyTime.bitEncode_append, ih, List.replicate_succ', List.flatten_append]
    cases top <;> rfl

private def encJobsU (x : List Bool) : List Bool :=
  delimit ((List.replicate (uHalf x).length (taskOne ++ taskTwo)).flatten) ++
    ((List.replicate (uP x).length (delimit (taskTwo ++ taskOne))).flatten ++
      (List.range (uLen x).length).flatMap fun i =>
        delimit ((List.replicate ((itemU x i).length + (uPad x).length)
          (taskTwo ++ taskOne)).flatten))

private def encPairsU (x : List Bool) : List Bool :=
  delimit (delimit (encodeNat (uWork x).length) ++ encodeNat ((uKb x).length + 1)) ++
    ((List.range (uP x).length).flatMap (fun r => delimit (delimit
        (encodeNat ((r + 1) * (uG x).length)) ++ encodeNat ((uKb x).length + 1))) ++
      (List.range (uLen x).length).flatMap fun i => delimit (delimit
        (encodeNat ((itemU x i).length + (uPad x).length)) ++
          encodeNat (2 * ((itemU x i).length + (uPad x).length))))

private def encInst (x : List Bool) : List Bool :=
  delimit (delimit (encodeNat 2) ++ (delimit (encJobsU x) ++ encodeNat (uKb x).length)) ++
    encPairsU x

private def jobBody (s : List Bool) : List Bool :=
  delimit ((List.replicate ((itemU (afterFrame s) (firstFrame s).length).length +
    (uPad (afterFrame s)).length) (taskTwo ++ taskOne)).flatten)

private def sepPairBody (s : List Bool) : List Bool :=
  delimit (delimit (encodeNat (((firstFrame s).length + 1) * (uG (afterFrame s)).length)) ++
    encodeNat ((uKb (afterFrame s)).length + 1))

private def itemPairBody (s : List Bool) : List Bool :=
  delimit (delimit (encodeNat ((itemU (afterFrame s) (firstFrame s).length).length +
      (uPad (afterFrame s)).length)) ++
    encodeNat (2 * ((itemU (afterFrame s) (firstFrame s).length).length +
      (uPad (afterFrame s)).length)))

private theorem poly_itemSize : IsPolyTime (fun s =>
    itemU (afterFrame s) (firstFrame s).length ++ uPad (afterFrame s)) := by
  have h2 := polyAfterFrame.comp poly_uPad
  exact polyAppend poly_itemU h2

private theorem poly_jobBody : IsPolyTime jobBody := by
  have h := (polyRepeatBlock poly_itemSize (polyConst (taskTwo ++ taskOne))).comp polyDelimit
  refine MetaMathlibExt.ComplexityTheory.PolyTime.of_eq h fun s => ?_
  simp only [Function.comp_apply, List.length_append, jobBody]

private theorem poly_K1 : IsPolyTime (fun x => encodeNat ((uKb x).length + 1)) := by
  have h := (polyAppend poly_uKb (polyConst [true])).comp isPolyTime_unaryToBin
  refine MetaMathlibExt.ComplexityTheory.PolyTime.of_eq h fun x => ?_
  simp only [Function.comp_apply, List.length_append, List.length_singleton]

private theorem poly_sepPairBody : IsPolyTime sepPairBody := by
  have hG := polyAfterFrame.comp poly_uG
  have hK := polyAfterFrame.comp poly_K1
  have hm := (polyUnaryMul (polyAppend polyFirstFrame (polyConst [true])) hG).comp
    isPolyTime_unaryToBin
  have h := (polyPack hm hK).comp polyDelimit
  refine MetaMathlibExt.ComplexityTheory.PolyTime.of_eq h fun s => ?_
  simp only [Function.comp_apply, List.length_replicate, List.length_append,
    List.length_singleton, sepPairBody]

private theorem poly_itemPairBody : IsPolyTime itemPairBody := by
  have h1 := poly_itemSize.comp isPolyTime_unaryToBin
  have h2 := (polyScale 2 poly_itemSize).comp isPolyTime_unaryToBin
  have h := (polyPack h1 h2).comp polyDelimit
  refine MetaMathlibExt.ComplexityTheory.PolyTime.of_eq h fun s => ?_
  simp only [Function.comp_apply, List.length_replicate, List.length_append, itemPairBody]

private theorem poly_encJobsU : IsPolyTime encJobsU := by
  have h1 := (polyRepeatBlock poly_uHalf (polyConst (taskOne ++ taskTwo))).comp polyDelimit
  have h2 := polyRepeatBlock poly_uP (polyConst (delimit (taskTwo ++ taskOne)))
  have h3 := polyFlatMapRange (n := fun x => (uLen x).length) (f := fun x i =>
      delimit ((List.replicate ((itemU x i).length + (uPad x).length)
        (taskTwo ++ taskOne)).flatten)) (PolyCount.length poly_uLen)
    (MetaMathlibExt.ComplexityTheory.PolyTime.of_eq poly_jobBody fun s => rfl)
  have h := polyAppend h1 (polyAppend h2 h3)
  exact MetaMathlibExt.ComplexityTheory.PolyTime.of_eq h fun x => by
    simp only [encJobsU, Function.comp_apply]

private theorem poly_encPairsU : IsPolyTime encPairsU := by
  have h0 := poly_uWork.comp isPolyTime_unaryToBin
  have h1 := (polyPack h0 poly_K1).comp polyDelimit
  have h2 := polyFlatMapRange (n := fun x => (uP x).length) (f := fun x r => delimit (delimit
        (encodeNat ((r + 1) * (uG x).length)) ++ encodeNat ((uKb x).length + 1)))
      (PolyCount.length poly_uP)
    (MetaMathlibExt.ComplexityTheory.PolyTime.of_eq poly_sepPairBody fun s => rfl)
  have h3 := polyFlatMapRange (n := fun x => (uLen x).length) (f := fun x i => delimit (delimit
        (encodeNat ((itemU x i).length + (uPad x).length)) ++
          encodeNat (2 * ((itemU x i).length + (uPad x).length))))
      (PolyCount.length poly_uLen)
    (MetaMathlibExt.ComplexityTheory.PolyTime.of_eq poly_itemPairBody fun s => rfl)
  have h := polyAppend h1 (polyAppend h2 h3)
  exact MetaMathlibExt.ComplexityTheory.PolyTime.of_eq h fun x => by
    simp only [encPairsU, Function.comp_apply]

private theorem poly_encInst : IsPolyTime encInst := by
  have h1 := poly_uKb.comp isPolyTime_unaryToBin
  have h2 := polyPack poly_encJobsU h1
  have h3 := polyPack (polyConst (encodeNat 2)) h2
  have h := polyPack h3 poly_encPairsU
  exact MetaMathlibExt.ComplexityTheory.PolyTime.of_eq h fun x => by
    simp only [encInst, Function.comp_apply]

private theorem flatMap_range_getD {β : Type} (h : ℕ → List β) (as : List ℕ) :
    (List.range as.length).flatMap (fun i => h (as.getD i 0)) = (as.map h).flatten := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.flatten_cons]
    rw [ih]

private theorem bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = (l.map fun a => delimit (bitEncode a)).flatten := by
  change ((l.map bitEncode).map delimit).flatten = _
  rw [List.map_map]
  rfl

private theorem bitEncode_sep : bitEncode (altJob false 2) = taskTwo ++ taskOne := by
  simpa using bitEncode_altJob false 1

private theorem encInst_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    encInst (encodeE n es) = bitEncode (graphInst n es) := by
  obtain ⟨hS, hP, hB⟩ := stream_facts n es
  rw [← length_colorTriples] at hP
  have hSum : (uSumA (encodeE n es)).length = (colorItems n es).sum := by
    simp only [uSumA, hS, length_bitMap_units]
  have hLen : (uLen (encodeE n es)).length = (colorItems n es).length := by
    simp only [uLen, hS, length_bitMap_ends]
  generalize hx : encodeE n es = x at hS hP hB hSum hLen ⊢
  generalize hp : (colorTriples n es).length = p at hP
  generalize hBdef : binTarget ((4 * n + 1) * es.length) = B at hB
  have hgi : graphInst n es = inst p B (colorItems n es) := by
    rw [graphInst, hp, hBdef]
  rw [hgi]
  generalize colorItems n es = as at hS hSum hLen ⊢
  have hPad : (uPad x).length = pad p B as := by
    simp only [uPad, List.length_append, List.length_replicate, List.length_singleton, hP, hB,
      hSum, pad]
  have hHalf : (uHalf x).length = as.sum + as.length * pad p B as + p := by
    simp only [uHalf, List.length_append, List.length_replicate, hSum, hLen, hPad, hP]
  have hWork : (uWork x).length = work p B as := by
    simp only [uWork, List.length_replicate, hHalf, work]
    ring
  have hG : (uG x).length = period p B as := by
    simp only [uG, List.length_replicate, hB, hPad, period]
  have hPG : (uPG x).length = p * period p B as := by
    simp only [uPG, List.length_replicate, hP, hG]
  have hMin : (uMin x).length = min (work p B as) (p * period p B as) := by
    simp only [uMin, List.length_drop, hWork, hPG]
    omega
  have hKb : (uKb x).length = bound p B as := by
    simp only [uKb, List.length_drop, List.length_append, List.length_replicate, uSq2, uSub,
      hMin, hG, hP, bound]
  have hItem := itemU_eq x as hS
  have hJobs : encJobsU x = bitEncode (jobsOf p B as) := by
    simp only [encJobsU, hHalf, hP, hLen, hItem, hPad, List.length_replicate]
    rw [flatMap_range_getD (fun a => delimit ((List.replicate (a + pad p B as)
      (taskTwo ++ taskOne)).flatten)) as]
    have hw : work p B as = 2 * (as.sum + as.length * pad p B as + p) := by
      unfold work
      ring
    rw [jobsOf, bitEncode_list, List.map_cons, List.flatten_cons, List.map_append,
      List.flatten_append, List.map_replicate, List.map_map, hw, bitEncode_altJob, bitEncode_sep]
    simp only [↓reduceIte, Function.comp_def, bitEncode_altJob, Bool.false_eq_true]
  have hPairs : encPairsU x = bitEncode (pairsOf p B as) := by
    simp only [encPairsU, hWork, hKb, hP, hG, hLen, hItem, hPad, List.length_replicate]
    rw [flatMap_range_getD (fun a => delimit (delimit (encodeNat (a + pad p B as)) ++
      encodeNat (2 * (a + pad p B as)))) as]
    rw [pairsOf, bitEncode_list, List.map_cons, List.flatten_cons, List.map_append,
      List.flatten_append, List.map_map, List.map_map]
    rfl
  simp only [encInst, hJobs, hPairs, hKb]
  change _ = bitEncode (((2, jobsOf p B as, bound p B as), pairsOf p B as) :
    UnitJobShopWeightedTardinessInstance)
  rw [MetaMathlibExt.ComplexityTheory.PolyTime.bitEncode_pair,
    MetaMathlibExt.ComplexityTheory.PolyTime.bitEncode_pair,
    MetaMathlibExt.ComplexityTheory.PolyTime.bitEncode_pair, BinaryNatEncoding.bitEncode_nat,
    BinaryNatEncoding.bitEncode_nat]

end Encoder

private theorem colorable_iff_exactFourBin (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hm : 1 ≤ es.length) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph n es).Colorable 3 ↔ ExactFourBin (colorTriples n es).length
      (binTarget ((4 * n + 1) * es.length)) (colorItems n es) := by
  have hq : 1 ≤ (4 * n + 1) * es.length := Nat.mul_pos (by omega) (by omega)
  have hmult := colorTriples_mults n es hn hm hes
  rw [colorable_iff_threeDM n es hn hm hes]
  exact threeDM_iff_exactFourBin _ (3 * n * es.length) _ hq (colorTriples_bounds n es hn hm hes)
    hmult.1 hmult.2.1 hmult.2.2

private theorem colorItems_ne_nil (n : ℕ) (es : List (ℕ × ℕ)) (hm : 1 ≤ es.length) :
    colorItems n es ≠ [] := by
  have hq : 0 < (4 * n + 1) * es.length := Nat.mul_pos (by omega) (by omega)
  have hx : xItems ((4 * n + 1) * es.length) (3 * n * es.length) ≠ [] := by
    intro h
    have h0 := List.flatMap_eq_nil_iff.mp h 0 (List.mem_range.mpr hq)
    split_ifs at h0
  intro h
  apply hx
  simp only [colorItems, fourBinItems, List.append_eq_nil_iff] at h
  exact h.1.1.1

private theorem one_le_length_colorTriples (n : ℕ) (es : List (ℕ × ℕ)) (hm : 1 ≤ es.length) :
    1 ≤ (colorTriples n es).length := by
  rw [length_colorTriples]
  exact Nat.mul_pos (by omega) hm

private theorem encoder : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ n es, 3 ≤ n → 1 ≤ es.length → (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      f (encodeE n es) = bitEncode (graphInst n es) :=
  ⟨encInst, poly_encInst, fun n es _ _ _ => encInst_encodeE n es⟩

/-- **SAT reduces to J2|p_ij=1|Σw_jT_j.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998). -/
public theorem satDec_polyManyOneRed_unitJobShopWeightedTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitJobShopWeightedTardinessDec := by
  obtain ⟨f, hf, hfe⟩ := encoder
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  open MPMParallelTwoMachinesUnitChainsWeightedCompletion Internal in
  obtain ⟨n, es, hred, hn, hm, he⟩ := reduceCol_good x
  have hp := one_le_length_colorTriples n es hm
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hred, hfe n es hn hm he,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [unitJobShopWeightedTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [colorable_iff_exactFourBin n es hn hm he]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨inst_wellFormed _ _ _ hp, feasible_of_exactFourBin _ _ _ hp h⟩
  · rintro ⟨_, h⟩
    exact ⟨fun e h' => ⟨(he e h').1, (he e h').2.1⟩,
      exactFourBin_of_feasible _ _ _ hp (colorItems_ne_nil n es hm) h⟩

end MetaMathlibExt.Complexity.NPComplete.UnitJobShopWeightedTardiness
