/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O3UnitChainsLateJobsDefs
public import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobsDefs

import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to three-machine unit open shop with chains and late jobs

The reductions `satDec_polyManyOneRed_o3UnitChainsLateJobs` and
`satDec_polyManyOneRed_o3UnitChainsNoWaitLateJobs` compose Karp's SAT-to-clique and
clique-to-independent-set maps with the same scheduling construction.

The reduction gives each vertex a chain of jobs with one checkpoint for each edge and one
initial checkpoint. Capacity before the last checkpoint bounds the number of chains that
can meet any checkpoint. Each edge deadline can accommodate at most one endpoint among the
chains meeting their checkpoints. In the other direction, an independent set determines batches
of up to three jobs, with cyclic machine orders inside each batch. Each job runs for three
consecutive time units, so this schedule also works when waiting is forbidden.

For NP membership in the no-wait case, rank the occupied time slots to bound all starts by
`3n` for `n` jobs. Job starts and operation times then form a polynomial-size certificate:
check the windows, machine and job conflicts, chain precedences and number of late jobs in
polynomial time, as proved in `O3UnitChainsNoWaitLateJobsMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsLateJobs

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed ChainsWellFormed)
open O3UnitChainsNoWaitLateJobs (O3UnitChainsNoWaitLateJobsFeasible)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private abbrev Edges := List (ℕ × ℕ)

private def initialLength (k m : ℕ) : ℕ := 3 * (2 * (k * m) + 2)

private def width (k m : ℕ) : ℕ := initialLength k m + 6 * m

private def endpoint (es : Edges) (r v : ℕ) : ℕ :=
  if ∃ e ∈ (es.drop r).take 1, v = e.1 ∨ v = e.2 then 3 else 0

private theorem endpoint_get (es : Edges) (r : Fin es.length) (v : ℕ) :
    endpoint es r v = if v = (es.get r).1 ∨ v = (es.get r).2 then 3 else 0 := by
  unfold endpoint
  have key (l : Edges) (i : ℕ) (hi : i < l.length) :
      (l.drop i).take 1 = [l[i]] := by
    induction l generalizing i with
    | nil => simp at hi
    | cons a l ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (by simpa using hi)
  have h := key es r.val r.isLt
  simp [h]

private theorem endpoint_cases (es : Edges) (r v : ℕ) :
    endpoint es r v = 0 ∨ endpoint es r v = 3 := by
  unfold endpoint
  split <;> simp

private def boundary (k : ℕ) (es : Edges) (v r : ℕ) : ℕ :=
  if r = 0 then initialLength k es.length else
    initialLength k es.length + 6 * (r - 1) + 3 + endpoint es (r - 1) v

private def checkpointDue (k m r : ℕ) : ℕ :=
  if r = 0 then k * initialLength k m else k * (initialLength k m + 6 * (r - 1) + 3) + 3

private theorem boundary_pos (k : ℕ) (es : Edges) (v r : ℕ) :
    0 < boundary k es v r := by
  simp only [boundary, initialLength]
  split <;> omega

private theorem boundary_le (k : ℕ) (es : Edges) (v r : ℕ) (hr : r ≤ es.length) :
    boundary k es v r ≤ width k es.length := by
  unfold boundary width
  rcases endpoint_cases es (r - 1) v with h | h <;> split <;> omega

private theorem boundary_strict (k : ℕ) (es : Edges) (v : ℕ) :
    StrictMono (boundary k es v) := by
  intro r s hrs
  have hr := endpoint_cases es (r - 1) v
  simp only [boundary]
  split <;> split <;> omega

private theorem checkpointDue_le (k m r : ℕ) (hk : 1 ≤ k) (hr : r ≤ m) :
    checkpointDue k m r ≤ k * width k m := by
  by_cases hz : r = 0
  · simp [checkpointDue, hz, width, Nat.mul_le_mul_left]
  · rw [checkpointDue, ite_eq_right hz, width]
    have h := Nat.mul_le_mul_left k (show initialLength k m + 6 * (r - 1) + 6 ≤
      initialLength k m + 6 * m by omega)
    rw [Nat.mul_add k _ 6] at h
    rw [Nat.mul_add k _ 3]
    omega

private theorem width_pos (k m : ℕ) : 0 < width k m := by
  simp [width, initialLength]

private def deadline (n k : ℕ) (es : Edges) (v j : ℕ) : ℕ :=
  let b := initialLength k es.length
  if j + 1 = b then checkpointDue k es.length 0
  else if b ≤ j ∧ (j - b) % 6 + 1 = 3 + endpoint es ((j - b) / 6) v then
    checkpointDue k es.length ((j - b) / 6 + 1)
  else k * width k es.length + 3 * (n * width k es.length)

private theorem deadline_checkpoint (n k : ℕ) (es : Edges) (v r : ℕ) :
    deadline n k es v (boundary k es v r - 1) = checkpointDue k es.length r := by
  by_cases hz : r = 0
  · have hp : 0 < initialLength k es.length := by simp [initialLength]
    simp [deadline, boundary, hz, Nat.sub_add_cancel hp]
  · have hh (e : ℕ) (he : e = 0 ∨ e = 3) :
        let j := initialLength k es.length + 6 * (r - 1) + 3 + e - 1
        (j - initialLength k es.length) / 6 = r - 1 ∧
          (j - initialLength k es.length) % 6 + 1 = 3 + e := by
      dsimp
      omega
    have he := endpoint_cases es (r - 1) v
    obtain ⟨hd, hm⟩ := hh _ he
    simp only [boundary, ite_eq_right hz, deadline]
    rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by rw [hd, hm]⟩, hd]
    congr 1
    omega

private theorem deadline_other (n k : ℕ) (es : Edges) (v j : ℕ)
    (hj : j < width k es.length)
    (h : ∀ r ≤ es.length, j + 1 ≠ boundary k es v r) :
    deadline n k es v j = k * width k es.length + 3 * (n * width k es.length) := by
  have h0 : j + 1 ≠ initialLength k es.length := by simpa [boundary] using h 0 (Nat.zero_le _)
  simp only [deadline, ite_eq_right h0]
  split
  · rename_i he
    obtain ⟨hb, hm⟩ := he
    have hr : (j - initialLength k es.length) / 6 + 1 ≤ es.length := by
      unfold width at hj
      omega
    exfalso
    apply h _ hr
    simp only [boundary, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    omega
  · rfl

private def chainArcs (n w : ℕ) : Edges :=
  ((List.range (n * w)).filter fun i => i % w + 1 < w).map fun i => (i, i + 1)

private theorem mem_chainArcs (n w x y : ℕ) :
    (x, y) ∈ chainArcs n w ↔ x < n * w ∧ x % w + 1 < w ∧ y = x + 1 := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := List.mem_map.mp h
    obtain ⟨hx, hy⟩ := Prod.mk.inj he
    subst a
    have ha' := List.mem_filter.mp ha
    exact ⟨List.mem_range.mp ha'.1, by simpa using ha'.2, hy.symm⟩
  · rintro ⟨hx, hr, rfl⟩
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_range.mpr hx, by simp [hr]⟩, rfl⟩

private def instanceOf (n k : ℕ) (es : Edges) : F3UnitChainsLateJobsInstance :=
  let w := width k es.length
  ((List.range (n * w)).map fun i => deadline n k es (i / w) (i % w),
    chainArcs n w, (n - k) * (es.length + 1))

private theorem instance_length (n k : ℕ) (es : Edges) :
    (instanceOf n k es).1.length = n * width k es.length := by simp [instanceOf]

private theorem instance_wellFormed (n k : ℕ) (es : Edges) :
    WellFormed (instanceOf n k es) := by
  let w := width k es.length
  change ChainsWellFormed _ (chainArcs n w)
  rw [instance_length]
  change ChainsWellFormed (n * w) (chainArcs n w)
  have increasing {x y : ℕ} (h : (x, y) ∈ chainArcs n w) : y = x + 1 :=
    (mem_chainArcs n w x y).1 h |>.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (List.nodup_range.filter _).map
    exact fun _ _ h => congrArg Prod.fst h
  · rintro ⟨x, y⟩ hy
    obtain ⟨hx, hr, rfl⟩ := (mem_chainArcs n w x y).1 hy
    have hd := Nat.mod_add_div x w
    have hq : x / w < n := by
      by_contra! hn
      have := Nat.mul_le_mul_left w hn
      rw [Nat.mul_comm w n] at this
      omega
    have hh := Nat.mul_le_mul_left w (show x / w + 1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm w n] at hh
    exact ⟨hx, by omega⟩
  · rintro ⟨x, y⟩ hx ⟨a, b⟩ ha hab
    obtain rfl : x = a := hab
    rw [increasing hx, increasing ha]
  · rintro ⟨x, y⟩ hx ⟨a, b⟩ ha hab
    have he : y = b := hab
    have hy := increasing hx
    have hb := increasing ha
    exact Prod.ext (by dsimp; omega) he
  · intro x h
    have hlt : ∀ {a b}, Relation.TransGen (fun i j => (i, j) ∈ chainArcs n w) a b → a < b := by
      intro a b hab
      induction hab with
      | single h => have := increasing h; omega
      | tail _ h ih => have := increasing h; omega
    exact (hlt h).false

private def job (n k : ℕ) (es : Edges) (v : Fin n) (j : Fin (width k es.length)) :
    Fin (instanceOf n k es).1.length :=
  ⟨width k es.length * v.val + j.val, by
    rw [instance_length]
    have h := Nat.mul_le_mul_left (width k es.length) (show v.val + 1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (width k es.length) n] at h
    omega⟩

private theorem job_val (n k : ℕ) (es : Edges) (v : Fin n) (j : Fin (width k es.length)) :
    ((job n k es v j : Fin (instanceOf n k es).1.length) : ℕ) =
      width k es.length * v.val + j.val := rfl

private theorem job_div (n k : ℕ) (es : Edges) (v : Fin n) (j : Fin (width k es.length)) :
    (job n k es v j).val / width k es.length = v.val := by
  rw [job_val, Nat.mul_add_div (width_pos k es.length),
    Nat.div_eq_of_lt j.isLt, Nat.add_zero]

private theorem job_mod (n k : ℕ) (es : Edges) (v : Fin n) (j : Fin (width k es.length)) :
    (job n k es v j).val % width k es.length = j.val := by
  rw [job_val, Nat.mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]

private theorem job_inj {n k : ℕ} {es : Edges} {v u : Fin n} {i j : Fin (width k es.length)}
    (h : job n k es v i = job n k es u j) : v = u ∧ i = j := by
  constructor <;> apply Fin.ext
  · rw [← job_div n k es v i, h, job_div]
  · rw [← job_mod n k es v i, h, job_mod]

private theorem job_surj {n k : ℕ} {es : Edges} (i : Fin (instanceOf n k es).1.length) :
    ∃ v j, job n k es v j = i := by
  have hi : i.val < n * width k es.length :=
    lt_of_lt_of_eq i.isLt (instance_length n k es)
  have hv : i.val / width k es.length < n := by
    rw [Nat.div_lt_iff_lt_mul (width_pos k es.length)]
    exact hi
  refine ⟨⟨_, hv⟩, ⟨_, Nat.mod_lt i.val (width_pos k es.length)⟩, Fin.ext ?_⟩
  exact (Nat.add_comm ..).trans (Nat.mod_add_div i.val _)

private theorem job_deadline {n k : ℕ} {es : Edges} (v : Fin n) (j : Fin (width k es.length)) :
    (instanceOf n k es).1.get (job n k es v j) = deadline n k es v j := by
  let w := width k es.length
  let f (i : ℕ) := deadline n k es (i / w) (i % w)
  have getDate (i : Fin (instanceOf n k es).1.length) :
      (instanceOf n k es).1.get i = f i.val := by
    have h : i.val < ((List.range (n * w)).map f).length := i.isLt
    change ((List.range (n * w)).map f)[i.val]'h = f i.val
    simp
  rw [getDate]
  unfold f w
  rw [job_div, job_mod]

private theorem job_arc {n k : ℕ} {es : Edges} {v u : Fin n}
    {i j : Fin (width k es.length)} :
    Prec (instanceOf n k es).2.1 (job n k es v i) (job n k es u j) ↔ v = u ∧ j.val = i.val + 1 := by
  change (_, _) ∈ chainArcs n (width k es.length) ↔ _
  rw [mem_chainArcs, job_mod]
  constructor
  · rintro ⟨_, hij, he⟩
    have hj : job n k es v ⟨i.val + 1, hij⟩ = job n k es u j := by
      apply Fin.ext
      simp only [job_val] at he ⊢
      omega
    exact ⟨(job_inj hj).1, (congrArg Fin.val (job_inj hj).2).symm⟩
  · rintro ⟨rfl, he⟩
    have hi : (job n k es v i).val < n * width k es.length :=
      lt_of_lt_of_eq (job n k es v i).isLt (instance_length n k es)
    exact ⟨hi, by omega, by simp [job_val, he, Nat.add_assoc]⟩

private abbrev Schedule (n k : ℕ) (es : Edges) :=
  Fin 3 → Fin (instanceOf n k es).1.length → ℕ

private def finish {n k : ℕ} {es : Edges} (σ : Schedule n k es)
    (i : Fin (instanceOf n k es).1.length) : ℕ :=
  completionTime (fun _ _ => 1) (fun j a => σ a j) i

private theorem finish_le {n k : ℕ} {es : Edges} {σ : Schedule n k es}
    {i : Fin (instanceOf n k es).1.length} {d : ℕ} :
    finish σ i ≤ d ↔ ∀ a, σ a i + 1 ≤ d := by
  simp [finish, completionTime, Finset.sup_le_iff]

private theorem start_mono {n k : ℕ} {es : Edges} {σ : Schedule n k es}
    (hs : IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ)
    (v : Fin n) (a : Fin 3) :
    Monotone (fun j => σ a (job n k es v j)) := by
  have key (b : ℕ) (hb : b < width k es.length) (i : Fin (width k es.length))
      (hi : i.val ≤ b) : σ a (job n k es v i) ≤ σ a (job n k es v ⟨b, hb⟩) := by
    induction b with
    | zero =>
      have h : i = ⟨0, hb⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
      rw [h]
    | succ b ih =>
      by_cases h : i.val = b + 1
      · rw [(Fin.ext h : i = ⟨b + 1, hb⟩)]
      · have hm := ih (by omega) (by omega)
        have hstep := hs.2.2 (job n k es v ⟨b, by omega⟩) (job n k es v ⟨b + 1, hb⟩)
          (job_arc.mpr ⟨rfl, rfl⟩) a a
        omega
  exact fun i j h => key j.val j.isLt i h

private def corner (n k : ℕ) (es : Edges) (v : Fin n) (r : Fin (es.length + 1)) :
    Fin (instanceOf n k es).1.length :=
  job n k es v ⟨boundary k es v r - 1, by
    have := boundary_le k es v r (by omega)
    have := boundary_pos k es v r
    omega⟩

private theorem corner_inj {n k : ℕ} {es : Edges} {v u : Fin n}
    {r s : Fin (es.length + 1)} (h : corner n k es v r = corner n k es u s) :
    v = u ∧ r = s := by
  have hj := job_inj h
  obtain rfl := hj.1
  have he := congrArg Fin.val hj.2
  change boundary k es v r - 1 = boundary k es v s - 1 at he
  apply And.intro rfl
  apply Fin.ext
  apply (boundary_strict k es v).injective
  have hr := boundary_pos k es v r
  have hs := boundary_pos k es v s
  omega

private theorem corner_due {n k : ℕ} {es : Edges} (v : Fin n) (r : Fin (es.length + 1)) :
    (instanceOf n k es).1.get (corner n k es v r) = checkpointDue k es.length r :=
  (job_deadline _ _).trans (deadline_checkpoint n k es v r)

private theorem prefixCapacity {n k : ℕ} {es : Edges} {σ : Schedule n k es}
    (hs : IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ)
    (S : Finset (Fin n)) (l : Fin n → ℕ) (D : ℕ)
    (hl : ∀ v ∈ S, l v ≤ width k es.length)
    (h : ∀ v ∈ S, ∀ j : Fin (width k es.length), j.val < l v → σ 0 (job n k es v j) < D) :
    (∑ v ∈ S, l v) ≤ D := by
  let A := S.sigma (fun v => Finset.range (l v))
  let f (p : Fin n × ℕ) :=
    if hp : p.2 < width k es.length then σ 0 (job n k es p.1 ⟨p.2, hp⟩) else 0
  have key (p : Σ _ : Fin n, ℕ) (hp : p ∈ A) :
      p.1 ∈ S ∧ p.2 < l p.1 ∧ p.2 < width k es.length := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sigma.mp hp
    have hh := Finset.mem_range.mp h₂
    exact ⟨h₁, hh, hh.trans_le (hl _ h₁)⟩
  have hc := Finset.card_le_card_of_injOn (s := A) (t := Finset.range D)
    (fun p => f (p.1, p.2)) (fun p hp => by
      obtain ⟨hv, hj, hw⟩ := key p hp
      simpa [f, hw] using h p.1 hv ⟨p.2, hw⟩ hj) (by
      rintro ⟨v, j⟩ hp ⟨u, i⟩ hq he
      have hj := (key _ hp).2.2
      have hi := (key _ hq).2.2
      simp only [f, dite_eq_left hj, dite_eq_left hi] at he
      obtain ⟨rfl, he⟩ := job_inj (hs.1 0 he)
      exact congrArg (Sigma.mk v) (congrArg Fin.val he))
  simpa [A, Finset.card_sigma] using hc

private theorem beforeCorner {n k : ℕ} {es : Edges} {σ : Schedule n k es}
    (hs : IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ)
    (v : Fin n) (r : Fin (es.length + 1)) (j : Fin (width k es.length))
    (hj : j.val < boundary k es v r)
    (hc : finish σ (corner n k es v r) ≤ checkpointDue k es.length r) :
    σ 0 (job n k es v j) < checkpointDue k es.length r := by
  have hw := boundary_le k es v r (by omega)
  have hle : j ≤ ⟨boundary k es v r - 1, by omega⟩ := by
    change j.val ≤ boundary k es v r - 1
    omega
  exact ((start_mono hs v 0 hle).trans_lt (Nat.lt_of_succ_le (finish_le.mp hc 0)))

private def Independent (es : Edges) {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, ∀ u ∈ S, ((v : ℕ), (u : ℕ)) ∉ es

private theorem independent_of_feasible {n k : ℕ} {es : Edges} (hk : 1 ≤ k) (hkn : k ≤ n)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hf : O3UnitChainsLateJobsFeasible (instanceOf n k es)) :
    ∃ S : Finset (Fin n), S.card = k ∧ Independent es S := by
  classical
  obtain ⟨σ, hs, hlate⟩ := hf
  let R := Fin (es.length + 1)
  let on (v : Fin n) (r : R) :=
    finish σ (corner n k es v r) ≤ checkpointDue k es.length r
  let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ r, on v r
  have hS : S.card ≤ k := by
    have hcap := prefixCapacity hs S (fun _ => initialLength k es.length) (k * width k es.length)
      (fun _ _ => Nat.le_add_right ..) (by
        intro v hv j hj
        obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hv).2
        have hb : initialLength k es.length ≤ boundary k es v r := by
          simpa [boundary] using (boundary_strict k es v).monotone (Nat.zero_le r.val)
        exact (beforeCorner hs v r j (hj.trans_le hb) hr).trans_le
          (checkpointDue_le k es.length r hk (by omega)))
    simp only [Finset.sum_const, nsmul_eq_mul] at hcap
    by_contra! h
    have hcard : k + 1 ≤ S.card := by omega
    have hl := (Nat.mul_le_mul_right (initialLength k es.length) hcard).trans hcap
    simp only [width, initialLength] at hl
    nlinarith
  let misses (r : R) := (Finset.univ : Finset (Fin n)).filter fun v => ¬ on v r
  have hcount (r : R) : (misses r).card = n - (Finset.univ.filter fun v => on v r).card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun v => on v r)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    dsimp [misses]
    omega
  have hsmall (r : R) : (Finset.univ.filter fun v => on v r).card ≤ S.card :=
    Finset.card_le_card fun v hv => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨r, (Finset.mem_filter.mp hv).2⟩⟩
  have hsum : (∑ r : R, (misses r).card) ≤ (n - k) * (es.length + 1) := by
    let A := Finset.univ.sigma misses
    have hc := Finset.card_le_card_of_injOn (s := A)
      (t := Finset.univ.filter fun i => (instanceOf n k es).1.get i < finish σ i)
      (fun (p : Σ _ : R, Fin n) => corner n k es p.2 p.1)
      (fun p hp => by
        have hp' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [corner_due]
          exact Nat.lt_of_not_ge hp'⟩)
      (by
        rintro ⟨r, v⟩ _ ⟨s, u⟩ _ h
        obtain ⟨rfl, rfl⟩ := corner_inj h
        rfl)
    rw [Finset.card_sigma] at hc
    exact hc.trans hlate
  have hfull (r : R) : (Finset.univ.filter fun v => on v r).card = k := by
    have hlower (s : R) : n - k ≤ (misses s).card := by
      rw [hcount]
      exact Nat.sub_le_sub_left ((hsmall s).trans hS) _
    apply le_antisymm ((hsmall r).trans hS)
    by_contra! h
    have hgt : n - k < (misses r).card := by rw [hcount]; omega
    have hs' := Finset.sum_lt_sum (s := (Finset.univ : Finset R))
      (fun s _ => hlower s) ⟨r, Finset.mem_univ _, hgt⟩
    apply (not_lt_of_ge hsum)
    simpa [R, Nat.mul_comm] using hs'
  have hcard : S.card = k := by
    have h := hsmall (0 : R)
    rw [hfull] at h
    omega
  have hon (v : Fin n) (hv : v ∈ S) (r : R) : on v r := by
    have eq : Finset.univ.filter (fun v => on v r) = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, (Finset.mem_filter.mp hu).2⟩⟩
      · rw [hfull, hcard]
    rw [← eq] at hv
    exact (Finset.mem_filter.mp hv).2
  refine ⟨S, hcard, ?_⟩
  intro v hv u hu huv
  obtain ⟨q, hq⟩ := List.mem_iff_get.mp huv
  let r : R := q.succ
  let b := initialLength k es.length + 6 * q.val + 3
  have hr (x : Fin n) : boundary k es x r = b + endpoint es q x := by
    simp [boundary, r, b]
  have hcap := prefixCapacity hs S (fun x => boundary k es x r)
    (checkpointDue k es.length r) (fun x _ => boundary_le k es x r (by omega))
    (fun x hx j hj => beforeCorner hs x r j hj (hon x hx r))
  have hvu : v ≠ u := by
    have he' := (he _ huv).1
    exact fun eq => (ne_of_lt he') (congrArg Fin.val eq)
  have hsum' : b * k + 6 ≤ ∑ x ∈ S, boundary k es x r := by
    have hbnd (x : Fin n) : (if x = v then 3 else 0) + (if x = u then 3 else 0) ≤
        endpoint es q x := by
      rw [endpoint_get, hq]
      simp only [Fin.val_inj]
      by_cases h₁ : x = v <;> by_cases h₂ : x = u <;> simp_all
    simp_rw [hr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_id]
    rw [Nat.mul_comm b k]
    apply Nat.add_le_add_left
    simpa [Finset.sum_add_distrib, Finset.sum_ite_eq', hv, hu] using
      (Finset.sum_le_sum (s := S) fun x _ => hbnd x)
  have hd : checkpointDue k es.length r = k * b + 3 := by
    simp [checkpointDue, r, b]
  rw [hd, Nat.mul_comm k b] at hcap
  omega

-- A batch has three lanes. Rotating the machines by the lane gives each job its three operations.
private structure Placement (k : ℕ) (len : Fin k → ℕ) (batches : ℕ) where
  slot : Fin k → ℕ → ℕ × Fin 3
  bound : ∀ v j, j < len v → (slot v j).1 < batches
  ordered : ∀ v {j j'}, j < j' → j' < len v → (slot v j).1 < (slot v j').1
  unique : ∀ {v u j i}, j < len v → i < len u → slot v j = slot u i → v = u ∧ j = i

-- Split the linear run across batch rows and visit its residues in increasing order.
private def scatter (b a d j : ℕ) : ℕ :=
  let t := min d (b - a % b)
  a + if j < d - t then t + j else j - (d - t)

private theorem scatter_range {b a d j : ℕ} (hj : j < d) :
    a ≤ scatter b a d j ∧ scatter b a d j < a + d := by
  have ht : min d (b - a % b) ≤ d := min_le_left _ _
  dsimp only [scatter]
  split <;> omega

private theorem scatter_mod {b a d j : ℕ} (hb : 0 < b) (hd : d ≤ b) (hj : j < d) :
    (scatter b a d j) % b =
      if j < d - min d (b - a % b) then j else a % b + (j - (d - min d (b - a % b))) := by
  let t := min d (b - a % b)
  have ha := Nat.mod_lt a hb
  have ht : t ≤ d := min_le_left _ _
  have ht' : t ≤ b - a % b := min_le_right _ _
  change (a + if j < d - t then t + j else j - (d - t)) % b = _
  by_cases h : j < d - t
  · have he : t = b - a % b := by
      have h' : b - a % b ≤ d := by
        by_contra! hc
        have : t = d := min_eq_left hc.le
        omega
      exact min_eq_right h'
    rw [ite_eq_left h, ite_eq_left h, ← Nat.mod_add_mod,
      show a % b + (t + j) = j + b by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (hj.trans_le hd)]
  · rw [ite_eq_right h, ite_eq_right h, ← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem scatter_strict {b a d j i : ℕ} (hb : 0 < b) (hd : d ≤ b)
    (hji : j < i) (hi : i < d) :
    scatter b a d j % b < scatter b a d i % b := by
  rw [scatter_mod hb hd (hji.trans hi), scatter_mod hb hd hi]
  have ht : d - min d (b - a % b) ≤ a % b := by
    rcases le_total d (b - a % b) with h | h
    · simp [min_eq_left h]
    · rw [min_eq_right h]
      omega
  split <;> split <;> omega

private theorem placement {k b : ℕ} (hb : 0 < b) (d : Fin k → ℕ) (hd : ∀ v, d v ≤ b)
    (hs : (∑ v, d v) ≤ 3 * b) : Nonempty (Placement k d b) := by
  let f (v : ℕ) := if h : v < k then d ⟨v, h⟩ else 0
  let a (v : ℕ) := ∑ i ∈ Finset.range v, f i
  have ha {v u : ℕ} (h : v ≤ u) : a v ≤ a u :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hnext (v : Fin k) : a (v.val + 1) = a v + d v := by
    simp [a, Finset.sum_range_succ, f, v.isLt]
  have hall : a k = ∑ v, d v := by
    dsimp only [a]
    rw [← Fin.sum_univ_eq_sum_range f k]
    simp [f]
  have hlt (v : Fin k) (j : ℕ) (hj : j < d v) :
      scatter b (a v) (d v) j < 3 * b := by
    exact (scatter_range hj).2.trans_le ((hnext v).symm ▸
      (ha (show v.val + 1 ≤ k by omega)).trans (hall.symm ▸ hs))
  let index (v : Fin k) (j : ℕ) := scatter b (a v) (d v) j
  let slot (v : Fin k) (j : ℕ) : ℕ × Fin 3 :=
    (index v j % b, ⟨index v j / b % 3, Nat.mod_lt _ (by decide)⟩)
  refine ⟨⟨slot, fun _ _ _ => Nat.mod_lt _ hb, ?_, ?_⟩⟩
  · intro v j j' hj hj'
    exact scatter_strict hb (hd v) hj hj'
  · intro v u j i hj hi he
    have hv : index v j / b < 3 := (Nat.div_lt_iff_lt_mul hb).mpr (hlt _ _ hj)
    have hu : index u i / b < 3 := (Nat.div_lt_iff_lt_mul hb).mpr (hlt _ _ hi)
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg (fun p : ℕ × Fin 3 => p.2.val) he
    change index v j % b = index u i % b at h₁
    change index v j / b % 3 = index u i / b % 3 at h₂
    rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hu] at h₂
    have heq : index v j = index u i := by
      rw [← Nat.mod_add_div (index v j) b, ← Nat.mod_add_div (index u i) b, h₁, h₂]
    have hr (x y : Fin k) (hx : x < y) (s t : ℕ) (hs : s < d x) (ht : t < d y) :
        index x s < index y t := by
      have hxy := ha (show x.val + 1 ≤ y.val by exact hx)
      rw [hnext] at hxy
      exact (scatter_range hs).2.trans_le (hxy.trans (scatter_range ht).1)
    have huv : v = u := by
      rcases lt_trichotomy v u with h | h | h
      · exact False.elim ((hr v u h j i hj hi).ne heq)
      · exact h
      · exact False.elim ((hr u v h i j hi hj).ne heq.symm)
    subst u
    refine ⟨rfl, le_antisymm ?_ ?_⟩
    · by_contra! h
      exact (scatter_strict hb (hd v) h hj).ne h₁.symm
    · by_contra! h
      exact (scatter_strict hb (hd v) h hi).ne h₁

private def Placement.append {k x y : ℕ} {a b c : Fin k → ℕ}
    (p : Placement k a x) (q : Placement k b y) (h : ∀ v, a v + b v = c v) :
    Placement k c (x + y) where
  slot v j := if j < a v then p.slot v j
    else ((q.slot v (j - a v)).1 + x, (q.slot v (j - a v)).2)
  bound v j hj := by
    split
    · rename_i hp
      have := p.bound v j hp
      omega
    · rename_i hn
      have := q.bound v (j - a v) (by have := h v; omega)
      omega
  ordered v j i hji hi := by
    split <;> split <;> rename_i hj' hi'
    · exact p.ordered v hji hi'
    · have := p.bound v j hj'
      omega
    · omega
    · have := q.ordered v (show j - a v < i - a v by omega) (by have := h v; omega)
      omega
  unique := by
    intro v u j i hj hi he
    split at he <;> split at he <;> rename_i hj' hi'
    · exact p.unique hj' hi' he
    · have := p.bound v j hj'
      have := congrArg Prod.fst he
      dsimp at this
      omega
    · have := p.bound u i hi'
      have := congrArg Prod.fst he
      dsimp at this
      omega
    · have hq := q.unique (v := v) (u := u) (j := j - a v) (i := i - a u)
        (by have := h v; omega) (by have := h u; omega)
        (Prod.ext (Nat.add_right_cancel (Prod.mk.inj he).1) (Prod.mk.inj he).2)
      obtain ⟨rfl, hq⟩ := hq
      exact ⟨rfl, by omega⟩

private def Placement.changeBatches {k x y : ℕ} {a : Fin k → ℕ}
    (p : Placement k a x) (h : x = y) : Placement k a y where
  slot := p.slot
  bound v j hj := h ▸ p.bound v j hj
  ordered := p.ordered
  unique := p.unique

private def Placement.repeat {k m d b : ℕ} (p : Fin m → Placement k (fun _ => d) b)
    (hd : 0 < d) : Placement k (fun _ => d * m) (b * m) where
  slot v j := if h : j / d < m then
    let s := (p ⟨j / d, h⟩).slot v (j % d)
    (b * (j / d) + s.1, s.2)
    else (0, 0)
  bound v j hj := by
    have h : j / d < m := by apply (Nat.div_lt_iff_lt_mul hd).mpr; rwa [Nat.mul_comm]
    rw [dite_eq_left h]
    have hb := (p ⟨j / d, h⟩).bound v (j % d) (Nat.mod_lt _ hd)
    have hm := Nat.mul_le_mul_left b (show j / d + 1 ≤ m by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    dsimp only
    omega
  ordered v j i hji hi := by
    have hj' : j / d < m := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [Nat.mul_comm]
      omega
    have hi' : i / d < m := by apply (Nat.div_lt_iff_lt_mul hd).mpr; rwa [Nat.mul_comm]
    rw [dite_eq_left hj', dite_eq_left hi']
    rcases lt_or_eq_of_le (Nat.div_le_div_right hji.le : j / d ≤ i / d) with h | h
    · have hb := (p ⟨j / d, hj'⟩).bound v (j % d) (Nat.mod_lt _ hd)
      have hm := Nat.mul_le_mul_left b (show j / d + 1 ≤ i / d by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      dsimp
      omega
    · have hm : j % d < i % d := by
        have e₁ := Nat.mod_add_div j d
        have e₂ := Nat.mod_add_div i d
        rw [h] at e₁
        omega
      simp only [h, Nat.add_lt_add_iff_left]
      exact (p _).ordered v hm (Nat.mod_lt _ hd)
  unique := by
    intro v u j i hj hi he
    have hj' : j / d < m := by apply (Nat.div_lt_iff_lt_mul hd).mpr; rwa [Nat.mul_comm]
    have hi' : i / d < m := by apply (Nat.div_lt_iff_lt_mul hd).mpr; rwa [Nat.mul_comm]
    rw [dite_eq_left hj', dite_eq_left hi'] at he
    have h₁ := congrArg Prod.fst he
    dsimp at h₁
    have h₀ : j / d = i / d := by
      have step {r s : ℕ} (h : r < s) :
          b * r + b ≤ b * s := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left b (show r + 1 ≤ s by omega)
      have hv := (p ⟨j / d, hj'⟩).bound v (j % d) (Nat.mod_lt _ hd)
      have hu := (p ⟨i / d, hi'⟩).bound u (i % d) (Nat.mod_lt _ hd)
      rcases lt_trichotomy (j / d) (i / d) with h | h | h
      · have := step h
        omega
      · exact h
      · have := step h
        omega
    simp only [h₀] at he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    obtain ⟨rfl, hm⟩ := (p _).unique (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)
      (Prod.ext (Nat.add_left_cancel he₁) he₂)
    refine ⟨rfl, ?_⟩
    rw [← Nat.mod_add_div j d, ← Nat.mod_add_div i d, hm, h₀]

private def stretch {k : ℕ} (c v : Fin k) : ℕ := if v = c then 3 else 0

private theorem phase {k : ℕ} (hk : 5 ≤ k) (c : Fin k) :
    ∃ p : Placement k (fun _ => 6) (2 * k),
      ∀ v j, j < 3 + stretch c v → (p.slot v j).1 < k + 1 := by
  let a (v : Fin k) := 3 + stretch c v
  let b (v : Fin k) := 3 - stretch c v
  have hab (v : Fin k) : a v + b v = 6 := by
    by_cases h : v = c <;> simp [a, b, stretch, h]
  have htotal : (∑ v : Fin k, stretch c v) = 3 := by
    simp [stretch, Finset.sum_ite_eq']
  have ha : (∑ v, a v) = 3 * (k + 1) := by
    simp only [a, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id, htotal]
    omega
  have hb : (∑ v, b v) ≤ 3 * (k - 1) := by
    have h : (∑ v, a v) + (∑ v, b v) = 6 * k := by
      simp [← Finset.sum_add_distrib, hab, Nat.mul_comm]
    omega
  obtain ⟨p⟩ := placement (b := k + 1) (by omega) a (fun v => by
    by_cases h : v = c <;> simp [a, stretch, h] <;> omega) ha.le
  obtain ⟨q⟩ := placement (b := k - 1) (by omega) b (fun v => by
    dsimp [b]
    omega) hb
  have h : (k + 1) + (k - 1) = 2 * k := by omega
  refine ⟨(p.append q hab).changeBatches h, ?_⟩
  intro v j hj
  change j < a v at hj
  simpa only [Placement.changeBatches, Placement.append, ite_eq_left hj] using p.bound v j hj

private theorem choosePivot {n k : ℕ} {es : Edges} {S : Finset (Fin n)}
    (hi : Independent es S) (e : Fin k ≃ ↥S) (hk : 0 < k) (r : Fin es.length) :
    ∃ c : Fin k, ∀ v, endpoint es r (e v).val ≤ stretch c v := by
  by_cases hex : ∃ c : Fin k, endpoint es r (e c).val = 3
  · obtain ⟨c, hc⟩ := hex
    refine ⟨c, fun v => ?_⟩
    by_cases hvc : v = c
    · simp [hvc, stretch, hc]
    · have hb : endpoint es r (e v).val = 0 := by
        rcases endpoint_cases es r (e v).val with h | h
        · exact h
        · exfalso
          have hne : (e v).val.val ≠ (e c).val.val := fun h =>
            hvc (e.injective (Subtype.ext (Fin.ext h)))
          have get (w : Fin k) (h : endpoint es r (e w).val = 3) :
              (e w).val.val = (es.get r).1 ∨ (e w).val.val = (es.get r).2 := by
            rw [endpoint_get] at h
            split at h <;> simp_all
          have hem : es.get r ∈ es := List.get_mem es r
          rcases get v h with hv | hv <;> rcases get c hc with hc | hc
          · exact hne (hv.trans hc.symm)
          · apply hi (e v).val (e v).property (e c).val (e c).property
            rw [hv, hc]
            exact hem
          · apply hi (e c).val (e c).property (e v).val (e v).property
            rw [hc, hv]
            exact hem
          · exact hne (hv.trans hc.symm)
      simp [hb]
  · refine ⟨⟨0, hk⟩, fun v => ?_⟩
    rcases endpoint_cases es r (e v).val with h | h
    · simp [h]
    · exact (hex ⟨v, h⟩).elim

private def batchCount (k m : ℕ) := k * (2 * (k * m) + 2) + 2 * k * m

private theorem batchCount_time (k m : ℕ) : 3 * batchCount k m = k * width k m := by
  unfold batchCount width initialLength
  ring

private theorem chosenPlacement {n k : ℕ} {es : Edges} {S : Finset (Fin n)}
    (hi : Independent es S) (e : Fin k ≃ ↥S) (hk : 5 ≤ k) :
    ∃ P : Placement k (fun _ => width k es.length) (batchCount k es.length),
      ∀ v (r : Fin (es.length + 1)),
        3 * ((P.slot v (boundary k es (e v).val r - 1)).1 + 1) ≤ checkpointDue k es.length r := by
  classical
  let m := es.length
  let C := k * (2 * (k * m) + 2)
  have hp : 0 < initialLength k m := by simp [initialLength]
  have hC : initialLength k m ≤ C := by
    dsimp [initialLength, C]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨initial⟩ := placement (b := C) (hp.trans_le hC) (fun _ : Fin k => initialLength k m)
    (fun _ => hC) (by
      apply le_of_eq
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
        C, initialLength]
      ring)
  choose pivot hpivot using fun r : Fin m => choosePivot hi e (by omega) r
  choose pieces hpieces using fun r : Fin m => phase hk (pivot r)
  let P := initial.append (Placement.repeat pieces (by decide)) (fun _ => rfl)
  refine ⟨P, fun v r => ?_⟩
  by_cases hr : r.val = 0
  · have hb : initialLength k m - 1 < initialLength k m := by omega
    have h := initial.bound v (initialLength k m - 1) hb
    have hfirst : boundary k es (e v).val r = initialLength k m := by
      rw [boundary, ite_eq_left hr]
    have he : checkpointDue k m 0 = 3 * C := by unfold checkpointDue initialLength C; simp; ring
    rw [hfirst, hr, he]
    simp only [P, Placement.append, ite_eq_left hb]
    omega
  · let q : Fin m := ⟨r.val - 1, by have h := r.isLt; change r.val < m + 1 at h; omega⟩
    have hqr : q.val = r.val - 1 := rfl
    have htime : checkpointDue k m r = 3 * (C + 2 * k * q.val + (k + 1)) := by
      rw [checkpointDue, ite_eq_right hr, ← hqr]
      unfold initialLength C
      ring
    rw [htime]
    have ha := endpoint_cases es q (e v).val
    let j := boundary k es (e v).val r - 1
    have hform : j = initialLength k m + 6 * q.val + 2 + endpoint es q (e v).val := by
      change boundary k es (e v).val r - 1 =
        initialLength k es.length + 6 * (r.val - 1) + 2 + endpoint es (r.val - 1) (e v).val
      rw [boundary, ite_eq_right hr]
      omega
    have hbase : ¬j < initialLength k m := by omega
    have hdiv : (j - initialLength k m) / 6 = q.val := by omega
    have hmod : (j - initialLength k m) % 6 = 2 + endpoint es q (e v).val := by omega
    have hlocal := hpieces q v (2 + endpoint es q (e v).val) (by
      have := hpivot q v
      omega)
    change 3 * ((P.slot v j).1 + 1) ≤ _
    simp only [P, Placement.append, ite_eq_right hbase, Placement.repeat, hdiv, hmod,
      dite_eq_left q.isLt]
    change 3 * (2 * k * q.val +
      ((pieces q).slot v (2 + endpoint es q (e v).val)).1 + C + 1) ≤ _
    omega

private theorem feasible_of_noWait {i : F3UnitChainsLateJobsInstance}
    (h : O3UnitChainsNoWaitLateJobsFeasible i) : O3UnitChainsLateJobsFeasible i := by
  obtain ⟨t, σ, ⟨hs, hw⟩, hl⟩ := h
  refine ⟨σ, hs, le_trans (Finset.card_le_card ?_) hl⟩
  refine Finset.monotone_filter_right _ fun j _ hj => hj.trans_le ?_
  exact Finset.sup_le_iff.mpr fun a _ => (hw a j).2

private theorem feasible_of_independent {n k : ℕ} {es : Edges} (hk : 5 ≤ k)
    {S : Finset (Fin n)} (hcard : S.card = k) (hi : Independent es S) :
    O3UnitChainsNoWaitLateJobsFeasible (instanceOf n k es) := by
  classical
  let w := width k es.length
  let T := batchCount k es.length
  let e := (Finset.equivFinOfCardEq hcard).symm
  obtain ⟨P, hP⟩ := chosenPlacement hi e hk
  let idJob : Fin n × Fin w ≃ Fin (instanceOf n k es).1.length :=
    Equiv.ofBijective (fun p => job n k es p.1 p.2) ⟨
      fun _ _ h => Prod.ext (job_inj h).1 (job_inj h).2,
      fun i => by obtain ⟨v, j, h⟩ := job_surj i; exact ⟨(v, j), h⟩⟩
  let loc (v : Fin n) (j : Fin w) : ℕ × Fin 3 :=
    if hv : v ∈ S then P.slot (e.symm ⟨v, hv⟩) j else (T + (job n k es v j).val, 0)
  let σ : Schedule n k es := fun a i =>
    let p := idJob.symm i
    3 * (loc p.1 p.2).1 + (a.val + (loc p.1 p.2).2.val) % 3
  have start (a : Fin 3) (v : Fin n) (j : Fin w) :
      σ a (job n k es v j) = 3 * (loc v j).1 + (a.val + (loc v j).2.val) % 3 := by
    change σ a (idJob (v, j)) = _
    simp [σ]
  have loc_bound (v : Fin n) (j : Fin w) : (loc v j).1 < T + n * w := by
    by_cases hv : v ∈ S
    · simp only [loc, dite_eq_left hv]
      exact (P.bound _ _ j.isLt).trans_le (Nat.le_add_right ..)
    · have hj : (job n k es v j).val < n * w :=
        lt_of_lt_of_eq (job n k es v j).isLt (instance_length n k es)
      simp only [loc, dite_eq_right hv]
      omega
  have loc_inj {v u : Fin n} {j i : Fin w} (h : loc v j = loc u i) : v = u ∧ j = i := by
    by_cases hv : v ∈ S <;> by_cases hu : u ∈ S
    · simp only [loc, dite_eq_left hv, dite_eq_left hu] at h
      obtain ⟨he, hj⟩ := P.unique j.isLt i.isLt h
      exact ⟨congrArg Subtype.val (e.symm.injective he), Fin.ext hj⟩
    · have hh := congrArg Prod.fst h
      simp only [loc, dite_eq_left hv, dite_eq_right hu] at hh
      have := P.bound (e.symm ⟨v, hv⟩) j j.isLt
      omega
    · have hh := congrArg Prod.fst h
      simp only [loc, dite_eq_right hv, dite_eq_left hu] at hh
      have := P.bound (e.symm ⟨u, hu⟩) i i.isLt
      omega
    · have hh := congrArg Prod.fst h
      simp only [loc, dite_eq_right hv, dite_eq_right hu] at hh
      exact job_inj (Fin.ext (Nat.add_left_cancel hh))
  have schedule : IsUnitOpenShopSchedule 3 _ (instanceOf n k es).2.1 σ := by
    refine ⟨?_, ?_, ?_⟩
    · intro a i₁ i₂ h
      obtain ⟨v, j, rfl⟩ := job_surj i₁
      obtain ⟨u, i, rfl⟩ := job_surj i₂
      rw [start, start] at h
      have h₁ : (loc v j).1 = (loc u i).1 := by omega
      have h₂ : (loc v j).2 = (loc u i).2 := by
        apply Fin.ext
        have h₃ := (loc v j).2.isLt
        have h₄ := (loc u i).2.isLt
        omega
      obtain ⟨rfl, rfl⟩ := loc_inj (Prod.ext h₁ h₂)
      rfl
    · intro i a b h
      obtain ⟨v, j, rfl⟩ := job_surj i
      change σ a (job n k es v j) = σ b (job n k es v j) at h
      rw [start, start] at h
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      omega
    · intro i₁ i₂ h a b
      obtain ⟨v, j, rfl⟩ := job_surj i₁
      obtain ⟨u, i, rfl⟩ := job_surj i₂
      obtain ⟨rfl, hi⟩ := job_arc.mp h
      have ho : (loc v j).1 < (loc v i).1 := by
        by_cases hv : v ∈ S
        · simp only [loc, dite_eq_left hv]
          exact P.ordered _ (by omega) i.isLt
        · simp only [loc, dite_eq_right hv, job_val]
          omega
      rw [start, start]
      omega
  let t (i : Fin (instanceOf n k es).1.length) := 3 * (loc (idJob.symm i).1 (idJob.symm i).2).1
  have batchStart (v : Fin n) (j : Fin w) : t (job n k es v j) = 3 * (loc v j).1 := by
    change t (idJob (v, j)) = _
    simp [t]
  refine ⟨t, σ, ⟨schedule, ?_⟩, ?_⟩
  · intro a i
    obtain ⟨v, j, rfl⟩ := job_surj i
    rw [batchStart, start]
    omega
  let late := Finset.univ.filter fun i => (instanceOf n k es).1.get i < t i + 3
  let A : Finset (Fin n × Fin (es.length + 1)) := (Finset.univ \ S) ×ˢ Finset.univ
  have hsub : late ⊆ A.image (fun p => corner n k es p.1 p.2) := by
    intro i h
    obtain ⟨v, j, rfl⟩ := job_surj i
    have hl := (Finset.mem_filter.mp h).2
    by_cases hc : ∃ r : Fin (es.length + 1), job n k es v j = corner n k es v r
    · obtain ⟨r, hr⟩ := hc
      rw [hr] at hl ⊢
      refine Finset.mem_image.mpr ⟨(v, r), ?_, rfl⟩
      simp only [A, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true]
      intro hv
      have hh := hP (e.symm ⟨v, hv⟩) r
      rw [e.apply_symm_apply] at hh
      change 3 * ((P.slot (e.symm ⟨v, hv⟩) (boundary k es v r - 1)).1 + 1) ≤ _ at hh
      apply (not_lt_of_ge ?_) hl
      rw [corner_due]
      unfold corner
      rw [batchStart]
      simp only [loc, dite_eq_left hv]
      omega
    · exfalso
      apply (not_lt_of_ge ?_) hl
      rw [job_deadline, deadline_other n k es v j j.isLt]
      · rw [batchStart, ← batchCount_time]
        have hh := loc_bound v j
        change (loc v j).1 < batchCount k es.length + n * width k es.length at hh
        omega
      · intro r hr he
        apply hc
        refine ⟨⟨r, by omega⟩, ?_⟩
        apply congrArg (job n k es v)
        apply Fin.ext
        dsimp
        omega
  have hl := (Finset.card_le_card hsub).trans Finset.card_image_le
  change late.card ≤ _
  simpa [A, Finset.card_sdiff_of_subset (Finset.subset_univ S), hcard, instanceOf] using hl

private def original (n : ℕ) : Fin n ↪ Fin (n + 6) :=
  ⟨fun v => ⟨v.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (Fin.val (n := n + 6)) h)⟩

private def added (n : ℕ) : Fin 6 ↪ Fin (n + 6) :=
  ⟨fun v => ⟨n + v.val, by omega⟩, fun _ _ h => Fin.ext (by
    have he := congrArg Fin.val h
    dsimp at he
    omega)⟩

private theorem padded {n k : ℕ} {es : Edges}
    (he : ∀ a ∈ es, a.1 < a.2 ∧ a.2 < n) :
    (∃ S : Finset (Fin (n + 6)), S.card = k + 6 ∧ Independent es S) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ Independent es S := by
  classical
  let extra := Finset.univ.map (added n)
  have extra_mem (v : Fin (n + 6)) : v ∈ extra ↔ n ≤ v.val := by
    constructor
    · intro hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv
      change n ≤ n + a.val
      omega
    · intro hv
      refine Finset.mem_map.mpr ⟨⟨v.val - n, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change n + (v.val - n) = v.val
      omega
  have hcard : extra.card = 6 := by simp [extra]
  constructor
  · rintro ⟨S, hc, hi⟩
    let X : Finset (Fin n) := Finset.univ.filter fun v => original n v ∈ S
    have hsubset : S ⊆ X.map (original n) ∪ extra := by
      intro v hv
      by_cases h : v.val < n
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨⟨v.val, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Fin.ext rfl⟩)
      · exact Finset.mem_union_right _ ((extra_mem v).mpr (by omega))
    have hx := (Finset.card_le_card hsubset).trans (Finset.card_union_le _ _)
    rw [hc, Finset.card_map, hcard] at hx
    obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (show k ≤ X.card by omega)
    refine ⟨Y, hYc, fun v hv u hu h => ?_⟩
    exact hi (original n v) (Finset.mem_filter.mp (hY hv)).2
      (original n u) (Finset.mem_filter.mp (hY hu)).2 h
  · rintro ⟨S, hc, hi⟩
    have hd : Disjoint (S.map (original n)) extra := by
      rw [Finset.disjoint_left]
      intro v hv he
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      have hh := (extra_mem _).mp he
      change n ≤ u.val at hh
      omega
    refine ⟨S.map (original n) ∪ extra, by simp [Finset.card_union_of_disjoint hd, hcard, hc], ?_⟩
    intro v hv u hu huv
    obtain ⟨hvlt, hult⟩ := he _ huv
    have vnot : v ∉ extra := fun h => by have := (extra_mem v).mp h; omega
    have unot : u ∉ extra := fun h => by have := (extra_mem u).mp h; omega
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ((Finset.mem_union.mp hv).resolve_right vnot)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp ((Finset.mem_union.mp hu).resolve_right unot)
    exact hi x hx y hy huv

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits edge_increasing
  mem_edges cliqueToDensest)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private theorem independent_iff_graph {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    (∃ S : Finset (Fin n), S.card = k ∧ Independent (edgesOfBits n bits) S) ↔
      ∃ S, (toGraph n bits).IsNIndepSet k S := by
  constructor
  · rintro ⟨S, hc, hi⟩
    refine ⟨S, ⟨?_, hc⟩⟩
    intro u hu v hv huv hadj
    rcases lt_or_gt_of_ne huv with h | h
    · exact hi u hu v hv ((mem_edges hb h v.isLt).mpr hadj.2)
    · exact hi v hv u hu ((mem_edges hb h u.isLt).mpr ((toGraph n bits).adj_symm hadj).2)
  · rintro ⟨S, hi⟩
    refine ⟨S, hi.card_eq, ?_⟩
    intro u hu v hv h
    have hlt := (edge_increasing h).1
    have hne : u ≠ v := fun h => hlt.ne (congrArg Fin.val h)
    exact hi.isIndepSet hu hv hne ⟨hne, (mem_edges hb hlt v.isLt).mp h⟩

private def reject : F3UnitChainsLateJobsInstance := ([], [(0, 0)], 0)

private theorem reject_not_wellFormed : ¬ WellFormed reject := by
  intro h
  have hz := h.2.1 (0, 0) (by simp [reject])
  simp [reject] at hz

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack polyIte polyIsEmpty)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

section PolynomialTime

variable {α : Type} [BitstringEncoding α]

private theorem rawAdd {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a + g a) := (hf.pair hg).comp natAdd_raw

private theorem rawSub {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a - g a) := (hf.pair hg).comp natSub_raw

private theorem rawMul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a * g a) := (hf.pair hg).comp natMul_raw

private theorem rawDiv {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a / g a) := (hf.pair hg).comp natDiv_raw

private theorem rawMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a % g a) := (hf.pair hg).comp natMod_raw

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := (hf.pair hg).comp .natLt

private theorem rawLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a ≤ g a)) := (hf.pair hg).comp natLe_raw

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := (hf.pair hg).comp .natEq

private theorem rawMin {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => min (f a) (g a)) :=
  (PolyRaw.ite (rawLe hf hg) hf hg).congr fun a => by
    by_cases h : f a ≤ g a <;> simp [h, le_of_not_ge]

private theorem rawPrefix {k m : α → ℕ} (hk : PolyRaw k) (hm : PolyRaw m) :
    PolyRaw (fun a => initialLength (k a) (m a)) :=
  rawMul (.const 3) (rawAdd (rawMul (.const 2) (rawMul hk hm)) (.const 2))

private theorem rawWidth {k m : α → ℕ} (hk : PolyRaw k) (hm : PolyRaw m) :
    PolyRaw (fun a => width (k a) (m a)) :=
  rawAdd (rawPrefix hk hm) (rawMul (.const 6) hm)

private theorem rawCheckpoint {k m r : α → ℕ} (hk : PolyRaw k) (hm : PolyRaw m)
    (hr : PolyRaw r) : PolyRaw (fun a => checkpointDue (k a) (m a) (r a)) := by
  have hp := rawPrefix hk hm
  refine (PolyRaw.ite (rawEq hr (.const 0)) (rawMul hk hp)
    (rawAdd (rawMul hk (rawAdd (rawAdd hp (rawMul (.const 6) (rawSub hr (.const 1))))
      (.const 3))) (.const 3))).congr fun a => ?_
  simp [checkpointDue]

private theorem rawEndpoint {es : α → Edges} {r v : α → ℕ}
    (he : PolyRaw es) (hr : PolyRaw r) (hv : PolyRaw v) :
    PolyRaw (fun a => endpoint (es a) (r a) (v a)) := by
  have htake := (he.pair hr).comp PolyRaw.dropTakeOne
  let incident (a : α) (e : ℕ × ℕ) := v a = e.1 ∨ v a = e.2
  classical
  have hp : PolyRaw (fun p : α × (ℕ × ℕ) => decide (incident p.1 p.2)) := by
    have h₀ : PolyRaw (fun p : α × (ℕ × ℕ) => v p.1) := PolyRaw.fst.comp hv
    have h₁ : PolyRaw (fun p : α × (ℕ × ℕ) => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
    have h₂ : PolyRaw (fun p : α × (ℕ × ℕ) => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
    exact (PolyRaw.boolOp (· || ·) (rawEq h₀ h₁) (rawEq h₀ h₂)).congr fun p => by simp [incident]
  have hfl := PolyRaw.listFlatMap (f := fun a e => if incident a e then [true] else [])
    htake ((PolyRaw.ite hp (PolyRaw.const [true]) (PolyRaw.const [])).congr fun p => by simp)
  refine (PolyRaw.ite (hfl.comp (PolyRaw.of_bits polyIsEmpty)) (PolyRaw.const 0)
    (PolyRaw.const 3)).congr fun a => ?_
  have key : ∀ l : Edges,
      (l.flatMap fun e => if incident a e then [true] else []).isEmpty = true ↔
        ¬∃ e ∈ l, incident a e := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      by_cases h : incident a e <;> simp [h, ih]
  change (if _ = true then 0 else 3) = _
  by_cases h : ∃ e ∈ ((es a).drop (r a)).take 1, incident a e
  · rw [ite_eq_right (fun he => (key _).mp he h), endpoint, ite_eq_left h]
  · rw [ite_eq_left ((key _).mpr h), endpoint, ite_eq_right h]

private theorem rawDeadline {n k : α → ℕ} {es : α → Edges} {v j : α → ℕ}
    (hn : PolyRaw n) (hk : PolyRaw k) (he : PolyRaw es) (hv : PolyRaw v) (hj : PolyRaw j) :
    PolyRaw (fun a => deadline (n a) (k a) (es a) (v a) (j a)) := by
  have hm := he.comp PolyRaw.length
  have hp := rawPrefix hk hm
  have hw := rawWidth hk hm
  have hs := rawSub hj hp
  have hr := rawDiv hs (PolyRaw.const 6)
  have hcheck := rawEq (rawAdd (rawMod hs (PolyRaw.const 6)) (PolyRaw.const 1))
    (rawAdd (PolyRaw.const 3) (rawEndpoint he hr hv))
  have htest := PolyRaw.boolOp (· && ·) (rawLe hp hj) hcheck
  exact (PolyRaw.ite (rawEq (rawAdd hj (.const 1)) hp) (rawCheckpoint hk hm (.const 0))
    (PolyRaw.ite htest (rawCheckpoint hk hm (rawAdd hr (.const 1)))
    (rawAdd (rawMul hk hw) (rawMul (.const 3) (rawMul hn hw))))).congr fun a => by
      simp [deadline]

private theorem rawInstance {n k : α → ℕ} {es : α → Edges}
    (hn : PolyRaw n) (hk : PolyRaw k) (hes : PolyRaw es) (p : Polynomial ℕ)
    (hbound : ∀ a, n a * width (k a) (es a).length ≤ p.eval (bitEncode a).length) :
    PolyRaw (fun a => instanceOf (n a) (k a) (es a)) := by
  have hm := hes.comp PolyRaw.length
  have hw := rawWidth hk hm
  have hR := PolyRaw.range (rawMul hn hw) p hbound
  let Q := α × ℕ
  have hi : PolyRaw (fun a : Q => a.2) := PolyRaw.snd
  have hW : PolyRaw (fun a : Q => width (k a.1) (es a.1).length) := PolyRaw.fst.comp hw
  have hz : PolyRaw (fun a : Q => a.2 % width (k a.1) (es a.1).length) := rawMod hi hW
  have hDates := PolyRaw.listMap (f := fun a i =>
    deadline (n a) (k a) (es a) (i / width (k a) (es a).length) (i % width (k a) (es a).length))
    hR (rawDeadline (PolyRaw.fst.comp hn) (PolyRaw.fst.comp hk)
      (PolyRaw.fst.comp hes) (rawDiv hi hW) hz)
  have hArcs : PolyRaw (fun a => chainArcs (n a) (width (k a) (es a).length)) := by
    refine (PolyRaw.listFlatMap (f := fun a i =>
      if i % width (k a) (es a).length + 1 < width (k a) (es a).length then [(i, i + 1)] else [])
      hR ((PolyRaw.ite (rawLt (rawAdd hz (.const 1)) hW)
      (PolyRaw.singleton (hi.pair (rawAdd hi (.const 1)))) (PolyRaw.const [])).congr
        fun a => by simp)).congr ?_
    intro a
    unfold chainArcs
    induction List.range (n a * width (k a) (es a).length) with
    | nil => rfl
    | cons i l ih =>
      by_cases h : i % width (k a) (es a).length + 1 < width (k a) (es a).length <;>
        simp [h, ih]
  exact hDates.pair (hArcs.pair (rawMul (rawSub hn hk) (rawAdd hm (.const 1))))

end PolynomialTime

private abbrev Input := List Bool × ℕ × Edges × ℕ × ℕ

private def numVertices (u : Input) : ℕ := min u.2.1 u.1.length + 6

private def targetSize (u : Input) : ℕ := min u.2.2.2.1 u.1.length + 6

private def build (u : Input) : F3UnitChainsLateJobsInstance :=
  if targetSize u ≤ numVertices u then instanceOf (numVertices u) (targetSize u) u.2.2.1
  else reject

private theorem rawBuild : PolyRaw build := by
  have hx : PolyRaw (fun u : Input => u.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hn : PolyRaw numVertices := rawAdd (rawMin (PolyRaw.snd.comp PolyRaw.fst) hx) (.const 6)
  have hk : PolyRaw targetSize :=
    rawAdd (rawMin (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))) hx)
      (.const 6)
  have he : PolyRaw (fun u : Input => u.2.2.1) :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hsize (u : Input) :
      numVertices u * width (targetSize u) u.2.2.1.length ≤
        (Polynomial.C 90 * (Polynomial.X + 6) ^ 3).eval (bitEncode u).length := by
    let L := (bitEncode u).length
    have h₁ : u.1.length ≤ L := by
      have := PolyRaw.length_le_encode_list u.1
      dsimp [L]
      rw [PolyRaw.encode_prod]
      simp
      omega
    have h₂ : u.2.2.1.length ≤ L := by
      have := PolyRaw.length_le_encode_list u.2.2.1
      dsimp [L]
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    have hn' : numVertices u ≤ L + 6 := by
      unfold numVertices
      exact Nat.add_le_add_right ((min_le_right ..).trans h₁) _
    have hk' : targetSize u ≤ L + 6 := by
      unfold targetSize
      exact Nat.add_le_add_right ((min_le_right ..).trans h₁) _
    have hW : width (targetSize u) u.2.2.1.length ≤ 90 * (L + 6) ^ 2 := by
      unfold width initialLength
      have hm := Nat.mul_le_mul hk' h₂
      nlinarith
    calc
      _ ≤ (L + 6) * (90 * (L + 6) ^ 2) := Nat.mul_le_mul hn' hW
      _ = 90 * (L + 6) ^ 3 := by ring
      _ = _ := by simp [L]
  exact (PolyRaw.ite (rawLe hk hn) (rawInstance hn hk he _ hsize)
    (PolyRaw.const reject)).congr fun u => by simp [build]

-- The forward construction needs no waiting. The converse only uses open-shop feasibility.
private theorem satReduction {D : DecisionProblem} (hno : D [] = false)
    (accept : ∀ i, WellFormed i → O3UnitChainsNoWaitLateJobsFeasible i → D (bitEncode i) = true)
    (sound : ∀ i, D (bitEncode i) = true → WellFormed i ∧ O3UnitChainsLateJobsFeasible i) :
    PolyManyOneRed Cslib.CookLevin.satDec D := by
  refine satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans ?_)
  obtain ⟨F, hF, hFe⟩ := rawBuild
  let convert := cliqueToDensest
  have hp : IsPolyTime convert := isPolyTime_cliqueToDensest
  refine ⟨fun x => if (convert x).isEmpty then [] else F (delimit (bitEncode x) ++ convert x),
    polyIte (hp.comp polyIsEmpty) (polyConst []) ((polyPack polyEncode hp).comp hF), ?_⟩
  intro x
  have reject_false : D (bitEncode reject) = false :=
    Bool.eq_false_iff.mpr fun h => reject_not_wellFormed (sound _ h).1
  cases hx : decodeKG x with
  | none =>
    rw [indSetDec, kgDec_of_decodeKG_eq_none hx]
    simp [convert, cliqueToDensest, hx, hno]
  | some data =>
    obtain ⟨k, n, bits⟩ := data
    rw [decodeKG_eq_some_iff] at hx
    subst x
    by_cases hb : bits.length = (pairs n).length
    · let es := edgesOfBits n bits
      let x := encodeKG k n bits
      let u : Input := (x, n, es, k, k.choose 2)
      have he : ∀ a ∈ es, a.1 < a.2 ∧ a.2 < n := fun _ ha => edge_increasing ha
      have hx : convert x = bitEncode (n, es, k, k.choose 2) := by
        simp [x, es, convert, cliqueToDensest, decodeKG_encodeKG, hb]
      have hne : (convert x).isEmpty = false := by
        rw [hx, PolyRaw.encode_pair]
        cases bitEncode n <;> rfl
      have hu : numVertices u = n + 6 ∧ targetSize u = k + 6 := by
        have h₁ : n ≤ x.length := by simp [x, encodeKG]; omega
        have h₂ : k ≤ x.length := by simp [x, encodeKG]
        exact ⟨by simp [numVertices, u, min_eq_left h₁],
          by simp [targetSize, u, min_eq_left h₂]⟩
      change indSetDec x = D (if (convert x).isEmpty then [] else _)
      rw [ite_eq_right (by simp [hne]), hx]
      change indSetDec x = D (F (bitEncode u))
      rw [hFe, Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
      simp only [hb, true_and]
      by_cases hk : k ≤ n
      · simp only [build, hu.1, hu.2, Nat.add_le_add_iff_right, hk, ite_true]
        refine (independent_iff_graph hb).symm.trans ((padded he).symm.trans ?_)
        exact ⟨fun ⟨S, hc, hi⟩ => accept _ (instance_wellFormed ..)
            (feasible_of_independent (by omega) hc hi),
          fun hf => independent_of_feasible (by omega) (by omega)
            (fun a ha => ⟨(he a ha).1, (he a ha).2.trans_le (by omega)⟩) (sound _ hf).2⟩
      · simp only [build, hu.1, hu.2, Nat.add_le_add_iff_right, hk, ite_false, reject_false,
          Bool.false_eq_true, iff_false]
        rintro ⟨S, h⟩
        exact hk (by simpa [h.card_eq] using S.card_le_univ)
    · rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
      simp [convert, cliqueToDensest, decodeKG_encodeKG, hb, hno]

/-- **SAT reduces to OPEN SHOP `O3|p_ij=1;chains|ΣU_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (strongly NP-hard),
citing Timkovsky (2003). -/
public theorem satDec_polyManyOneRed_o3UnitChainsLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec o3UnitChainsLateJobsDec := by
  refine satReduction rfl ?_ ?_
  · intro i hw hf
    simp [o3UnitChainsLateJobsDec, hw, feasible_of_noWait hf]
  · simp [o3UnitChainsLateJobsDec]

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsLateJobs

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobs

open O3UnitChainsLateJobs (satReduction feasible_of_noWait)

/-- **SAT reduces to NO-WAIT OPEN SHOP `O3|p_ij=1;chains;no-wait|ΣU_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (strongly NP-hard),
citing Timkovsky (2003); membership in NP is the certificate argument in the module docstring. -/
public theorem satDec_polyManyOneRed_o3UnitChainsNoWaitLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec o3UnitChainsNoWaitLateJobsDec := by
  refine satReduction rfl ?_ ?_
  · intro i hw hf
    simp [o3UnitChainsNoWaitLateJobsDec, hw, hf]
  · intro i h
    simp only [o3UnitChainsNoWaitLateJobsDec, BitstringEncoding.bitDecode_bitEncode,
      decide_eq_true_eq] at h
    exact ⟨h.1, feasible_of_noWait h.2⟩

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitLateJobs
