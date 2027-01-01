/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardinessDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SAT reduces to the three-machine robot flow shop with total tardiness

We reduce PARTITION via a single machine. Each entry gives two jobs, with processing
times differing by twice the entry. The first transport does the processing, the second
takes no time, and each due date includes three extra ticks for the unit operations.

For an order of `2n + 1` jobs, lower-bound twice the tardiness by ignoring the first `n`
jobs, counting lateness once at the middle job and twice thereafter. In terms of total
processing time `T`, the bound is `(2n + 1) * T` minus the middle due date and the scores
`(2k + 1) * processing time + 2 * due date` of the subsequent jobs in slots `k = 0, …, n - 1`.
The cutoff forces equality: the middle job finishes exactly on time and each subsequent
slot takes one of its designated pair. Their processing times then encode a partition.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness

open RobotFlowShopThreeMachinesWeightedTardiness

/-! ### Serializing the first transports -/

-- Processing time and due date, before charging for the three unit operations.
private abbrev Task := ℕ × ℕ

private def robot (j : Task) : ℕ × ℕ × ℕ × ℕ := (j.1, 0, j.2 + 3, 1)

private def cost (t : ℕ) : List Task → ℕ
  | [] => 0
  | j :: l => (t + j.1 - j.2) + cost (t + j.1) l

-- Moving each first transport as far left as possible cannot increase tardiness.
private theorem cost_le {n : ℕ} (g : Fin n → Task) (b f : Fin n → ℕ) (t : ℕ)
    (start : ∀ i, t + 1 ≤ b i) (stop : ∀ i, b i + (g i).1 + 1 ≤ f i)
    (sep : ∀ i j, i < j → b i + (g i).1 ≤ b j) :
    cost t (List.ofFn g) ≤ ∑ i, (f i + 1 - ((g i).2 + 3)) := by
  induction n generalizing t with
  | zero => simp [cost]
  | succ n ih =>
    rw [List.ofFn_succ, cost, Fin.sum_univ_succ]
    refine Nat.add_le_add (by have := start 0; have := stop 0; omega)
      (ih (fun i => g i.succ) (fun i => b i.succ) (fun i => f i.succ) (t + (g 0).1) ?_
        (fun i => stop _) (fun i j h => sep _ _ (Fin.succ_lt_succ_iff.mpr h)))
    intro i
    have := start 0
    have := sep 0 i.succ (Fin.succ_pos i)
    omega

private theorem serial {n : ℕ} (g : Fin n → Task) (t : ℕ) :
    ∃ a : Fin n → ℕ, (∀ i, t ≤ a i) ∧ (∀ i j, i < j → a i + (g i).1 ≤ a j) ∧
      ∑ i, (a i + (g i).1 - (g i).2) = cost t (List.ofFn g) := by
  induction n generalizing t with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp [cost]⟩
  | succ n ih =>
    obtain ⟨a, ha, hs, hc⟩ := ih (fun i => g i.succ) (t + (g 0).1)
    refine ⟨Fin.cons t a, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using le_trans (Nat.le_add_right _ _) (ha i)
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa using ha j
        | succ i => simpa using hs i j (Fin.succ_lt_succ_iff.mp hij)
    · rw [List.ofFn_succ, cost, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hc]

-- Lift a permutation of the list to a bijection of positions, also for repeated jobs.
private theorem positions {n : ℕ} (g : Fin n → Task) {l : List Task}
    (h : l.Perm (List.ofFn g)) : ∃ e : Fin l.length ≃ Fin n, l = List.ofFn (g ∘ e) := by
  rw [List.ofFn_eq_map] at h
  obtain ⟨u, rfl, hu⟩ := (congrFun (congrFun (List.eq_map_comp_perm g) l) _).mpr h
  let e : Fin (u.map g).length → Fin n := fun i => u.get (Fin.cast (List.length_map g) i)
  have hinj : Function.Injective e := by
    have hn := List.nodup_iff_injective_get.mp (hu.nodup_iff.mpr (List.nodup_finRange _))
    exact fun _ _ h => Fin.ext (congrArg (@Fin.val u.length) (hn h))
  have hb := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨hinj, by simp [hu.length_eq]⟩
  refine ⟨Equiv.ofBijective e hb, ?_⟩
  conv => lhs; rw [← List.ofFn_get (u.map g)]
  congr 1
  funext i
  simp [e, List.get_eq_getElem]

private theorem shop_iff (I : RobotFlowShopThreeMachinesWeightedTardinessInstance)
    (g : Job I → Task) (hj : ∀ i, I.1.get i = robot (g i)) (hp : ∀ i, 0 < (g i).1) :
    RobotFlowShopThreeMachinesWeightedTardinessFeasible I ↔
      ∃ l, l.Perm (List.ofFn g) ∧ cost 0 l ≤ I.2 := by
  unfold RobotFlowShopThreeMachinesWeightedTardinessFeasible IsRobotSchedule
  simp only [hj, robot, Nat.add_zero, one_mul]
  constructor
  · rintro ⟨a, b, c, e, f, ⟨ho, _, _, _, hd, _, _⟩, hc⟩
    let σ := Tuple.sort b
    refine ⟨_, σ.ofFn_comp_perm g, (cost_le _ (b ∘ σ) (f ∘ σ) 0 ?_ ?_ ?_).trans ?_⟩
    · intro i
      exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) (ho (σ i)).1
    · intro i
      obtain ⟨_, h, h', h''⟩ := ho (σ i)
      simp only [Function.comp_apply]
      omega
    · intro i j hij
      have hm : b (σ i) ≤ b (σ j) := Tuple.monotone_sort b hij.le
      have hs := Finset.disjoint_left.mp (hd (σ i) (σ j) (σ.injective.ne hij.ne))
      by_contra! h
      exact hs (Finset.mem_Ico.mpr ⟨hm, h⟩)
        (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (hp _)⟩)
    · exact (Equiv.sum_comp σ (fun i => f i + 1 - ((g i).2 + 3))).le.trans hc
  · rintro ⟨l, hl, hc⟩
    obtain ⟨σ, he⟩ := positions g hl
    obtain ⟨s, _, hs, hcost⟩ := serial (g ∘ σ) 0
    let a (i : Job I) := s (σ.symm i)
    let finish (i : Job I) := a i + (g i).1
    have sep (i j : Job I) (h : σ.symm i < σ.symm j) : finish i ≤ a j := by
      simpa [finish, a] using hs _ _ h
    have distinct (i j : Job I) (h : i ≠ j) : finish i ≤ a j ∨ finish j ≤ a i :=
      (lt_or_gt_of_ne (σ.symm.injective.ne h)).imp (sep i j) (sep j i)
    have pos (i) : a i < finish i := Nat.lt_add_of_pos_right (hp i)
    have inj (k : ℕ) : Function.Injective (fun i => finish i + k) := by
      intro i j h
      dsimp only at h
      by_contra ne
      have := distinct i j ne
      have := pos i
      have := pos j
      omega
    refine ⟨a, fun i => a i + 1, fun i => finish i + 1, fun i => finish i + 2,
      fun i => finish i + 2, ⟨?_, ?_, inj 1, inj 2, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      dsimp only [finish]
      omega
    · intro i j h
      by_contra ne
      have := distinct i j ne
      have := pos i
      have := pos j
      omega
    · intro i j h
      dsimp only
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have := Finset.mem_Ico.mp hx
      have := Finset.mem_Ico.mp hy
      have hsep := distinct i j h
      unfold finish at hsep
      omega
    · simp
    · simp
    · rw [← Equiv.sum_comp σ]
      rw [he, ← hcost] at hc
      simpa [finish, a, Function.comp_def, ← Nat.add_assoc] using hc

private theorem robots (l : List Task) (K : ℕ) (hp : ∀ j ∈ l, 0 < j.1) :
    RobotFlowShopThreeMachinesWeightedTardinessFeasible (l.map robot, K) ↔
      ∃ r, r.Perm l ∧ cost 0 r ≤ K := by
  let g := fun i : Fin (l.map robot).length => l.get (Fin.cast (List.length_map robot) i)
  have hg : List.ofFn g = l := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [g, List.get_eq_getElem]
  rw [shop_iff _ g (by intro i; simp [g, List.get_eq_getElem])
    (fun i => hp _ (List.get_mem _ _)), hg]

/-! ### Paired jobs -/

private def work (l : List Task) := (l.map Prod.fst).sum

private theorem work_cons (j : Task) (l : List Task) : work (j :: l) = j.1 + work l := by
  simp [work]

private theorem work_append (l r : List Task) : work (l ++ r) = work l + work r := by
  simp [work]

private theorem cost_append (l r : List Task) (t : ℕ) :
    cost t (l ++ r) = cost t l + cost (t + work l) r := by
  induction l generalizing t with
  | nil => simp [work, cost]
  | cons a l ih => simp only [List.cons_append, cost, work_cons, ih, Nat.add_assoc]

private theorem on_time (l : List Task) (t : ℕ) (h : ∀ j ∈ l, t + work l ≤ j.2) :
    cost t l = 0 := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    rw [work_cons] at h
    rw [cost, ih]
    · have := h a (by simp)
      omega
    · intro j hj
      rw [Nat.add_assoc]
      exact h j (List.mem_cons_of_mem _ hj)

-- With g larger than every entry, moving a job one slot loses more than its
-- perturbation can recover. The job indexed by i competes for late slot i (from zero).
private def offset (g i z : ℕ) := g * (2 * i * (i + 1) + 1) + (2 * i + 1) * z

private def duration (g p i : ℕ) := p + 4 * g * (i + 1)

private def piece (g p d i z : ℕ) : Task := (duration g p i + 2 * z, d - offset g i z)

private def pairs (g p d k : ℕ) (xs : List ℕ) :=
  (xs.zipIdx k).flatMap fun q => [piece g p d q.2 0, piece g p d q.2 q.1]

private def pool (g p d : ℕ) (xs : List ℕ) := (p, d) :: pairs g p d 0 xs

private def baseWork (g p k : ℕ) (xs : List ℕ) :=
  ((xs.zipIdx k).map fun q => duration g p q.2).sum

private theorem totals (g p d k : ℕ) (xs : List ℕ) :
    (pairs g p d k xs).length = 2 * xs.length ∧
      work (pairs g p d k xs) = 2 * baseWork g p k xs + 2 * xs.sum := by
  induction xs generalizing k with
  | nil => simp [pairs, work, baseWork]
  | cons x xs ih =>
    have h := ih (k + 1)
    simp only [pairs, baseWork, List.zipIdx_cons, List.flatMap_cons, List.cons_append,
      List.nil_append, List.length_cons, work_cons, List.map_cons, List.sum_cons] at h ⊢
    simp only [piece] at h ⊢
    omega

private def score (k : ℕ) (j : Task) := (2 * k + 1) * j.1 + 2 * j.2

private def best (g p d k : ℕ) := (2 * k + 1) * p + 2 * d + g * (4 * k * k + 8 * k + 2)

private def budget (g p d k : ℕ) (xs : List ℕ) :=
  ((xs.zipIdx k).map fun q => best g p d q.2).sum

-- The loss relative to the best score is 4(i-k)(g(i-k)+z).
private theorem score_piece {g p d i z : ℕ} (hz : z < g) (hd : offset g i z ≤ d) (k : ℕ) :
    score k (piece g p d i z) ≤ best g p d k ∧
      (score k (piece g p d i z) = best g p d k ↔ i = k) := by
  have he := Nat.sub_add_cancel hd
  simp only [score, piece, duration, best, offset] at he ⊢
  rcases lt_trichotomy i k with h | rfl | h
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    rw [hr]
    have gap : (r + 1) * z < (r + 1) * (g * (r + 1)) :=
      Nat.mul_lt_mul_of_pos_left (by rw [Nat.mul_add, Nat.mul_one]; omega) (by omega)
    have ne : i ≠ i.succ + r := by omega
    exact ⟨by nlinarith only [he, gap], iff_of_false (by nlinarith only [he, gap]) ne⟩
  · have eq : (2 * i + 1) * (p + 4 * g * (i + 1) + 2 * z) + 2 *
        (d - (g * (2 * i * (i + 1) + 1) + (2 * i + 1) * z)) =
        (2 * i + 1) * p + 2 * d + g * (4 * i * i + 8 * i + 2) := by nlinarith only [he]
    exact ⟨eq.le, iff_of_true eq rfl⟩
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    subst i
    have hg : 0 < g := by omega
    have gap : 0 < (r + 1) * (g * (r + 1) + z) := by positivity
    exact ⟨by nlinarith only [he, gap], iff_of_false (by nlinarith only [he, gap]) (by omega)⟩

private structure Scale (g p d : ℕ) (ws : List ℕ) : Prop where
  gap : ws.sum < g
  big : offset g ws.length ws.sum < p
  due : d = p + baseWork g p 0 ws + ws.sum

variable {g p d : ℕ} {ws : List ℕ}

private theorem piece_bounds (h : Scale g p d ws) {x i z : ℕ} (hi : (x, i) ∈ ws.zipIdx)
    (hz : z = 0 ∨ z = x) : z < g ∧ offset g i z < p ∧ offset g i z ≤ d := by
  have hx : x ≤ ws.sum := List.le_sum_of_mem (by
    have he := List.mem_zipIdx hi
    rw [he.2.2]
    exact List.getElem_mem _)
  have hi' : i ≤ ws.length := by have := List.mem_zipIdx hi; omega
  have hz' : z ≤ ws.sum := by omega
  have ho : offset g i z < p := by
    refine lt_of_le_of_lt ?_ h.big
    unfold offset
    gcongr
  exact ⟨hz'.trans_lt h.gap, ho, by rw [h.due]; omega⟩

private theorem pool_mem {a : Task} (ha : a ∈ pool g p d ws) :
    a = (p, d) ∨ ∃ x i z, (x, i) ∈ ws.zipIdx ∧ (z = 0 ∨ z = x) ∧ a = piece g p d i z := by
  rcases List.mem_cons.mp ha with e | h
  · exact Or.inl e
  obtain ⟨⟨x, i⟩, hi, hx⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h
  · exact Or.inr ⟨x, i, 0, hi, Or.inl rfl, h⟩
  · exact Or.inr ⟨x, i, x, hi, Or.inr rfl, h⟩

private theorem window (h : Scale g p d ws) {a : Task} (ha : a ∈ pool g p d ws) :
    0 < a.1 ∧ d ≤ p + a.2 ∧ a.2 ≤ d := by
  have hp := h.big
  rcases pool_mem ha with rfl | ⟨x, i, z, hi, hz, rfl⟩
  · dsimp only; omega
  · have := piece_bounds h hi hz
    dsimp only [piece, duration]
    omega

private def wins (g p d : ℕ) (q : ℕ × ℕ) (a : Task) : Prop :=
  a = piece g p d q.2 0 ∨ a = piece g p d q.2 q.1

private theorem score_bound (h : Scale g p d ws) {a : Task} (ha : a ∈ pool g p d ws)
    {x k : ℕ} (hk : (x, k) ∈ ws.zipIdx) :
    score k a ≤ best g p d k ∧ (score k a = best g p d k ↔ wins g p d (x, k) a) := by
  have win : wins g p d (x, k) a → score k a = best g p d k := by
    rintro (rfl | rfl)
    · obtain ⟨hz, _, hd⟩ := piece_bounds h hk (Or.inl rfl)
      exact (score_piece hz hd k).2.mpr rfl
    · obtain ⟨hz, _, hd⟩ := piece_bounds h hk (Or.inr rfl)
      exact (score_piece hz hd k).2.mpr rfl
  refine ⟨?_, ?_, win⟩ <;> clear win <;>
    rcases pool_mem ha with rfl | ⟨y, i, z, hi, hz, rfl⟩
  · simp [score, best]
  · obtain ⟨hl, _, hd⟩ := piece_bounds h hi hz
    exact (score_piece hl hd k).1
  · have hg : 0 < g := (Nat.zero_le _).trans_lt h.gap
    have : 0 < g * (4 * k * k + 8 * k + 2) := by positivity
    simp only [score, best]
    omega
  · obtain ⟨hl, _, hd⟩ := piece_bounds h hi hz
    intro e
    obtain rfl := (score_piece hl hd k).2.mp e
    have hy : y = x := Option.some.inj ((List.mem_zipIdx_iff_getElem?.mp hi).symm.trans
      (List.mem_zipIdx_iff_getElem?.mp hk))
    subst y
    rcases hz with rfl | rfl <;> simp [wins]

/-! ### The supporting bound -/

-- Charge the remaining jobs twice their tardiness and credit each remaining slot
-- its best score. Removing the first job cannot increase this quantity.
private def charge (g p d k t : ℕ) (xs : List ℕ) (l : List Task) :=
  2 * cost t l + budget g p d k xs + (2 * k + 1) * t

private theorem charge_step (g p d k t x : ℕ) (xs : List ℕ) (a : Task) (l : List Task) :
    charge g p d k t (x :: xs) (a :: l) + 2 * (t + a.1) + score k a =
      charge g p d (k + 1) (t + a.1) xs l + 2 * (t + a.1 - a.2) + 2 * a.2 + best g p d k := by
  simp only [charge, cost, budget, List.zipIdx_cons, List.map_cons, List.sum_cons, score]
  ring

-- Equality forces each late slot to contain one of its two designated jobs.
-- Conversely, this suffices for equality when the late block starts at d or later.
private theorem late (h : Scale g p d ws) (k t : ℕ) (xs : List ℕ) (l : List Task)
    (hx : xs.zipIdx k ⊆ ws.zipIdx) (hl : l ⊆ pool g p d ws) (hn : l.length = xs.length) :
    let rhs := (2 * (k + xs.length) + 1) * (t + work l)
    let lhs := charge g p d k t xs l
    let hw := List.Forall₂ (wins g p d) (xs.zipIdx k) l
    rhs ≤ lhs ∧ (lhs = rhs → hw) ∧ (hw → d ≤ t → lhs = rhs) := by
  dsimp only
  induction xs generalizing k t l with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at hn
    subst l
    simp [work, charge, cost, budget]
  | cons x xs ih =>
    cases l with
    | nil => simp at hn
    | cons a l =>
      rw [List.zipIdx_cons] at hx ⊢
      have ha := hl (List.mem_cons_self ..)
      have hk := hx (List.mem_cons_self ..)
      obtain ⟨hs, he⟩ := score_bound h ha hk
      obtain ⟨hi, hi₁, hi₂⟩ := ih (k + 1) (t + a.1) l
        (fun _ hq => hx (List.mem_cons_of_mem _ hq))
        (fun _ hq => hl (List.mem_cons_of_mem _ hq)) (Nat.succ.inj hn)
      have step := charge_step g p d k t x xs a l
      rw [List.forall₂_cons, List.length_cons,
        show k + (xs.length + 1) = k + 1 + xs.length by omega, work_cons, ← Nat.add_assoc t]
      refine ⟨by omega, fun e => ⟨he.mp (by omega), hi₁ (by omega)⟩, ?_⟩
      rintro ⟨hw, hw'⟩ ht
      have := (window h ha).2.2
      have := hi₂ hw' (by omega)
      have := he.mpr hw
      omega

private theorem read_choices {xs : List ℕ} {k : ℕ} {l : List Task}
    (h : List.Forall₂ (wins g p d) (xs.zipIdx k) l) :
    ∃ s : List ℕ, s.Sublist xs ∧ work l = baseWork g p k xs + 2 * s.sum := by
  induction xs generalizing k l with
  | nil =>
    cases h
    exact ⟨[], .slnil, by simp [work, baseWork]⟩
  | cons x xs ih =>
    rw [List.zipIdx_cons] at h
    obtain ⟨a, l, ha, hl, rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain ⟨s, hs, he⟩ := ih hl
    rw [work_cons, he]
    simp only [baseWork, List.zipIdx_cons, List.map_cons, List.sum_cons]
    rcases ha with rfl | rfl
    · exact ⟨s, hs.cons x, by dsimp only [piece]; omega⟩
    · exact ⟨x :: s, hs.cons_cons x, by simp only [piece, List.sum_cons]; omega⟩

-- Put the selected entries in the late block. The other member of each pair goes early.
private theorem choose_jobs (g p d k : ℕ) {s xs : List ℕ} (h : s.Sublist xs) :
    ∃ e l, (e ++ l).Perm (pairs g p d k xs) ∧ List.Forall₂ (wins g p d) (xs.zipIdx k) l ∧
      work l = baseWork g p k xs + 2 * s.sum := by
  induction h generalizing k with
  | slnil => exact ⟨[], [], .nil, .nil, by simp [work, baseWork]⟩
  | cons x _ ih =>
    obtain ⟨e, l, hp, hw, he⟩ := ih (k + 1)
    refine ⟨piece g p d k x :: e, piece g p d k 0 :: l, ?_, ?_, ?_⟩
    · simp only [pairs, List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.nil_append]
      exact (List.Perm.cons _ (List.perm_middle.trans (hp.cons _))).trans (.swap _ _ _)
    · rw [List.zipIdx_cons]
      exact .cons (Or.inl rfl) hw
    · rw [work_cons, he]
      simp only [piece, baseWork, List.zipIdx_cons, List.map_cons, List.sum_cons]
      omega
  | cons_cons x _ ih =>
    obtain ⟨e, l, hp, hw, he⟩ := ih (k + 1)
    refine ⟨piece g p d k 0 :: e, piece g p d k x :: l, ?_, ?_, ?_⟩
    · simp only [pairs, List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.nil_append]
      exact .cons _ (List.perm_middle.trans (hp.cons _))
    · rw [List.zipIdx_cons]
      exact .cons (Or.inr rfl) hw
    · rw [work_cons, he]
      simp only [piece, baseWork, List.zipIdx_cons, List.map_cons, List.sum_cons]
      omega

/-! ### Exactness of the threshold -/

private def total (g p d : ℕ) (ws : List ℕ) := d + baseWork g p 0 ws + ws.sum

private def cutoff (g p d : ℕ) (ws : List ℕ) :=
  ((2 * ws.length + 1) * total g p d ws - (budget g p d 0 ws + d)) / 2

private theorem total_eq (h : Scale g p d ws) {r : List Task} (hr : r.Perm (pool g p d ws)) :
    work r = total g p d ws := by
  have he : work r = work (pool g p d ws) := (hr.map Prod.fst).sum_eq
  rw [he, pool, work_cons, (totals g p d 0 ws).2, total]
  have := h.due
  dsimp only
  omega

private theorem late_eq (h : Scale g p d ws) {e l : List Task}
    (hp : (e ++ l).Perm (pairs g p d 0 ws)) (hw : List.Forall₂ (wins g p d) ws.zipIdx l) :
    2 * cost d l + budget g p d 0 ws + d = (2 * ws.length + 1) * (d + work l) := by
  have hl : l ⊆ pool g p d ws := fun a ha =>
    List.mem_cons_of_mem _ (hp.mem_iff.mp (List.mem_append_right _ ha))
  have hn : l.length = ws.length := by simpa using hw.length_eq.symm
  simpa [charge] using (late h 0 d ws l (fun _ hq => hq) hl hn).2.2 hw le_rfl

-- Even choosing all the shorter jobs late gives a nonnegative cost. Its total
-- processing time after the pivot is no more than the target late workload.
private theorem budget_le (h : Scale g p d ws) :
    budget g p d 0 ws + d ≤ (2 * ws.length + 1) * total g p d ws := by
  obtain ⟨e, l, hp, hw, he⟩ := choose_jobs g p d 0 (List.nil_sublist ws)
  have eq := late_eq h hp hw
  simp only [List.sum_nil] at he
  refine le_trans ?_ (Nat.mul_le_mul_left (2 * ws.length + 1)
    (show d + work l ≤ total g p d ws by unfold total; omega))
  omega

private theorem partition_of_cost (h : Scale g p d ws) {r : List Task}
    (hr : r.Perm (pool g p d ws)) (hc : cost 0 r ≤ cutoff g p d ws) :
    Partition.PartitionFeasible ws := by
  have len := hr.length_eq
  rw [pool, List.length_cons, (totals g p d 0 ws).1] at len
  have hs : ∃ e m l, r = e ++ m :: l ∧ l.length = ws.length := by
    have he := List.take_append_drop ws.length r
    have hn := List.length_drop (i := ws.length) (l := r)
    cases hdrop : r.drop ws.length with
    | nil => rw [hdrop, List.length_nil] at hn; omega
    | cons m l =>
      rw [hdrop] at he hn
      exact ⟨_, m, l, he.symm, by simp only [List.length_cons] at hn; omega⟩
  obtain ⟨e, m, l, rfl, hn⟩ := hs
  have hm := window h (hr.mem_iff.mp (List.mem_append_right _ List.mem_cons_self))
  have hl : l ⊆ pool g p d ws := fun a ha =>
    hr.mem_iff.mp (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
  have ht := total_eq h hr
  rw [work_append, work_cons, ← Nat.add_assoc] at ht
  obtain ⟨hb, he, _⟩ := late h 0 (work e + m.1) ws l (fun _ hq => hq) hl hn
  simp only [charge, Nat.zero_add, Nat.mul_zero, Nat.one_mul, ht] at hb he
  rw [cost_append, Nat.zero_add, cost, cutoff] at hc
  have := budget_le h
  -- At the middle slot, 2 * (C - d)⁺ ≥ C - d is tight only when C = d.
  have mid : work e + m.1 = d := by omega
  obtain ⟨s, hs, hw⟩ := read_choices (he (by omega))
  unfold total at ht
  exact ⟨s, hs, by omega⟩

private theorem cost_of_partition (h : Scale g p d ws) (hs : Partition.PartitionFeasible ws) :
    ∃ r : List Task, r.Perm (pool g p d ws) ∧ cost 0 r ≤ cutoff g p d ws := by
  obtain ⟨s, hs, hsum⟩ := hs
  obtain ⟨e, l, hp, hw, he⟩ := choose_jobs g p d 0 hs
  have hr : (e ++ (p, d) :: l).Perm (pool g p d ws) := List.perm_middle.trans (hp.cons _)
  have ht := total_eq h hr
  rw [work_append, work_cons] at ht
  have eq := late_eq h hp hw
  have hlate : d + work l = total g p d ws := by unfold total; omega
  rw [hlate] at eq
  have mid : work e + p = d := by dsimp only at ht; omega
  have early : cost 0 e = 0 := by
    refine on_time e 0 fun a ha => ?_
    have := window h (hr.mem_iff.mp (List.mem_append_left _ ha))
    omega
  refine ⟨_, hr, ?_⟩
  rw [cost_append, early, Nat.zero_add, Nat.zero_add, cost]
  dsimp only [cutoff]
  rw [mid]
  omega

/-! ### The encoded reduction -/

open Cslib.Complexity PolynomialEncoding BitstringEncoding

private abbrev Instance := RobotFlowShopThreeMachinesWeightedTardinessInstance

private def gap (xs : List ℕ) := xs.sum + 1

private def pivot (xs : List ℕ) := offset (gap xs) xs.length xs.sum + 1

private def due (xs : List ℕ) := pivot xs + baseWork (gap xs) (pivot xs) 0 xs + xs.sum

private def build (xs : List ℕ) : Instance :=
  ((pool (gap xs) (pivot xs) (due xs) xs).map robot, cutoff (gap xs) (pivot xs) (due xs) xs)

private theorem build_correct (xs : List ℕ) :
    Partition.PartitionFeasible xs ↔
      WellFormed (build xs) ∧ RobotFlowShopThreeMachinesWeightedTardinessFeasible (build xs) := by
  have h : Scale (gap xs) (pivot xs) (due xs) xs := ⟨Nat.lt_succ_self _, Nat.lt_succ_self _, rfl⟩
  have wf : WellFormed (build xs) := by
    intro j hj
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
    rfl
  rw [and_iff_right wf, build, robots _ _ (fun _ hj => (window h hj).1)]
  exact ⟨cost_of_partition h, fun ⟨_, hr, hc⟩ => partition_of_cost h hr hc⟩

-- The first frame output by the PARTITION membership machine is the sum in binary.
private theorem polySum : PolyRaw (fun xs : List ℕ => xs.sum) := by
  refine ⟨fun x => FrameLoop.firstFrame (Partition.reduceToSubsetSum x),
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp FrameLoop.polyFirstFrame,
    fun xs => ?_⟩
  simp [Partition.reduceToSubsetSum, bitDecode_bitEncode, Karp.encodeSS]

private theorem polyOffset {α : Type} [BitstringEncoding α] {g i z : α → ℕ}
    (hg : PolyRaw g) (hi : PolyRaw i) (hz : PolyRaw z) :
    PolyRaw (fun x => offset (g x) (i x) (z x)) := by
  have hi₂ := (PolyRaw.const 2).natMul hi
  exact (hg.natMul ((hi₂.natMul (hi.natAdd (.const 1))).natAdd (.const 1))).natAdd
    ((hi₂.natAdd (.const 1)).natMul hz)

private theorem polyBuild : PolyRaw build := by
  have hg : PolyRaw gap := polySum.natAdd (.const 1)
  have hp : PolyRaw pivot := (polyOffset hg PolyRaw.length polySum).natAdd (.const 1)
  have hxs : PolyRaw (fun q : List ℕ × ℕ × ℕ => q.1) := PolyRaw.fst
  have hi : PolyRaw (fun q : List ℕ × ℕ × ℕ => q.2.2) := PolyRaw.snd_snd
  have hlen : PolyRaw (fun q : List ℕ × ℕ × ℕ => duration (gap q.1) (pivot q.1) q.2.2) :=
    (hxs.comp hp).natAdd (((PolyRaw.const 4).natMul (hxs.comp hg)).natMul (hi.natAdd (.const 1)))
  have hb : PolyRaw (fun xs => baseWork (gap xs) (pivot xs) 0 xs) :=
    (PolyRaw.listMapIdx (h := fun xs : List ℕ => xs)
      (f := fun xs q => duration (gap xs) (pivot xs) q.2) PolyRaw.id hlen).comp polySum
  have hd : PolyRaw due := (hp.natAdd hb).natAdd polySum
  have hj {z : List ℕ × ℕ × ℕ → ℕ} (hz : PolyRaw z) :
      PolyRaw (fun q => piece (gap q.1) (pivot q.1) (due q.1) q.2.2 (z q)) :=
    (hlen.natAdd ((PolyRaw.const 2).natMul hz)).pair
      ((hxs.comp hd).natSub (polyOffset (hxs.comp hg) hi hz))
  have hjobs : PolyRaw (fun xs => pool (gap xs) (pivot xs) (due xs) xs) :=
    (hp.pair hd).cons (PolyRaw.listFlatMapIdx (h := fun xs : List ℕ => xs)
      (f := fun xs q => [piece (gap xs) (pivot xs) (due xs) q.2 0,
        piece (gap xs) (pivot xs) (due xs) q.2 q.1]) PolyRaw.id
      ((hj (.const 0)).cons (hj PolyRaw.snd_fst).singleton))
  have hscore : PolyRaw (fun q : List ℕ × ℕ × ℕ => best (gap q.1) (pivot q.1) (due q.1) q.2.2) := by
    have rank := ((PolyRaw.const 2).natMul hi).natAdd (.const 1)
    have quad := ((((PolyRaw.const 4).natMul hi).natMul hi).natAdd
      ((PolyRaw.const 8).natMul hi)).natAdd (.const 2)
    exact ((rank.natMul (hxs.comp hp)).natAdd ((PolyRaw.const 2).natMul (hxs.comp hd))).natAdd
      ((hxs.comp hg).natMul quad)
  have hm : PolyRaw (fun xs => budget (gap xs) (pivot xs) (due xs) 0 xs) :=
    (PolyRaw.listMapIdx (h := fun xs : List ℕ => xs)
      (f := fun xs q => best (gap xs) (pivot xs) (due xs) q.2) PolyRaw.id hscore).comp polySum
  have ht := (hd.natAdd hb).natAdd polySum
  have hn : PolyRaw (fun xs : List ℕ => 2 * xs.length + 1) :=
    ((PolyRaw.const 2).natMul PolyRaw.length).natAdd (.const 1)
  have hrobot : PolyRaw robot := PolyRaw.fst.pair
    ((PolyRaw.const 0).pair ((PolyRaw.snd.natAdd (.const 3)).pair (.const 1)))
  exact (PolyRaw.listMap (f := fun _ j => robot j) hjobs (PolyRaw.snd.comp hrobot)).pair
    (((hn.natMul ht).natSub (hm.natAdd hd)).natDiv (.const 2))

-- Malformed inputs map to an instance with a nonunit weight.
private def bad : Instance := ([(0, 0, 0, 0)], 0)

private def reduce (x : List Bool) := bitEncode ((bitDecode x).elim bad build)

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) polyBuild bad).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to ROBOT FLOW SHOP, TOTAL TARDINESS `F3;R1|p_ij=1;t_ik|ΣT_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Knust (1999), as recorded by Brucker and Knust; Hurink and
Knust (2001) for the model. -/
public theorem satDec_polyManyOneRed_robotFlowShopThreeMachinesTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopThreeMachinesTotalTardinessDec := by
  refine PolyManyOneRed.trans (Partition.partition_npComplete.2 _ SatVerifier.Machine.satDec_mem_NP)
    ⟨reduce, polyReduce, fun x => ?_⟩
  simp only [Partition.partitionDec, robotFlowShopThreeMachinesTotalTardinessDec, reduce,
    bitDecode_bitEncode]
  cases bitDecode (α := List ℕ) x with
  | none => simp [bad, WellFormed]
  | some xs => exact decide_eq_decide.mpr (build_correct xs)

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness
