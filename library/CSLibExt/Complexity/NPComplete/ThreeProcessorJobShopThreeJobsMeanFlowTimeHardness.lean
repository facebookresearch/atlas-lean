/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# THREE-PROCESSOR JOB-SHOP MEAN FLOW TIME with three jobs (J3|n=3|ΣC_i) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING (the
parent problem);
Yu. N. Sotskov and N. V. Shakhlevich, "NP-hardness of shop-scheduling problems with three
jobs", Discrete Applied Mathematics 59 (1995), 237-266, doi:10.1016/0166-218X(95)80004-N;
P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/, class `j_nop`, entry `J3|n=3|ΣC_i`
(minimal NP-hard in the ordinary sense, citing Sotskov and Shakhlevich 1995).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTimeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# SAT reduces to THREE-PROCESSOR JOB-SHOP MEAN FLOW TIME with three jobs

`satDec_polyManyOneRed_threeProcessorJobShopThreeJobsMeanFlowTime` reduces SAT to THREE-PROCESSOR
JOB-SHOP MEAN FLOW TIME with three jobs (`J3|n=3|ΣC_i`). The reduction goes through PARTITION; its
step from PARTITION is derived here.

For a list `as` of `n` weights with sum `s`, let `g = 2 * s + 1`. The instance `shop as g` has the
bound `80 * g * n + 70 * g + 6 * s + 2` on the total completion time and the following three jobs,
where `(l, p)` is a task of length `l` on processor `p`:

* job 1 has `n` periods `(2 * g, 1), (5 * g, 3), (2 * g, 1), (2 * g, 3), (9 * g, 2)` and then the
  task `(10 * g, 1)`;
* job 2 has the task `(10 * g, 2)`, then `n` of the same periods, then the task `(1, 1)`;
* job 3 has the tasks `(5 * g + 4 * a, 1), (1, 3)` for each weight `a`, in order, and then the task
  `(20 * g * (n + 2), 1)`.

It has a schedule within the bound if and only if some sublist of `as` sums to half of `s`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime

open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)
open TwoProcessorJobShopMeanFlowTime (TwoProcessorJobShopMeanFlowTimeFeasible)
open Finset (range)

/-! ### Schedules of three jobs -/

-- A slot `(t, l, p)`: a task of length `l` on processor `p` that starts at time `t`.
private abbrev Slot := ℕ × ℕ × ℕ

-- The two slots do not overlap if they are on the same processor.
private def Clear (p q : Slot) : Prop :=
  p.2.2 = q.2.2 → p.1 + p.2.1 ≤ q.1 ∨ q.1 + q.2.1 ≤ p.1

-- The slots `L` run the tasks of the job `J`, all of positive length, in order until time `c`.
private structure Line (J : List (ℕ × ℕ)) (L : List Slot) (c : ℕ) : Prop where
  map : L.map Prod.snd = J
  pos : ∀ p ∈ L, 0 < p.2.1
  ordered : L.Pairwise fun p q => p.1 + p.2.1 ≤ q.1
  last : ∃ M p, L = M ++ [p] ∧ p.1 + p.2.1 = c

private theorem feasible_of_lines {J₁ J₂ J₃ : List (ℕ × ℕ)} {L₁ L₂ L₃ : List Slot} {c₁ c₂ c₃ K : ℕ}
    (h₁ : Line J₁ L₁ c₁) (h₂ : Line J₂ L₂ c₂) (h₃ : Line J₃ L₃ c₃)
    (h₁₂ : ∀ p ∈ L₁, ∀ q ∈ L₂, Clear p q) (h₁₃ : ∀ p ∈ L₁, ∀ q ∈ L₃, Clear p q)
    (h₂₃ : ∀ p ∈ L₂, ∀ q ∈ L₃, Clear p q) (hK : c₁ + c₂ + c₃ ≤ K) :
    TwoProcessorJobShopMeanFlowTimeFeasible (3, [J₁, J₂, J₃], K) := by
  let L : Fin 3 → List Slot := ![L₁, L₂, L₃]
  have hL (j : Fin 3) : Line ([J₁, J₂, J₃].get j) (L j) (![c₁, c₂, c₃] j) := by
    fin_cases j <;> assumption
  have hsep (j j' : Fin 3) (hj : j < j') : ∀ p ∈ L j, ∀ q ∈ L j', Clear p q := by
    fin_cases j <;> fin_cases j' <;> first | assumption | exact absurd hj (by decide)
  have hlen (j : Fin 3) : (L j).length = ([J₁, J₂, J₃].get j).length := by
    rw [← (hL j).map, List.length_map]
  let slot (t : Task (3, [J₁, J₂, J₃], K)) : Slot := (L t.1)[t.2.1]'((hlen t.1).symm ▸ t.2.2)
  have hmem (t : Task (3, [J₁, J₂, J₃], K)) : slot t ∈ L t.1 := List.getElem_mem _
  have hcopy (t : Task (3, [J₁, J₂, J₃], K)) : ([J₁, J₂, J₃].get t.1).get t.2 = (slot t).2 := by
    rw [List.get_eq_getElem, List.getElem_of_eq (hL t.1).map.symm, List.getElem_map]
  have hl (t : Task (3, [J₁, J₂, J₃], K)) : taskLength _ t = (slot t).2.1 := by
    rw [taskLength, ← hcopy]
  have hp (t : Task (3, [J₁, J₂, J₃], K)) : taskProcessor _ t = (slot t).2.2 := by
    rw [taskProcessor, ← hcopy]
  have hlt (j : Fin 3) (k k' : Fin ([J₁, J₂, J₃].get j).length) (h : k.1 < k'.1) :
      (slot ⟨j, k⟩).1 + (slot ⟨j, k⟩).2.1 ≤ (slot ⟨j, k'⟩).1 :=
    List.pairwise_iff_getElem.mp (hL j).ordered _ _ _ _ h
  have key (t t' : Task (3, [J₁, J₂, J₃], K)) (h : taskProcessor _ t = taskProcessor _ t') :
      t = t' ∨ (slot t).1 + (slot t).2.1 ≤ (slot t').1 ∨
        (slot t').1 + (slot t').2.1 ≤ (slot t).1 := by
    rw [hp, hp] at h
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := t'
    rcases lt_trichotomy j j' with hj | rfl | hj
    · exact .inr (hsep j j' hj _ (hmem _) _ (hmem _) h)
    · rcases lt_trichotomy k k' with hk | rfl | hk
      · exact .inr (.inl (hlt j k k' hk))
      · exact .inl rfl
      · exact .inr (.inr (hlt j k' k hk))
    · exact .inr (hsep j' j hj _ (hmem _) _ (hmem _) h.symm).symm
  refine ⟨fun t => (slot t).1, fun t t' h he => ?_, fun t t' h he => ?_, fun j k k' h => ?_,
    ![c₁, c₂, c₃], fun j k h => ?_, (Fin.sum_univ_three _).trans_le hK⟩
  · have := (hL _).pos _ (hmem t)
    have := (hL _).pos _ (hmem t')
    beta_reduce at he
    exact (key t t' h).resolve_right (by omega)
  · have := (hL _).pos _ (hmem t)
    beta_reduce at he ⊢
    rw [hl]
    rcases key t t' h with rfl | h | h <;> omega
  · beta_reduce
    rw [hl]
    exact hlt j k k' (by omega)
  · beta_reduce
    rw [hl]
    obtain ⟨M, p, e, hc⟩ := (hL j).last
    have hk : (L j)[k.1]? = some (slot ⟨j, k⟩) := List.getElem?_eq_getElem _
    have hkM : k.1 = M.length := by
      have := hlen j
      rw [e, List.length_append] at this
      exact Nat.succ_inj.mp (h.trans this.symm)
    rw [e, hkM, List.getElem?_concat_length] at hk
    rw [← Option.some.inj hk, hc]

-- `s` starts the tasks of the job `J` in order, and the last one ends at time `c`.
private structure Runs (J : List (ℕ × ℕ)) (s : ℕ → ℕ) (c : ℕ) : Prop where
  next : ∀ m t t', J[m]? = some t → J[m + 1]? = some t' → s m + t.1 ≤ s (m + 1)
  last : ∀ m t, J[m]? = some t → m + 1 = J.length → s m + t.1 = c

-- Tasks of the jobs `J` and `J'` on the same processor do not overlap.
private def Apart (J : List (ℕ × ℕ)) (s : ℕ → ℕ) (J' : List (ℕ × ℕ)) (s' : ℕ → ℕ) : Prop :=
  ∀ m m' t t', J[m]? = some t → J'[m']? = some t' → t.2 = t'.2 →
    s m + t.1 ≤ s' m' ∨ s' m' + t'.1 ≤ s m

private theorem exists_starts {J₁ J₂ J₃ : List (ℕ × ℕ)} {K : ℕ}
    (h : TwoProcessorJobShopMeanFlowTimeFeasible (3, [J₁, J₂, J₃], K)) :
    ∃ (s₁ s₂ s₃ : ℕ → ℕ) (c₁ c₂ c₃ : ℕ), Runs J₁ s₁ c₁ ∧ Runs J₂ s₂ c₂ ∧ Runs J₃ s₃ c₃ ∧
      Apart J₁ s₁ J₂ s₂ ∧ Apart J₁ s₁ J₃ s₃ ∧ Apart J₂ s₂ J₃ s₃ ∧ c₁ + c₂ + c₃ ≤ K := by
  obtain ⟨σ, hinj, hmach, hch, C, hC, hK⟩ := h
  let s (j : Fin 3) (m : ℕ) : ℕ :=
    if h : m < ([J₁, J₂, J₃].get j).length then σ ⟨j, ⟨m, h⟩⟩ else 0
  have hs (j : Fin 3) {m : ℕ} {t : ℕ × ℕ} (h : ([J₁, J₂, J₃].get j)[m]? = some t) :
      ∃ k : Fin ([J₁, J₂, J₃].get j).length, k.1 = m ∧ s j m = σ ⟨j, k⟩ ∧
        ([J₁, J₂, J₃].get j).get k = t := by
    obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨⟨m, hm⟩, rfl, dite_eq_left hm, rfl⟩
  have hr (j : Fin 3) : Runs ([J₁, J₂, J₃].get j) (s j) (C j) := by
    refine ⟨fun m t t' ht ht' => ?_, fun m t ht hm => ?_⟩
    · obtain ⟨k, rfl, e, rfl⟩ := hs j ht
      obtain ⟨k', hk', e', -⟩ := hs j ht'
      rw [e, e']
      exact hch j k k' hk'
    · obtain ⟨k, rfl, e, rfl⟩ := hs j ht
      rw [e]
      exact (hC j k hm).symm
  have ha (j j' : Fin 3) (hj : j ≠ j') :
      Apart ([J₁, J₂, J₃].get j) (s j) ([J₁, J₂, J₃].get j') (s j') := by
    intro m m' t t' ht ht' hp
    obtain ⟨k, rfl, e, rfl⟩ := hs j ht
    obtain ⟨k', rfl, e', rfl⟩ := hs j' ht'
    rw [e, e']
    rcases lt_trichotomy (σ ⟨j, k⟩) (σ ⟨j', k'⟩) with hlt | he | hgt
    · exact .inl (hmach ⟨j', k'⟩ ⟨j, k⟩ hp.symm hlt)
    · exact (hj (congrArg Sigma.fst (hinj ⟨j, k⟩ ⟨j', k'⟩ hp he))).elim
    · exact .inr (hmach ⟨j, k⟩ ⟨j', k'⟩ hp hgt)
  exact ⟨s 0, s 1, s 2, C 0, C 1, C 2, hr 0, hr 1, hr 2, ha 0 1 (by decide), ha 0 2 (by decide),
    ha 1 2 (by decide), (Fin.sum_univ_three C).symm.trans_le hK⟩

/-! ### The instance -/

-- A period of the first two jobs. The lengths of its tasks sum to `20 * g`.
private def period (g : ℕ) : List (ℕ × ℕ) :=
  [(2 * g, 1), (5 * g, 3), (2 * g, 1), (2 * g, 3), (9 * g, 2)]

-- A lane: one period for each weight and then a task of length `e` on processor `1`.
private def lane (as : List ℕ) (g e : ℕ) : List (ℕ × ℕ) :=
  as.flatMap (fun _ => period g) ++ [(e, 1)]

-- The third job: an item, which is a task on processor `1`, for each weight, each followed by a
-- task of length `1`, and then a long task on processor `1`.
private def items (as : List ℕ) (g : ℕ) : List (ℕ × ℕ) :=
  as.flatMap (fun a => [(5 * g + 4 * a, 1), (1, 3)]) ++ [(20 * g * (as.length + 2), 1)]

private def shop (as : List ℕ) (g : ℕ) : JobShopSchedulingInstance :=
  (3, [lane as g (10 * g), (10 * g, 2) :: lane as g 1, items as g],
    80 * g * as.length + 70 * g + 6 * as.sum + 2)

-- Task `r` of block `k` and the last task of a job made of blocks of `c` tasks and one more task.
private theorem blocks_get {f : ℕ → List (ℕ × ℕ)} {c : ℕ} (hf : ∀ a, (f a).length = c)
    (as : List ℕ) (z : ℕ × ℕ) : (∀ k < as.length, ∀ r < c,
      (as.flatMap f ++ [z])[c * k + r]? = (f (as.getD k 0))[r]?) ∧
    (as.flatMap f ++ [z])[c * as.length]? = some z ∧
      c * as.length + 1 = (as.flatMap f ++ [z]).length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    have hs (m : ℕ) : (f a ++ (as.flatMap f ++ [z]))[c + m]? = (as.flatMap f ++ [z])[m]? := by
      rw [List.getElem?_append_right (by rw [hf]; omega), hf, Nat.add_sub_cancel_left]
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, Nat.mul_succ, Nat.add_comm _ c]
    refine ⟨fun k hk r hr => ?_, (hs _).trans h₂, by rw [List.length_append, hf, ← h₃, add_assoc]⟩
    cases k with
    | zero => simp [List.getElem?_append_left, hf, hr]
    | succ k =>
      rw [Nat.mul_succ, Nat.add_comm _ c, add_assoc, hs, h₁ k (by omega) r hr,
        List.getD_cons_succ]

private theorem lane_get {as : List ℕ} {g e k r : ℕ} (hk : k < as.length) (hr : r < 5) :
    (lane as g e)[5 * k + r]? = (period g)[r]? :=
  (blocks_get (f := fun _ => period g) (fun _ => rfl) as (e, 1)).1 k hk r hr

private theorem lane_last (as : List ℕ) (g e : ℕ) :
    (lane as g e)[5 * as.length]? = some (e, 1) ∧ 5 * as.length + 1 = (lane as g e).length :=
  (blocks_get (f := fun _ => period g) (fun _ => rfl) as (e, 1)).2

private theorem items_get {as : List ℕ} {g k r : ℕ} (hk : k < as.length) (hr : r < 2) :
    (items as g)[2 * k + r]? = [(5 * g + 4 * as.getD k 0, 1), (1, 3)][r]? :=
  (blocks_get (f := fun a => [(5 * g + 4 * a, 1), (1, 3)]) (fun _ => rfl) as _).1 k hk r hr

private theorem items_last (as : List ℕ) (g : ℕ) :
    (items as g)[2 * as.length]? = some (20 * g * (as.length + 2), 1) ∧
      2 * as.length + 1 = (items as g).length :=
  (blocks_get (f := fun a => [(5 * g + 4 * a, 1), (1, 3)]) (fun _ => rfl) as _).2

private theorem sum_getD (as : List ℕ) : ∑ i ∈ range as.length, as.getD i 0 = as.sum := by
  rw [Finset.sum_range, ← Fin.sum_univ_getElem]
  exact Finset.sum_congr rfl fun i _ => List.getD_eq_getElem _ _ i.2

private theorem range_map_getD (as : List ℕ) :
    (List.range as.length).map (as.getD · 0) = as := by
  simpa using Cslib.Complexity.CookLevin.InitFamily.map_range_getD as id

private theorem partitionFeasible_iff (as : List ℕ) : Partition.PartitionFeasible as ↔
    ∃ S ⊆ range as.length, 2 * ∑ i ∈ S, as.getD i 0 = as.sum := by
  have h := List.exists_sublist_map_sum_eq_iff (List.range as.length) List.nodup_range
    (as.getD · 0)
  simp only [range_map_getD, List.mem_range, ← Finset.mem_range] at h
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨S, hS, hSt⟩ := (h t.sum).mp ⟨t, ht, rfl⟩
    exact ⟨S, hS, by rw [hSt, ← he, Nat.mul_comm]⟩
  · rintro ⟨S, hS, he⟩
    obtain ⟨t, ht, hts⟩ := (h _).mpr ⟨S, hS, rfl⟩
    exact ⟨t, ht, by rw [hts, ← he, Nat.mul_comm]⟩

/-! ### From a schedule to a partition -/

-- Start times `x k`, `y k` and `z k` of the first, third and fifth tasks of the periods `k < n` of
-- a lane, and `x n` of its last task. The lane starts at time `o` or later. Its gap `k` is the time
-- between the first and the third task of period `k`.
private structure Lane (g n o : ℕ) (x y z : ℕ → ℕ) : Prop where
  zero : o ≤ x 0
  gap : ∀ k < n, x k + 7 * g ≤ y k
  tail : ∀ k < n, y k + 4 * g ≤ z k
  next : ∀ k < n, z k + 9 * g ≤ x (k + 1)

private theorem lane_of_runs {as : List ℕ} {g e o c : ℕ} {s : ℕ → ℕ}
    (h : Runs (lane as g e) s c) (ho : o ≤ s 0) :
    Lane g as.length o (fun k => s (5 * k)) (fun k => s (5 * k + 2)) (fun k => s (5 * k + 4)) := by
  have hn (k r : ℕ) (hk : k < as.length) (hr : r < 4) :
      s (5 * k + r) + ((period g).getD r (0, 0)).1 ≤ s (5 * k + (r + 1)) := by
    have h₁ := lane_get (g := g) (e := e) hk (show r < 5 by omega)
    have h₂ := lane_get (g := g) (e := e) hk (show r + 1 < 5 by omega)
    interval_cases r <;> exact h.next _ _ _ h₁ h₂
  refine ⟨ho, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · have h₀ : s (5 * k) + 2 * g ≤ s (5 * k + 1) := hn k 0 hk (by omega)
    have h₁ : s (5 * k + 1) + 5 * g ≤ s (5 * k + 2) := hn k 1 hk (by omega)
    omega
  · have h₂ : s (5 * k + 2) + 2 * g ≤ s (5 * k + 3) := hn k 2 hk (by omega)
    have h₃ : s (5 * k + 3) + 2 * g ≤ s (5 * k + 4) := hn k 3 hk (by omega)
    omega
  · have := (lane_last as g e).2
    exact h.next _ _ _ (lane_get hk (r := 4) (by omega)) (List.getElem?_eq_getElem (by omega))

namespace Lane

variable {g n o : ℕ} {x y z : ℕ → ℕ}

private theorem mono (h : Lane g n o x y z) {k d : ℕ} (hd : k + d ≤ n) :
    x k + 20 * g * d ≤ x (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := ih (by omega)
    have := h.gap (k + d) (by omega)
    have := h.tail (k + d) (by omega)
    have := h.next (k + d) (by omega)
    change x k + (20 * g * d + 20 * g) ≤ x (k + d + 1)
    omega

private theorem le_start (h : Lane g n o x y z) {k : ℕ} (hk : k ≤ n) : o + 20 * g * k ≤ x k := by
  have := h.mono (k := 0) (d := k) (by omega)
  have := h.zero
  rw [Nat.zero_add] at *
  omega

private theorem start_le (h : Lane g n o x y z) {k : ℕ} (hk : k ≤ n) :
    x k + 20 * g * n ≤ x n + 20 * g * k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have := h.mono (d := d) le_rfl
  rw [Nat.mul_add]
  omega

-- An interval on processor `1` that ends by `x n` lies before `x 0` or between `x k` and
-- `x (k + 1)` for some `k < n`.
private theorem locate {t l : ℕ} (hx : ∀ k < n, t + l ≤ x k ∨ x k + 2 * g ≤ t) (ht : t + l ≤ x n) :
    t + l ≤ x 0 ∨ ∃ k < n, x k + 2 * g ≤ t ∧ t + l ≤ x (k + 1) := by
  induction n with
  | zero => exact .inl ht
  | succ n ih =>
    rcases hx n n.lt_succ_self with h | h
    · exact (ih (fun k hk => hx k (by omega)) h).imp_right fun ⟨k, hk, h⟩ => ⟨k, by omega, h⟩
    · exact .inr ⟨n, by omega, h, ht⟩

-- Such an interval of length `l` delays `x n` by at least `l - 18 * g`.
private theorem delay_of_interval (h : Lane g n o x y z) (ho : o ≤ 10 * g) {t l : ℕ}
    (hx : ∀ k < n, t + l ≤ x k ∨ x k + 2 * g ≤ t) (ht : t + l ≤ x n) :
    o + 20 * g * n + l ≤ x n + 18 * g := by
  rcases locate hx ht with h' | ⟨k, hk, h', h''⟩
  · have := h.start_le n.zero_le
    rw [Nat.mul_zero] at this
    omega
  · have := h.start_le (k := k + 1) hk
    have := h.le_start (k := k) hk.le
    rw [Nat.mul_succ] at *
    omega

-- The items `i ∈ S`, of weights `a i`, run in gaps of the lane and delay it by `4 * a i` each.
private theorem delay_of_items (h : Lane g n o x y z) (hg : 0 < g) {N : ℕ} {τ a : ℕ → ℕ}
    (ha : 4 * ∑ i ∈ range N, a i ≤ 5 * g)
    (hτ : ∀ i j, i < j → j ≤ N → τ i + (5 * g + 4 * a i) ≤ τ j)
    (hx : ∀ i < N, ∀ k < n, τ i + (5 * g + 4 * a i) ≤ x k ∨ x k + 2 * g ≤ τ i) {S : Finset ℕ}
    (hS : ∀ i ∈ S, ∃ k < n, x k + 2 * g ≤ τ i ∧ τ i + (5 * g + 4 * a i) ≤ y k) {m k : ℕ}
    (hm : m ≤ N) (hk : k ≤ n) (hb : ∀ i < m, τ i + (5 * g + 4 * a i) ≤ x k) :
    o + 20 * g * k + 4 * ∑ i ∈ range m with i ∈ S, a i ≤ x k := by
  induction m generalizing k with
  | zero => simpa using h.le_start hk
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hmS
    · -- item `m` runs in gap `l` for some `l < k`
      obtain ⟨l, hl, h₁, h₂⟩ := hS m hmS
      have hlk : l < k := by
        by_contra hle
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hle)
        have := h.mono hl.le
        have := hb m m.lt_succ_self
        omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlk
      rw [Finset.sum_insert (by simp), show 20 * g * (l + d + 1) =
        20 * g * l + 20 * g * d + 20 * g by ring]
      have h₃ := h.mono (k := l + 1) (d := d) (by omega)
      rw [show l + 1 + d = l + d + 1 by omega] at h₃
      have := h.tail l hl
      have := h.next l hl
      suffices o + 20 * g * l + 4 * ∑ i ∈ range m with i ∈ S, a i + 2 * g ≤ τ m by omega
      by_cases hall : ∀ i < m, τ i + (5 * g + 4 * a i) ≤ x l
      · have := ih (by omega) hl.le hall
        omega
      · -- otherwise an earlier item runs in gap `l` too, and takes longer than all delays together
        push Not at hall
        obtain ⟨i, hi, hlt⟩ := hall
        have := (hx i (by omega) l hl).resolve_left (by omega)
        have := hτ i m hi (by omega)
        have := h.le_start hl.le
        have : ∑ i ∈ range m with i ∈ S, a i ≤ ∑ i ∈ range N, a i :=
          Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans
            (Finset.range_mono (by omega)))
        omega
    · exact ih (by omega) hk fun i hi => hb i (by omega)

end Lane

-- The interval `[t, t + l)` on processor `1` overlaps no task of the lane, whose last task has
-- length `e`.
private def Avoids (g n e : ℕ) (x y : ℕ → ℕ) (t l : ℕ) : Prop :=
  (∀ k < n, (t + l ≤ x k ∨ x k + 2 * g ≤ t) ∧ (t + l ≤ y k ∨ y k + 2 * g ≤ t)) ∧
    (t + l ≤ x n ∨ x n + e ≤ t)

private theorem avoids_of_apart {as : List ℕ} {g e l m : ℕ} {J : List (ℕ × ℕ)} {s s' : ℕ → ℕ}
    (h : Apart (lane as g e) s J s') (hm : J[m]? = some (l, 1)) :
    Avoids g as.length e (fun k => s (5 * k)) (fun k => s (5 * k + 2)) (s' m) l :=
  ⟨fun _ hk => ⟨(h _ _ _ _ (lane_get hk (r := 0) (by omega)) hm rfl).symm,
    (h _ _ _ _ (lane_get hk (r := 2) (by omega)) hm rfl).symm⟩,
    (h _ _ _ _ (lane_last as g e).1 hm rfl).symm⟩

-- `τ i` is the start time of item `i < n`, `τ n` that of the long task of the third job, and `u`
-- that of the first task of the second job.
private theorem exists_half {g n u : ℕ} {a x₁ y₁ z₁ x₂ y₂ z₂ τ : ℕ → ℕ}
    (hg : g = 2 * ∑ i ∈ range n, a i + 1) (h₁ : Lane g n 0 x₁ y₁ z₁)
    (h₂ : Lane g n (10 * g) x₂ y₂ z₂) (hu : u + 10 * g ≤ x₂ 0)
    (hτ : ∀ i < n, τ i + (5 * g + 4 * a i) ≤ τ (i + 1))
    (hτ₁ : ∀ i < n, Avoids g n (10 * g) x₁ y₁ (τ i) (5 * g + 4 * a i))
    (hτ₂ : ∀ i < n, Avoids g n 1 x₂ y₂ (τ i) (5 * g + 4 * a i))
    (hn₁ : Avoids g n (10 * g) x₁ y₁ (τ n) (20 * g * (n + 2)))
    (hn₂ : Avoids g n 1 x₂ y₂ (τ n) (20 * g * (n + 2)))
    (hz : ∀ k < n, ∀ l < n, z₁ k + 9 * g ≤ z₂ l ∨ z₂ l + 9 * g ≤ z₁ k)
    (hzu : ∀ k < n, z₁ k + 9 * g ≤ u ∨ u + 10 * g ≤ z₁ k)
    (hK : (x₁ n + 10 * g) + (x₂ n + 1) + (τ n + 20 * g * (n + 2)) ≤
      80 * g * n + 70 * g + 6 * ∑ i ∈ range n, a i + 2) :
    ∃ S ⊆ range n, 2 * ∑ i ∈ S, a i = ∑ i ∈ range n, a i := by
  classical
  have hlt (i j : ℕ) (hij : i < j) (hj : j ≤ n) : τ i + (5 * g + 4 * a i) ≤ τ j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := hτ j (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
      · have := ih h (by omega)
        omega
      · exact this
  rw [show 20 * g * (n + 2) = 20 * g * n + 40 * g by ring] at hn₁ hn₂ hK
  rw [show 80 * g * n = 4 * (20 * g * n) by ring] at hK
  have b₁ := h₁.le_start le_rfl
  have b₂ := h₂.le_start le_rfl
  -- the long task runs after both lanes, and every item before the last tasks of the lanes
  have hF₁ : x₁ n + 10 * g ≤ τ n := hn₁.2.resolve_left fun h => by
    have := h₁.delay_of_interval (Nat.zero_le _) (fun k hk => (hn₁.1 k hk).1) h
    omega
  have hF₂ : x₂ n + 1 ≤ τ n := hn₂.2.resolve_left fun h => by
    have := h₂.delay_of_interval le_rfl (fun k hk => (hn₂.1 k hk).1) h
    omega
  have hT₁ (i : ℕ) (hi : i < n) : τ i + (5 * g + 4 * a i) ≤ x₁ n :=
    (hτ₁ i hi).2.resolve_right fun h => by
      have := hlt i n hi le_rfl
      omega
  have hT₂ (i : ℕ) (hi : i < n) : τ i + (5 * g + 4 * a i) ≤ x₂ n :=
    (hτ₂ i hi).2.resolve_right fun h => by
      have := hlt i n hi le_rfl
      omega
  -- every item runs in a gap of one of the lanes
  let S (x y : ℕ → ℕ) : Finset ℕ :=
    {i ∈ range n | ∃ k < n, x k + 2 * g ≤ τ i ∧ τ i + (5 * g + 4 * a i) ≤ y k}
  have hsub (x y : ℕ → ℕ) : S x y ⊆ range n := Finset.filter_subset _ _
  have hS : S x₁ y₁ ∪ S x₂ y₂ = range n := by
    refine (Finset.union_subset (hsub _ _) (hsub _ _)).antisymm fun i hi => ?_
    simp only [S, Finset.mem_union, Finset.mem_filter, hi, true_and]
    rw [Finset.mem_range] at hi
    by_contra hbad
    push Not at hbad
    rcases Lane.locate (fun k hk => ((hτ₁ i hi).1 k hk).1) (hT₁ i hi) with
      h | ⟨k, hk, hk₁, hk₂⟩
    · have := h₁.start_le n.zero_le
      rw [Nat.mul_zero] at this
      omega
    · have := hbad.1 k hk hk₁
      have := ((hτ₁ i hi).1 k hk).2
      have := h₁.le_start hk.le
      have := h₁.gap k hk
      have := h₁.tail k hk
      have := h₁.next k hk
      have l₁ := h₁.start_le (k := k + 1) hk
      rw [Nat.mul_succ] at l₁
      rcases Lane.locate (fun k hk => ((hτ₂ i hi).1 k hk).1) (hT₂ i hi) with
        h | ⟨l, hl, hl₁, hl₂⟩
      · have l₂ := h₂.start_le n.zero_le
        rw [Nat.mul_zero] at l₂
        have := hzu k hk
        omega
      · have := hbad.2 l hl hl₁
        have := ((hτ₂ i hi).1 l hl).2
        have := h₂.le_start hl.le
        have := h₂.gap l hl
        have := h₂.tail l hl
        have := h₂.next l hl
        have l₂ := h₂.start_le (k := l + 1) hl
        rw [Nat.mul_succ] at l₂
        have := hz k hk l hl
        omega
  have d₁ := h₁.delay_of_items (by omega) (by omega) hlt (fun i hi k hk => ((hτ₁ i hi).1 k hk).1)
    (S := S x₁ y₁) (fun i hi => (Finset.mem_filter.mp hi).2) le_rfl le_rfl hT₁
  have d₂ := h₂.delay_of_items (by omega) (by omega) hlt (fun i hi k hk => ((hτ₂ i hi).1 k hk).1)
    (S := S x₂ y₂) (fun i hi => (Finset.mem_filter.mp hi).2) le_rfl le_rfl hT₂
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub _ _)] at d₁ d₂
  have hsum := Finset.sum_union_inter (s₁ := S x₁ y₁) (s₂ := S x₂ y₂) (f := a)
  rw [hS] at hsum
  exact ⟨S x₁ y₁, hsub _ _, by omega⟩

private theorem partition_of_feasible {as : List ℕ} {g : ℕ} (hg : g = 2 * as.sum + 1)
    (h : TwoProcessorJobShopMeanFlowTimeFeasible (shop as g)) : Partition.PartitionFeasible as := by
  obtain ⟨s₁, s₂, s₃, c₁, c₂, c₃, r₁, r₂, r₃, a₁₂, a₁₃, a₂₃, hK⟩ := exists_starts h
  obtain ⟨p₁, q₁⟩ := lane_last as g (10 * g)
  obtain ⟨p₂, q₂⟩ := lane_last as g 1
  obtain ⟨p₃, q₃⟩ := items_last as g
  have r₂' : Runs (lane as g 1) (fun m => s₂ (m + 1)) c₂ :=
    ⟨fun m => r₂.next (m + 1), fun m t ht hm => r₂.last (m + 1) t ht (congrArg (· + 1) hm)⟩
  have a₂₃' : Apart (lane as g 1) (fun m => s₂ (m + 1)) (items as g) s₃ := fun m => a₂₃ (m + 1)
  have hu : s₂ 0 + 10 * g ≤ s₂ 1 :=
    r₂.next 0 (10 * g, 2) _ rfl (List.getElem?_eq_getElem (by rw [List.length_cons]; omega))
  rw [partitionFeasible_iff, ← sum_getD]
  refine exists_half (τ := fun k => s₃ (2 * k)) (by rw [sum_getD, hg])
    (lane_of_runs r₁ (Nat.zero_le _)) (lane_of_runs r₂' (le_trans (Nat.le_add_left _ _) hu)) hu
    (fun i hi => ?_) (fun i hi => avoids_of_apart a₁₃ (items_get hi (r := 0) (by omega)))
    (fun i hi => avoids_of_apart a₂₃' (items_get hi (r := 0) (by omega))) (avoids_of_apart a₁₃ p₃)
    (avoids_of_apart a₂₃' p₃) (fun k hk l hl => ?_) (fun k hk => ?_) ?_
  · have h₁ : s₃ (2 * i) + (5 * g + 4 * as.getD i 0) ≤ s₃ (2 * i + 1) :=
      r₃.next _ _ _ (items_get hi (r := 0) (by omega)) (items_get hi (r := 1) (by omega))
    have h₂ : s₃ (2 * i + 1) + 1 ≤ s₃ (2 * (i + 1)) :=
      r₃.next _ _ _ (items_get hi (r := 1) (by omega)) (List.getElem?_eq_getElem (by omega))
    omega
  · exact a₁₂ (5 * k + 4) (5 * l + 4 + 1) (9 * g, 2) (9 * g, 2) (lane_get hk (by omega))
      (lane_get hl (r := 4) (by omega)) rfl
  · exact a₁₂ (5 * k + 4) 0 (9 * g, 2) (10 * g, 2) (lane_get hk (by omega)) rfl rfl
  · rw [sum_getD]
    have e₁ := r₁.last _ _ p₁ q₁
    have e₂ := r₂'.last _ _ p₂ q₂
    have e₃ := r₃.last _ _ p₃ q₃
    rw [← e₁, ← e₂, ← e₃] at hK
    exact hK

/-! ### From a partition to a schedule -/

-- The slots of a lane that starts at time `o`: period `k` starts `D k` late, and the last task, of
-- length `e`, starts `D n` late.
private def laneSlots (g o e n : ℕ) (D : ℕ → ℕ) : List Slot :=
  (List.range n).flatMap (fun k => [(o + 20 * g * k + D k, 2 * g, 1),
    (o + 20 * g * k + 2 * g + D k, 5 * g, 3), (o + 20 * g * k + 7 * g + D (k + 1), 2 * g, 1),
    (o + 20 * g * k + 9 * g + D (k + 1), 2 * g, 3),
    (o + 20 * g * k + 11 * g + D (k + 1), 9 * g, 2)]) ++ [(o + 20 * g * n + D n, e, 1)]

-- The slots of the third job: item `k`, of weight `a k`, starts at time `t k`, and the long task at
-- time `t n`.
private def itemSlots (g n : ℕ) (a t : ℕ → ℕ) : List Slot :=
  (List.range n).flatMap (fun k => [(t k, 5 * g + 4 * a k, 1), (t k + 5 * g + 4 * a k, 1, 3)]) ++
    [(t n, 20 * g * (n + 2), 1)]

private theorem mem_laneSlots {g o e n : ℕ} {D : ℕ → ℕ} {p : Slot} :
    p ∈ laneSlots g o e n D ↔ (∃ k < n, p = (o + 20 * g * k + D k, 2 * g, 1) ∨
      p = (o + 20 * g * k + 2 * g + D k, 5 * g, 3) ∨
      p = (o + 20 * g * k + 7 * g + D (k + 1), 2 * g, 1) ∨
      p = (o + 20 * g * k + 9 * g + D (k + 1), 2 * g, 3) ∨
      p = (o + 20 * g * k + 11 * g + D (k + 1), 9 * g, 2)) ∨ p = (o + 20 * g * n + D n, e, 1) := by
  simp [laneSlots]

private theorem mem_itemSlots {g n : ℕ} {a t : ℕ → ℕ} {p : Slot} :
    p ∈ itemSlots g n a t ↔ (∃ k < n, p = (t k, 5 * g + 4 * a k, 1) ∨
      p = (t k + 5 * g + 4 * a k, 1, 3)) ∨ p = (t n, 20 * g * (n + 2), 1) := by
  simp [itemSlots]

private theorem step {g k l : ℕ} (h : k < l) : 20 * g * k + 20 * g ≤ 20 * g * l :=
  (Nat.mul_succ _ _).symm.trans_le (Nat.mul_le_mul_left _ h)

private theorem steps (g k l : ℕ) : k = l ∨ 20 * g * k + 20 * g ≤ 20 * g * l ∨
    20 * g * l + 20 * g ≤ 20 * g * k := by
  rcases lt_trichotomy k l with h | h | h
  · exact .inr (.inl (step h))
  · exact .inl h
  · exact .inr (.inr (step h))

private theorem late {g k l : ℕ} {D : ℕ → ℕ} (hD : Monotone D) (h : k < l) :
    D k ≤ D (k + 1) ∧ D (k + 1) ≤ D l ∧ 20 * g * k + 20 * g ≤ 20 * g * l :=
  ⟨hD (Nat.le_add_right k 1), hD h, step h⟩

private theorem line_lane {as : List ℕ} {n g o e : ℕ} {D : ℕ → ℕ} (hn : as.length = n)
    (hD : Monotone D) (hg : 0 < g) (he : 0 < e) :
    Line (lane as g e) (laneSlots g o e n D) (o + 20 * g * n + D n + e) := by
  refine ⟨?_, fun p hp => ?_, ?_, _, _, rfl, rfl⟩
  · subst hn
    rw [laneSlots, lane, List.map_append, List.map_flatMap]
    conv_rhs => rw [← range_map_getD as, List.flatMap_map]
    rfl
  · rcases mem_laneSlots.mp hp with ⟨k, -, rfl | rfl | rfl | rfl | rfl⟩ | rfl <;> simp only <;>
      omega
  · simp only [laneSlots, List.pairwise_append, List.pairwise_flatMap, List.pairwise_cons,
      List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, false_imp_iff, implies_true, and_true, true_and]
    refine ⟨⟨fun k _ => ?_, List.pairwise_lt_range.imp fun {k l} h => ?_⟩, ?_⟩
    · have := hD (Nat.le_add_right k 1)
      omega
    · have := late (g := g) hD h
      have := hD (Nat.le_add_right l 1)
      omega
    · rintro p ⟨k, h, hp⟩
      have := late (g := g) hD h
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

private theorem line_items {as : List ℕ} {n g : ℕ} {t : ℕ → ℕ} (hn : as.length = n) (hg : 0 < g)
    (ht : ∀ i j, i < j → j ≤ n → t i + 5 * g + 4 * as.getD i 0 + 1 ≤ t j) :
    Line (items as g) (itemSlots g n (as.getD · 0) t) (t n + 20 * g * (n + 2)) := by
  refine ⟨?_, fun p hp => ?_, ?_, _, _, rfl, rfl⟩
  · subst hn
    rw [itemSlots, items, List.map_append, List.map_flatMap]
    conv_rhs => rw [← range_map_getD as, List.flatMap_map, List.length_map, List.length_range]
    rfl
  · rcases mem_itemSlots.mp hp with ⟨k, -, rfl | rfl⟩ | rfl <;> simp only <;> try omega
    exact Nat.mul_pos (by omega) (by omega)
  · simp only [itemSlots, List.pairwise_append, List.pairwise_flatMap, List.pairwise_cons,
      List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, false_imp_iff, implies_true, and_true, true_and]
    refine ⟨⟨fun k _ => by omega, List.pairwise_lt_range.imp_of_mem fun {k l} _ hl h => ?_⟩, ?_⟩
    · have := ht k l h (List.mem_range.mp hl).le
      omega
    · rintro p ⟨k, h, hp⟩
      have := ht k n h le_rfl
      rcases hp with rfl | rfl <;> simp only <;> omega

private theorem lanes_clear {g n : ℕ} {D E : ℕ → ℕ} (hD : Monotone D) (hE : Monotone E)
    (hDg : D n < g) (hDE : D n = E n) {p q : Slot} (hp : p ∈ laneSlots g 0 (10 * g) n D)
    (hq : q ∈ laneSlots g (10 * g) 1 n E) : Clear p q := by
  intro h
  rcases mem_laneSlots.mp hp with ⟨k, hk, hp⟩ | rfl <;>
    rcases mem_laneSlots.mp hq with ⟨l, hl, hq⟩ | rfl
  · have := late (g := g) hD hk
    have := late (g := g) hE hl
    rcases steps g k l with rfl | hkl <;> rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only at h ⊢ <;> omega
  · have := late (g := g) hD hk
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only at h ⊢ <;> omega
  · have := late (g := g) hE hl
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only at h ⊢ <;> omega
  · simp only
    omega

-- Item `k` starts with gap `k` of the lane, or runs half a period later or earlier, while the lane
-- is not on processor `1`.
private theorem items_clear {g o e n : ℕ} {D a t : ℕ → ℕ} (hD : Monotone D) (hDg : D n < g)
    (hi : ∀ k < n, (t k = o + 20 * g * k + 2 * g + D k ∧ D (k + 1) = D k + 4 * a k) ∨
      (o + 20 * g * k + 12 * g ≤ t k ∧ t k + 4 * a k < o + 20 * g * k + 13 * g) ∨
      (o + 20 * g * k ≤ t k + 8 * g ∧ t k + 4 * a k + 7 * g < o + 20 * g * k))
    (hn : o + 20 * g * n + D n + e ≤ t n) {p q : Slot} (hp : p ∈ laneSlots g o e n D)
    (hq : q ∈ itemSlots g n a t) : Clear p q := by
  intro h
  rcases mem_laneSlots.mp hp with ⟨k, hk, hp⟩ | rfl <;>
    rcases mem_itemSlots.mp hq with ⟨l, hl, hq⟩ | rfl
  · have := late (g := g) hD hk
    have := late (g := g) hD hl
    have := hi l hl
    rcases steps g k l with rfl | hkl <;> rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl <;> simp only at h ⊢ <;> omega
  · have := late (g := g) hD hk
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only at h ⊢ <;> omega
  · have := late (g := g) hD hl
    have := hi l hl
    rcases hq with rfl | rfl <;> simp only at h ⊢ <;> omega
  · simp only
    omega

private theorem feasible_of_partition {as : List ℕ} {g : ℕ} (hg : g = 2 * as.sum + 1)
    (h : Partition.PartitionFeasible as) : TwoProcessorJobShopMeanFlowTimeFeasible (shop as g) := by
  obtain ⟨S, hS, hhalf⟩ := (partitionFeasible_iff as).mp h
  obtain ⟨n, hn⟩ : ∃ n, as.length = n := ⟨_, rfl⟩
  rw [hn] at hS
  -- the items in `S` run in the first lane and the others in the second one
  let D (k : ℕ) := ∑ i ∈ range k, if i ∈ S then 4 * as.getD i 0 else 0
  let E (k : ℕ) := ∑ i ∈ range k, if i ∈ S then 0 else 4 * as.getD i 0
  have hD : Monotone D := fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hE : Monotone E := fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hDn : D n = 2 * as.sum := by
    simp only [D, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
      ← Finset.mul_sum, ← hhalf]
    omega
  have hDE : D n + E n = 4 * as.sum := by
    rw [← sum_getD, hn, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  let t (k : ℕ) := if k = n then 20 * g * n + 11 * g else
    if k ∈ S then 20 * g * k + 2 * g + D k else 20 * g * k + 12 * g + E k
  have ht : t n = 20 * g * n + 11 * g := ite_eq_left rfl
  have hi (k : ℕ) (hk : k < n) :
      (t k = 20 * g * k + 2 * g + D k ∧ D (k + 1) = D k + 4 * as.getD k 0) ∨
        (t k = 20 * g * k + 12 * g + E k ∧ E (k + 1) = E k + 4 * as.getD k 0) := by
    simp only [t, D, E, Finset.sum_range_succ, hk.ne, ite_false]
    by_cases hkS : k ∈ S <;> simp [hkS]
  have ord (i j : ℕ) (hij : i < j) (hj : j ≤ n) : t i + 5 * g + 4 * as.getD i 0 + 1 ≤ t j := by
    have := hi i (by omega)
    have := late (g := g) hD (show i < n by omega)
    have := late (g := g) hE (show i < n by omega)
    have := step (g := g) hij
    rcases hj.lt_or_eq with hj | rfl
    · have := hi j hj
      omega
    · omega
  have l₂ := line_lane (o := 10 * g) hn hE (show 0 < g by omega) one_pos
  refine feasible_of_lines (line_lane (o := 0) (D := D) hn hD (by omega) (by omega))
    (L₂ := (0, 10 * g, 2) :: laneSlots g (10 * g) 1 n E) (c₂ := 10 * g + 20 * g * n + E n + 1)
    ⟨congrArg _ l₂.map, List.forall_mem_cons.mpr ⟨show 0 < 10 * g by omega, l₂.pos⟩,
      List.pairwise_cons.mpr ⟨fun p hp => ?_, l₂.ordered⟩, _ :: _, _, rfl, rfl⟩
    (line_items hn (by omega) ord) (fun p hp q hq => ?_) (fun p hp q hq => ?_)
    (fun p hp q hq => ?_) ?_
  · rcases mem_laneSlots.mp hp with ⟨k, -, rfl | rfl | rfl | rfl | rfl⟩ | rfl <;> simp only <;>
      omega
  · rcases List.mem_cons.mp hq with rfl | hq
    · intro h
      rcases mem_laneSlots.mp hp with ⟨k, -, rfl | rfl | rfl | rfl | rfl⟩ | rfl <;>
        simp only at h ⊢ <;> omega
    · exact lanes_clear hD hE (by omega) (by omega) hp hq
  · refine items_clear hD (by omega) (fun k hk => ?_) (by omega) hp hq
    have := hi k hk
    have := late (g := g) hD hk
    have := late (g := g) hE hk
    omega
  · rcases List.mem_cons.mp hp with rfl | hp
    · intro h
      rcases mem_itemSlots.mp hq with ⟨k, -, rfl | rfl⟩ | rfl <;> simp at h
    · refine items_clear hE (by omega) (fun k hk => ?_) (by omega) hp hq
      have := hi k hk
      have := late (g := g) hD hk
      have := late (g := g) hE hk
      omega
  · rw [hn, ht, show 20 * g * (n + 2) = 20 * g * n + 40 * g by ring,
      show 80 * g * n = 4 * (20 * g * n) by ring]
    omega

/-! ### The reduction -/

private theorem lane_chain (as : List ℕ) (g e : ℕ) :
    (lane as g e).IsChain fun t t' => t.2 ≠ t'.2 := by
  induction as with
  | nil => exact .singleton _
  | cons a as ih =>
    cases as with
    | nil => simp [lane, period]
    | cons b as => simpa [lane, period] using ih

private theorem items_chain (as : List ℕ) (g : ℕ) (z : ℕ) :
    (as.flatMap (fun a => [(5 * g + 4 * a, 1), (1, 3)]) ++ [(z, 1)]).IsChain
      fun t t' : ℕ × ℕ => t.2 ≠ t'.2 := by
  induction as with
  | nil => exact .singleton _
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b as => simpa using ih

private theorem shop_wellFormed (as : List ℕ) (g : ℕ) :
    ThreeProcessorJobShopThreeJobs.RestrictedWellFormed (shop as g) := by
  have hl (e : ℕ) : ∀ t ∈ lane as g e, 1 ≤ t.2 ∧ t.2 ≤ 3 := by
    simp only [lane, period, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro t (⟨-, -, rfl | rfl | rfl | rfl | rfl⟩ | rfl) <;> simp
  have hi : ∀ t ∈ items as g, 1 ≤ t.2 ∧ t.2 ≤ 3 := by
    simp only [items, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (⟨-, -, rfl | rfl⟩ | rfl) <;> simp
  have hc : ((10 * g, 2) :: lane as g 1).IsChain fun t t' => t.2 ≠ t'.2 := by
    have := lane_chain as g 1
    cases as with
    | nil => simp [lane]
    | cons a as => simpa [lane, period] using this
  refine ⟨⟨Nat.succ_pos _, ?_, ?_, ?_, Nat.succ_pos _⟩, rfl, rfl⟩ <;>
    simp only [shop, List.forall_mem_cons]
  · simp [lane, items]
  · exact ⟨hl _, ⟨by simp, hl _⟩, hi, by simp⟩
  · exact ⟨lane_chain as g _, hc, items_chain as g _, by simp⟩

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open PolyRaw (pair fst snd natAdd natMul const singleton cons append listFlatMap)

private theorem size_foldl_le (l : List ℕ) (c : ℕ) :
    (l.foldl (fun c a => c + a) c).size ≤ c.size + (bitEncode l).length := by
  induction l generalizing c with
  | nil => exact Nat.le_add_right _ _
  | cons a l ih =>
    have h : (c + a).size ≤ c.size + a.size + 1 := by
      have h₁ := c.lt_size_self.trans_le (Nat.pow_le_pow_right two_pos (c.size.le_add_right a.size))
      have h₂ := a.lt_size_self.trans_le (Nat.pow_le_pow_right two_pos (a.size.le_add_left c.size))
      rw [Nat.size_le, Nat.pow_succ]
      omega
    have := ih (c + a)
    rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    omega

private theorem polySum : PolyRaw fun as : List ℕ => as.sum := by
  have h := PolyRaw.foldl (natAdd (fst (α := ℕ) (β := ℕ)) snd) Polynomial.X fun c l => by
    have : (l.foldl (fun c a => (c, a).1 + (c, a).2) c).size ≤ _ := size_foldl_le l c
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode]
    omega
  exact ((pair (const 0) PolyRaw.id).comp h).congr fun as => List.sum_eq_foldl.symm

private theorem polyPeriod : PolyRaw period :=
  cons (pair (natMul (const 2) PolyRaw.id) (const 1))
    (cons (pair (natMul (const 5) PolyRaw.id) (const 3))
      (cons (pair (natMul (const 2) PolyRaw.id) (const 1))
        (cons (pair (natMul (const 2) PolyRaw.id) (const 3))
          (singleton (pair (natMul (const 9) PolyRaw.id) (const 2))))))

section

variable {g : List ℕ → ℕ} (hg : PolyRaw g)

include hg

private theorem polyLane {e : List ℕ → ℕ} (he : PolyRaw e) :
    PolyRaw fun as => lane as (g as) (e as) :=
  append (listFlatMap (f := fun as _ => period (g as)) PolyRaw.id
    (fst.comp (hg.comp polyPeriod))) (singleton (pair he (const 1)))

private theorem polyItems : PolyRaw fun as => items as (g as) :=
  append (listFlatMap (f := fun as a => [(5 * g as + 4 * a, 1), (1, 3)]) PolyRaw.id
    (cons (pair (natAdd (natMul (const 5) (fst.comp hg)) (natMul (const 4) snd)) (const 1))
      (const [(1, 3)])))
    (singleton (pair (natMul (natMul (const 20) hg) (natAdd PolyRaw.length (const 2))) (const 1)))

private theorem polyShop : PolyRaw fun as => shop as (g as) :=
  pair (const 3) (pair (cons (polyLane hg (natMul (const 10) hg))
    (cons (cons (pair (natMul (const 10) hg) (const 2)) (polyLane hg (const 1)))
      (singleton (polyItems hg))))
    (natAdd (natAdd (natAdd (natMul (natMul (const 80) hg) PolyRaw.length) (natMul (const 70) hg))
      (natMul (const 6) polySum)) (const 2)))

end

-- Bit strings that encode no list of weights go to a malformed instance.
private def reduce (x : List Bool) : JobShopSchedulingInstance :=
  (bitDecode (α := List ℕ) x).elim (0, [], 0) fun as => shop as (2 * as.sum + 1)

private theorem polyReduce : ComplexityTheory.IsPolyTime reduce :=
  PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)
    (polyShop (natAdd (natMul (const 2) polySum) (const 1))) _

private theorem reduce_correct (x : List Bool) : Partition.partitionDec x =
    threeProcessorJobShopThreeJobsMeanFlowTimeDec (bitEncode (reduce x)) := by
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have h : ¬ ThreeProcessorJobShopThreeJobs.RestrictedWellFormed (0, [], 0) :=
      fun h => absurd h.2.1 (by decide)
    simp [Partition.partitionDec, threeProcessorJobShopThreeJobsMeanFlowTimeDec, reduce, hx, h]
  | some as =>
    have h : TwoProcessorJobShopMeanFlowTimeFeasible (shop as (2 * as.sum + 1)) ↔
        Partition.PartitionFeasible as := ⟨partition_of_feasible rfl, feasible_of_partition rfl⟩
    simp [Partition.partitionDec, threeProcessorJobShopThreeJobsMeanFlowTimeDec, reduce, hx,
      shop_wellFormed, h]

/-- **SAT reduces to THREE-PROCESSOR JOB-SHOP MEAN FLOW TIME with three jobs (`J3|n=3|ΣC_i`).**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Sotskov and Shakhlevich (1995); Brucker and Knust's
classification; Garey and Johnson (1979), [SS18] (the parent problem). -/
public theorem satDec_polyManyOneRed_threeProcessorJobShopThreeJobsMeanFlowTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorJobShopThreeJobsMeanFlowTimeDec :=
  (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨_, polyReduce.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime
