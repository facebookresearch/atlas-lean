/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionSizes
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import MathlibExt.Data.List.ToChunksUniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# SAT reduces to MPT FLOW SHOP WITH THREE JOBS (`FMPT|n = 3|C_max`)

This module proves `satDec_polyManyOneRed_multiprocessorTaskFlowShopThreeJobs` through a
polynomial-time many-one reduction from PARTITION (`Partition.partitionDec`), derived here. The
instance built from a list of `n` numbers with sum `b` (`gadget`) has `8 * n` stages,
`8 * n + 2` machines and the bound `18 * b * n + b`.

Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsMemNP`. The sources of the
problem and of its NP-hardness are listed in
`CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs

open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTFlowShopSchedule)

/-! ### The instance -/

/-- The machine sets of the eight stages built from the `j`-th number of a list. Machines `0` and
`1` are shared, and machine `s + 2` belongs to stage `s` only. -/
private def itemStages (j : ℕ) : List (List ℕ) :=
  [[0, 8 * j + 2], [8 * j + 3], [0, 8 * j + 4], [0, 8 * j + 5],
    [1, 8 * j + 6], [1, 8 * j + 7], [8 * j + 8], [0, 1, 8 * j + 9]]

private def stages (n : ℕ) : List (List ℕ) := (List.range n).flatMap itemStages

/-- The flow shop built from the PARTITION instance `l`. Of the eight stages built from a number
`a`, job one works in the first four, job two in the next three, and job three for time `2 * a` in
the last. -/
private def gadget (l : List ℕ) : MultipurposeFlowShopThreeJobsInstance :=
  (8 * l.length + 2, stages l.length,
    [l.flatMap fun _ => [3 * l.sum, 6 * l.sum, 6 * l.sum, 3 * l.sum, 0, 0, 0, 0],
      l.flatMap fun _ => [0, 0, 0, 0, 6 * l.sum, 6 * l.sum, 6 * l.sum, 0],
      l.flatMap fun a => [0, 0, 0, 0, 0, 0, 0, a * 2]],
    18 * l.sum * l.length + l.sum)

/-- Entry `s` of a concatenation of blocks of length eight. -/
private theorem getElem?_flatMap_eight {α β : Type} (f : α → List β)
    (hf : ∀ a, (f a).length = 8) (l : List α) (s : ℕ) :
    (l.flatMap f)[s]? = l[s / 8]?.bind fun a => (f a)[s % 8]? := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    rcases Nat.lt_or_ge s 8 with hs | hs
    · rw [List.getElem?_append_left (by rwa [hf]), Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs]
      rfl
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
      rw [List.getElem?_append_right (by rw [hf]; omega), hf, Nat.add_sub_cancel, ih,
        Nat.add_div_right _ (by decide), Nat.add_mod_right, List.getElem?_cons_succ]

private theorem length_stages (n : ℕ) : (stages n).length = 8 * n := by
  rw [stages, List.length_flatMap_of_const_length (k := 8) _ _ fun _ _ => rfl, List.length_range]

private theorem mem_stage {n s : ℕ} (hs : s < (stages n).length) (k : ℕ) :
    k ∈ (stages n)[s] ↔ k = s + 2 ∨
      k = 0 ∧ (s % 8 = 0 ∨ s % 8 = 2 ∨ s % 8 = 3 ∨ s % 8 = 7) ∨
      k = 1 ∧ (s % 8 = 4 ∨ s % 8 = 5 ∨ s % 8 = 7) := by
  have hs' := length_stages n ▸ hs
  have h := getElem?_flatMap_eight itemStages (fun _ => rfl) (List.range n) s
  obtain ⟨j, c, hc, rfl⟩ : ∃ j c, c < 8 ∧ s = 8 * j + c :=
    ⟨s / 8, s % 8, Nat.mod_lt _ (by decide), by omega⟩
  rw [show (8 * j + c) / 8 = j by omega, show (8 * j + c) % 8 = c by omega,
    List.getElem?_range (by omega), Option.bind_some] at h
  replace h := (List.getElem?_eq_getElem hs).symm.trans h
  interval_cases c <;> rw [Option.some.inj h] <;> simp <;> omega

private theorem gadget_wellFormed {l : List ℕ} (hl : l ≠ []) : WellFormed (gadget l) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, rfl, ?_⟩, ?_⟩
  · rw [← List.length_pos_iff]
    have := List.length_pos_iff.mpr hl
    exact (length_stages l.length).symm ▸ (by omega)
  · intro M hM k hk
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hM
    have := (mem_stage hs k).mp hk
    have := length_stages l.length ▸ hs
    change k < 8 * l.length + 2
    omega
  · rw [List.Nodup, List.pairwise_iff_getElem]
    intro s s' hs hs' hlt heq
    simp only [List.length_map, List.getElem_map] at hs hs' heq
    have := (mem_stage hs' (s + 2)).mp (List.mem_toFinset.mp (heq ▸
      List.mem_toFinset.mpr ((mem_stage hs (s + 2)).mpr (Or.inl rfl))))
    omega
  · change ∀ job ∈ ([_, _, _] : List (List ℕ)), job.length = (stages l.length).length
    simp only [List.forall_mem_cons, length_stages]
    exact ⟨List.length_flatMap_of_const_length _ l fun _ _ => rfl,
      List.length_flatMap_of_const_length _ l fun _ _ => rfl,
      List.length_flatMap_of_const_length _ l fun _ _ => rfl, by simp⟩
  · intro M hM h
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hM
    exact List.not_mem_nil (h ▸ (mem_stage hs (s + 2)).mpr (Or.inl rfl))

/-- The processing time of job one in stage `s`. -/
private def p₁ (b s : ℕ) : ℕ :=
  if s % 8 = 0 ∨ s % 8 = 3 then 3 * b else if s % 8 = 1 ∨ s % 8 = 2 then 6 * b else 0

/-- The processing time of job two in stage `s`. -/
private def p₂ (b s : ℕ) : ℕ := if s % 8 = 4 ∨ s % 8 = 5 ∨ s % 8 = 6 then 6 * b else 0

/-- The processing times of the three jobs in stage `s`. -/
private def proc (l : List ℕ) : Fin 3 → ℕ → ℕ :=
  ![p₁ l.sum, p₂ l.sum, fun s => if s % 8 = 7 then l.getD (s / 8) 0 * 2 else 0]

private theorem processingTime_gadget (l : List ℕ) (i : Fin 3) (s : Stage (gadget l)) :
    processingTime (gadget l) i s = proc l i s := by
  have hs : s.1 / 8 < l.length := by
    have : s.1 < 8 * l.length := length_stages l.length ▸ s.2
    omega
  have h (f : ℕ → List ℕ) (hf : ∀ a, (f a).length = 8) :
      (l.flatMap f).getD s 0 = (f l[s.1 / 8]).getD (s % 8) 0 := by
    rw [List.getD_eq_getElem?_getD, getElem?_flatMap_eight f hf, List.getElem?_eq_getElem hs,
      Option.bind_some, List.getD_eq_getElem?_getD]
  have hc := Nat.mod_lt s.1 (show 0 < 8 by decide)
  fin_cases i <;> refine (h _ fun _ => rfl).trans ?_
  · change _ = p₁ l.sum s
    unfold p₁
    generalize s.1 % 8 = c at hc
    interval_cases c <;> rfl
  · change _ = p₂ l.sum s
    unfold p₂
    generalize s.1 % 8 = c at hc
    interval_cases c <;> rfl
  · change _ = if s.1 % 8 = 7 then l.getD (s.1 / 8) 0 * 2 else 0
    rw [List.getD_eq_getElem _ _ hs]
    generalize s.1 % 8 = c at hc
    interval_cases c <;> rfl

private theorem feasible_iff (l : List ℕ) :
    MultiprocessorTaskFlowShopThreeJobsFeasible (gadget l) ↔
      ∃ σ : Fin 3 → Fin (stages l.length).length → ℕ,
        IsMPTFlowShopSchedule (stages l.length) (fun i s => proc l i s) σ ∧
          ∀ i, completionTime (fun i s => proc l i s) σ i ≤ 18 * l.sum * l.length + l.sum := by
  have h : processingTime (gadget l) = fun (i : Fin 3) (s : Stage (gadget l)) => proc l i s :=
    funext₂ (processingTime_gadget l)
  rw [MultiprocessorTaskFlowShopThreeJobsFeasible, h]
  rfl

section Schedules

open Finset

/-! ### Chains of operations -/

/-- Operations with start times `t` and lengths `p` run one after another. -/
private abbrev Chain (r : ℕ) (t p : ℕ → ℕ) : Prop := ∀ s, s + 1 < r → t s + p s ≤ t (s + 1)

private theorem disjoint_Ico {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a) :
    Disjoint (Ico a b) (Ico c d) := by
  simp only [disjoint_left, mem_Ico]
  omega

private theorem Chain.le {r : ℕ} {t p : ℕ → ℕ} (h : Chain r t p) {s s' : ℕ} (hs : s < s')
    (hs' : s' < r) : t s + p s ≤ t s' := by
  induction s', hs using Nat.le_induction with
  | base => exact h s hs'
  | succ m _ ih => exact (ih (by omega)).trans ((Nat.le_add_right _ _).trans (h m hs'))

private theorem Chain.disjoint {r : ℕ} {t p : ℕ → ℕ} (h : Chain r t p) {s s' : ℕ} (hs : s < r)
    (hs' : s' < r) (hne : s ≠ s') :
    Disjoint (Ico (t s) (t s + p s)) (Ico (t s') (t s' + p s')) :=
  disjoint_Ico <| (Nat.lt_or_gt_of_ne hne).imp (h.le · hs') (h.le · hs)

/-- An operation starts no earlier than the total length of the operations before it, and at most
`b` later when the chain ends within `b` of its total length. -/
private theorem Chain.start_bounds {r b : ℕ} {t p : ℕ → ℕ} (h : Chain r t p)
    (hend : ∀ s < r, t s + p s ≤ ∑ i ∈ range r, p i + b) {s : ℕ} (hs : s < r) :
    ∑ i ∈ range s, p i ≤ t s ∧ t s ≤ ∑ i ∈ range s, p i + b := by
  have mono (a s' : ℕ) (ha : a ≤ s') (hs' : s' < r) :
      t a + ∑ i ∈ range s', p i ≤ t s' + ∑ i ∈ range a, p i := by
    induction s', ha using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      have h₁ := ih (by omega)
      have h₂ := h m hs'
      rw [sum_range_succ]
      omega
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have h₁ := mono 0 s (Nat.zero_le s) hs
  have h₂ := mono s r (by omega) (by omega)
  have h₃ := hend r (by omega)
  rw [sum_range_succ] at h₃
  rw [sum_range_zero] at h₁
  omega

/-- The time slots that some operations of a chain occupy are as many as their total length. -/
private theorem Chain.card_biUnion {r : ℕ} {t p : ℕ → ℕ} (h : Chain r t p) {S : Finset ℕ}
    (hS : S ⊆ range r) : (S.biUnion fun s => Ico (t s) (t s + p s)).card = ∑ s ∈ S, p s := by
  rw [Finset.card_biUnion fun s hs s' hs' hne =>
    h.disjoint (mem_range.mp (hS hs)) (mem_range.mp (hS hs')) hne]
  simp

/-! ### Schedules of the gadget -/

/-- The conditions on the start times `t` of job one or two, with processing times `p`, against
the operations of job three for the `n` numbers, with start times `u` and lengths `d`. The stages
with remainder `e` modulo `8` share no machine with job three. -/
private structure Fits (n K e : ℕ) (p t d u : ℕ → ℕ) : Prop where
  chain : Chain (8 * n) t p
  ends : ∀ s < 8 * n, t s + p s ≤ K
  disj : ∀ j < n, ∀ s < 8 * n, s % 8 ≠ e →
    Disjoint (Ico (u j) (u j + d j)) (Ico (t s) (t s + p s))

/-- The start times `t₁`, `t₂` and `u` of the three jobs form a schedule with makespan at most
`18 * b * n + b`. -/
private structure Schedule (n b : ℕ) (d t₁ t₂ u : ℕ → ℕ) : Prop where
  one : Fits n (18 * b * n + b) 1 (p₁ b) t₁ d u
  two : Fits n (18 * b * n + b) 6 (p₂ b) t₂ d u
  chain : Chain n u d
  ends : ∀ j < n, u j + d j ≤ 18 * b * n + b

private theorem Schedule.of_feasible {l : List ℕ}
    (h : MultiprocessorTaskFlowShopThreeJobsFeasible (gadget l)) :
    ∃ t₁ t₂ u, Schedule l.length l.sum (fun j => l.getD j 0 * 2) t₁ t₂ u := by
  obtain ⟨σ, ⟨hchain, hdisj⟩, hend⟩ := (feasible_iff l).mp h
  have hr := length_stages l.length
  let t (i : Fin 3) (s : ℕ) : ℕ := if hs : s < (stages l.length).length then σ i ⟨s, hs⟩ else 0
  have ht (i : Fin 3) {s : ℕ} (hs : s < 8 * l.length) :
      t i s = σ i ⟨s, hr ▸ hs⟩ := dite_eq_left (hr ▸ hs)
  have chain (i : Fin 3) : Chain (8 * l.length) (t i) (proc l i) := fun s hs => by
    rw [ht i hs, ht i (by omega)]
    exact hchain i ⟨s, by omega⟩ (hr ▸ hs)
  have ends (i : Fin 3) (s : ℕ) (hs : s < 8 * l.length) :
      t i s + proc l i s ≤ 18 * l.sum * l.length + l.sum := by
    rw [ht i hs]
    exact (le_sup (f := fun s => σ i s + proc l i s) (mem_univ ⟨s, hr ▸ hs⟩)).trans (hend i)
  have hproc (j : ℕ) : proc l 2 (8 * j + 7) = l.getD j 0 * 2 := by
    change (if (8 * j + 7) % 8 = 7 then l.getD ((8 * j + 7) / 8) 0 * 2 else 0) = _
    rw [ite_eq_left (by omega), show (8 * j + 7) / 8 = j by omega]
  -- Job one needs machine `0`, and job two machine `1`, in every stage where it works, except in
  -- those with remainder `e`.
  have fits (i : Fin 3) (e : ℕ) (hi : (2 : Fin 3) ≠ i)
      (he : ∀ s (hs : s < (stages l.length).length), s % 8 ≠ e →
        proc l i s = 0 ∨ i.1 < 2 ∧ i.1 ∈ (stages l.length)[s]) :
      Fits l.length (18 * l.sum * l.length + l.sum) e (proc l i) (t i)
        (fun j => l.getD j 0 * 2) (fun j => t 2 (8 * j + 7)) := by
    refine ⟨chain i, ends i, fun j hj s hs hse => ?_⟩
    rcases he s (hr ▸ hs) hse with h | ⟨h₂, h⟩
    · simp [h]
    · rw [← hproc, ht 2 (by omega), ht i hs]
      exact hdisj 2 ⟨8 * j + 7, by omega⟩ i ⟨s, by omega⟩ (fun h => hi (Prod.ext_iff.mp h).1)
        ⟨i, (mem_stage _ _).mpr (by omega), h⟩
  refine ⟨t 0, t 1, fun j => t 2 (8 * j + 7), fits 0 1 (by decide) fun s hs he => ?_,
    fits 1 6 (by decide) fun s hs he => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [mem_stage]
    change p₁ l.sum s = 0 ∨ 0 < 2 ∧ (0 = _ ∨ _)
    unfold p₁
    split_ifs <;> omega
  · rw [mem_stage]
    change p₂ l.sum s = 0 ∨ 1 < 2 ∧ (1 = _ ∨ _)
    unfold p₂
    split_ifs <;> omega
  · exact hproc j ▸ (chain 2).le (show 8 * j + 7 < 8 * (j + 1) + 7 by omega) (by omega)
  · exact hproc j ▸ ends 2 (8 * j + 7) (by omega)

private theorem Schedule.feasible {l : List ℕ} {t₁ t₂ u : ℕ → ℕ}
    (h : Schedule l.length l.sum (fun j => l.getD j 0 * 2) t₁ t₂ u) :
    MultiprocessorTaskFlowShopThreeJobsFeasible (gadget l) := by
  have hr := length_stages l.length
  let t : Fin 3 → ℕ → ℕ := ![t₁, t₂, fun s => u (s / 8)]
  have chain (i : Fin 3) : Chain (8 * l.length) (t i) (proc l i) := by
    fin_cases i
    · exact h.one.chain
    · exact h.two.chain
    · intro s hs
      change u (s / 8) + (if s % 8 = 7 then l.getD (s / 8) 0 * 2 else 0) ≤ u ((s + 1) / 8)
      split_ifs with h7
      · rw [show (s + 1) / 8 = s / 8 + 1 by omega]
        exact h.chain _ (by omega)
      · rw [show (s + 1) / 8 = s / 8 by omega]
        rfl
  have ends (i : Fin 3) (s : ℕ) (hs : s < 8 * l.length) :
      t i s + proc l i s ≤ 18 * l.sum * l.length + l.sum := by
    fin_cases i
    · exact h.one.ends s hs
    · exact h.two.ends s hs
    · refine le_trans ?_ (h.ends (s / 8) (by omega))
      change u (s / 8) + (if s % 8 = 7 then _ else 0) ≤ _
      split_ifs <;> omega
  have three (i : Fin 3) {s s' : ℕ} (hi : s' % 8 = 7 →
        Disjoint (Ico (u (s' / 8)) (u (s' / 8) + l.getD (s' / 8) 0 * 2))
          (Ico (t i s) (t i s + proc l i s))) :
      Disjoint (Ico (t i s) (t i s + proc l i s)) (Ico (t 2 s') (t 2 s' + proc l 2 s')) := by
    change Disjoint _ (Ico (u (s' / 8)) (u (s' / 8) +
      if s' % 8 = 7 then l.getD (s' / 8) 0 * 2 else 0))
    split_ifs with h7
    · exact (hi h7).symm
    · simp
  have disj (i i' : Fin 3) (hlt : i < i') (s s' : Fin (stages l.length).length)
      (hk : ∃ k, k ∈ (stages l.length).get s ∧ k ∈ (stages l.length).get s') :
      Disjoint (Ico (t i s) (t i s + proc l i s)) (Ico (t i' s') (t i' s' + proc l i' s')) := by
    obtain ⟨k, hk, hk'⟩ := hk
    rw [List.get_eq_getElem, mem_stage] at hk hk'
    have hs : s.1 < 8 * l.length := hr ▸ s.2
    have hs' : s'.1 < 8 * l.length := hr ▸ s'.2
    fin_cases i <;> fin_cases i' <;> try exact absurd hlt (by decide)
    · change Disjoint (Ico (t₁ s) (t₁ s + p₁ l.sum s)) (Ico (t₂ s') (t₂ s' + p₂ l.sum s'))
      unfold p₁ p₂
      split_ifs <;> first | omega | simp
    · exact three 0 fun h7 => h.one.disj _ (by omega) s hs (by omega)
    · exact three 1 fun h7 => h.two.disj _ (by omega) s hs (by omega)
  refine (feasible_iff l).mpr ⟨fun i s => t i s, ⟨fun i s hs => chain i s (hr ▸ hs),
    fun i s i' s' hne hk => ?_⟩, fun i => Finset.sup_le fun s _ => ends i s (hr ▸ s.2)⟩
  rcases lt_trichotomy i i' with hlt | rfl | hlt
  · exact disj i i' hlt s s' hk
  · exact (chain i).disjoint (hr ▸ s.2) (hr ▸ s'.2) fun h => hne (by rw [Fin.ext h])
  · exact (disj i' i hlt s' s (hk.imp fun _ => And.symm)).symm

private theorem sum_p₁ (b j : ℕ) : ∑ s ∈ range (8 * j), p₁ b s = 18 * b * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Nat.mul_succ, sum_range_succ, ih]
    simp [p₁]
    omega

private theorem sum_p₂ (b j : ℕ) : ∑ s ∈ range (8 * j), p₂ b s = 18 * b * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Nat.mul_succ, sum_range_succ, ih]
    simp [p₂]
    omega

/-- Operations of job three that also avoid the stages with remainder `e` of a job fit in the idle
time of that job. -/
private theorem Fits.sum_le {n K e : ℕ} {p t d u : ℕ → ℕ} (h : Fits n K e p t d u)
    (hu : Chain n u d) (hend : ∀ j < n, u j + d j ≤ K) {S : Finset ℕ} (hS : S ⊆ range n)
    (hd : ∀ j ∈ S, ∀ s < 8 * n, s % 8 = e →
      Disjoint (Ico (u j) (u j + d j)) (Ico (t s) (t s + p s))) :
    ∑ s ∈ range (8 * n), p s + ∑ j ∈ S, d j ≤ K := by
  have hdisj : Disjoint ((range (8 * n)).biUnion fun s => Ico (t s) (t s + p s))
      (S.biUnion fun j => Ico (u j) (u j + d j)) := by
    simp only [disjoint_biUnion_left, disjoint_biUnion_right, mem_range]
    exact fun j hj s hs =>
      ((em (s % 8 = e)).elim (hd j hj s hs) (h.disj j (mem_range.mp (hS hj)) s hs)).symm
  rw [← h.chain.card_biUnion Subset.rfl, ← hu.card_biUnion hS, ← card_union_of_disjoint hdisj]
  refine (card_le_card fun x hx => mem_range.mpr ?_).trans_eq (card_range K)
  simp only [mem_union, mem_biUnion, mem_Ico] at hx
  rcases hx with ⟨s, hs, _, hx⟩ | ⟨j, hj, _, hx⟩
  · exact hx.trans_le (h.ends s (mem_range.mp hs))
  · exact hx.trans_le (hend j (mem_range.mp (hS hj)))

private theorem Schedule.exists_sum_eq {n b : ℕ} {d t₁ t₂ u : ℕ → ℕ}
    (h : Schedule n b d t₁ t₂ u) (hd : ∑ j ∈ range n, d j = 2 * b) :
    ∃ S ⊆ range n, ∑ j ∈ S, d j = b := by
  classical
  let S := (range n).filter fun j =>
    ∀ s < 8 * n, s % 8 = 1 → Disjoint (Ico (u j) (u j + d j)) (Ico (t₁ s) (t₁ s + p₁ b s))
  have hS : S ⊆ range n := filter_subset _ _
  have h₁ := h.one.sum_le h.chain h.ends hS fun j hj => (mem_filter.mp hj).2
  have h₂ := h.two.sum_le h.chain h.ends (S := range n \ S) sdiff_subset
    fun j hj s' hs' he' => ?_
  · have h₃ := sum_sdiff hS (f := d)
    rw [sum_p₁] at h₁
    rw [sum_p₂] at h₂
    exact ⟨S, hS, by omega⟩
  -- For `j` outside `S`, the operation of job three meets one of job one in a stage with remainder
  -- `1`, so it is too short to reach one of job two in a stage with remainder `6`.
  obtain ⟨hj, hjS⟩ := mem_sdiff.mp hj
  simp only [S, mem_filter, hj, true_and, not_forall] at hjS
  obtain ⟨s, hs, he, hne⟩ := hjS
  obtain ⟨i, rfl⟩ : ∃ i, s = 8 * i + 1 := ⟨s / 8, by omega⟩
  obtain ⟨i', rfl⟩ : ∃ i', s' = 8 * i' + 6 := ⟨s' / 8, by omega⟩
  obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hne
  refine disjoint_left.mpr fun y hy hy' => ?_
  have hdj : d j ≤ 2 * b := hd ▸ single_le_sum (fun _ _ => Nat.zero_le _) hj
  have b₁ := h.one.chain.start_bounds (by simpa only [sum_p₁] using h.one.ends) hs
  have b₂ := h.two.chain.start_bounds (by simpa only [sum_p₂] using h.two.ends) hs'
  have hi : 18 * b * i' + 18 * b ≤ 18 * b * i ∨ 18 * b * i ≤ 18 * b * i' :=
    (Nat.lt_or_ge i' i).imp (Nat.mul_le_mul_left (18 * b)) (Nat.mul_le_mul_left (18 * b))
  simp only [sum_range_succ, sum_p₁, sum_p₂] at b₁ b₂
  simp [p₁, p₂] at b₁ b₂ hx hx' hy hy'
  omega

/-- Start times of a job that idles for time `X (j + 1) - X j` before stage `8 * j + c`, for every
`j < n`. The `j`-th operation of job three runs in that idle time, or during stage `8 * j + e`. -/
private theorem Fits.of_delays {n b c e : ℕ} {p X d u : ℕ → ℕ} (he : e < 8)
    (hp : ∑ i ∈ range (8 * n), p i = 18 * b * n) (hX : Monotone X) (hXn : X n = b)
    (hu : ∀ j < n, u j = ∑ i ∈ range (8 * j + c), p i + X j ∧ X (j + 1) = X j + d j ∨
      ∑ i ∈ range (8 * j + e), p i + b ≤ u j ∧ u j + d j ≤ ∑ i ∈ range (8 * j + e + 1), p i) :
    Fits n (18 * b * n + b) e p (fun s => ∑ i ∈ range s, p i + X ((s + 8 - c) / 8)) d u := by
  have mono {a a' : ℕ} (h : a ≤ a') : ∑ i ∈ range a, p i ≤ ∑ i ∈ range a', p i :=
    sum_le_sum_of_subset (range_mono h)
  have next (s : ℕ) := sum_range_succ p s
  refine ⟨fun s _ => ?_, fun s hs => ?_, fun j hj s hs hse => disjoint_Ico ?_⟩
  · have h₁ := next s
    have h₂ := hX (show (s + 8 - c) / 8 ≤ (s + 1 + 8 - c) / 8 by omega)
    omega
  · have h₁ := next s
    have h₂ : ∑ i ∈ range (s + 1), p i ≤ _ := mono hs
    have h₃ := hX (show (s + 8 - c) / 8 ≤ n by omega)
    omega
  · have h₁ := next s
    have h₂ := hX (show (s + 8 - c) / 8 ≤ n by omega)
    rcases hu j hj with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · rcases Nat.lt_or_ge s (8 * j + c) with hlt | hge
      · have h₅ : ∑ i ∈ range (s + 1), p i ≤ _ := mono hlt
        have h₆ := hX (show (s + 8 - c) / 8 ≤ j by omega)
        omega
      · have h₅ := mono hge
        have h₆ := hX (show j + 1 ≤ (s + 8 - c) / 8 by omega)
        omega
    · rcases Nat.lt_or_ge s (8 * j + e) with hlt | hge
      · have h₅ : ∑ i ∈ range (s + 1), p i ≤ _ := mono hlt
        omega
      · have h₅ := mono (show 8 * j + e + 1 ≤ s by omega)
        omega

private theorem exists_schedule {n b : ℕ} {d : ℕ → ℕ} (hd : ∑ j ∈ range n, d j = 2 * b)
    {S : Finset ℕ} (hS : S ⊆ range n) (hb : ∑ j ∈ S, d j = b) :
    ∃ t₁ t₂ u, Schedule n b d t₁ t₂ u := by
  -- Job one waits for the operations of job three with `j ∈ S`, and job two for the others.
  let X (j : ℕ) : ℕ := ∑ i ∈ range j, if i ∈ S then d i else 0
  let Y (j : ℕ) : ℕ := ∑ i ∈ range j, if i ∈ S then 0 else d i
  have hX : Monotone X := fun _ _ h => sum_le_sum_of_subset (range_mono h)
  have hY : Monotone Y := fun _ _ h => sum_le_sum_of_subset (range_mono h)
  have hXn : X n = b := by simp only [X, sum_ite_mem, inter_eq_right.mpr hS, hb]
  have hYn : Y n = b := by
    have : X n + Y n = 2 * b := by
      rw [← hd, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by split_ifs <;> omega
    omega
  have step {j : ℕ} (hj : j < n) : X (j + 1) = X j + (if j ∈ S then d j else 0) ∧
      Y (j + 1) = Y j + (if j ∈ S then 0 else d j) ∧ X (j + 1) ≤ b ∧ Y (j + 1) ≤ b :=
    ⟨sum_range_succ _ _, sum_range_succ _ _, hXn ▸ hX hj, hYn ▸ hY hj⟩
  refine ⟨_, _, fun j => 18 * b * j + if j ∈ S then 15 * b + X j else 6 * b + Y j,
    .of_delays (c := 3) (by decide) (sum_p₁ b n) hX hXn fun j hj => ?_,
    .of_delays (c := 5) (by decide) (sum_p₂ b n) hY hYn fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · have h := step hj
    simp only [sum_range_succ, sum_p₁]
    by_cases hjS : j ∈ S <;> simp [hjS, p₁] at h ⊢ <;> omega
  · have h := step hj
    simp only [sum_range_succ, sum_p₂]
    by_cases hjS : j ∈ S <;> simp [hjS, p₂] at h ⊢ <;> omega
  · have h := step (show j < n by omega)
    rw [Nat.mul_succ]
    split_ifs at h ⊢ <;> omega
  · have h := step hj
    have : 18 * b * j + 18 * b ≤ 18 * b * n := Nat.mul_le_mul_left (18 * b) hj
    split_ifs at h ⊢ <;> omega

private theorem gadget_feasible (l : List ℕ) :
    MultiprocessorTaskFlowShopThreeJobsFeasible (gadget l) ↔ Partition.PartitionFeasible l := by
  have hmap : l.map (· * 2) = (List.range l.length).map fun j => l.getD j 0 * 2 :=
    List.ext_getElem (by simp) fun j h _ => by
      rw [List.length_map] at h
      simp [h]
  have hsum : ∑ j ∈ range l.length, l.getD j 0 * 2 = 2 * l.sum := by
    have : (l.map (· * 2)).sum = l.sum * 2 := by simpa using List.sum_map_mul_right l id 2
    rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range, ← hmap, this, Nat.mul_comm]
  rw [Partition.feasible_iff_doubled_sublist, hmap,
    List.exists_sublist_map_sum_eq_iff _ List.nodup_range]
  simp only [List.mem_range, ← mem_range (n := l.length), ← subset_iff]
  constructor
  · intro h
    obtain ⟨_, _, _, h⟩ := Schedule.of_feasible h
    exact h.exists_sum_eq hsum
  · rintro ⟨S, hS, hb⟩
    obtain ⟨_, _, _, h⟩ := exists_schedule hsum hS hb
    exact h.feasible

end Schedules

/-! ### The polynomial-time map -/

section PolynomialTime

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyDecodable_list polyDecodable_nat)
open PolyRaw (pair fst snd const cons singleton natAdd natMul listFlatMap)

private theorem polySum : PolyRaw fun l : List ℕ => l.sum := by
  have hf (c : ℕ) (l : List ℕ) : l.foldl (fun c a => c + a) c = (c :: l).sum := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih => simp [ih, Nat.add_assoc]
  have h := PolyRaw.foldl (f := fun p : ℕ × ℕ => p.1 + p.2) (natAdd fst snd) Polynomial.X
    fun c l => by
      rw [Polynomial.eval_X, hf]
      exact Partition.sum_encoding_length_le (c :: l)
  exact ((pair (const 0) PolyRaw.id).comp h).congr fun l => by simp [hf]

private theorem polyStages : PolyRaw fun l : List ℕ => stages l.length := by
  have h (c : ℕ) : PolyRaw fun p : List ℕ × ℕ => 8 * p.2 + c :=
    natAdd (natMul (const 8) snd) (const c)
  have c₀ : PolyRaw fun _ : List ℕ × ℕ => 0 := const 0
  have c₁ : PolyRaw fun _ : List ℕ × ℕ => 1 := const 1
  exact listFlatMap (f := fun _ => itemStages) PolyRaw.rangeLength <|
    cons (cons c₀ (singleton (h 2))) <| cons (singleton (h 3)) <|
    cons (cons c₀ (singleton (h 4))) <| cons (cons c₀ (singleton (h 5))) <|
    cons (cons c₁ (singleton (h 6))) <| cons (cons c₁ (singleton (h 7))) <|
    cons (singleton (h 8)) <| singleton (cons c₀ (cons c₁ (singleton (h 9))))

private theorem polyGadget : PolyRaw gadget := by
  have h (c : ℕ) : PolyRaw fun p : List ℕ × ℕ => c * p.1.sum := natMul (const c) (fst.comp polySum)
  have c₀ : PolyRaw fun _ : List ℕ × ℕ => 0 := const 0
  have j₁ := listFlatMap (f := fun (l : List ℕ) (_ : ℕ) =>
      [3 * l.sum, 6 * l.sum, 6 * l.sum, 3 * l.sum, 0, 0, 0, 0]) PolyRaw.id <|
    cons (h 3) <| cons (h 6) <| cons (h 6) <| cons (h 3) <| cons c₀ <| cons c₀ <| cons c₀ <|
    singleton c₀
  have j₂ := listFlatMap (f := fun (l : List ℕ) (_ : ℕ) =>
      [0, 0, 0, 0, 6 * l.sum, 6 * l.sum, 6 * l.sum, 0]) PolyRaw.id <|
    cons c₀ <| cons c₀ <| cons c₀ <| cons c₀ <| cons (h 6) <| cons (h 6) <| cons (h 6) <|
    singleton c₀
  have j₃ := listFlatMap (f := fun (_ : List ℕ) (a : ℕ) => [0, 0, 0, 0, 0, 0, 0, a * 2])
    PolyRaw.id <|
    cons c₀ <| cons c₀ <| cons c₀ <| cons c₀ <| cons c₀ <| cons c₀ <| cons c₀ <|
    singleton (natMul snd (const 2))
  exact pair (natAdd (natMul (const 8) PolyRaw.length) (const 2)) <|
    pair polyStages <| pair (cons j₁ (cons j₂ (singleton j₃))) <|
    natAdd (natMul (natMul (const 18) polySum) PolyRaw.length) polySum

/-- The reduction from PARTITION. A bit string that encodes no list goes to an instance without
stages, which is malformed; adding the number `0` to a list keeps all others well formed. -/
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := List ℕ) x).elim (0, [], [], 0) fun l => gadget (0 :: l))

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim (g := fun l => gadget (0 :: l)) (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat) ((cons (const 0) PolyRaw.id).comp polyGadget)
    (0, [], [], 0)).comp Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem partitionFeasible_cons_zero (l : List ℕ) :
    Partition.PartitionFeasible (0 :: l) ↔ Partition.PartitionFeasible l := by
  constructor
  · rintro ⟨s, hs, he⟩
    rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
    · exact ⟨s, hs, by simpa using he⟩
    · exact ⟨r, hr, by simpa using he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs.cons 0, by simpa using he⟩

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x = multiprocessorTaskFlowShopThreeJobsDec (reduce x) := by
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have hw : ¬WellFormed (0, [], [], 0) := fun h => h.1.1.1 rfl
    simp [Partition.partitionDec, multiprocessorTaskFlowShopThreeJobsDec, reduce, hx, hw]
  | some l =>
    simp [Partition.partitionDec, multiprocessorTaskFlowShopThreeJobsDec, reduce, hx,
      gadget_wellFormed, gadget_feasible, partitionFeasible_cons_zero]

end PolynomialTime

/-- **SAT reduces to MPT FLOW SHOP WITH THREE JOBS (`FMPT|n = 3|C_max`).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Krämer (1995), as recorded in the Brucker-Knust
classification; Brucker (2007), Chapter 11 (model). -/
public theorem satDec_polyManyOneRed_multiprocessorTaskFlowShopThreeJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskFlowShopThreeJobsDec :=
  (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs
