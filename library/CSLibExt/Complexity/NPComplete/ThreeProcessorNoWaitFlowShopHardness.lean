/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShopDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Correct
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import Batteries.Data.List.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to three-processor no-wait flow-shop scheduling

This module proves `satDec_polyManyOneRed_threeProcessorNoWaitFlowShop`: SAT reduces to
THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING, through exact-size VERTEX COVER.
-/
@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop

open NoWaitFlowShopScheduling

section Order

variable {α : Type} (a b c : α → ℕ)

/-- The time the second processor idles between the consecutive jobs `x` and `y`. -/
private def gap (x y : α) : ℕ := max (a y - b x) (c x - b y)

/-- The total time the second processor idles between the jobs of a list run in that order. -/
private def idle : List α → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: l => gap a b c x y + idle (y :: l)

/-- The three-processor instance with the given jobs, whose deadline exceeds the total length on
the second processor by `B`. -/
private abbrev shop (J : List α) (B : ℕ) : NoWaitFlowShopSchedulingInstance :=
  (3, J.map fun x => [a x, b x, c x], (J.map b).sum + B)

/-- What the three processors ask of the times at which the second processor starts two jobs. -/
private def Before (a b c : α → ℕ) (x y : α) (s t : ℕ) : Prop :=
  s + a y ≤ t ∧ s + b x ≤ t ∧ s + b x + c x ≤ t + b y

private theorem idle_map {β : Type} (f : β → α) (l : List β) :
    idle (a ∘ f) (b ∘ f) (c ∘ f) l = idle a b c (l.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l => simpa [idle, gap] using ih

/-- Start times increasing along a list leave room for its idle times. -/
private theorem total_le (t : α → ℕ) (D : ℕ) (hD : ∀ x, t x + b x + c x ≤ D)
    (ht : ∀ x y, t x < t y → Before a b c x y (t x) (t y)) :
    ∀ (l : List α) (x : α), (x :: l).Pairwise (fun x y => t x < t y) →
      t x + ((x :: l).map b).sum + idle a b c (x :: l) +
        c ((x :: l).getLast (List.cons_ne_nil x l)) ≤ D
  | [], x, _ => by simpa [idle, Nat.add_assoc] using hD x
  | y :: l, x, h => by
    have ih := total_le t D hD ht l y h.of_cons
    obtain ⟨h₁, h₂, h₃⟩ := ht x y (List.rel_of_pairwise_cons h (List.mem_cons_self ..))
    rw [List.getLast_cons_cons]
    simp only [List.map_cons, List.sum_cons, idle, gap] at ih ⊢
    omega

/-- Start times of the jobs run in the order of a list with no avoidable idle time. -/
private theorem exists_starts :
    ∀ (l : List α) (x : α) (T : ℕ), a x ≤ T →
      ∃ t : Fin (x :: l).length → ℕ, t 0 = T ∧ (∀ i, a (x :: l)[i] ≤ t i) ∧
        (∀ i j, i < j → Before a b c (x :: l)[i] (x :: l)[j] (t i) (t j)) ∧
        ∀ i, t i + b (x :: l)[i] + c (x :: l)[i] ≤ T + ((x :: l).map b).sum +
          idle a b c (x :: l) + c ((x :: l).getLast (List.cons_ne_nil x l))
  | [], x, T, hT => by
    refine ⟨fun _ => T, rfl, fun i => ?_, fun i j h => ?_, fun i => ?_⟩
    · simpa using hT
    · have := i.isLt; have := j.isLt; simp only [List.length_singleton] at *; omega
    · simp [idle]
  | y :: l, x, T, hT => by
    obtain ⟨t, h0, ha, hb, hc⟩ := exists_starts l y (T + b x + gap a b c x y) (by
      unfold gap; omega)
    have hxy : Before a b c x y T (T + b x + gap a b c x y) := by
      unfold Before gap; omega
    refine ⟨Fin.cons T t, rfl, fun i => ?_, fun i j h => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hT
      · exact ha i
    · revert h
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => absurd h (lt_irrefl _)
      · intro _
        change Before a b c x (y :: l)[j] T (t j)
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · rw [h0]; exact hxy
        · have h1 := hb 0 k.succ (Fin.succ_pos k)
          rw [h0] at h1
          change Before a b c y (y :: l)[k.succ] _ _ at h1
          unfold Before at h1 hxy ⊢
          omega
      · exact fun h => absurd h (Fin.not_lt_zero _)
      · exact fun h => hb i j (Fin.succ_lt_succ_iff.mp h)
    · rw [List.getLast_cons_cons]
      have h1 := hc 0
      rw [h0] at h1
      refine Fin.cases ?_ (fun i => ?_) i
      · change T + b x + c x ≤ _
        change _ + b y + c y ≤ _ at h1
        unfold Before at hxy
        simp only [List.map_cons, List.sum_cons, idle] at h1 ⊢
        omega
      · change t i + b (y :: l)[i] + c (y :: l)[i] ≤ _
        refine (hc i).trans (le_of_eq ?_)
        simp only [List.map_cons, List.sum_cons, idle]
        omega

private theorem task_shop (J : List α) (B : ℕ) (p : Fin 3)
    (j : Fin (shop a b c J B).2.1.length) :
    taskLength (shop a b c J B) p j =
      [a (J[j.val]'(by simpa using j.isLt)), b (J[j.val]'(by simpa using j.isLt)),
        c (J[j.val]'(by simpa using j.isLt))].getD p 0 := by
  simp only [taskLength, List.get_eq_getElem, List.getElem_map]

/-- The three processors' constraints on a no-wait schedule, read off at the second processor:
the start times there of any two jobs run one after the other. -/
private theorem before_of_schedule (J : List α) (B : ℕ)
    {σ : Fin 3 → Fin (shop a b c J B).2.1.length → ℕ}
    (hσ : IsOpenShopSchedule (shop a b c J B) σ)
    (hw : ∀ j (p q : Fin 3), q.1 = p.1 + 1 → σ q j = σ p j + taskLength (shop a b c J B) p j)
    {j k : Fin (shop a b c J B).2.1.length} (hjk : σ 1 j < σ 1 k) :
    Before a b c (J[j.val]'(by simpa using j.isLt)) (J[k.val]'(by simpa using k.isLt))
      (σ 1 j) (σ 1 k) := by
  have h01j := hw j 0 1 rfl
  have h12j := hw j 1 2 rfl
  have h01k := hw k 0 1 rfl
  have h12k := hw k 1 2 rfl
  have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hjk
  have hl := fun p q r h => hσ.2.1 p q r h
  simp only [task_shop] at h01j h12j h01k h12k hl
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getD_cons_zero,
    List.getD_cons_succ] at h01j h12j h01k h12k
  have h1 := hl 1 k j hjk
  simp only [Fin.isValue, Fin.val_one, List.getD_cons_succ, List.getD_cons_zero] at h1
  have h0 : σ 0 j < σ 0 k := by
    rcases lt_trichotomy (σ 0 j) (σ 0 k) with h | h | h
    · exact h
    · exact absurd (hσ.1 0 h) hne
    · have := hl 0 j k h
      simp only [Fin.isValue, Fin.val_zero, List.getD_cons_zero] at this
      omega
  have h0' := hl 0 k j h0
  simp only [Fin.isValue, Fin.val_zero, List.getD_cons_zero] at h0'
  have h2 : σ 2 j < σ 2 k := by
    rcases lt_trichotomy (σ 2 j) (σ 2 k) with h | h | h
    · exact h
    · exact absurd (hσ.1 2 h) hne
    · have := hl 2 j k h
      simp only [Fin.isValue, Fin.val_two, List.getD_cons_succ, List.getD_cons_zero] at this
      omega
  have h2' := hl 2 k j h2
  simp only [Fin.isValue, Fin.val_two, List.getD_cons_succ, List.getD_cons_zero] at h2'
  exact ⟨by omega, by omega, by omega⟩

/-- A three-processor instance has a no-wait schedule meeting its deadline exactly when some
order of its jobs fits its first task, the second processor's idle time and its last task in the
slack of the deadline. -/
private theorem feasible_shop_iff (J : List α) (B : ℕ) (hJ : J ≠ [])
    (hpos : ∀ x ∈ J, 0 < a x ∧ 0 < b x ∧ 0 < c x) :
    NoWaitFlowShopSchedulingFeasible (shop a b c J B) ↔
      ∃ x l, (x :: l).Perm J ∧
        a x + idle a b c (x :: l) + c ((x :: l).getLast (List.cons_ne_nil x l)) ≤ B := by
  classical
  let job (j : Fin (shop a b c J B).2.1.length) : α := J[j.val]'(by simpa using j.isLt)
  have hjobs : (List.finRange (shop a b c J B).2.1.length).map job = J :=
    List.ext_getElem (by simp) fun i h₁ h₂ => by simp [job]
  have hsum {L : List α} (hL : L.Perm J) : (L.map b).sum = (J.map b).sum := (hL.map b).sum_eq
  constructor
  · rintro ⟨σ, ⟨hσ, -⟩, hw⟩
    let t := σ 1
    let L := (List.finRange (shop a b c J B).2.1.length).mergeSort fun j k => decide (t j ≤ t k)
    have hperm : L.Perm (List.finRange _) := List.mergeSort_perm _ _
    have hsorted : L.Pairwise fun j k => t j < t k := by
      have h₁ := List.pairwise_mergeSort (le := fun j k => decide (t j ≤ t k))
        (fun _ _ _ h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega)
        (fun _ _ => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
        (List.finRange (shop a b c J B).2.1.length)
      refine (h₁.and (hperm.nodup_iff.mpr (List.nodup_finRange _))).imp ?_
      rintro j k ⟨hle, hne⟩
      simp only [decide_eq_true_eq] at hle
      exact lt_of_le_of_ne hle fun h => hne (hσ.1 1 h)
    obtain ⟨x, l, hx⟩ : ∃ x l, L = x :: l := List.exists_cons_of_ne_nil fun h => hJ (by
      have := hperm.length_eq
      rw [h] at this
      simpa using this.symm)
    have hD (j) : t j + (b ∘ job) j + (c ∘ job) j ≤ (J.map b).sum + B := by
      have h₁ := hσ.2.2.2 2 j
      have h₂ := hw j 1 2 rfl
      simp only [task_shop, Fin.isValue, Fin.val_one, Fin.val_two, List.getD_cons_succ,
        List.getD_cons_zero] at h₁ h₂
      dsimp only [Function.comp_apply, job, t]
      omega
    have key := total_le (a ∘ job) (b ∘ job) (c ∘ job) t _ hD
      (fun j k h => before_of_schedule a b c J B hσ hw h) l x (hx ▸ hsorted)
    have hax : a (job x) ≤ t x := by
      have h₁ := hw x 0 1 rfl
      simp only [task_shop, Fin.isValue, Fin.val_zero, List.getD_cons_zero] at h₁
      dsimp only [job, t]
      omega
    have hp : ((x :: l).map job).Perm J := by
      have := (hx ▸ hperm).map job
      rwa [hjobs] at this
    refine ⟨job x, l.map job, hp, ?_⟩
    rw [idle_map, ← List.map_map, hsum hp] at key
    have hlast : (c ∘ job) ((x :: l).getLast (List.cons_ne_nil x l)) =
        c (((x :: l).map job).getLast (by simp)) := by
      rw [List.getLast_map]; rfl
    rw [hlast] at key
    simp only [List.map_cons] at key ⊢
    change a (job x) + _ + _ ≤ _
    omega
  · rintro ⟨x, l, hp, hB⟩
    obtain ⟨t, -, ha, hbef, hdl⟩ := exists_starts a b c l x (a x) le_rfl
    have hp' : J.Perm (x :: l) := hp.symm
    let e (j : Fin (shop a b c J B).2.1.length) : Fin (x :: l).length :=
      hp'.idxBij ⟨j.val, by simpa using j.isLt⟩
    have he (j) : (x :: l)[(e j : ℕ)] = job j := hp'.getElem_idxBij_eq_getElem _
    have heinj : Function.Injective e := fun j k h => Fin.ext (by
      have := congrArg Fin.val (hp'.idxBij_injective h)
      simpa using this)
    have hord (j k) (h : e j < e k) : Before a b c (job j) (job k) (t (e j)) (t (e k)) := by
      have := hbef (e j) (e k) h
      simp only [Fin.getElem_fin] at this
      rwa [he, he] at this
    have hA (j) : a (job j) ≤ t (e j) := by
      have := ha (e j)
      simp only [Fin.getElem_fin] at this
      rwa [he] at this
    have hP (j) := hpos (job j) (List.getElem_mem _)
    have hdl' (j) : t (e j) + b (job j) + c (job j) ≤ (J.map b).sum + B := by
      have := hdl (e j)
      simp only [Fin.getElem_fin] at this
      rw [he, hsum hp] at this
      omega
    let σ : Fin 3 → Fin (shop a b c J B).2.1.length → ℕ := fun p j =>
      t (e j) - a (job j) + [0, a (job j), a (job j) + b (job j)].getD p 0
    have hlen (p j) : taskLength (shop a b c J B) p j =
        [a (job j), b (job j), c (job j)].getD p 0 := task_shop a b c J B p j
    -- Two distinct jobs run one after the other on every processor.
    have hsep (p : Fin 3) (j k) (h : e j < e k) :
        σ p j + taskLength (shop a b c J B) p j ≤ σ p k ∧ σ p j < σ p k := by
      have hb := hord j k h
      have := hA j; have := hA k; have := hP j; have := hP k
      unfold Before at hb
      rw [hlen]
      fin_cases p <;> simp [σ] <;> omega
    refine ⟨σ, ⟨⟨fun p j k h => ?_, fun p j k h => ?_, fun j p q hpq => ?_, fun p j => ?_⟩,
      fun j p q hpq => ?_⟩, fun j p q hpq => ?_⟩
    · by_contra hne
      rcases lt_or_gt_of_ne (heinj.ne hne) with h' | h'
      · exact (hsep p j k h').2.ne h
      · exact (hsep p k j h').2.ne h.symm
    · rcases lt_trichotomy (e k) (e j) with h' | h' | h'
      · exact (hsep p k j h').1
      · exact absurd (heinj h') (fun h'' => by subst h''; exact lt_irrefl _ h)
      · exact absurd h (not_lt.mpr (hsep p j k h').2.le)
    · rw [hlen, hlen, Set.disjoint_left]
      intro y hy hy'
      simp only [Set.mem_Ico] at hy hy'
      have := hA j
      fin_cases p <;> fin_cases q <;> simp [σ] at hy hy' hpq <;> omega
    · have := hA j; have := hdl' j
      rw [hlen]
      fin_cases p <;> simp [σ] <;> omega
    · have := hA j
      rw [hlen]
      fin_cases p <;> fin_cases q <;> simp [σ] at hpq ⊢
      omega
    · have := hA j
      rw [hlen]
      fin_cases p <;> fin_cases q <;> simp [σ] at hpq ⊢
      omega

/-- The idle time of a list is the sum of the gaps of its consecutive pairs. -/
private theorem idle_eq_sum : ∀ (x : α) (l : List α),
    idle a b c (x :: l) = (((x :: l).zip l).map fun q => gap a b c q.1 q.2).sum
  | _, [] => rfl
  | x, y :: l => by
    rw [idle, idle_eq_sum y l]
    simp

private theorem sum_zip_snd (f : α → ℕ) : ∀ (x : α) (l : List α),
    (((x :: l).zip l).map fun q => f q.2).sum + f x = ((x :: l).map f).sum
  | _, [] => by simp
  | x, y :: l => by
    have := sum_zip_snd f y l
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
    omega

private theorem sum_zip_fst (g : α → ℕ) : ∀ (x : α) (l : List α),
    (((x :: l).zip l).map fun q => g q.1).sum + g ((x :: l).getLast (List.cons_ne_nil x l)) =
      ((x :: l).map g).sum
  | _, [] => by simp
  | x, y :: l => by
    have := sum_zip_fst g y l
    rw [List.getLast_cons_cons]
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons] at this ⊢
    omega

private theorem eq_of_sum_eq {β : Type} (F G : β → ℕ) : ∀ (P : List β), (∀ q ∈ P, F q ≤ G q) →
    (P.map F).sum = (P.map G).sum → ∀ q ∈ P, F q = G q
  | [], _, _ => by simp
  | p :: P, h, hs => by
    have h₁ := h p (List.mem_cons_self ..)
    have h₂ : (P.map F).sum ≤ (P.map G).sum :=
      List.sum_le_sum fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons] at hs
    have ih := eq_of_sum_eq F G P (fun q hq => h q (List.mem_cons_of_mem _ hq)) (by omega)
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · omega
    · exact ih q hq

private theorem exists_succ : ∀ (x : α) (l : List α) (j : α), j ∈ x :: l →
    j ≠ (x :: l).getLast (List.cons_ne_nil x l) → ∃ k, (j, k) ∈ (x :: l).zip l
  | x, [], j, hj, hne => by simp at hj; simp [hj] at hne
  | x, y :: l, j, hj, hne => by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨y, by simp⟩
    · rw [List.getLast_cons_cons] at hne
      obtain ⟨k, hk⟩ := exists_succ y l j hj hne
      exact ⟨k, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hk⟩

private theorem index_of_mem_zip {L : List α} {j k : α} (h : (j, k) ∈ L.zip L.tail) :
    ∃ i, ∃ hi : i + 1 < L.length, L[i] = j ∧ L[i + 1] = k := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
  rw [List.getElem_zip] at he
  simp only [Prod.mk.injEq, List.getElem_tail] at he
  exact ⟨i, by omega, he.1, he.2⟩

private theorem ne_last_of_mem_zip {x : α} {l : List α} (hnd : (x :: l).Nodup)
    {j k : α} (h : (j, k) ∈ (x :: l).zip l) : j ≠ (x :: l).getLast (List.cons_ne_nil x l) := by
  obtain ⟨i, hi, rfl, -⟩ := index_of_mem_zip (L := x :: l) h
  rw [List.getLast_eq_getElem]
  intro he
  have := (List.Nodup.getElem_inj_iff hnd).mp he
  omega

private theorem no_cycle {L : List α} (hnd : L.Nodup) {j₁ j₂ j₃ j₄ : α}
    (h₁ : (j₁, j₂) ∈ L.zip L.tail) (h₂ : (j₂, j₃) ∈ L.zip L.tail)
    (h₃ : (j₃, j₄) ∈ L.zip L.tail) (h₄ : (j₄, j₁) ∈ L.zip L.tail) : False := by
  classical
  have step {j k : α} (h : (j, k) ∈ L.zip L.tail) : L.idxOf k = L.idxOf j + 1 := by
    obtain ⟨i, hi, rfl, rfl⟩ := index_of_mem_zip h
    rw [hnd.idxOf_getElem, hnd.idxOf_getElem]
  have := step h₁; have := step h₂; have := step h₃; have := step h₄
  omega

end Order

section Gadget

/-- The jobs: one for each vertex, a final one, and four for each edge. -/
private inductive Job where
  | root (v : ℕ)
  | stop
  | port (v i w : ℕ)
  | link (v i w : ℕ)
  deriving DecidableEq

variable (n m K : ℕ)

/-- The unit of the construction, larger than any idle time a schedule can afford. -/
private def scale : ℕ := m + K + 3

/-- The level at which the edge chains of vertex `v` enter its block. -/
private def entry (v : ℕ) : ℕ := (2 * v + 2) * scale m K + 1

/-- The level between the two halves of an edge chain at vertex `v`. -/
private def turn (v : ℕ) : ℕ := (2 * v + 3) * scale m K

/-- The first task lengths. -/
private def ja : Job → ℕ
  | .root v => 2 * v * scale m K + 1
  | .stop => 2 * n * scale m K + 1
  | .port v i _ => entry m K v + 1 + i
  | .link v _ _ => turn m K v

/-- The second task lengths. -/
private def jb : Job → ℕ
  | .root v => entry m K v + m
  | .stop => (2 * n + 2) * scale m K
  | .port v _ _ => turn m K v
  | .link _ i w => entry m K w + 1 + i

/-- The third task lengths. -/
private def jc : Job → ℕ
  | .root v => turn m K v + 1
  | .stop => 1
  | .port _ i w => entry m K w + 1 + i
  | .link _ _ _ => scale m K

/-- The four jobs of an edge, given with its index. -/
private def gadget (p : (ℕ × ℕ) × ℕ) : List Job :=
  [.port p.1.1 p.2 p.1.2, .link p.1.1 p.2 p.1.2, .port p.1.2 p.2 p.1.1, .link p.1.2 p.2 p.1.1]

/-- All jobs of the graph with `n` vertices and the edge list `es`. -/
private def jobs (es : List (ℕ × ℕ)) : List Job :=
  (List.range n).map .root ++ .stop :: es.zipIdx.flatMap gadget

/-- The scheduling instance of the graph with `n` vertices, the edge list `es` and the cover
size `K`. -/
private def shopOf (es : List (ℕ × ℕ)) : NoWaitFlowShopSchedulingInstance :=
  shop (ja n es.length K) (jb n es.length K) (jc es.length K) (jobs n es) (K + 2)

variable {n K}

variable {m}

private theorem scale_ge : 3 ≤ scale m K := by unfold scale; omega

private theorem entry_eq (v : ℕ) : entry m K v = 2 * (v * scale m K) + 2 * scale m K + 1 := by
  unfold entry; ring

private theorem turn_eq (v : ℕ) : turn m K v = 2 * (v * scale m K) + 3 * scale m K := by
  unfold turn; ring

private theorem ja_root (v : ℕ) : ja n m K (.root v) = 2 * (v * scale m K) + 1 := by
  simp only [ja]; ring

private theorem ja_stop : ja n m K .stop = 2 * (n * scale m K) + 1 := by
  simp only [ja]; ring

private theorem ja_port (v i w : ℕ) : ja n m K (.port v i w) = entry m K v + 1 + i := rfl

private theorem ja_link (v i w : ℕ) : ja n m K (.link v i w) = turn m K v := rfl

private theorem jb_root (v : ℕ) : jb n m K (.root v) = entry m K v + m := rfl

private theorem jb_stop : jb n m K .stop = 2 * (n * scale m K) + 2 * scale m K := by
  simp only [jb]; ring

private theorem jb_port (v i w : ℕ) : jb n m K (.port v i w) = turn m K v := rfl

private theorem jb_link (v i w : ℕ) : jb n m K (.link v i w) = entry m K w + 1 + i := rfl

private theorem jc_root (v : ℕ) : jc m K (.root v) = turn m K v + 1 := rfl

private theorem jc_stop : jc m K .stop = 1 := rfl

private theorem jc_port (v i w : ℕ) : jc m K (.port v i w) = entry m K w + 1 + i := rfl

private theorem jc_link (v i w : ℕ) : jc m K (.link v i w) = scale m K := rfl

/-- The four jobs of an edge with index `i`, starting at its end `v`, with other end `x`. -/
private def quad (v i x : ℕ) : List Job := [.port v i x, .link v i x, .port x i v, .link x i v]

/-- The end of an edge that its jobs follow in the order built from a cover `s`: its first end if
that is in `s`, else its second end. -/
private def owner (s : Finset ℕ) (p : (ℕ × ℕ) × ℕ) : ℕ := if p.1.1 ∈ s then p.1.1 else p.1.2

/-- The other end. -/
private def other (s : Finset ℕ) (p : (ℕ × ℕ) × ℕ) : ℕ := if p.1.1 ∈ s then p.1.2 else p.1.1

/-- The jobs of the edges whose jobs follow vertex `v`, latest index first. -/
private def tail (s : Finset ℕ) (es : List (ℕ × ℕ)) (v : ℕ) : List Job :=
  ((es.zipIdx.filter (owner s · = v)).reverse).flatMap fun p => quad v p.2 (other s p)

/-- The indices increase along `es.zipIdx`. -/
private theorem zipIdx_pairwise (es : List (ℕ × ℕ)) :
    es.zipIdx.Pairwise (fun p q => p.2 < q.2) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_zipIdx]
  omega

/-- Running the edge jobs of a vertex, latest index first, costs no idle time. -/
private theorem idle_quads (s : Finset ℕ) (v : ℕ) {h : Job} (hh₁ : ja n m K h ≤ entry m K v)
    (hh₂ : scale m K ≤ jb n m K h) (rest : List Job) :
    ∀ ts : List ((ℕ × ℕ) × ℕ), ts.Pairwise (fun p q => q.2 < p.2) →
      idle (ja n m K) (jb n m K) (jc m K)
          (ts.flatMap (fun p => quad v p.2 (other s p)) ++ h :: rest) =
        idle (ja n m K) (jb n m K) (jc m K) (h :: rest)
  | [], _ => rfl
  | p :: ts, hpw => by
    have ih := idle_quads s v hh₁ hh₂ rest ts hpw.of_cons
    have hM := scale_ge (m := m) (K := K)
    obtain ⟨y, rest', hy, hgap⟩ : ∃ y rest',
        ts.flatMap (fun p => quad v p.2 (other s p)) ++ h :: rest = y :: rest' ∧
          gap (ja n m K) (jb n m K) (jc m K) (.link (other s p) p.2 v) y = 0 := by
      cases ts with
      | nil =>
        refine ⟨h, rest, rfl, ?_⟩
        simp only [gap, jb_link, jc_link, entry_eq] at hh₁ ⊢
        omega
      | cons q ts =>
        have hq : q.2 < p.2 := List.rel_of_pairwise_cons hpw (List.mem_cons_self ..)
        refine ⟨.port v q.2 (other s q), _, rfl, ?_⟩
        simp only [gap, ja_port, jb_port, jb_link, jc_link, entry_eq, turn_eq]
        omega
    have g₁ : gap (ja n m K) (jb n m K) (jc m K) (.port v p.2 (other s p))
        (.link v p.2 (other s p)) = 0 := by
      simp only [gap, ja_link, jb_port, jb_link, jc_port]; omega
    have g₂ : gap (ja n m K) (jb n m K) (jc m K) (.link v p.2 (other s p))
        (.port (other s p) p.2 v) = 0 := by
      simp only [gap, ja_port, jb_port, jb_link, jc_link, turn_eq]; omega
    have g₃ : gap (ja n m K) (jb n m K) (jc m K) (.port (other s p) p.2 v)
        (.link (other s p) p.2 v) = 0 := by
      simp only [gap, ja_link, jb_port, jb_link, jc_port]; omega
    rw [hy] at ih
    rw [List.flatMap_cons, List.append_assoc, hy]
    simp only [quad, List.cons_append, List.nil_append, idle, hgap, ih, g₁, g₂, g₃, zero_add]

/-- Splitting a list by a key below `n` and joining the parts in key order permutes it. -/
private theorem perm_flatMap_filter {β : Type} (κ : β → ℕ) (n : ℕ) (L : List β)
    (h : ∀ p ∈ L, κ p < n) : ((List.range n).flatMap fun v => L.filter (κ · = v)).Perm L := by
  classical
  rw [List.perm_iff_count]
  intro p
  rw [List.count_flatMap]
  by_cases hp : p ∈ L
  · have hk := h p hp
    have key (n : ℕ) (hk : κ p < n) :
        ((List.range n).map (List.count p ∘ fun v => L.filter (κ · = v))).sum = L.count p := by
      induction n with
      | zero => omega
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        by_cases h' : κ p < n
        · rw [ih h']
          have : List.count p (L.filter (κ · = n)) = 0 :=
            List.count_eq_zero_of_not_mem fun hm => by
              have := (List.mem_filter.mp hm).2
              simp only [decide_eq_true_eq] at this
              omega
          simp [this]
        · have hn : κ p = n := by omega
          have : ((List.range n).map (List.count p ∘ fun v => L.filter (κ · = v))).sum = 0 := by
            refine List.sum_eq_zero fun c hc => ?_
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
            refine List.count_eq_zero_of_not_mem fun hm => ?_
            have := (List.mem_filter.mp hm).2
            simp only [decide_eq_true_eq, List.mem_range] at this hw
            omega
          rw [this]
          simp [List.count_filter (p := (κ · = n)) (by simpa using hn)]
    exact key n hk
  · rw [List.count_eq_zero_of_not_mem hp]
    refine List.sum_eq_zero fun c hc => ?_
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hc
    exact List.count_eq_zero_of_not_mem fun hm => hp (List.mem_filter.mp hm).1

/-- A cover gives an order of the jobs that idles at most once per cover vertex. -/
private theorem order_of_cover {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    {s : Finset ℕ} (hs : s.card ≤ K) (hc : ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s) :
    ∃ x l, (x :: l).Perm (jobs n es) ∧
      ja n es.length K x + idle (ja n es.length K) (jb n es.length K) (jc es.length K) (x :: l) +
        jc es.length K ((x :: l).getLast (List.cons_ne_nil x l)) ≤ K + 2 := by
  classical
  have hM := scale_ge (m := es.length) (K := K)
  have hinc := zipIdx_pairwise es
  have hlt (p) (hp : p ∈ es.zipIdx) : p.2 < es.length := by
    have := List.mem_zipIdx (x := p.1) (i := p.2) hp
    omega
  have hdec (v) : ((es.zipIdx.filter (owner s · = v)).reverse).Pairwise
      (fun p q => q.2 < p.2) := List.pairwise_reverse.mpr (hinc.filter _)
  let blk (v : ℕ) : List Job := .root v :: tail s es v
  -- The order from vertex `v` on.
  have hsuf (d : ℕ) : ∀ v, v + d = n → ∃ y rest,
      (List.range' v d).flatMap blk ++ [.stop] = y :: rest ∧
      ja n es.length K y = 2 * (v * scale es.length K) + 1 ∧
      2 * (v * scale es.length K) + 2 * scale es.length K ≤ jb n es.length K y ∧
      idle (ja n es.length K) (jb n es.length K) (jc es.length K) (y :: rest) ≤
        ((List.range' v d).filter fun w => tail s es w ≠ []).length := by
    induction d with
    | zero =>
      intro v hv
      obtain rfl : v = n := by omega
      refine ⟨.stop, [], rfl, ja_stop, (jb_stop).ge, by simp [idle]⟩
    | succ d ih =>
      intro v hv
      obtain ⟨y, rest, hy, hy₁, hy₂, hidle⟩ := ih (v + 1) (by omega)
      refine ⟨.root v, tail s es v ++ y :: rest, ?_, ja_root v, ?_, ?_⟩
      · rw [List.range'_succ, List.flatMap_cons, List.append_assoc, hy]
        rfl
      · simp only [jb_root, entry_eq]; omega
      · have hvM : (v + 1) * scale es.length K = v * scale es.length K + scale es.length K := by
          ring
        rw [hvM] at hy₁ hy₂
        rw [List.range'_succ, List.filter_cons]
        have hy₁' : ja n es.length K y ≤ entry es.length K v := by rw [entry_eq]; omega
        have hy₂' : scale es.length K ≤ jb n es.length K y := by omega
        by_cases ht : tail s es v = []
        · have : gap (ja n es.length K) (jb n es.length K) (jc es.length K) (.root v) y = 0 := by
            simp only [gap, jb_root, jc_root, entry_eq, turn_eq]; omega
          simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.nil_append, idle, this, zero_add]
          exact hidle
        · obtain ⟨p, ps, hps⟩ := List.exists_cons_of_ne_nil (fun h : (es.zipIdx.filter
            (owner s · = v)).reverse = [] => ht (by simp only [tail, h, List.flatMap_nil]))
          have hpm : p ∈ es.zipIdx := by
            have : p ∈ (es.zipIdx.filter (owner s · = v)).reverse := by
              rw [hps]; exact List.mem_cons_self ..
            exact (List.mem_filter.mp (List.mem_reverse.mp this)).1
          have hp2 := hlt p hpm
          have hq := idle_quads (n := n) (m := es.length) (K := K) s v hy₁' hy₂' rest _ (hdec v)
          have g : gap (ja n es.length K) (jb n es.length K) (jc es.length K) (.root v)
              (.port v p.2 (other s p)) = 1 := by
            simp only [gap, ja_port, jb_root, jb_port, jc_root, entry_eq, turn_eq]; omega
          simp only [ne_eq, ht, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
          have htail : tail s es v = .port v p.2 (other s p) :: (.link v p.2 (other s p) ::
              .port (other s p) p.2 v :: .link (other s p) p.2 v ::
              ps.flatMap fun p => quad v p.2 (other s p)) := by
            rw [tail, hps]; rfl
          rw [hps, List.flatMap_cons, List.append_assoc] at hq
          rw [htail]
          simp only [quad, List.cons_append, List.nil_append] at hq ⊢
          have e (z : Job) (l : List Job) : idle (ja n es.length K) (jb n es.length K)
              (jc es.length K) (.root v :: z :: l) = gap (ja n es.length K) (jb n es.length K)
              (jc es.length K) (.root v) z + idle (ja n es.length K) (jb n es.length K)
              (jc es.length K) (z :: l) := rfl
          rw [e, g, hq]
          simp only [ne_eq] at hidle ⊢
          omega
  obtain ⟨y, rest, hy, hy₁, -, hidle⟩ := hsuf n 0 (by omega)
  have howner (p) (hp : p ∈ es.zipIdx) : owner s p < n := by
    have he := hes p.1 (by
      have := List.mem_zipIdx (x := p.1) (i := p.2) hp
      rw [this.2.2]; exact List.getElem_mem _)
    unfold owner; split <;> omega
  have hquad (p) : (quad (owner s p) p.2 (other s p)).Perm (gadget p) := by
    unfold owner other quad gadget
    split
    · rfl
    · exact List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _])
  have htails : ((List.range n).flatMap (tail s es)).Perm (es.zipIdx.flatMap gadget) := by
    have h₁ : ((List.range n).flatMap (tail s es)).Perm
        ((List.range n).flatMap fun v => (es.zipIdx.filter (owner s · = v)).flatMap gadget) := by
      refine List.Perm.flatMap_left _ fun v _ => ?_
      refine (List.Perm.flatMap_left _ fun p hp => ?_).trans
        (List.Perm.flatMap_right gadget (List.reverse_perm _))
      have := (List.mem_filter.mp (List.mem_reverse.mp hp)).2
      simp only [decide_eq_true_eq] at this
      exact this ▸ hquad p
    refine h₁.trans ?_
    rw [← List.flatMap_assoc]
    exact List.Perm.flatMap_right gadget (perm_flatMap_filter _ n _ howner)
  refine ⟨y, rest, ?_, ?_⟩
  · rw [← hy, jobs, ← List.range_eq_range']
    have h₂ : ((List.range n).flatMap blk).Perm
        ((List.range n).map Job.root ++ (List.range n).flatMap (tail s es)) := by
      rw [List.map_eq_flatMap]
      exact (List.flatMap_append_perm (List.range n) (fun v => [Job.root v]) (tail s es)).symm
    refine (h₂.append_right _).trans ?_
    rw [List.append_assoc]
    refine List.Perm.append_left _ ?_
    exact (List.perm_append_comm).trans (List.Perm.cons _ htails)
  · have hlast : ∀ (l : List Job) (h : l ≠ []), l = (List.range' 0 n).flatMap blk ++ [.stop] →
        l.getLast h = .stop := by
      rintro l h rfl; simp
    have hcount : ((List.range' 0 n).filter fun w => tail s es w ≠ []).length ≤ s.card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_range' 1 (by decide)).filter _)]
      refine Finset.card_le_card fun w hw => ?_
      have hw' := (List.mem_filter.mp (List.mem_toFinset.mp hw)).2
      simp only [ne_eq, decide_eq_true_eq] at hw'
      obtain ⟨p, hp⟩ : ∃ p, p ∈ (es.zipIdx.filter (owner s · = w)).reverse := by
        by_contra hne
        exact hw' (by
          rw [tail, List.eq_nil_iff_forall_not_mem.mpr fun p hp => hne ⟨p, hp⟩,
            List.flatMap_nil])
      have hp' := List.mem_filter.mp (List.mem_reverse.mp hp)
      simp only [decide_eq_true_eq] at hp'
      rw [← hp'.2]
      have he := hc p.1 (by
        have := List.mem_zipIdx (x := p.1) (i := p.2) hp'.1
        rw [this.2.2]; exact List.getElem_mem _)
      unfold owner; split
      · assumption
      · exact he.resolve_left ‹_›
    rw [hlast _ _ hy.symm]
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at hy₁
    simp only [jc_stop]
    omega

private theorem pos_jobs (es : List (ℕ × ℕ)) (x : Job) :
    0 < ja n es.length K x ∧ 0 < jb n es.length K x ∧ 0 < jc es.length K x := by
  have h : 3 ≤ scale es.length K := by unfold scale; omega
  cases x <;> simp only [ja, jb, jc, entry, turn] <;> refine ⟨?_, ?_, ?_⟩ <;> positivity

/-- The level of a first task, in units of `scale`. -/
private def la (n : ℕ) : Job → ℕ
  | .root v => 2 * v
  | .stop => 2 * n
  | .port v _ _ => 2 * v + 2
  | .link v _ _ => 2 * v + 3

/-- The level of a second task, in units of `scale`. -/
private def lb (n : ℕ) : Job → ℕ
  | .root v => 2 * v + 2
  | .stop => 2 * n + 2
  | .port v _ _ => 2 * v + 3
  | .link _ _ w => 2 * w + 2

private theorem mem_gadget {j : Job} {p : (ℕ × ℕ) × ℕ} : j ∈ gadget p ↔
    j = .port p.1.1 p.2 p.1.2 ∨ j = .link p.1.1 p.2 p.1.2 ∨ j = .port p.1.2 p.2 p.1.1 ∨
      j = .link p.1.2 p.2 p.1.1 := by
  simp [gadget]

private theorem mem_jobs {es : List (ℕ × ℕ)} {j : Job} : j ∈ jobs n es ↔
    (∃ v < n, j = .root v) ∨ j = .stop ∨ ∃ p ∈ es.zipIdx, j ∈ gadget p := by
  simp only [jobs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_flatMap]
  constructor
  · rintro (⟨v, hv, rfl⟩ | rfl | h)
    · exact .inl ⟨v, hv, rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr h)
  · rintro (⟨v, hv, rfl⟩ | rfl | h)
    · exact .inl ⟨v, hv, rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr h)

/-- A port or link job belongs to an edge: its two vertices are that edge's ends. -/
private theorem edge_of_mem {es : List (ℕ × ℕ)} {j : Job} (hj : j ∈ jobs n es) {v i x : ℕ}
    (hpl : j = .port v i x ∨ j = .link v i x) :
    ∃ e, es[i]? = some e ∧ ((e.1 = v ∧ e.2 = x) ∨ (e.1 = x ∧ e.2 = v)) := by
  rcases mem_jobs.mp hj with ⟨w, -, rfl⟩ | rfl | ⟨p, hp, hjp⟩
  · rcases hpl with h | h <;> cases h
  · rcases hpl with h | h <;> cases h
  · have hq := List.mem_zipIdx_iff_getElem?.mp hp
    rcases mem_gadget.mp hjp with rfl | rfl | rfl | rfl <;> rcases hpl with h | h <;> cases h <;>
      exact ⟨p.1, hq, by simp⟩

/-- Each job's first task is at least its level and its second task at most its level plus
`m + 1`, in units of `scale`. -/
private theorem levels {es : List (ℕ × ℕ)} {j : Job} (hj : j ∈ jobs n es) :
    la n j * scale es.length K ≤ ja n es.length K j ∧
      jb n es.length K j ≤ lb n j * scale es.length K + es.length + 1 := by
  rcases mem_jobs.mp hj with ⟨w, -, rfl⟩ | rfl | ⟨p, hp, hjp⟩
  · simp only [la, lb, ja_root, jb_root, entry_eq]; constructor <;> ring_nf <;> omega
  · simp only [la, lb, ja_stop, jb_stop]; constructor <;> ring_nf <;> omega
  · have hi : p.2 < es.length := by
      have := List.mem_zipIdx (x := p.1) (i := p.2) hp
      omega
    rcases mem_gadget.mp hjp with rfl | rfl | rfl | rfl <;>
      simp only [la, lb, ja_port, ja_link, jb_port, jb_link, entry_eq, turn_eq] <;>
      constructor <;> ring_nf <;> omega

private theorem sum_flatMap_map {β : Type} (L : List β) (g : β → List Job) (F : Job → ℕ) :
    ((L.flatMap g).map F).sum = (L.map fun p => ((g p).map F).sum).sum := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [List.flatMap_cons, ih]

/-- Two weights equal on the vertex jobs and the final job, with the same total on the four jobs
of every edge, have the same total on all jobs. -/
private theorem sum_jobs_congr (es : List (ℕ × ℕ)) (F G : Job → ℕ)
    (hr : ∀ v, F (.root v) = G (.root v)) (hs : F .stop = G .stop)
    (hg : ∀ p, ((gadget p).map F).sum = ((gadget p).map G).sum) :
    ((jobs n es).map F).sum = ((jobs n es).map G).sum := by
  simp only [jobs, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hs,
    sum_flatMap_map, List.map_map]
  congr 2
  · exact List.map_congr_left fun v _ => hr v
  · exact congrArg List.sum (List.map_congr_left fun p _ => hg p)

/-- The levels across the whole job list: second tasks exceed first tasks by `2 * n + 2`. -/
private theorem sum_levels (es : List (ℕ × ℕ)) :
    ((jobs n es).map (lb n)).sum = ((jobs n es).map (la n)).sum + 2 * n + 2 := by
  have hr (N : ℕ) : (((List.range N).map Job.root).map (lb n)).sum =
      (((List.range N).map Job.root).map (la n)).sum + 2 * N := by
    induction N with
    | zero => rfl
    | succ N ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, la, lb]
      ring
  have hg : ((es.zipIdx.flatMap gadget).map (lb n)).sum =
      ((es.zipIdx.flatMap gadget).map (la n)).sum := by
    rw [sum_flatMap_map, sum_flatMap_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [gadget, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, la, lb]
    ring
  simp only [jobs, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hr n, hg]
  simp only [la, lb]
  ring

/-- The job lists have no repetitions. -/
private theorem jobs_nodup {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    (jobs n es).Nodup := by
  have hidx {p : (ℕ × ℕ) × ℕ} {j : Job} (hj : j ∈ gadget p) :
      ∃ v x, j = .port v p.2 x ∨ j = .link v p.2 x := by
    rcases mem_gadget.mp hj with rfl | rfl | rfl | rfl <;> simp
  rw [jobs, List.nodup_append, List.nodup_cons, List.nodup_flatMap]
  refine ⟨List.nodup_range.map fun _ _ h => by cases h; rfl, ⟨fun h => ?_, fun p hp => ?_,
    (zipIdx_pairwise es).imp fun {p q} hpq => ?_⟩, fun j hj k hk => ?_⟩
  · obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp h
    obtain ⟨v, x, h | h⟩ := hidx hp <;> cases h
  · have he := hes p.1 (by
      rw [List.mem_zipIdx_iff_getElem?] at hp
      exact List.mem_of_getElem? hp)
    have hne : p.1.1 ≠ p.1.2 := he.1.ne
    simp [gadget, hne, hne.symm]
  · refine List.disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨v, x, h | h⟩ := hidx hj <;> obtain ⟨v', x', h' | h'⟩ := hidx hj' <;>
      rw [h] at h' <;> simp only [Job.port.injEq, Job.link.injEq, reduceCtorEq] at h' <;> omega
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hj
    rcases List.mem_cons.mp hk with h | h
    · rw [h]; exact fun h' => by cases h'
    · obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp h
      obtain ⟨w, x, h | h⟩ := hidx hp <;> rw [h] <;> simp

private theorem stop_of_jc {j : Job} (h : jc m K j < scale m K) : j = .stop := by
  cases j with
  | stop => rfl
  | root v => simp only [jc_root, turn_eq] at h; omega
  | port v i w => simp only [jc_port, entry_eq] at h; omega
  | link v i w => simp only [jc_link] at h; omega

private theorem length_filter_le_sum {β : Type} (F : β → ℕ) :
    ∀ P : List β, (P.filter fun q => 0 < F q).length ≤ (P.map F).sum
  | [] => le_rfl
  | p :: P => by
    have := length_filter_le_sum F P
    by_cases h : 0 < F p <;> simp [h] <;> omega

/-- An edge index has one edge. -/
private theorem index_unique {es : List (ℕ × ℕ)} (hnd : es.Nodup) {i i' : ℕ} {e : ℕ × ℕ}
    (h : es[i]? = some e) (h' : es[i']? = some e) : i = i' := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hi', he'⟩ := List.getElem?_eq_some_iff.mp h'
  exact (hnd.getElem_inj_iff (hi := hi) (hj := hi')).mp (he.trans he'.symm)

/-- An order of the jobs that idles at most `K` times gives a cover with at most `K` vertices. -/
private theorem cover_of_order {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hnd : es.Nodup) {x : Job} {l : List Job} (hp : (x :: l).Perm (jobs n es))
    (hle : ja n es.length K x +
        idle (ja n es.length K) (jb n es.length K) (jc es.length K) (x :: l) +
        jc es.length K ((x :: l).getLast (List.cons_ne_nil x l)) ≤ K + 2) :
    ∃ s : Finset ℕ, s.card ≤ K ∧ ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s := by
  classical
  have hM := scale_ge (m := es.length) (K := K)
  have hLnd : (x :: l).Nodup := hp.nodup_iff.mpr (jobs_nodup hes)
  have hmem (j) (hj : j ∈ x :: l) : j ∈ jobs n es := hp.subset hj
  have hzmem {j k} (h : (j, k) ∈ (x :: l).zip l) : j ∈ jobs n es ∧ k ∈ jobs n es :=
    ⟨hmem _ (List.of_mem_zip h).1, hmem _ (List.mem_cons_of_mem _ (List.of_mem_zip h).2)⟩
  have hx1 := (pos_jobs (n := n) (K := K) es x).1
  have hl1 := (pos_jobs (n := n) (K := K) es ((x :: l).getLast (List.cons_ne_nil x l))).2.2
  have hidle : idle (ja n es.length K) (jb n es.length K) (jc es.length K) (x :: l) ≤ K := by
    omega
  have hgap {j k} (h : (j, k) ∈ (x :: l).zip l) :
      gap (ja n es.length K) (jb n es.length K) (jc es.length K) j k ≤ K := by
    rw [idle_eq_sum] at hidle
    exact (List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun q => gap (ja n es.length K) (jb n es.length K) (jc es.length K) q.1 q.2) h)).trans
      hidle
  -- The last job is the final one, and the first job has level zero.
  have hstop : (x :: l).getLast (List.cons_ne_nil x l) = .stop :=
    stop_of_jc (m := es.length) (K := K) (by unfold scale; omega)
  have hx0 : la n x = 0 := by
    have := (levels (K := K) (hmem x (List.mem_cons_self ..))).1
    by_contra h
    have : scale es.length K ≤ la n x * scale es.length K := Nat.le_mul_of_pos_left _ (by omega)
    unfold scale at *
    omega
  -- Every transition keeps the level.
  have hstep {j k} (h : (j, k) ∈ (x :: l).zip l) : la n k ≤ lb n j := by
    obtain ⟨hj, hk⟩ := hzmem h
    have g := hgap h
    have h₁ := (levels (K := K) hk).1
    have h₂ := (levels (K := K) hj).2
    unfold gap at g
    by_contra hc
    have h₃ : (lb n j + 1) * scale es.length K ≤ la n k * scale es.length K :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h₃
    unfold scale at *
    omega
  have hlev {j k} (h : (j, k) ∈ (x :: l).zip l) : la n k = lb n j := by
    refine eq_of_sum_eq (fun q => la n q.2) (fun q => lb n q.1) ((x :: l).zip l)
      (fun q hq => hstep hq) ?_ (j, k) h
    have h₁ := sum_zip_snd (la n) x l
    have h₂ := sum_zip_fst (lb n) x l
    rw [hstop] at h₂
    have h₃ : ((x :: l).map (la n)).sum = ((jobs n es).map (la n)).sum := (hp.map _).sum_eq
    have h₄ : ((x :: l).map (lb n)).sum = ((jobs n es).map (lb n)).sum := (hp.map _).sum_eq
    have h₅ := sum_levels (n := n) es
    have hls : lb n .stop = 2 * n + 2 := rfl
    rw [hls] at h₂
    omega
  have hparb {j : Job} {v : ℕ} (h : lb n j = 2 * v + 3) : ∃ i y, j = .port v i y := by
    cases j with
    | root w => simp only [lb] at h; omega
    | stop => simp only [lb] at h; omega
    | port w i y => simp only [lb] at h; exact ⟨i, y, by rw [show w = v by omega]⟩
    | link w i y => simp only [lb] at h; omega
  have hpara {k : Job} {v : ℕ} (h : la n k = 2 * v + 3) : ∃ i y, k = .link v i y := by
    cases k with
    | root w => simp only [la] at h; omega
    | stop => simp only [la] at h; omega
    | port w i y => simp only [la] at h; omega
    | link w i y => simp only [la] at h; exact ⟨i, y, by rw [show w = v by omega]⟩
  have hends {j : Job} (hj : j ∈ jobs n es) {v i y : ℕ} (hpl : j = .port v i y ∨ j = .link v i y) :
      v < n ∧ y < n ∧ i < es.length ∧ v ≠ y := by
    obtain ⟨e, he, hev⟩ := edge_of_mem hj hpl
    have h₁ := hes e (List.mem_of_getElem? he)
    have h₂ := (List.getElem?_eq_some_iff.mp he).1
    omega
  -- Two jobs of the same index and the same two vertices belong to the same edge.
  have hsame {j k : Job} (hj : j ∈ jobs n es) (hk : k ∈ jobs n es) {v i y v' i' y' : ℕ}
      (hpj : j = .port v i y ∨ j = .link v i y) (hpk : k = .port v' i' y' ∨ k = .link v' i' y')
      (hvy : (v = v' ∧ y = y') ∨ (v = y' ∧ y = v')) : i = i' := by
    obtain ⟨e, he, hev⟩ := edge_of_mem hj hpj
    obtain ⟨e', he', hev'⟩ := edge_of_mem hk hpk
    have h₁ := hes e (List.mem_of_getElem? he)
    have h₂ := hes e' (List.mem_of_getElem? he')
    have hee : e = e' := by
      rcases hev with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> rcases hev' with ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩ <;>
        exact Prod.ext (by omega) (by omega)
    exact index_unique hnd he (hee ▸ he')
  -- A port is always followed by the link of its edge.
  have hport {v i y k} (h : (Job.port v i y, k) ∈ (x :: l).zip l) : k = .link v i y := by
    let f : Job → ℕ := fun j => match j with | .link _ _ z => n - z | _ => 0
    let g : Job → ℕ := fun j => match j with | .port _ _ z => n - z | _ => 0
    have hfg {j k} (h : (j, k) ∈ (x :: l).zip l) : f k ≤ g j := by
      cases k with
      | link w i' z =>
        obtain ⟨i'', y'', rfl⟩ := hparb (v := w) (hlev h).symm
        have g' := hgap h
        obtain ⟨hj, hk⟩ := hzmem h
        have := hends hk (.inr rfl)
        have := (List.getElem?_eq_some_iff.mp (edge_of_mem hk (.inr rfl)).choose_spec.1).1
        simp only [gap, jc_port, jb_link, entry_eq] at g'
        change n - z ≤ n - y''
        by_contra hc
        have h₃ : (z + 1) * scale es.length K ≤ y'' * scale es.length K :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h₃
        unfold scale at *
        omega
      | root _ => exact Nat.zero_le _
      | stop => exact Nat.zero_le _
      | port _ _ _ => exact Nat.zero_le _
    have hsum : (((x :: l).zip l).map fun q => f q.2).sum =
        (((x :: l).zip l).map fun q => g q.1).sum := by
      have h₁ := sum_zip_snd f x l
      have h₂ := sum_zip_fst g x l
      rw [hstop] at h₂
      have h₃ : ((x :: l).map f).sum = ((jobs n es).map f).sum := (hp.map _).sum_eq
      have h₄ : ((x :: l).map g).sum = ((jobs n es).map g).sum := (hp.map _).sum_eq
      have h₅ : ((jobs n es).map f).sum = ((jobs n es).map g).sum :=
        sum_jobs_congr es f g (fun _ => rfl) rfl fun p => by
          simp only [gadget, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, f, g]
          omega
      have hfx : f x = 0 := by
        cases x with
        | link w _ _ => simp [la] at hx0
        | _ => rfl
      have hgs : g .stop = 0 := rfl
      omega
    have key := eq_of_sum_eq (fun q => f q.2) (fun q => g q.1) _ (fun q hq => hfg hq) hsum _ h
    obtain ⟨hj, hk⟩ := hzmem h
    obtain ⟨i', y', rfl⟩ := hpara (v := v) (hlev h)
    have := hends hk (.inr rfl)
    have := hends hj (.inl rfl)
    simp only [f, g] at key
    obtain rfl : y' = y := by omega
    rw [hsame hj hk (.inl rfl) (.inr rfl) (.inl ⟨rfl, rfl⟩)]
  -- The vertices whose blocks pay idle time.
  let own : Job → ℕ := fun j => match j with
    | .root v => v
    | .port v _ _ => v
    | .link _ _ w => w
    | .stop => 0
  let C : Finset ℕ := ((((x :: l).zip l).filter fun q : Job × Job =>
    0 < gap (ja n es.length K) (jb n es.length K) (jc es.length K) q.1 q.2).map
      fun q : Job × Job => own q.1).toFinset
  have hcard : C.card ≤ K := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    refine (length_filter_le_sum (fun q : Job × Job =>
      gap (ja n es.length K) (jb n es.length K) (jc es.length K) q.1 q.2) _).trans ?_
    rw [← idle_eq_sum]
    exact hidle
  have hfree {j k} (h : (j, k) ∈ (x :: l).zip l) (hj : own j ∉ C) :
      gap (ja n es.length K) (jb n es.length K) (jc es.length K) j k = 0 := by
    by_contra hne
    exact hj (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨(j, k), List.mem_filter.mpr ⟨h, by simpa using Nat.pos_of_ne_zero hne⟩, rfl⟩))
  -- At a vertex outside `C`, a link is followed by the port of its edge.
  have hlink {y i v k} (hv : v ∉ C) (h : (Job.link y i v, k) ∈ (x :: l).zip l) :
      k = .port v i y := by
    let f : Job → ℕ := fun j => match j with | .port w i _ => if w ∈ C then 0 else i + 1 | _ => 0
    let g : Job → ℕ := fun j => match j with | .link _ i w => if w ∈ C then 0 else i + 1 | _ => 0
    have hfg {j k} (h : (j, k) ∈ (x :: l).zip l) : f k ≤ g j := by
      cases k with
      | port w i' z =>
        by_cases hw : w ∈ C
        · simp [f, hw]
        · have hl := hlev h
          have hjs : j ≠ .stop := hstop ▸ ne_last_of_mem_zip hLnd h
          cases j with
          | root w' =>
            simp only [la, lb] at hl
            obtain rfl : w' = w := by omega
            have := hfree h hw
            simp only [gap, ja_port, jb_root, jc_root, jb_port, entry_eq, turn_eq] at this
            omega
          | stop => exact absurd rfl hjs
          | port w' _ _ => simp only [la, lb] at hl; omega
          | link y' i'' w' =>
            simp only [la, lb] at hl
            obtain rfl : w' = w := by omega
            have := hfree h hw
            simp only [gap, ja_port, jb_link, entry_eq] at this
            simp only [f, g, hw, ite_false]
            omega
      | root _ => exact Nat.zero_le _
      | stop => exact Nat.zero_le _
      | link _ _ _ => exact Nat.zero_le _
    have hsum : (((x :: l).zip l).map fun q => f q.2).sum =
        (((x :: l).zip l).map fun q => g q.1).sum := by
      have h₁ := sum_zip_snd f x l
      have h₂ := sum_zip_fst g x l
      rw [hstop] at h₂
      have h₃ : ((x :: l).map f).sum = ((jobs n es).map f).sum := (hp.map _).sum_eq
      have h₄ : ((x :: l).map g).sum = ((jobs n es).map g).sum := (hp.map _).sum_eq
      have h₅ : ((jobs n es).map f).sum = ((jobs n es).map g).sum :=
        sum_jobs_congr es f g (fun _ => rfl) rfl fun p => by
          simp only [gadget, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, f, g]
          omega
      have hfx : f x = 0 := by
        cases x with
        | port w _ _ => simp [la] at hx0
        | _ => rfl
      have hgs : g .stop = 0 := rfl
      omega
    have key := eq_of_sum_eq (fun q => f q.2) (fun q => g q.1) _ (fun q hq => hfg hq) hsum _ h
    obtain ⟨hj, hk⟩ := hzmem h
    have hl := hlev h
    cases k with
    | port w i' z =>
      simp only [la, lb] at hl
      obtain rfl : w = v := by omega
      simp only [f, g, hv, ite_false] at key
      obtain rfl : i' = i := by omega
      have := hends hk (.inl rfl)
      have := hends hj (.inr rfl)
      have hz : z = y := by
        obtain ⟨e, he, hev⟩ := edge_of_mem hj (.inr rfl)
        obtain ⟨e', he', hev'⟩ := edge_of_mem hk (.inl rfl)
        have hee : e = e' := Option.some.inj (he.symm.trans he')
        subst hee
        have := hes e (List.mem_of_getElem? he)
        omega
      rw [hz]
    | root _ => simp [f, g, hv] at key
    | stop => simp [f, g, hv] at key
    | link _ _ _ => simp [f, g, hv] at key
  -- `C` covers every edge.
  refine ⟨C, hcard, fun e he => ?_⟩
  by_contra hcov
  simp only [not_or] at hcov
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hzi : (e, i) ∈ es.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hi
  have hin (j) (hj : j ∈ gadget (e, i)) : j ∈ x :: l :=
    hp.symm.subset (mem_jobs.mpr (.inr (.inr ⟨_, hzi, hj⟩)))
  have hne (j) (hj : j ∈ gadget (e, i)) : j ≠ (x :: l).getLast (List.cons_ne_nil x l) := by
    rw [hstop]
    rcases mem_gadget.mp hj with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨k₁, h₁⟩ := exists_succ x l (.link e.2 i e.1) (hin _ (by simp [gadget]))
    (hne _ (by simp [gadget]))
  rw [hlink hcov.1 h₁] at h₁
  obtain ⟨k₂, h₂⟩ := exists_succ x l (.port e.1 i e.2) (hin _ (by simp [gadget]))
    (hne _ (by simp [gadget]))
  rw [hport h₂] at h₂
  obtain ⟨k₃, h₃⟩ := exists_succ x l (.link e.1 i e.2) (hin _ (by simp [gadget]))
    (hne _ (by simp [gadget]))
  rw [hlink hcov.2 h₃] at h₃
  obtain ⟨k₄, h₄⟩ := exists_succ x l (.port e.2 i e.1) (hin _ (by simp [gadget]))
    (hne _ (by simp [gadget]))
  rw [hport h₄] at h₄
  exact no_cycle hLnd h₁ h₂ h₃ h₄

private theorem wellFormed_shopOf (es : List (ℕ × ℕ)) : WellFormed (shopOf n K es) := by
  refine ⟨⟨by simp [shopOf], fun job hjob => ?_, by simp [shopOf]⟩, rfl⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hjob
  rfl

/-- The instance is feasible exactly when the graph has a vertex cover of at most `K` vertices. -/
private theorem feasible_shopOf_iff {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hnd : es.Nodup) :
    NoWaitFlowShopSchedulingFeasible (shopOf n K es) ↔
      ∃ s : Finset ℕ, s.card ≤ K ∧ ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s := by
  rw [shopOf, feasible_shop_iff _ _ _ _ _ (by simp [jobs]) fun x _ => pos_jobs es x]
  constructor
  · rintro ⟨x, l, hp, hle⟩
    exact cover_of_order hes hnd hp hle
  · rintro ⟨s, hs, hc⟩
    exact order_of_cover hes hs hc

end Gadget

section Reduction

open BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

/-- The reduction from exact-size VERTEX COVER: a malformed input, or one asking for more
vertices than the graph has, goes to the empty bit string; otherwise the graph's edges, with the
input length as the number of vertices. -/
private def vertexCoverToShop (x : List Bool) : List Bool :=
  match decodeKG x with
  | none => []
  | some (k, n, bits) =>
    if bits.length = (pairs n).length ∧ k ≤ n then
      bitEncode (shopOf x.length k (edgesOfBits n bits))
    else []

/-- For `k ≤ n`, a graph read from pair bits has a vertex cover of exactly `k` vertices exactly
when its edge list has a cover of at most `k` vertices. -/
private theorem vertexCover_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      ∃ s : Finset ℕ, s.card ≤ k ∧ ∀ e ∈ edgesOfBits n bits, e.1 ∈ s ∨ e.2 ∈ s := by
  constructor
  · rintro ⟨s, rfl, hc⟩
    refine ⟨s.image Fin.val, Finset.card_image_le, fun e he => ?_⟩
    obtain ⟨h₁, h₂⟩ := edge_increasing he
    have hadj : (toGraph n bits).Adj ⟨e.1, h₁.trans h₂⟩ ⟨e.2, h₂⟩ :=
      ⟨fun h => h₁.ne (congrArg Fin.val h), (mem_edges hb h₁ h₂).mp he⟩
    exact (hc hadj).imp (fun h => Finset.mem_image_of_mem Fin.val h)
      (fun h => Finset.mem_image_of_mem Fin.val h)
  · rintro ⟨s, hs, hc⟩
    let t := s.preimage (Fin.val : Fin n → ℕ) Fin.val_injective.injOn
    have ht : t.card ≤ k := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hs
    obtain ⟨r, hr, -, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t) ht
      (by simpa using hk)
    have hit {i j : Fin n} (h : (toGraph n bits).Adj i j) (hlt : i.val < j.val) :
        i ∈ r ∨ j ∈ r :=
      (hc _ ((mem_edges hb hlt j.isLt).mpr h.2)).imp
        (fun hi => hr (Finset.mem_preimage.mpr hi)) (fun hj => hr (Finset.mem_preimage.mpr hj))
    refine ⟨r, hcard, fun i j h => ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h.ne) with hlt | hlt
    · exact hit h hlt
    · exact (hit h.symm hlt).symm

private theorem vertexCoverToShop_correct (x : List Bool) :
    vertexCoverDec x = threeProcessorNoWaitFlowShopDec (vertexCoverToShop x) := by
  classical
  have reject : threeProcessorNoWaitFlowShopDec [] = false := rfl
  rw [vertexCoverToShop]
  cases hx : decodeKG x with
  | none => exact (kgDec_of_decodeKG_eq_none hx).trans reject.symm
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    obtain rfl := decodeKG_eq_some_iff.mp hx
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    dsimp only
    by_cases h : bits.length = (pairs n).length ∧ k ≤ n
    · have hn : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
      have hes : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < (encodeKG k n bits).length :=
        fun e he => ⟨(edge_increasing he).1, (edge_increasing he).2.trans_le hn⟩
      rw [ite_eq_left h, and_iff_right h.1, vertexCover_iff h.1 h.2,
        threeProcessorNoWaitFlowShopDec, bitDecode_bitEncode, decide_eq_true_eq,
        and_iff_right (wellFormed_shopOf _),
        feasible_shopOf_iff hes ((pairs_nodup n).sublist (edges_sublist n bits))]
    · rw [ite_eq_right h, reject]
      refine iff_of_false ?_ Bool.false_ne_true
      rintro ⟨hb, s, hs, -⟩
      exact h ⟨hb, by simpa [hs] using Finset.card_le_univ s⟩

section Build

open Cslib.Complexity.PolynomialEncoding

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le, pow_add, pow_add, pow_one]
  have h₁ := Nat.lt_size_self a
  have h₂ := Nat.lt_size_self b
  have h₃ := Nat.one_le_two_pow (n := a.size)
  have h₄ := Nat.one_le_two_pow (n := b.size)
  nlinarith

private theorem size_foldl_le (l : List ℕ) (c : ℕ) :
    (l.foldl (· + ·) c).size ≤ c.size + (l.map fun x => x.size + 1).sum := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    have := ih (c + x)
    have := size_add_le c x
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    omega

private theorem sum_size_le (l : List ℕ) :
    (l.map fun x => x.size + 1).sum ≤ (bitEncode l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, List.map_cons, List.sum_cons,
      PolyRaw.encode_nat, BinaryNatEncoding.length_encodeNat]
    omega

private theorem polyRaw_sum : PolyRaw (fun l : List ℕ => l.sum) := by
  have h := PolyRaw.foldl (PolyRaw.natAdd PolyRaw.fst PolyRaw.snd) Polynomial.X fun c l => by
    have h₁ := size_foldl_le l c
    have h₂ := sum_size_le l
    simp only [Polynomial.eval_X, PolyRaw.encode_nat, PolyRaw.encode_pair, List.length_append,
      length_delimit, BinaryNatEncoding.length_encodeNat]
    omega
  refine ((PolyRaw.pair (PolyRaw.const 0) PolyRaw.id).comp h).congr fun l => ?_
  simp only [List.sum_eq_foldl_nat]

/-- The input of the instance builder: a bit string whose length is the number of vertices, the
edges and the cover size. -/
private abbrev Inp := List Bool × List (ℕ × ℕ) × ℕ

/-- The instance built from an input. -/
private def build (t : Inp) : NoWaitFlowShopSchedulingInstance := shopOf t.1.length t.2.2 t.2.1

/-- The task lengths of a job. -/
private def row (n m K : ℕ) (j : Job) : List ℕ := [ja n m K j, jb n m K j, jc m K j]

section Arith

variable {α : Type} [BitstringEncoding α] {m K z : α → ℕ}

private theorem polyRaw_scale (hm : PolyRaw m) (hK : PolyRaw K) :
    PolyRaw (fun a => scale (m a) (K a)) :=
  (PolyRaw.natAdd (PolyRaw.natAdd hm hK) (PolyRaw.const 3)).congr fun _ => rfl

private theorem polyRaw_entry (hm : PolyRaw m) (hK : PolyRaw K) (hz : PolyRaw z) :
    PolyRaw (fun a => entry (m a) (K a) (z a)) :=
  (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hz)
    (PolyRaw.const 2)) (polyRaw_scale hm hK)) (PolyRaw.const 1)).congr fun _ => rfl

private theorem polyRaw_turn (hm : PolyRaw m) (hK : PolyRaw K) (hz : PolyRaw z) :
    PolyRaw (fun a => turn (m a) (K a) (z a)) :=
  (PolyRaw.natMul (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hz) (PolyRaw.const 3))
    (polyRaw_scale hm hK)).congr fun _ => rfl

private theorem polyRaw_three {f g h : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g)
    (hh : PolyRaw h) : PolyRaw (fun a => [f a, g a, h a]) :=
  PolyRaw.cons hf (PolyRaw.cons hg (PolyRaw.singleton hh))

end Arith

private theorem polyRaw_one : PolyRaw (fun t : Inp => t.1) :=
  PolyRaw.fst (α := List Bool) (β := List (ℕ × ℕ) × ℕ)

private theorem polyRaw_es : PolyRaw (fun t : Inp => t.2.1) :=
  (PolyRaw.snd (α := List Bool) (β := List (ℕ × ℕ) × ℕ)).comp
    (PolyRaw.fst (α := List (ℕ × ℕ)) (β := ℕ))

private theorem polyRaw_N : PolyRaw (fun t : Inp => t.1.length) :=
  polyRaw_one.comp (PolyRaw.length (α := Bool))

private theorem polyRaw_m : PolyRaw (fun t : Inp => t.2.1.length) :=
  polyRaw_es.comp (PolyRaw.length (α := ℕ × ℕ))

private theorem polyRaw_K : PolyRaw (fun t : Inp => t.2.2) :=
  (PolyRaw.snd (α := List Bool) (β := List (ℕ × ℕ) × ℕ)).comp
    (PolyRaw.snd (α := List (ℕ × ℕ)) (β := ℕ))

/-- The rows of the vertex jobs. -/
private theorem polyRaw_rootRow :
    PolyRaw (fun q : Inp × ℕ => row q.1.1.length q.1.2.1.length q.1.2.2 (.root q.2)) := by
  have hm' := (PolyRaw.fst (β := ℕ)).comp polyRaw_m
  have hK' := (PolyRaw.fst (β := ℕ)).comp polyRaw_K
  have hv : PolyRaw (fun q : Inp × ℕ => q.2) := PolyRaw.snd
  exact (polyRaw_three
    (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 2) hv)
      (polyRaw_scale hm' hK')) (PolyRaw.const 1))
    (PolyRaw.natAdd (polyRaw_entry hm' hK' hv) hm')
    (PolyRaw.natAdd (polyRaw_turn hm' hK' hv) (PolyRaw.const 1))).congr fun _ => rfl

/-- The row of the final job. -/
private theorem polyRaw_stopRow :
    PolyRaw (fun t : Inp => row t.1.length t.2.1.length t.2.2 .stop) :=
  (polyRaw_three
    (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.natMul (PolyRaw.const 2) polyRaw_N)
      (polyRaw_scale polyRaw_m polyRaw_K)) (PolyRaw.const 1))
    (PolyRaw.natMul (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) polyRaw_N)
      (PolyRaw.const 2)) (polyRaw_scale polyRaw_m polyRaw_K))
    (PolyRaw.const 1)).congr fun _ => rfl

/-- The rows of the four jobs of an edge. -/
private theorem polyRaw_gadgetRows : PolyRaw (fun q : Inp × ((ℕ × ℕ) × ℕ) =>
    (gadget q.2).map (row q.1.1.length q.1.2.1.length q.1.2.2)) := by
  have hm' := (PolyRaw.fst (β := (ℕ × ℕ) × ℕ)).comp polyRaw_m
  have hK' := (PolyRaw.fst (β := (ℕ × ℕ) × ℕ)).comp polyRaw_K
  have hu : PolyRaw (fun q : Inp × ((ℕ × ℕ) × ℕ) => q.2.1.1) :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hw : PolyRaw (fun q : Inp × ((ℕ × ℕ) × ℕ) => q.2.1.2) :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd)
  have hi : PolyRaw (fun q : Inp × ((ℕ × ℕ) × ℕ) => q.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hEu := PolyRaw.natAdd (PolyRaw.natAdd (polyRaw_entry hm' hK' hu) (PolyRaw.const 1)) hi
  have hEw := PolyRaw.natAdd (PolyRaw.natAdd (polyRaw_entry hm' hK' hw) (PolyRaw.const 1)) hi
  have hTu := polyRaw_turn hm' hK' hu
  have hTw := polyRaw_turn hm' hK' hw
  have hS := polyRaw_scale hm' hK'
  exact (PolyRaw.cons (polyRaw_three hEu hTu hEw) (PolyRaw.cons (polyRaw_three hTu hEw hS)
    (PolyRaw.cons (polyRaw_three hEw hTw hEu) (PolyRaw.singleton (polyRaw_three hTw hEu hS)))
    )).congr fun _ => rfl

private theorem polyRaw_roots : PolyRaw (fun t : Inp =>
    (List.range t.1.length).map fun v => row t.1.length t.2.1.length t.2.2 (.root v)) :=
  PolyRaw.listMap (h := fun t : Inp => List.range t.1.length)
    (f := fun t v => row t.1.length t.2.1.length t.2.2 (.root v))
    (PolyRaw.comp (g := fun l : List Bool => List.range l.length) polyRaw_one PolyRaw.rangeLength)
    polyRaw_rootRow

private theorem polyRaw_edges : PolyRaw (fun t : Inp =>
    t.2.1.zipIdx.flatMap fun p => (gadget p).map (row t.1.length t.2.1.length t.2.2)) :=
  PolyRaw.listFlatMap (h := fun t : Inp => t.2.1.zipIdx)
    (f := fun t p => (gadget p).map (row t.1.length t.2.1.length t.2.2))
    (PolyRaw.comp (g := fun l : List (ℕ × ℕ) => l.zipIdx) polyRaw_es PolyRaw.zipIdx)
    polyRaw_gadgetRows

private theorem polyRaw_rows : PolyRaw (fun t : Inp =>
    (jobs t.1.length t.2.1).map (row t.1.length t.2.1.length t.2.2)) := by
  refine (PolyRaw.append polyRaw_roots (PolyRaw.cons polyRaw_stopRow polyRaw_edges)).congr
    fun t => ?_
  simp only [jobs, List.map_append, List.map_map, List.map_cons, List.map_flatMap]
  rfl

private theorem polyRaw_deadline : PolyRaw (fun t : Inp =>
    ((jobs t.1.length t.2.1).map (jb t.1.length t.2.1.length t.2.2)).sum + (t.2.2 + 2)) := by
  have hget : PolyRaw (fun q : Inp × List ℕ => ((q.2.drop 1).take 1).sum) :=
    ((PolyRaw.pair PolyRaw.snd (PolyRaw.const 1)).comp PolyRaw.dropTakeOne).comp polyRaw_sum
  refine (PolyRaw.natAdd (PolyRaw.comp (g := fun l : List ℕ => l.sum)
    (PolyRaw.listMap (h := fun t : Inp =>
      (jobs t.1.length t.2.1).map (row t.1.length t.2.1.length t.2.2))
      (f := fun _ r => ((r.drop 1).take 1).sum) polyRaw_rows hget) polyRaw_sum)
    (PolyRaw.natAdd polyRaw_K (PolyRaw.const 2))).congr fun t => ?_
  simp [row, List.map_map, Function.comp_def]

private theorem polyRaw_build : PolyRaw build :=
  (PolyRaw.pair (PolyRaw.const (α := Inp) 3) (PolyRaw.pair polyRaw_rows polyRaw_deadline)).congr
    fun _ => rfl

end Build

open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
  Computability MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
private theorem isPolyTime_vertexCoverToShop :
    MetaMathlibExt.ComplexityTheory.IsPolyTime vertexCoverToShop := by
  obtain ⟨G, hG, hGe⟩ := polyRaw_build
  have hy := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hk : MetaMathlibExt.ComplexityTheory.IsPolyTime fun x =>
      firstFrame (afterFrame (afterFrame (cliqueToDensest x))) :=
    hy.comp ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have hT : MetaMathlibExt.ComplexityTheory.IsPolyTime fun x =>
      delimit (bitEncode x) ++ (delimit (firstFrame (afterFrame (cliqueToDensest x))) ++
        firstFrame (afterFrame (afterFrame (cliqueToDensest x)))) :=
    polyPack polyEncode
      (polyPack (hy.comp (polyAfterFrame.comp polyFirstFrame)) hk)
  have heq (x : List Bool) : vertexCoverToShop x =
      if (cliqueToDensest x).isEmpty then [] else
        if decide (decodeNat (firstFrame (cliqueToDensest x)) <
            decodeNat (firstFrame (afterFrame (afterFrame (cliqueToDensest x))))) then []
        else G (delimit (bitEncode x) ++ (delimit (firstFrame (afterFrame (cliqueToDensest x))) ++
          firstFrame (afterFrame (afterFrame (cliqueToDensest x))))) := by
    unfold vertexCoverToShop cliqueToDensest
    cases decodeKG x with
    | none => rfl
    | some v =>
      obtain ⟨k, n, bits⟩ := v
      by_cases hb : bits.length = (pairs n).length
      · have fields : bitEncode (n, edgesOfBits n bits, k, k.choose 2) =
            delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
              (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := rfl
        have nonempty (u v : List Bool) : (delimit u ++ v).isEmpty = false := by cases u <;> rfl
        have hG' := hGe ((x, edgesOfBits n bits, k) : Inp)
        simp only [hb, ↓reduceIte, fields, nonempty, Bool.false_eq_true, firstFrame_delimit,
          afterFrame_delimit, decode_encodeNat, decide_eq_true_eq, true_and]
        by_cases hkn : k ≤ n
        · simp only [hkn, ↓reduceIte, Nat.not_lt.mpr hkn]
          exact hG'.symm
        · simp [hkn, Nat.lt_of_not_ge hkn]
      · simp [hb]
  rw [show vertexCoverToShop = _ from funext heq]
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt (hy.comp polyFirstFrame) hk) (polyConst []) (hT.comp hG))

end Reduction

/-- **SAT reduces to THREE-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS16], comment; Röck (1984). -/
public theorem satDec_polyManyOneRed_threeProcessorNoWaitFlowShop :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorNoWaitFlowShopDec :=
  (Cslib.Complexity.Karp.vertexCoverDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨vertexCoverToShop, isPolyTime_vertexCoverToShop, vertexCoverToShop_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop
