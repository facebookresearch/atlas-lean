/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLatenessDefs

import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# SAT reduces to the multiprocessor task flow shop with tree precedence and unit times

We reduce graph 3-colorability to instances with empty precedence. Two jobs with tight
deadlines fix reference offsets. Each other job's offset specifies a vertex and one of three
colors. Shared machines rule out repeated vertices and equal colors on adjacent vertices.
There are more test blocks than units of waiting time, so every feasible schedule has a
block with constant offsets from which we can recover a coloring.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule)
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp

/-- The two reference jobs have tight deadlines; the other jobs may wait up to `H` steps. -/
private def slack (H j : ℕ) : ℕ := if j < 2 then j else H

/-- One complete block of tests has a group of `H + 1` stages for each possible gap. -/
private def blockSize (H : ℕ) : ℕ := (H + 1) * (H + 1)

/-- There are more test blocks than units of waiting time across all jobs. -/
private def stageCount (n H : ℕ) : ℕ := ((n + 2) * H + 1) * blockSize H

/-- A private machine identifies each stage. A forbidden gap adds one shared machine
at the two positions that test that gap. -/
private def machineSet (stage group gap pos : ℕ) (permitted : Bool) : List ℕ :=
  2 * stage :: if (!decide (gap = 0) && !permitted) && (decide (pos = 0) || decide (pos = gap))
    then [2 * group + 1] else []

private def machines (H : ℕ) (allowed : ℕ → Bool) (s : ℕ) : List ℕ :=
  let width := H + 1
  let group := s / width
  let gap := group % width
  machineSet s group gap (s % width) (allowed gap)

private def timedJob (stages H index : ℕ) : List ℕ × ℕ × ℕ :=
  (List.replicate stages 1, (stages + slack H index, 0))

/-- All jobs follow the same route. Their precedence graph is empty. -/
private def instanceOf (n H : ℕ) (allowed : ℕ → Bool) :
    MultiprocessorTaskFlowShopTreeLatenessInstance :=
  let r := stageCount n H
  (2 * r, (List.range r).map (machines H allowed),
    (List.range (n + 2)).map (timedJob r H), [], (0, 0))

private theorem even_machine {H s t : ℕ} {allowed : ℕ → Bool}
    (h : 2 * t ∈ machines H allowed s) : s = t := by
  simp only [machines, machineSet] at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> omega

private theorem machine_bound {H s k : ℕ} {allowed : ℕ → Bool}
    (h : k ∈ machines H allowed s) : k < 2 * (s + 1) := by
  have hdiv := Nat.div_le_self s (H + 1)
  simp only [machines, machineSet] at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> omega

private theorem wellFormed_instanceOf (n H : ℕ) (allowed : ℕ → Bool) :
    WellFormed (instanceOf n H allowed) := by
  have hr : 0 < stageCount n H := by
    unfold stageCount blockSize
    positivity
  have noPath {N : ℕ} {a b : Fin N} :
      ¬ Relation.TransGen (Prec ([] : List (ℕ × ℕ))) a b := by
    intro h
    induction h with
    | single h => simp [Prec] at h
    | tail _ _ ih => exact ih
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [instanceOf]
  · simpa [instanceOf, List.range_eq_nil] using hr.ne'
  · simp only [instanceOf, List.forall_mem_map, List.mem_range]
    exact fun s hs k hk => (machine_bound hk).trans_le (by omega)
  · rw [instanceOf, List.map_map]
    apply List.nodup_range.map
    intro s t h
    apply even_machine (H := H) (allowed := allowed)
    change (machines H allowed s).toFinset = (machines H allowed t).toFinset at h
    have hm : 2 * t ∈ (machines H allowed t).toFinset := by simp [machines, machineSet]
    rwa [← h, List.mem_toFinset] at hm
  · simp [instanceOf, machines, machineSet]
  · simp [instanceOf, timedJob, UnitJobs]
  · exact ⟨by simp [instanceOf], fun a => noPath (a := a) (b := a)⟩
  · exact Or.inr (fun _ _ _ ha _ => (noPath ha.1).elim)

/-- The stage constraints make the accumulated waiting time nondecreasing. -/
private theorem monotone_wait {r : ℕ} {t : Fin r → ℕ}
    (h : ∀ (s : Fin r) (hs : s.val + 1 < r), t s + 1 ≤ t ⟨s.val + 1, hs⟩) :
    (∀ s, s.val ≤ t s) ∧ Monotone (fun s => t s - s.val) := by
  cases r with
  | zero => exact ⟨fun s => s.elim0, fun s => s.elim0⟩
  | succ r =>
    have wait : Monotone (fun s : Fin (r + 1) => (t s : ℤ) - s.val) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have ht : t i.castSucc + 1 ≤ t i.succ := h i.castSucc i.succ.isLt
      change (t i.castSucc : ℤ) - (i.val : ℤ) ≤ (t i.succ : ℤ) - (↑(i.val + 1) : ℤ)
      omega
    have nonneg (s : Fin (r + 1)) : s.val ≤ t s := by
      have hs := wait (Fin.zero_le s)
      change (t 0 : ℤ) - 0 ≤ (t s : ℤ) - (s.val : ℤ) at hs
      omega
    refine ⟨nonneg, fun s u hsu => ?_⟩
    have hs := nonneg s
    have hu := nonneg u
    have hsu' := wait hsu
    change (t s : ℤ) - (s.val : ℤ) ≤ (t u : ℤ) - (u.val : ℤ) at hsu'
    change t s - s.val ≤ t u - u.val
    omega

/-- Offsets occupy distinct slots, subject to the designated gap tests. -/
private def Offsets (n H : ℕ) (allowed : ℕ → Bool) : Prop :=
  ∃ p : Fin (n + 2) → ℕ, (∀ j, p j ≤ slack H j.val) ∧
    ∀ i j, i ≠ j → p i ≠ p j ∧ allowed (p j - p i + (p i - p j)) = true

private theorem group_position {L b k : ℕ} (h : k < L) :
    (b * L + k) / L = b ∧ (b * L + k) % L = k := by
  rw [Nat.mul_comm b L, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h,
    Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.add_zero]
  exact ⟨rfl, rfl⟩

private theorem common_machine {H s t : ℕ} {allowed : ℕ → Bool}
    (h : ∃ k, k ∈ machines H allowed s ∧ k ∈ machines H allowed t) :
    s = t ∨ allowed (t - s + (s - t)) = false := by
  obtain ⟨k, hs, ht⟩ := h
  have odd_mem (a : ℕ) :
      k ∈ machines H allowed a →
      k = 2 * a ∨ (k = 2 * (a / (H + 1)) + 1 ∧
        allowed (a / (H + 1) % (H + 1)) = false ∧
        (a % (H + 1) = 0 ∨ a % (H + 1) = a / (H + 1) % (H + 1))) := by
    simp only [machines, machineSet, List.mem_cons]
    split <;> simp_all
  rcases odd_mem s hs with hs | ⟨hs, hf, hp⟩ <;>
    rcases odd_mem t ht with ht | ⟨ht, _, hq⟩
  · exact Or.inl (by omega)
  · omega
  · omega
  · have he : s / (H + 1) = t / (H + 1) := by omega
    rw [← he] at hq
    have hd := Nat.mod_add_div s (H + 1)
    have hd' := Nat.mod_add_div t (H + 1)
    rw [← he] at hd'
    by_cases e : s = t
    · exact Or.inl e
    · right
      convert hf using 2
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> omega

private theorem fit_iff_offsets (n H : ℕ) (allowed : ℕ → Bool) (hH : 1 ≤ H) :
    MultiprocessorTaskFlowShopTreeLatenessFeasible (instanceOf n H allowed) ↔
      Offsets n H allowed := by
  let r := stageCount n H
  have hr : 0 < r := by dsimp [r, stageCount, blockSize]; positivity
  have hj : (instanceOf n H allowed).2.2.1.length = n + 2 := by simp [instanceOf]
  have hs : (instanceOf n H allowed).2.1.length = r := by simp [instanceOf, r]
  let model (t : Fin (n + 2) → Fin r → ℕ) : Prop :=
    (∀ j s (h : s.val + 1 < r), t j s + 1 ≤ t j ⟨s.val + 1, h⟩) ∧
    (∀ j s k u, (j, s) ≠ (k, u) →
      (∃ m, m ∈ machines H allowed s.val ∧ m ∈ machines H allowed u.val) →
      t j s ≠ t k u) ∧
    ∀ j s, t j s + 1 ≤ r + slack H j.val
  have hm : MultiprocessorTaskFlowShopTreeLatenessFeasible (instanceOf n H allowed) ↔
      ∃ t, model t := by
    unfold MultiprocessorTaskFlowShopTreeLatenessFeasible
    generalize he : instanceOf n H allowed = inst
    rw [he] at hj hs
    -- Transport the job and stage indices to the two dimensions of the constructed instance.
    let e := Fin.castOrderIso hj
    let f := Fin.castOrderIso hs
    have entry {α : Type} (row : ℕ → α) (size index : ℕ)
        (h : index < ((List.range size).map row).length) :
        ((List.range size).map row).get ⟨index, h⟩ = row index := by
      rw [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have jobs (j : Fin inst.2.2.1.length) :
        dueDate inst j = ↑(r + slack H j.val) := by
      subst inst
      let J := (List.range (n + 2)).map (timedJob r H)
      let k : Fin J.length := ⟨j.val, j.isLt⟩
      change ((J.get k).2.1 : ℤ) - ((J.get k).2.2 : ℤ) = _
      rw [entry (timedJob r H) (n + 2) j.val j.isLt]
      simp [timedJob]
    have st (s : Fin inst.2.1.length) : inst.2.1.get s = machines H allowed s.val := by
      subst inst
      exact entry (machines H allowed) r s.val s.isLt
    have hprs : inst.2.2.2.1 = [] := by subst inst; rfl
    have hb : bound inst = 0 := by subst inst; rfl
    simp only [IsMPTPrecedenceSchedule,
      MultiprocessorTaskFlowShopPrecedenceMakespan.IsMPTFlowShopSchedule, hprs, Prec,
      List.not_mem_nil, false_implies, implies_true, and_true, Nat.Ico_succ_singleton,
      Finset.disjoint_singleton, st, hb, jobs,
      sub_nonpos, Nat.cast_le, completionTime, Finset.sup_le_iff, Finset.mem_univ, true_implies]
    constructor
    · rintro ⟨t, ⟨hinc, hsep⟩, hdead⟩
      refine ⟨fun j s => t (e.symm j) (f.symm s), ?_, ?_, ?_⟩
      · intro j s h
        exact hinc (e.symm j) (f.symm s) (by change s.val + 1 < inst.2.1.length; rwa [hs])
      · intro j s k u h hm
        exact hsep (e.symm j) (f.symm s) (e.symm k) (f.symm u)
          (fun heq => h (Prod.ext (e.symm.injective (congrArg Prod.fst heq))
            (f.symm.injective (congrArg Prod.snd heq)))) hm
      · exact fun j s => hdead (e.symm j) (f.symm s)
    · rintro ⟨t, hinc, hsep, hdead⟩
      refine ⟨fun j s => t (e j) (f s), ⟨?_, ?_⟩, ?_⟩
      · intro j s h
        exact hinc (e j) (f s) (by change s.val + 1 < r; rwa [← hs])
      · intro j s k u h hm
        exact hsep (e j) (f s) (e k) (f u)
          (fun heq => h (Prod.ext (e.injective (congrArg Prod.fst heq))
            (f.injective (congrArg Prod.snd heq)))) hm
      · exact fun j s => hdead (e j) (f s)
  rw [hm]
  constructor
  · rintro ⟨t, hinc, hsep, hdead⟩
    let w (j : Fin (n + 2)) (s : Fin r) := t j s - s.val
    have wmono (j : Fin (n + 2)) : Monotone (w j) := (monotone_wait (hinc j)).2
    have wt (j : Fin (n + 2)) (s : Fin r) : t j s = s.val + w j s := by
      have := (monotone_wait (hinc j)).1 s
      unfold w
      omega
    have wb (j : Fin (n + 2)) (s : Fin r) : w j s ≤ slack H j.val := by
      let z : Fin r := ⟨r - 1, by omega⟩
      have hp := hdead j z
      rw [wt] at hp
      have hm := wmono j (show s ≤ z from by have := s.isLt; change s.val ≤ r - 1; omega)
      change r - 1 + w j z + 1 ≤ _ at hp
      omega
    let B := (n + 2) * H
    let start (b : Fin (B + 1)) : Fin r :=
      ⟨b.val * blockSize H, Nat.mul_lt_mul_of_pos_right b.isLt (by unfold blockSize; positivity)⟩
    let finish (b : Fin (B + 1)) : Fin r :=
      ⟨(b.val + 1) * blockSize H - 1, by
        have he : (b.val + 1) * blockSize H ≤ r :=
          Nat.mul_le_mul_right _ (by have := b.isLt; omega)
        have hp : 0 < (b.val + 1) * blockSize H := by unfold blockSize; positivity
        omega⟩
    have order (b : Fin (B + 1)) : start b ≤ finish b := by
      have hp : 0 < blockSize H := by unfold blockSize; positivity
      change b.val * blockSize H ≤ (b.val + 1) * blockSize H - 1
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have stable : ∃ b, ∀ j, w j (start b) = w j (finish b) := by
      by_contra hn
      push Not at hn
      let potential (s : Fin r) := ∑ j, w j s
      have step (b : Fin (B + 1)) : potential (start b) < potential (finish b) := by
        obtain ⟨j, hj⟩ := hn b
        exact Finset.sum_lt_sum (fun k _ => wmono k (order b))
          ⟨j, Finset.mem_univ _, lt_of_le_of_ne (wmono j (order b)) hj⟩
      have low (b : Fin (B + 1)) : b.val + 1 ≤ potential (finish b) := by
        induction b using Fin.induction with
        | zero =>
          change 1 ≤ potential (finish 0)
          exact Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (step 0))
        | succ b ih =>
          have hz : finish b.castSucc ≤ start b.succ := by
            change (b.val + 1) * blockSize H - 1 ≤ (b.val + 1) * blockSize H
            exact Nat.sub_le ..
          have hm : potential (finish b.castSucc) ≤ potential (start b.succ) :=
            Finset.sum_le_sum fun j _ => wmono j hz
          have ht := step b.succ
          simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
          omega
      have hu (s : Fin r) : potential s ≤ B := by
        calc
          _ ≤ ∑ _j : Fin (n + 2), H := Finset.sum_le_sum fun j _ =>
            (wb j s).trans (by have := j.isLt; simp [slack]; split <;> omega)
          _ = B := by simp [B]
      have hl := low (Fin.last B)
      have hupper := hu (finish (Fin.last B))
      simp only [Fin.val_last] at hl
      omega
    obtain ⟨b, hb⟩ := stable
    have hw (j : Fin (n + 2)) (s : Fin r) (hs₁ : start b ≤ s) (hs₂ : s ≤ finish b) :
        w j s = w j (start b) :=
      le_antisymm ((wmono j hs₂).trans (hb j).ge) (wmono j hs₁)
    refine ⟨fun j => w j (start b), fun j => wb j _, fun i j hij => ⟨?_, ?_⟩⟩
    · intro eq
      change w i (start b) = w j (start b) at eq
      apply hsep i (start b) j (start b) (fun he => hij (congrArg Prod.fst he))
        ⟨2 * (start b).val, by simp [machines, machineSet], by simp [machines, machineSet]⟩
      rw [wt, wt, eq]
    · let d := w j (start b) - w i (start b) + (w i (start b) - w j (start b))
      have dpos : 0 < d := by
        by_contra hn
        have eq : w i (start b) = w j (start b) := by unfold d at hn; omega
        exact hsep i (start b) j (start b) (fun he => hij (congrArg Prod.fst he))
          ⟨2 * (start b).val, by simp [machines, machineSet], by simp [machines, machineSet]⟩
          (by rw [wt, wt, eq])
      have hd : d < H + 1 := by
        have hi := wb i (start b)
        have hj := wb j (start b)
        unfold slack at hi hj
        unfold d
        split at hi <;> split at hj <;> omega
      let L := H + 1
      let g := b.val * L + d
      have hstage (a : ℕ) (ha : a < L) :
          (start b).val ≤ g * L + a ∧ g * L + a ≤ (finish b).val := by
        change b.val * (L * L) ≤ g * L + a ∧
          g * L + a ≤ (b.val + 1) * (L * L) - 1
        have hmul := Nat.mul_le_mul_right L (show d + 1 ≤ L by exact hd)
        dsimp [g]
        simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at hmul ⊢
        omega
      let lo : Fin r := ⟨g * L, by
        have := (hstage 0 (by dsimp [L]; omega)).2
        have := (finish b).isLt
        omega⟩
      let hi : Fin r := ⟨g * L + d, ((hstage d hd).2).trans_lt (finish b).isLt⟩
      cases hallow : allowed d with
      | true => rfl
      | false =>
        exfalso
        have shared : ∃ m, m ∈ machines H allowed lo.val ∧ m ∈ machines H allowed hi.val := by
          have hg := (group_position (b := b.val) hd).2
          have atStage (k : ℕ) (hk : k < L) (he : k = 0 ∨ k = d) :
              2 * g + 1 ∈ machines H allowed (g * L + k) := by
            have hpos := group_position (b := g) hk
            change _ ∈ 2 * (g * L + k) ::
              if (!decide ((g * L + k) / L % L = 0) && !(allowed ((g * L + k) / L % L))) &&
                (decide ((g * L + k) % L = 0) ||
                  decide ((g * L + k) % L = (g * L + k) / L % L))
              then [2 * ((g * L + k) / L) + 1] else []
            rw [hpos.1, hpos.2, show g % L = d from hg]
            rcases he with rfl | rfl <;> simp [dpos.ne', hallow]
          exact ⟨2 * g + 1, by simpa [lo] using atStage 0 (by dsimp [L]; omega) (Or.inl rfl),
            atStage d hd (Or.inr rfl)⟩
        have wl (j) : w j lo = w j (start b) :=
          hw j lo
            (by change (start b).val ≤ g * L; simpa using (hstage 0 (by omega)).1)
            (by change g * L ≤ (finish b).val; simpa using (hstage 0 (by omega)).2)
        have wh (j) : w j hi = w j (start b) := hw j hi (hstage d hd).1 (hstage d hd).2
        by_cases hp : w i (start b) ≤ w j (start b)
        · apply hsep i hi j lo (fun he => hij (congrArg Prod.fst he))
            (by obtain ⟨m, hl, hh⟩ := shared; exact ⟨m, hh, hl⟩)
          rw [wt, wt, wh, wl]
          change g * L + d + _ = g * L + _
          unfold d
          omega
        · apply hsep j hi i lo (fun he => hij (congrArg Prod.fst he).symm)
            (by obtain ⟨m, hl, hh⟩ := shared; exact ⟨m, hh, hl⟩)
          rw [wt, wt, wh, wl]
          change g * L + d + _ = g * L + _
          unfold d
          omega
  · rintro ⟨p, hb, hp⟩
    refine ⟨fun j s => s.val + p j, ?_, ?_, ?_⟩
    · intro j s h
      change s.val + p j + 1 ≤ s.val + 1 + p j
      omega
    · intro j s k u h hc eq
      change s.val + p j = u.val + p k at eq
      rcases common_machine hc with eqStage | bad
      · have est : s = u := Fin.ext eqStage
        subst u
        have hjk : j ≠ k := fun e => h (by rw [e])
        exact (hp j k hjk).1 (by omega)
      · have hjk : j ≠ k := by
          intro e
          subst k
          have he : s = u := Fin.ext (by omega)
          exact h (by rw [he])
        have he : u.val - s.val + (s.val - u.val) = p k - p j + (p j - p k) := by omega
        rw [he, (hp j k hjk).2] at bad
        contradiction
    · intro j s
      change s.val + p j + 1 ≤ r + slack H j.val
      have := hb j
      have := s.isLt
      omega

/-! ### Vertex offsets and color constraints -/

/-- A polynomially bounded label with distinct positive differences. -/
private def mark (n i : ℕ) : ℕ := 32 * ((2 * n * n + 1) * i + i * i)

private theorem mark_sep {n i j : ℕ} (h : i < j) : mark n i + 32 ≤ mark n j := by
  unfold mark
  have h₁ := Nat.mul_le_mul_left (2 * n * n + 1) (show i + 1 ≤ j by omega)
  have h₂ := Nat.mul_self_le_mul_self h.le
  rw [Nat.mul_add, Nat.mul_one] at h₁
  omega

private theorem mark_gap_unique {n i j u v : ℕ}
    (hi : i < j) (hj : j < n) (hu : u < v) (hv : v < n)
    (h : (mark n j : ℤ) - mark n i = (mark n v : ℤ) - mark n u) :
    i = u ∧ j = v := by
  have hi' : (i : ℤ) < j := by exact_mod_cast hi
  have hu' : (u : ℤ) < v := by exact_mod_cast hu
  have hj' : (j : ℤ) < n := by exact_mod_cast hj
  have hv' : (v : ℤ) < n := by exact_mod_cast hv
  let b : ℤ := 2 * n * n + 1
  have hh : b * ((j : ℤ) - i - (v - u)) = v * v - u * u - (j * j - i * i) := by
    simp only [mark, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
    dsimp [b]
    linarith only [show (32 : ℤ) * (((2 * n * n + 1) * j + j * j) -
        ((2 * n * n + 1) * i + i * i) - (((2 * n * n + 1) * v + v * v) -
        ((2 * n * n + 1) * u + u * u))) = 0 by linarith only [h]]
  have hs (x : ℤ) (hx : 0 ≤ x) (hn : x ≤ n) : x * x ≤ (n : ℤ) * n :=
    mul_le_mul hn hn hx (by positivity)
  have hjj := hs j (by positivity) hj'.le
  have hvv := hs v (by positivity) hv'.le
  have hii := hs i (by positivity) (hi'.le.trans hj'.le)
  have huu := hs u (by positivity) (hu'.le.trans hv'.le)
  have hb : 0 < b := by dsimp [b]; positivity
  have he : (j : ℤ) - i = (v : ℤ) - u := by
    rcases lt_trichotomy ((j : ℤ) - i) ((v : ℤ) - u) with hl | he | hr
    · have hle : (j : ℤ) - i - (v - u) ≤ -1 := by omega
      have hh' := mul_le_mul_of_nonneg_left hle hb.le
      rw [hh] at hh'
      dsimp [b] at hh'
      nlinarith only [hh', hii, hvv, huu, hjj, sq_nonneg (v : ℤ), sq_nonneg (i : ℤ)]
    · exact he
    · have hge : 1 ≤ (j : ℤ) - i - (v - u) := by omega
      have hh' := mul_le_mul_of_nonneg_left hge hb.le
      rw [hh] at hh'
      dsimp [b] at hh'
      nlinarith only [hh', hii, hvv, huu, hjj, sq_nonneg (u : ℤ), sq_nonneg (j : ℤ)]
  rw [show (j : ℤ) - i - (v - u) = 0 by omega, mul_zero] at hh
  have hprod : ((j : ℤ) - i) * (j + i) = ((j : ℤ) - i) * (v + u) := by
    calc
      _ = (j : ℤ) * j - i * i := by ring
      _ = (v : ℤ) * v - u * u := by linarith only [hh]
      _ = ((v : ℤ) - u) * (v + u) := by ring
      _ = _ := by rw [he]
  have hnz : (j : ℤ) - i ≠ 0 := by omega
  have hsum := mul_left_cancel₀ hnz hprod
  exact ⟨by omega, by omega⟩

/-- The two reference offsets are 0 and 1. Vertex offsets occupy a separate range. -/
private def base (n : ℕ) : ℕ := mark n n + 16

private def slot (n i c : ℕ) : ℕ := base n + mark n i + 4 * c

private theorem slot_bounds {n i c : ℕ} (hi : i < n) (hc : c < 3) :
    base n ≤ slot n i c ∧ slot n i c < 2 * base n ∧ slot n i c % 4 = 0 := by
  have h := mark_sep (n := n) hi
  refine ⟨by unfold slot; omega, ?_, ?_⟩
  · unfold slot base
    omega
  · unfold slot base mark
    omega

private theorem slot_order {n i j c d : ℕ} (h : i < j) (hc : c < 3) (hd : d < 3) :
    slot n i c + 8 < slot n j d := by
  have := mark_sep h (n := n)
  unfold slot
  omega

/-- Gap one separates the two reference jobs; large gaps reach vertex slots from them.
The other legal gaps are multiples of four that can separate different vertex labels. -/
private def allow (n : ℕ) (es : List (ℕ × ℕ)) (d : ℕ) : Bool :=
  decide (d = 1) ||
    (List.range n).any (fun i => [0, 1, 2].any (fun c =>
      d == slot n i c || d + 1 == slot n i c)) ||
    (decide (8 < d ∧ d + 1 < base n ∧ d % 4 = 0) &&
      es.all (fun e => mark n e.1 + d != mark n e.2 && mark n e.2 + d != mark n e.1))

private theorem allow_iff {n : ℕ} {es : List (ℕ × ℕ)} {d : ℕ} :
    allow n es d = true ↔
      d = 1 ∨ (∃ i < n, ∃ c < 3, d = slot n i c ∨ d + 1 = slot n i c) ∨
      (8 < d ∧ d + 1 < base n ∧ d % 4 = 0 ∧
        ∀ e ∈ es, mark n e.1 + d ≠ mark n e.2 ∧ mark n e.2 + d ≠ mark n e.1) := by
  have h (c : ℕ) : c ∈ [0, 1, 2] ↔ c < 3 := by simp; omega
  simp only [allow, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne, List.mem_range, h, or_assoc, and_assoc]

private theorem base_bound (n : ℕ) : 16 ≤ base n := by unfold base; omega

private theorem anchor_slots {n : ℕ} {es : List (ℕ × ℕ)} {p : ℕ} (hp : 1 < p)
    (ha : allow n es p = true) (hb : allow n es (p - 1) = true) :
    ∃ i < n, ∃ c < 3, p = slot n i c := by
  rcases allow_iff.mp ha with h | ⟨i, hi, c, hc, rfl | h⟩ | h
  · omega
  · exact ⟨i, hi, c, hc, rfl⟩
  · have hs := slot_bounds hi hc
    have hbase := base_bound n
    rcases allow_iff.mp hb with h' | ⟨j, hj, d, hd, h'⟩ | h'
    · omega
    · have ht := slot_bounds hj hd
      omega
    · omega
  · have hbase := base_bound n
    rcases allow_iff.mp hb with h' | ⟨j, hj, d, hd, h'⟩ | h'
    · omega
    · have ht := slot_bounds hj hd
      omega
    · omega

private theorem small_gap {n : ℕ} {es : List (ℕ × ℕ)} {d : ℕ}
    (hd : 1 < d) (hlt : d + 1 < base n) (h : allow n es d = true) :
    8 < d ∧ d % 4 = 0 ∧
      ∀ e ∈ es, mark n e.1 + d ≠ mark n e.2 ∧ mark n e.2 + d ≠ mark n e.1 := by
  rcases allow_iff.mp h with h | ⟨i, hi, c, hc, h⟩ | h
  · omega
  · have := (slot_bounds hi hc).1
    omega
  · exact ⟨h.1, h.2.2.1, h.2.2.2⟩

private theorem slot_gap {n : ℕ} {es : List (ℕ × ℕ)} {i j c d : ℕ}
    (hi : i < j) (hj : j < n) (hc : c < 3) (hd : d < 3)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hproper : c = d → (i, j) ∉ es ∧ (j, i) ∉ es) :
    allow n es (slot n j d - slot n i c) = true := by
  have hlt := slot_order (n := n) hi hc hd
  have hgap : slot n j d - slot n i c + 1 < base n := by
    have h := mark_sep (n := n) hj
    unfold slot base at *
    omega
  have hm := (slot_bounds (hi.trans hj) hc).2.2
  have hm' := (slot_bounds hj hd).2.2
  apply allow_iff.mpr
  refine Or.inr (Or.inr ⟨by omega, hgap, by omega, ?_⟩)
  intro e he
  obtain ⟨hu, hv, _⟩ := hb e he
  let x := slot n j d - slot n i c
  have check (u v : ℕ) (hu : u < n) (hv : v < n)
      (he : (u, v) ∈ es ∨ (v, u) ∈ es) (h : mark n u + x = mark n v) : False := by
    have huv : u < v := by
      by_contra hn
      rcases eq_or_lt_of_le (show v ≤ u by omega) with eq | lt
      · subst v; omega
      · have := mark_sep (n := n) lt
        omega
    have four (k : ℕ) : mark n k % 16 = 0 := by unfold mark; omega
    have fu := four u
    have fv := four v
    have fi := four i
    have fj := four j
    have hx : x + slot n i c = slot n j d := by omega
    unfold slot at hx
    have hcd : c = d := by omega
    have heq : (mark n j : ℤ) - mark n i = (mark n v : ℤ) - mark n u := by
      have e₁ : (mark n u : ℤ) + x = mark n v := by exact_mod_cast h
      omega
    obtain ⟨rfl, rfl⟩ := mark_gap_unique hi hj huv hv heq
    have hp := hproper hcd
    exact he.elim hp.1 hp.2
  exact ⟨check e.1 e.2 hu hv (Or.inl he), check e.2 e.1 hv hu (Or.inr he)⟩

private theorem offsets_iff_coloring (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Offsets n (2 * base n) (allow n es) ↔ ∃ c, ColProper c es := by
  classical
  let a : Fin (n + 2) := ⟨0, by omega⟩
  let b : Fin (n + 2) := ⟨1, by omega⟩
  let job (i : Fin n) : Fin (n + 2) := ⟨i.val + 2, by have := i.isLt; omega⟩
  have hab : a ≠ b := fun h => by have e : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have hja (i : Fin n) : job i ≠ a := fun h => by
    have hh := congrArg Fin.val h
    change i.val + 2 = 0 at hh
    omega
  have hjb (i : Fin n) : job i ≠ b := fun h => by
    have hh := congrArg Fin.val h
    change i.val + 2 = 1 at hh
    omega
  have hji : Function.Injective job := by
    intro i j h
    have hh := congrArg Fin.val h
    change i.val + 2 = j.val + 2 at hh
    exact Fin.ext (by omega)
  constructor
  · rintro ⟨p, hp, hd⟩
    have ha : p a = 0 := by simpa [a, slack] using hp a
    have hbb : p b = 1 := by
      have h := hp b
      have hn := (hd a b hab).1
      simp only [ha] at hn
      have h' : p b ≤ 1 := h
      omega
    have slots (j : Fin n) : ∃ (i : Fin n) (c : Fin 3), p (job j) = slot n i.val c.val := by
      have g₀ := hd a (job j) (hja j).symm
      have g₁ := hd b (job j) (hjb j).symm
      rw [ha] at g₀
      rw [hbb] at g₁
      have hpos : 1 < p (job j) := by omega
      have h₀ : p (job j) - 0 + (0 - p (job j)) = p (job j) := by omega
      have h₁ : p (job j) - 1 + (1 - p (job j)) = p (job j) - 1 := by omega
      rw [h₀] at g₀
      rw [h₁] at g₁
      obtain ⟨i, hi, c, hc, he⟩ := anchor_slots hpos g₀.2 g₁.2
      exact ⟨⟨i, hi⟩, ⟨c, hc⟩, he⟩
    choose label col hslot using slots
    have hlabel : Function.Injective label := by
      intro j k he
      by_contra hn
      have h := hd (job j) (job k) (fun e => hn (hji e))
      rw [hslot j, hslot k, he] at h
      let d := slot n (label k).val (col k).val - slot n (label k).val (col j).val +
        (slot n (label k).val (col j).val - slot n (label k).val (col k).val)
      obtain ⟨hneq, ha⟩ := h
      change allow n es d = true at ha
      have hj := (col j).isLt
      have hk := (col k).isLt
      have hbase := base_bound n
      have hsmall : 1 < d ∧ d ≤ 8 := by
        unfold d slot at *
        omega
      have hs := small_gap hsmall.1 (by omega) ha
      omega
    let inv := Function.surjInv (Finite.injective_iff_surjective.mp hlabel)
    have hinv : ∀ j, label (inv j) = j :=
      Function.rightInverse_surjInv (Finite.injective_iff_surjective.mp hlabel)
    let color (i : ℕ) : Fin 3 := if hi : i < n then col (inv ⟨i, hi⟩) else 0
    refine ⟨color, fun e he eq => ?_⟩
    obtain ⟨hu, hv, hn⟩ := hb e he
    let u : Fin n := ⟨e.1, hu⟩
    let v : Fin n := ⟨e.2, hv⟩
    have hne : inv u ≠ inv v := fun h => hn (by
      have h' := congrArg Fin.val ((hinv u).symm.trans ((congrArg label h).trans (hinv v)))
      exact h')
    have h := (hd _ _ (fun e => hne (hji e))).2
    rw [hslot (inv u), hslot (inv v), hinv u, hinv v] at h
    simp only [color, hu, hv, dite_true] at eq
    change col (inv u) = col (inv v) at eq
    rw [eq] at h
    let x := slot n e.2 (col (inv v)).val - slot n e.1 (col (inv v)).val +
      (slot n e.1 (col (inv v)).val - slot n e.2 (col (inv v)).val)
    change allow n es x = true at h
    have hu' := mark_sep (n := n) hu
    have hv' := mark_sep (n := n) hv
    have hlt : x + 1 < base n := by unfold x slot base; omega
    rcases lt_or_gt_of_ne hn with huv | hvu
    · have hm := mark_sep (n := n) huv
      have hx : mark n e.1 + x = mark n e.2 := by unfold x slot; omega
      exact ((small_gap (by omega) hlt h).2.2 e he).1 hx
    · have hm := mark_sep (n := n) hvu
      have hx : mark n e.2 + x = mark n e.1 := by unfold x slot; omega
      exact ((small_gap (by omega) hlt h).2.2 e he).2 hx
  · rintro ⟨c, hc⟩
    let p (j : Fin (n + 2)) := if j.val < 2 then j.val else slot n (j.val - 2) (c (j.val - 2)).val
    have hp₀ : p a = 0 := rfl
    have hp₁ : p b = 1 := rfl
    have hpj (j : Fin n) : p (job j) = slot n j.val (c j.val).val := by simp [p, job]
    have hul (j : Fin (n + 2)) : j = a ∨ j = b ∨ ∃ k, j = job k := by
      by_cases h : j.val < 2
      · rcases show j.val = 0 ∨ j.val = 1 by omega with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
      · refine Or.inr (Or.inr ⟨⟨j.val - 2, by have := j.isLt; omega⟩, Fin.ext ?_⟩)
        simp [job]
        omega
    refine ⟨p, fun j => ?_, ?_⟩
    · rcases hul j with rfl | rfl | ⟨k, rfl⟩
      · exact le_rfl
      · exact le_rfl
      · rw [hpj]
        simpa [slack, job] using (slot_bounds k.isLt (c k.val).isLt).2.1.le
    · have ordered (j k : Fin (n + 2)) (h : j < k) :
          p j < p k ∧ allow n es (p k - p j) = true := by
        change j.val < k.val at h
        rcases hul j with rfl | rfl | ⟨i, rfl⟩ <;> rcases hul k with rfl | rfl | ⟨l, rfl⟩
        all_goals simp only [a, b, job] at h
        all_goals try omega
        · rw [hp₀, hp₁]
          exact ⟨by omega, allow_iff.mpr (Or.inl rfl)⟩
        · rw [hp₀, hpj, Nat.sub_zero]
          have hslot := (slot_bounds l.isLt (c l.val).isLt).1
          have hb := base_bound n
          exact ⟨by omega, allow_iff.mpr (Or.inr (Or.inl
            ⟨_, l.isLt, _, (c l.val).isLt, Or.inl rfl⟩))⟩
        · rw [hp₁, hpj]
          have hslot := (slot_bounds l.isLt (c l.val).isLt).1
          have hb := base_bound n
          exact ⟨by omega, allow_iff.mpr (Or.inr (Or.inl ⟨_, l.isLt, _, (c l.val).isLt,
            Or.inr (by omega)⟩))⟩
        · rw [hpj, hpj]
          have hi : i.val < l.val := by omega
          exact ⟨by have := slot_order (n := n) hi (c i.val).isLt (c l.val).isLt; omega,
            slot_gap hi l.isLt (c i.val).isLt (c l.val).isLt hb
              (fun eq => ⟨fun he => hc _ he (Fin.ext eq), fun he => hc _ he (Fin.ext eq.symm)⟩)⟩
      intro j k hn
      rcases lt_or_gt_of_ne hn with hj | hk
      · obtain ⟨he, ht⟩ := ordered j k hj
        simpa [Nat.sub_eq_zero_of_le he.le, he.ne] using ht
      · obtain ⟨he, ht⟩ := ordered k j hk
        simpa [Nat.sub_eq_zero_of_le he.le, he.ne.symm] using ht

private theorem decision_iff_coloring (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    multiprocessorTaskFlowShopTreeLatenessDec
      (bitEncode (instanceOf n (2 * base n) (allow n es))) = true ↔
      (edgeGraph n es).Colorable 3 := by
  simp only [multiprocessorTaskFlowShopTreeLatenessDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_instanceOf, true_and]
  rw [fit_iff_offsets _ _ _ (by have := base_bound n; omega), offsets_iff_coloring n es hb,
    colorable_iff_exists_colProper hb]

/-! ### Polynomial-time encoding -/

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polySize polyLengthLe)

private theorem polyID : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode

/-- Encode the length of a bit string as a binary natural number. -/
private theorem polyLengthNat : IsPolyTime (fun w : Bits => bitEncode w.length) := by
  refine Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := .A) (cO := .O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl fun w => ?_
  obtain ⟨v, S, hrun, hout, _⟩ := UnaryNat.run_raw w.length [] false
    (Function.update (fun _ => []) .A (w.map fun _ => EmitSS.U))
    (by simp [TM2Program.cnt]) rfl rfl rfl rfl
  exact ⟨v, S, by simpa using hrun, by simpa using hout⟩

/-- A bounded loop concatenates outputs in order of their indices, encoded in unary. -/
private def table (f : Bits → Bits) (w x : Bits) : Bits :=
  (List.range w.length).flatMap fun i => f (delimit (List.replicate i false) ++ x)

/-- A countdown state keeps the loop argument, a reserve of bits, and the accumulated output. -/
private def loopState (q : Polynomial ℕ) (w x out : Bits) : Bits :=
  let len := (delimit w ++ x).length
  delimit w ++ (delimit x ++ (delimit (List.replicate (len * q.eval len) false) ++ out))

private theorem polyLoopState (q : Polynomial ℕ) {w x out : Bits → Bits}
    (hw : IsPolyTime w) (hx : IsPolyTime x) (ho : IsPolyTime out) :
    IsPolyTime fun s => loopState q (w s) (x s) (out s) := by
  have hp := (polyPack hw hx).comp (polySize (Polynomial.X * q))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_X] at hp
  exact polyPack hw (polyPack hx (polyPack hp ho))

private theorem polyTable {f w x : Bits → Bits} (hf : IsPolyTime f)
    (hw : IsPolyTime w) (hx : IsPolyTime x) :
    IsPolyTime fun s => table f (w s) (x s) := by
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hf
  let extract := afterFrame ∘ afterFrame ∘ afterFrame
  have hex : IsPolyTime extract := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  let advance (s : Bits) :=
    let remaining := (firstFrame s).tail
    let arg := firstFrame (afterFrame s)
    loopState q remaining arg (f (delimit remaining ++ arg) ++ extract s)
  have ha : IsPolyTime advance := by
    have ht := polyFirstFrame.comp polyTail
    have he := polyAfterFrame.comp polyFirstFrame
    exact polyLoopState q ht he (polyAppend ((polyPack ht he).comp hf) hex)
  -- The reserve pays for the next row. Guard the step on arbitrary input strings as well.
  let step (s : Bits) :=
    if !(firstFrame s).isEmpty && decide ((advance s).length ≤ s.length) then advance s else s
  have hstep : IsPolyTime step := polyIte
    (IsPolyTime.combine Bool.and (polyNotB (polyFirstFrame.comp polyIsEmpty))
      ((polyPair polyID ha).comp polyLengthLe)) ha polyID
  have hl := hstep.iterate 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    dsimp only [step]
    split
    · rename_i h
      exact Nat.mul_le_mul_left 3 (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
    · exact le_rfl
  have run (x out : Bits) (m k : ℕ) (hk : m ≤ k) :
      step^[k] (loopState q (List.replicate m false) x out) =
        loopState q [] x (table f (List.replicate m false) x ++ out) := by
    induction m generalizing out k with
    | zero =>
      simp only [table, List.replicate_zero, List.length_nil, List.range_zero,
        List.flatMap_nil, List.nil_append]
      apply Function.iterate_fixed
      simp [step, loopState]
    | succ m ih =>
      cases k with
      | zero => omega
      | succ k =>
        let old := loopState q (List.replicate (m + 1) false) x out
        let next := loopState q (List.replicate m false) x
          (f (delimit (List.replicate m false) ++ x) ++ out)
        have hn : advance old = next := by
          simp [advance, extract, old, next, loopState, List.replicate_succ]
        let len := (delimit (List.replicate m false) ++ x).length
        have hf : (f (delimit (List.replicate m false) ++ x)).length ≤ q.eval len := hq _
        have hmono := TM2Composition.eval_mono q (show len ≤ len + 2 by omega)
        have hpad : len * q.eval len + 2 * (q.eval len) ≤ (len + 2) * q.eval (len + 2) := by
          calc
            _ = (len + 2) * q.eval len := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hmono
        have hlen : (delimit (List.replicate (m + 1) false) ++ x).length = len + 2 := by
          simp [len, length_delimit]; omega
        have hnn : next.length ≤ old.length := by
          dsimp only [old, next, loopState]
          rw [hlen, show (delimit (List.replicate m false) ++ x).length = len from rfl]
          simp only [List.length_append, length_delimit, List.length_replicate]
          omega
        have hwold : firstFrame old = List.replicate (m + 1) false := by simp [old, loopState]
        have hempty : (firstFrame old).isEmpty = false := by rw [hwold]; simp
        have he : step old = next := by
          dsimp only [step]
          rw [hempty, hn]
          simp [hnn]
        rw [Function.iterate_succ_apply, he]
        change step^[k] (loopState q (List.replicate m false) x
          (f (delimit (List.replicate m false) ++ x) ++ out)) = _
        rw [ih _ k (by omega)]
        simp [table, List.range_succ, List.flatMap_append, List.append_assoc]
  have hinit := polyLoopState q
    (hw.comp (polySize Polynomial.X)) hx (polyConst [])
  simp only [Function.comp_def, Polynomial.eval_X] at hinit
  convert (hinit.comp hl).comp hex using 1
  funext s
  let init := loopState q (List.replicate (w s).length false) (x s) []
  change table f (w s) (x s) = extract (step^[(bitEncode init).length + 1] init)
  have hcount : (w s).length ≤ (bitEncode init).length + 1 := by
    simp [init, length_bitEncode_bits, loopState, length_delimit]
    omega
  dsimp only [init]
  rw [run _ _ _ _ hcount]
  simp [extract, loopState, table]

private noncomputable def basePolynomial : Polynomial ℕ :=
  ((64 * Polynomial.X + 32) * Polynomial.X + 32) * Polynomial.X + 16

private theorem basePolynomial_eval (n : ℕ) : basePolynomial.eval n = base n := by
  simp [basePolynomial, base, mark]
  ring

/-- Unary representations of the dimensions, obtained from the common vertex-count parameter. -/
private def baseW (w : Bits) : Bits := List.replicate (base w.length) false
private def widthW (w : Bits) : Bits := List.replicate (2 * base w.length + 1) false
private def roundsW (w : Bits) : Bits :=
  List.replicate ((w.length + 2) * (2 * base w.length) + 1) false
private def stagesW (w : Bits) : Bits :=
  List.replicate (stageCount w.length (2 * base w.length)) false

private theorem polyBaseW : IsPolyTime baseW := by
  convert polySize basePolynomial using 1
  funext w
  simp [baseW, basePolynomial_eval]

private theorem polyWidthW : IsPolyTime widthW := by
  convert polySize (Polynomial.C 2 * basePolynomial + 1) using 1
  funext w
  simp only [widthW, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one, basePolynomial_eval]

private theorem polyRoundsW : IsPolyTime roundsW := by
  convert polySize ((Polynomial.X + Polynomial.C 2) * (Polynomial.C 2 * basePolynomial) + 1) using 1
  funext w
  simp only [roundsW, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, basePolynomial_eval]

private theorem polyStagesW : IsPolyTime stagesW := by
  convert polySize (((Polynomial.X + Polynomial.C 2) * (Polynomial.C 2 * basePolynomial) + 1) *
    (Polynomial.C 2 * basePolynomial + 1) ^ 2) using 1
  funext w
  simp only [stagesW, stageCount, blockSize, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, basePolynomial_eval, pow_two]

private abbrev PolyNum (f : Bits → ℕ) : Prop :=
  IsPolyTime fun s => bitEncode (f s)

private theorem number_length {w : Bits → Bits} (hw : IsPolyTime w) :
    PolyNum fun s => (w s).length := hw.comp polyLengthNat

private theorem number_const (n : ℕ) : PolyNum fun _ => n := polyConst (bitEncode n)

private theorem number_add {a b : Bits → ℕ} (ha : PolyNum a) (hb : PolyNum b) :
    PolyNum fun s => a s + b s := by
  change IsPolyTime (fun s => Computability.encodeNat (a s + b s))
  simpa [Computability.decode_encodeNat] using polyEncodeAdd ha hb

private theorem number_mul {a b : Bits → ℕ} (ha : PolyNum a) (hb : PolyNum b) :
    PolyNum fun s => a s * b s := by
  change IsPolyTime (fun s => Computability.encodeNat (a s * b s))
  simpa [Computability.decode_encodeNat] using polyEncodeMul ha hb

private theorem number_eq {a b : Bits → ℕ} (ha : PolyNum a) (hb : PolyNum b) :
    IsPolyTime fun s => decide (a s = b s) := by
  simpa [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat] using polyNatEq ha hb

private theorem number_lt {a b : Bits → ℕ} (ha : PolyNum a) (hb : PolyNum b) :
    IsPolyTime fun s => decide (a s < b s) := by
  simpa [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat] using polyNatLt ha hb

private theorem number_mark {n i : Bits → ℕ} (hn : PolyNum n) (hi : PolyNum i) :
    PolyNum fun s => mark (n s) (i s) :=
  number_mul (number_const 32) (number_add
    (number_mul (number_add (number_mul (number_mul (number_const 2) hn) hn)
      (number_const 1)) hi) (number_mul hi hi))

private theorem number_slot {n i : Bits → ℕ} (hn : PolyNum n) (hi : PolyNum i) (c : ℕ) :
    PolyNum fun s => slot (n s) (i s) c :=
  number_add (number_add (number_mark hn hn) (number_const 16))
    (number_add (number_mark hn hi) (number_const (4 * c))) |> fun h => by
      simpa [slot, base, Nat.add_assoc] using h

/-- The vertex labels are supplied as unary indices to the existential scan. -/
private def indices (w : Bits) : Bits := table (fun s => delimit (firstFrame s)) w []

private theorem polyIndices : IsPolyTime indices :=
  polyTable (polyFirstFrame.comp polyDelimit) polyID (polyConst [])

private theorem indices_eq (w : Bits) :
    indices w = ((List.range w.length).map (delimit ∘ (List.replicate · false))).flatten := by
  have head (x : Bits) : firstFrame (delimit x) = x := by simpa using firstFrame_delimit x []
  simp [indices, table, List.flatMap_def, Function.comp_def, head]

private def slotHit (ctx ix : Bits) : Bool :=
  let n := (firstFrame ctx).length
  let d := (afterFrame ctx).length
  [0, 1, 2].any fun c =>
    decide (d = slot n ix.length c) || decide (d + 1 = slot n ix.length c)

private theorem polySlotHit : IsPolyTime fun s => slotHit (firstFrame s) (afterFrame s) := by
  have hn := number_length (polyFirstFrame.comp polyFirstFrame)
  have hd := number_length (polyFirstFrame.comp polyAfterFrame)
  have hi := number_length polyAfterFrame
  have hit (c : ℕ) : IsPolyTime fun s =>
      decide ((afterFrame (firstFrame s)).length =
        slot (firstFrame (firstFrame s)).length (afterFrame s).length c) ||
      decide ((afterFrame (firstFrame s)).length + 1 =
        slot (firstFrame (firstFrame s)).length (afterFrame s).length c) :=
    IsPolyTime.combine Bool.or (number_eq hd (number_slot hn hi c))
      (number_eq (number_add hd (number_const 1)) (number_slot hn hi c))
  simpa [slotHit] using
    IsPolyTime.combine Bool.or (hit 0) (IsPolyTime.combine Bool.or (hit 1) (hit 2))

private def edgePass (ctx edge : Bits) : Bool :=
  let n := (firstFrame ctx).length
  let d := (afterFrame ctx).length
  let u := Computability.decodeNat (firstFrame edge)
  let v := Computability.decodeNat (afterFrame edge)
  !decide (mark n u + d = mark n v) && !decide (mark n v + d = mark n u)

private theorem polyEdgePass {ctx edge : Bits → Bits} (hc : IsPolyTime ctx)
    (he : IsPolyTime edge) : IsPolyTime fun s => edgePass (ctx s) (edge s) := by
  have label {read : Bits → Bits} (hr : IsPolyTime read) :
      PolyNum fun s => mark (firstFrame (ctx s)).length (Computability.decodeNat (read s)) := by
    apply number_mark (number_length (hc.comp polyFirstFrame))
    change IsPolyTime fun s => Computability.encodeNat (Computability.decodeNat (read s))
    simpa only [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] using
      hr.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have gap := number_length (hc.comp polyAfterFrame)
  have check {u v : Bits → ℕ} (hu : PolyNum u) (hv : PolyNum v) :=
    polyNotB (number_eq (number_add hu gap) hv)
  have left := label (he.comp polyFirstFrame)
  have right := label (he.comp polyAfterFrame)
  exact IsPolyTime.combine Bool.and (check left right) (check right left)

/-- Count modulo four with a finite-state scan. -/
private theorem polyModFour : IsPolyTime fun s : Bits => decide (s.length % 4 = 0) := by
  let step (q : Fin 4) (_ : Bool) : Fin 4 × Bits := (q + 1, [])
  let finish (q : Fin 4) : Bits := [decide (q.val = 0)]
  have run (w : Bits) (q : Fin 4) :
      scan step finish q w = [decide ((q.val + w.length) % 4 = 0)] := by
    induction w generalizing q with
    | nil => have h := q.isLt; simp [scan, finish, Nat.mod_eq_of_lt h]
    | cons b w ih =>
      simp only [scan, step, List.nil_append, ih, Fin.val_add, Fin.val_one, List.length_cons]
      exact congrArg (fun m : ℕ => [decide (m = 0)]) (by omega)
  simpa [Function.comp_def, run] using polyHead (polyScan step finish 0)

private def allowWord (w d edges : Bits) : Bool :=
  let ctx := delimit w ++ d
  (decide (d.length = 1) || anyF slotHit ctx (indices w)) ||
    (((decide (8 < d.length) && decide (d.length + 1 < base w.length)) &&
      decide (d.length % 4 = 0)) && allF edgePass ctx edges)

private theorem polyAllowWord {w d edges : Bits → Bits}
    (hw : IsPolyTime w) (hd : IsPolyTime d) (he : IsPolyTime edges) :
    IsPolyTime fun s => allowWord (w s) (d s) (edges s) := by
  have dnum := number_length hd
  have ctx := polyPack hw hd
  have hc := polyAnyF polySlotHit ctx (hw.comp polyIndices)
  have hn := number_length (hw.comp polyBaseW)
  simp only [Function.comp_def, baseW, List.length_replicate] at hn
  have hz := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (number_lt (number_const 8) dnum)
      (number_lt (number_add dnum (number_const 1)) hn)) (hd.comp polyModFour)
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.or (number_eq dnum (number_const 1)) hc)
    (IsPolyTime.combine Bool.and hz (polyAllF (polyEdgePass polyFirstFrame polyAfterFrame) ctx he))

private theorem allowWord_eq (w d : Bits) (es : List (ℕ × ℕ)) :
    allowWord w d (bitEncode es) = allow w.length es d.length := by
  apply Bool.eq_iff_iff.mpr
  simp only [allowWord, allow_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hslots : anyF slotHit (delimit w ++ d) (indices w) = true ↔
      ∃ i < w.length, ∃ c < 3,
        d.length = slot w.length i c ∨ d.length + 1 = slot w.length i c := by
    have hc (c : ℕ) : c ∈ [0, 1, 2] ↔ c < 3 := by simp; omega
    unfold anyF
    rw [indices_eq, ← List.map_map, undelimitBlocks_flatten_delimit]
    simp only [List.any_eq_true, List.mem_map, List.mem_range, slotHit, firstFrame_delimit,
      afterFrame_delimit, Bool.or_eq_true, decide_eq_true_eq, hc]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, c, hc, h⟩
      exact ⟨i, hi, c, hc, by simpa using h⟩
    · rintro ⟨i, hi, c, hc, h⟩
      exact ⟨List.replicate i false, ⟨i, hi, rfl⟩, c, hc, by simpa using h⟩
  have hedges : allF edgePass (delimit w ++ d) (bitEncode es) = true ↔
      ∀ e ∈ es, mark w.length e.1 + d.length ≠ mark w.length e.2 ∧
        mark w.length e.2 + d.length ≠ mark w.length e.1 := by
    let Q (e : ℕ × ℕ) := !decide (mark w.length e.1 + d.length = mark w.length e.2) &&
      !decide (mark w.length e.2 + d.length = mark w.length e.1)
    have hread (b : Bits) (e : ℕ × ℕ) (hb : bitDecode b = some e) :
        edgePass (delimit w ++ d) b = Q e := by
      obtain ⟨hu, hv⟩ := decode_pair_fields hb
      change some (Computability.decodeNat (firstFrame b)) = some e.1 at hu
      change some (Computability.decodeNat (afterFrame b)) = some e.2 at hv
      simp [edgePass, Q, Option.some.inj hu, Option.some.inj hv]
    rw [allF_decode (bitDecode_bitEncode es) hread]
    simp [Q, List.all_eq_true]
  rw [hslots, hedges]
  simp only [or_assoc, and_assoc]

/-- Interpret the input as a vertex-count word followed by a list of edges. -/
private def scheduleFor (x : Bits) : MultiprocessorTaskFlowShopTreeLatenessInstance :=
  let w := firstFrame x
  instanceOf w.length (2 * base w.length) fun d =>
    allowWord w (List.replicate d false) (afterFrame x)

private theorem polyMachineSet {stage group gap pos : Bits → ℕ} {permitted : Bits → Bool}
    (hs : PolyNum stage) (hg : PolyNum group) (hd : PolyNum gap) (hp : PolyNum pos)
    (ha : IsPolyTime permitted) :
    IsPolyTime fun x => delimit (bitEncode
      (machineSet (stage x) (group x) (gap x) (pos x) (permitted x))) := by
  have extra := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (polyNotB (number_eq hd (number_const 0))) (polyNotB ha))
    (IsPolyTime.combine Bool.or (number_eq hp (number_const 0)) (number_eq hp hd))
  have shared := number_add (number_mul (number_const 2) hg) (number_const 1)
  have write := polyPack (number_mul (number_const 2) hs)
    (polyIte extra (shared.comp polyDelimit) (polyConst []))
  convert write.comp polyDelimit using 2 with x
  simp only [Function.comp_apply, machineSet, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
  split
  · simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons,
      show bitEncode ([] : List ℕ) = [] from rfl, List.append_nil]
  · rfl

private theorem range_prod (a b : ℕ) :
    List.range (a * b) =
      (List.range a).flatMap fun i => (List.range b).map (fun j => i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append]
    simp [Nat.add_comm]

private theorem polyStages : IsPolyTime fun x => bitEncode (scheduleFor x).2.1 := by
  -- The input to the innermost loop consists of position, gap and block, then the original input.
  have pos := number_length polyFirstFrame
  have gapWord := polyAfterFrame.comp polyFirstFrame
  have gap := number_length gapWord
  have block := number_length (polyAfterFrame.comp gapWord)
  have input := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  have vertices := input.comp polyFirstFrame
  have width := number_length (vertices.comp polyWidthW)
  have group := number_add (number_mul block width) gap
  have stage := number_add (number_mul group width) pos
  have field := polyMachineSet stage group gap pos (polyAllowWord vertices gapWord
    (input.comp polyAfterFrame))
  have positions := polyTable field
    (polyAfterFrame.comp (polyAfterFrame.comp (polyFirstFrame.comp polyWidthW))) polyID
  have gaps := polyTable positions (polyAfterFrame.comp (polyFirstFrame.comp polyWidthW)) polyID
  convert polyTable gaps (polyFirstFrame.comp polyRoundsW) polyID using 1
  funext x
  let w := firstFrame x
  let H := 2 * base w.length
  let L := H + 1
  let B := (w.length + 2) * H + 1
  have hr : stageCount w.length H = B * L * L := by
    simp [stageCount, B, L, blockSize, Nat.mul_assoc]
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  change ((List.range (stageCount w.length H)).map (machines H _)).flatMap (delimit ∘ bitEncode) = _
  rw [hr, range_prod (B * L) L, range_prod B L]
  simp only [List.flatMap_map, List.flatMap_assoc, Function.comp_apply, table, roundsW, widthW,
    id_eq, firstFrame_delimit, afterFrame_delimit, List.length_replicate]
  apply List.flatMap_congr
  intro b hb
  apply List.flatMap_congr
  intro d hd
  apply List.flatMap_congr
  intro k hk
  have hd' : d < L := List.mem_range.mp hd
  have hk' : k < L := List.mem_range.mp hk
  have hf := group_position (b := b * L + d) hk'
  have hg := (group_position (b := b) hd').2
  simp only [machines, show H + 1 = L from rfl, hf.1, hf.2, hg]
  rfl

private theorem polyUnitList : IsPolyTime fun s : Bits =>
    bitEncode (List.replicate s.length (1 : ℕ)) := by
  let f (_ : Unit) (_ : Bool) : Unit × Bits := ((), delimit (bitEncode (1 : ℕ)))
  convert polyScan f (fun _ => []) () using 1
  funext x
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons, List.replicate_succ,
      Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
    simp [scan, f, ih]

private theorem polyFramedJob {stages H index : Bits → ℕ}
    (hr : PolyNum stages) (hH : PolyNum H) (hi : PolyNum index)
    (hroute : IsPolyTime fun s => bitEncode (List.replicate (stages s) (1 : ℕ))) :
    IsPolyTime fun s => delimit (bitEncode (timedJob (stages s) (H s) (index s))) := by
  have extra : PolyNum fun s => slack (H s) (index s) := by
    unfold PolyNum
    convert polyIte (number_lt hi (number_const 2)) hi hH using 2 with s
    by_cases h : index s < 2 <;> simp [slack, h]
  exact (polyPack hroute (polyPack (number_add hr extra) (polyConst (bitEncode (0 : ℕ))))).comp
    polyDelimit

private theorem polyJobs : IsPolyTime fun x => bitEncode (scheduleFor x).2.2.1 := by
  have vertices := polyAfterFrame.comp polyFirstFrame
  have stages := vertices.comp polyStagesW
  have offset := number_mul (number_const 2) (number_length (vertices.comp polyBaseW))
  have field := polyFramedJob (number_length stages) offset
    (number_length polyFirstFrame) (stages.comp polyUnitList)
  convert polyTable field (polyAppend polyFirstFrame (polyConst [false, false])) polyID using 1
  funext x
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  simp [scheduleFor, instanceOf, List.flatMap_map, table, stagesW, baseW]

private theorem polySchedule : IsPolyTime fun x => bitEncode (scheduleFor x) := by
  have count := number_mul (number_const 2) (number_length (polyFirstFrame.comp polyStagesW))
  simp only [Function.comp_def, stagesW, List.length_replicate] at count
  exact polyPack count (polyPack polyStages (polyPack polyJobs (polyConst [false, false])))

private theorem scheduleFor_graph (w : Bits) (es : List (ℕ × ℕ)) :
    scheduleFor (delimit w ++ bitEncode es) = instanceOf w.length (2 * base w.length)
      (allow w.length es) := by
  simp [scheduleFor, allowWord_eq]

open GraphColoring.Transducer (convF isPolyTime_convF)
open GraphColoring.Hardness (target gad convF_encodeE colorable_target_iff gad_good)

private def source (x : Bits) : Bits :=
  delimit (List.replicate (4 * x.length) false) ++ firstFrame (afterFrame (convF x))

private theorem polySource : IsPolyTime source := by
  have h := polySize (Polynomial.C 4 * Polynomial.X)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h
  exact polyPack h (isPolyTime_convF.comp (polyAfterFrame.comp polyFirstFrame))

private theorem source_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    source (encodeE n es) =
      delimit (List.replicate (4 * (encodeE n es).length) false) ++ bitEncode (gad n es) := by
  unfold source
  rw [convF_encodeE]
  change _ ++ firstFrame (afterFrame
      (delimit (bitEncode (n + 3 * es.length)) ++ (delimit (bitEncode (gad n es)) ++
        bitEncode (3 : ℕ)))) = _
  simp

private theorem enough_labels (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 3 * es.length ≤ 4 * (encodeE n es).length := by
  have count : 2 * es.length ≤ (es.flatMap fun e : ℕ × ℕ =>
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append,
        List.length_replicate] at *
      omega
  simp [encodeE]
  omega

/-- **SAT reduces to `FMPT|tree; p_ij = 1|L_max`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust (1999); Brucker and Knust, *Complexity
results for scheduling problems*; Brucker (2004), Chapter 11. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskFlowShopTreeLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskFlowShopTreeLatenessDec := by
  refine ⟨(fun y => bitEncode (scheduleFor y)) ∘ source ∘ reduceCol,
    (isPolyTime_reduceCol.comp polySource).comp polySchedule, fun x => ?_⟩
  obtain ⟨n, es, hsrc, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg := (gad_good n es n le_rfl hr).2
  have ht : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧
      e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩
  have hp : ∀ e ∈ gad n es, e.1 < (List.replicate (4 * (encodeE n es).length) false).length ∧
      e.2 < (List.replicate (4 * (encodeE n es).length) false).length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨ha, hb, hn⟩ := ht e he
    simp only [List.length_replicate]
    exact ⟨ha.trans_le (enough_labels n es), hb.trans_le (enough_labels n es), hn⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hsrc, source_eq,
    scheduleFor_graph, Bool.eq_iff_iff, decision_iff_coloring _ _ hp, col3Dec_encodeE_eq_true,
    and_iff_right hr, ← colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper ht, colorable_iff_exists_colProper hp]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness
