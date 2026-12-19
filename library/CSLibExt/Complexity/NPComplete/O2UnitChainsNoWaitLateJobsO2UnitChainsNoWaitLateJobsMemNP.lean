/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|ΣU_i` belongs to NP

Source:
V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in
scheduling complexity", European Journal of Operational Research 149(2) (2003), 355-376,
doi:10.1016/S0377-2217(02)00767-1; recorded as strongly NP-hard (a minimal NP-hard problem) in P.
Brucker and S. Knust, *Complexity results for scheduling problems*, class "Open-shop problems with
nowait" (University of Osnabrück, http://www2.informatik.uni-osnabrueck.de/knust/class/), problem
`O2|p_ij=1;chains;no-wait|ΣU_i`, credited to Timkovsky (2003).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|ΣU_i` belongs to NP

This module proves `o2UnitChainsNoWaitLateJobs_mem_NP`.

Ranking all start times of a feasible schedule keeps it feasible (two start times that follow each
other directly keep ranks that follow each other directly, so the no-wait condition survives),
does not increase any completion time, so makes no further job late, and puts every start time
below `2n`. A certificate lists the start times on each machine, a flag `U_j` (`1` for a late job,
`0` otherwise), for each job `j` a list of `C_j` copies of `U_j`, the tails and the heads of the
chain arcs, and the slack of the bound `K`. The check asks that the start times on each machine and
within each job are distinct, that both start times of job `j` lie in `[C_j - 2, C_j)` (which, as
they differ, is the no-wait condition), that a job whose due date is below the length `C_j` of its
list has a nonzero flag, that the flags and the slack add up to `K`, that the precedences hold, and
that the arc tails and the arc heads are each pairwise distinct, which gives the well-formedness of
the chains; a cycle of arcs is impossible because the start times strictly increase along every
arc. The check is read on raw bit strings with the polynomial-time loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`, the frame multiplicity check of
`Cslib.Complexity.PolynomialEncoding.FrameCount`, and the SUBSET-SUM checker for the sum.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitLateJobs

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)

/-! ### Compressing a schedule -/

private def timeRank (T : Finset ℕ) (t : ℕ) : ℕ := (T.filter (· < t)).card

private theorem timeRank_le (T : Finset ℕ) (t : ℕ) : timeRank T t ≤ t := by
  classical
  have h : T.filter (· < t) ⊆ Finset.range t := by
    intro a ha
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
  exact (Finset.card_le_card h).trans_eq (Finset.card_range t)

private theorem timeRank_strict {T : Finset ℕ} {a b : ℕ} (ha : a ∈ T) (hab : a < b) :
    timeRank T a < timeRank T b := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hx, hxa⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx, hxa.trans hab⟩
  · intro he
    have hm : a ∈ T.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← he] at hm
    exact (Nat.lt_irrefl a) (Finset.mem_filter.mp hm).2

private theorem timeRank_lt_card {T : Finset ℕ} {a : ℕ} (ha : a ∈ T) :
    timeRank T a < T.card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro he
  have hm : a ∈ T.filter (· < a) := he.symm ▸ ha
  exact (Nat.lt_irrefl a) (Finset.mem_filter.mp hm).2

private theorem timeRank_injective (T : Finset ℕ) :
    Function.Injective (fun a : T => timeRank T a) := by
  intro a b he
  apply Subtype.ext
  rcases lt_trichotomy a.val b.val with hab | hab | hab
  · exact False.elim ((Nat.ne_of_lt (timeRank_strict a.property hab)) he)
  · exact hab
  · exact False.elim ((Nat.ne_of_lt (timeRank_strict b.property hab)) he.symm)

private theorem timeRank_succ {T : Finset ℕ} {a : ℕ} (ha : a ∈ T) :
    timeRank T (a + 1) = timeRank T a + 1 := by
  classical
  have he : T.filter (· < a + 1) = insert a (T.filter (· < a)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨hx, hlt⟩)
      · exact ⟨ha, Nat.lt_succ_self _⟩
      · exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
  unfold timeRank
  rw [he, Finset.card_insert_of_notMem]
  simp

private theorem compress_schedule {n : ℕ} {A : List (ℕ × ℕ)}
    {σ : Fin 2 → Fin n → ℕ} (hσ : IsUnitOpenShopSchedule 2 n A σ)
    (hnw : ∀ j, σ 0 j + 1 = σ 1 j ∨ σ 1 j + 1 = σ 0 j) :
    ∃ τ : Fin 2 → Fin n → ℕ, IsUnitOpenShopSchedule 2 n A τ ∧
      (∀ j, τ 0 j + 1 = τ 1 j ∨ τ 1 j + 1 = τ 0 j) ∧
      (∀ k j, τ k j < 3 * n) ∧ (∀ k j, τ k j ≤ σ k j) := by
  classical
  let T : Finset ℕ := Finset.univ.image (fun p : Fin 2 × Fin n => σ p.1 p.2)
  have hm (k : Fin 2) (j : Fin n) : σ k j ∈ T :=
    Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩
  have hc : T.card ≤ 3 * n := by
    calc
      T.card ≤ (Finset.univ : Finset (Fin 2 × Fin n)).card := Finset.card_image_le
      _ = 2 * n := by simp
      _ ≤ 3 * n := by omega
  let τ : Fin 2 → Fin n → ℕ := fun k j => timeRank T (σ k j)
  have hinj {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T)
      (h : timeRank T a = timeRank T b) : a = b :=
    congrArg Subtype.val (timeRank_injective T (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  refine ⟨τ, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k i j hij
    exact hσ.1 k (hinj (hm k i) (hm k j) hij)
  · intro j k l hkl
    exact hσ.2.1 j (hinj (hm k j) (hm l j) hkl)
  · intro i j hij k l
    have h := hσ.2.2 i j hij k l
    exact timeRank_strict (hm k i) (by omega)
  · intro j
    rcases hnw j with h | h
    · left
      change timeRank T (σ 0 j) + 1 = timeRank T (σ 1 j)
      rw [← h, timeRank_succ (hm 0 j)]
    · right
      change timeRank T (σ 1 j) + 1 = timeRank T (σ 0 j)
      rw [← h, timeRank_succ (hm 1 j)]
  · intro k j
    exact (timeRank_lt_card (hm k j)).trans_le hc
  · intro k j
    exact timeRank_le T (σ k j)

/-! ### The check on decoded instances -/

/-- The instance: the due dates, the chain arcs and the bound. -/
private abbrev Inst := F3UnitChainsLateJobsInstance

/-- The certificate: the start times on the two machines, for each job the list of `C_j`
copies of its late flag, the late flags, the arc tails, the arc heads and the slack. -/
private abbrev Cert :=
  List ℕ × List ℕ × List (List ℕ) × List ℕ × List ℕ × List ℕ × ℕ

/-- A test on corresponding entries of two lists of the same length. -/
private def zipOk {α β : Type} (f : α → β → Bool) (as : List α) (bs : List β) : Bool :=
  decide (as.length = bs.length) && (as.zip bs).all fun p => f p.1 p.2

/-- The start time `u` is below the start time of job `v` on both machines. -/
private def ltAll (u v : ℕ) (S0 S1 : List ℕ) : Bool :=
  decide (u < S0.getD v 0) && decide (u < S1.getD v 0)

/-- The arc `a` names two of the `n` jobs, and the precedence holds on both machines. -/
private def arcOk (n : ℕ) (S0 S1 : List ℕ) (a : ℕ × ℕ) : Bool :=
  decide (a.1 < n) && (decide (a.2 < n) && (ltAll (S0.getD a.1 0) a.2 S0 S1 &&
    ltAll (S1.getD a.1 0) a.2 S0 S1))

/-- The check of a certificate against a decoded instance. -/
private def check : Inst → Cert → Bool
  | (w, A, K), (S0, S1, R, P, F, G, sl) =>
    zipOk (fun a b => !decide (a = b)) S0 S1 && (decide S0.Nodup && (decide S1.Nodup &&
    (zipOk (fun dj rep => !(decide (dj < rep.length) && rep.all fun e => decide (e = 0))) w R &&
    (zipOk (fun s rep => decide (s < rep.length)) S0 R &&
    (zipOk (fun s rep => decide (s < rep.length)) S1 R &&
    (zipOk (fun s rep => !decide (s < (rep.drop 2).length)) S0 R &&
    (zipOk (fun s rep => !decide (s < (rep.drop 2).length)) S1 R &&
    (zipOk (fun p rep => rep.all fun e => decide (e = p)) P R && (decide ((P ++ [sl]).sum = K) &&
    (zipOk (fun f a => decide (f = a.1)) F A && (zipOk (fun g a => decide (g = a.2)) G A &&
    (decide F.Nodup && (decide G.Nodup && A.all (arcOk w.length S0 S1))))))))))))))

private theorem zipAll_iff {α β : Type} {f : α → β → Bool} {as : List α} {bs : List β} :
    ((as.zip bs).all fun p => f p.1 p.2) = true ↔
      ∀ j (h₁ : j < as.length) (h₂ : j < bs.length), f as[j] bs[j] = true := by
  rw [List.all_eq_true]
  constructor
  · intro h j h₁ h₂
    have hj : j < (as.zip bs).length := by simp only [List.length_zip]; omega
    have := h _ (List.getElem_mem hj)
    simpa only [List.getElem_zip] using this
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip] at hj
    simp only [List.getElem_zip]
    exact h j (by omega) (by omega)

private theorem zipOk_iff {α β : Type} {f : α → β → Bool} {as : List α} {bs : List β} :
    zipOk f as bs = true ↔
      as.length = bs.length ∧
        ∀ j (h₁ : j < as.length) (h₂ : j < bs.length), f as[j] bs[j] = true := by
  rw [zipOk, Bool.and_eq_true, decide_eq_true_eq, zipAll_iff]

/-! ### Soundness -/

private theorem inj_of_nodup {S : List ℕ} {n : ℕ} (hl : S.length = n) (hS : S.Nodup) :
    Function.Injective fun j : Fin n => S.getD j 0 := by
  intro a b hab
  simp only at hab
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hab
  exact Fin.ext ((List.Nodup.getElem_inj_iff hS).mp hab)

private theorem sum_getD (P : List ℕ) {n : ℕ} (h : P.length = n) :
    ∑ j : Fin n, P.getD j 0 = P.sum := by
  subst h
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp

private theorem getD_ne {S T : List ℕ} {n : ℕ} (hS : S.length = n) (hT : T.length = n)
    (h : ∀ j (h₁ : j < S.length) (h₂ : j < T.length), (!decide (S[j] = T[j])) = true)
    (j : Fin n) : S.getD j 0 ≠ T.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  simpa using h j (by omega) (by omega)

private theorem getD_lt {S : List ℕ} {R : List (List ℕ)} {n : ℕ} (hS : S.length = n)
    (hR : R.length = n)
    (h : ∀ j (h₁ : j < S.length) (h₂ : j < R.length), decide (S[j] < R[j].length) = true)
    (j : Fin n) : S.getD j 0 < (R.getD j []).length := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  simpa using h j (by omega) (by omega)

private theorem getD_ge {S : List ℕ} {R : List (List ℕ)} {n : ℕ} (hS : S.length = n)
    (hR : R.length = n)
    (h : ∀ j (h₁ : j < S.length) (h₂ : j < R.length),
      (!decide (S[j] < (R[j].drop 2).length)) = true)
    (j : Fin n) : (R.getD j []).length - 2 ≤ S.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have := h j (by omega) (by omega)
  simp only [List.length_drop, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at this
  exact this

private theorem check_sound {w : List ℕ} {A : List (ℕ × ℕ)} {K : ℕ} {S0 S1 : List ℕ}
    {R : List (List ℕ)} {P F G : List ℕ} {sl : ℕ}
    (h : check (w, A, K) (S0, S1, R, P, F, G, sl) = true) :
    WellFormed ((w, A, K) : Inst) ∧
      O2UnitChainsNoWaitLateJobsFeasible ((w, A, K) : Inst) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h01, n0, n1, hwR, h0R, h1R, g0R, g1R, hPR, hsum, hFA, hGA, nF, nG, hArc⟩ := h
  rw [zipOk_iff] at h01 hwR h0R h1R g0R g1R hPR hFA hGA
  rw [List.all_eq_true] at hArc
  set n := w.length with hn
  have l0 : S0.length = n := by omega
  have l1 : S1.length = n := by omega
  have lR : R.length = n := by omega
  have lP : P.length = n := by omega
  have hFmap : F = A.map Prod.fst :=
    List.ext_getElem (by simp [hFA.1]) fun j h₁ h₂ => by
      simpa using hFA.2 j h₁ (by simpa using h₂)
  have hGmap : G = A.map Prod.snd :=
    List.ext_getElem (by simp [hGA.1]) fun j h₁ h₂ => by
      simpa using hGA.2 j h₁ (by simpa using h₂)
  rw [hFmap] at nF
  rw [hGmap] at nG
  have arc : ∀ a ∈ A, a.1 < n ∧ a.2 < n ∧
      (S0.getD a.1 0 < S0.getD a.2 0 ∧ S0.getD a.1 0 < S1.getD a.2 0) ∧
      (S1.getD a.1 0 < S0.getD a.2 0 ∧ S1.getD a.1 0 < S1.getD a.2 0) := by
    intro a ha
    simpa only [arcOk, ltAll, Bool.and_eq_true, decide_eq_true_eq] using hArc a ha
  refine ⟨⟨nF.of_map _, fun a ha => ⟨(arc a ha).1, (arc a ha).2.1⟩,
    List.inj_on_of_nodup_map nF, List.inj_on_of_nodup_map nG, ?_⟩, ?_⟩
  · have hstep : ∀ a b, (a, b) ∈ A → S0.getD a 0 < S0.getD b 0 :=
      fun a b hab => (arc _ hab).2.2.1.1
    have htrans : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ A) a b →
        S0.getD a 0 < S0.getD b 0 := by
      intro a b hab
      induction hab with
      | single h => exact hstep _ _ h
      | tail _ h ih => exact ih.trans (hstep _ _ h)
    intro i hi
    exact lt_irrefl _ (htrans i i hi)
  · let σ : Fin 2 → Fin n → ℕ := fun k j => (![S0, S1] k).getD j 0
    have e01 := getD_ne l0 l1 h01.2
    have lt0 := getD_lt l0 lR h0R.2
    have lt1 := getD_lt l1 lR h1R.2
    have ge0 := getD_ge l0 lR g0R.2
    have ge1 := getD_ge l1 lR g1R.2
    have hC : ∀ j : Fin n, max (σ 0 j) (σ 1 j) + 1 ≤ (R.getD j []).length :=
      fun j => Nat.succ_le_of_lt (max_lt (lt0 j) (lt1 j))
    have hlate : ∀ j : Fin n, w.get j < max (σ 0 j) (σ 1 j) + 1 → 1 ≤ P.getD j 0 := by
      intro j hj
      have hd := hwR.2 j (by omega) (by omega)
      have hp := hPR.2 j (by omega) (by omega)
      have hCj := hC j
      rw [List.getD_eq_getElem _ _ (by omega)] at hCj
      rw [List.getD_eq_getElem _ _ (by omega)]
      rw [List.get_eq_getElem] at hj
      by_contra hP0
      have hall : ((R[(j : ℕ)]'(by omega)).all fun e => decide (e = 0)) = true := by
        rw [List.all_eq_true] at hp ⊢
        intro e he
        have := hp e he
        simp only [decide_eq_true_eq] at this ⊢
        omega
      have hlt : decide (w[(j : ℕ)]'(by omega) < (R[(j : ℕ)]'(by omega)).length) = true :=
        decide_eq_true (by omega)
      rw [hlt, hall] at hd
      exact absurd hd (by decide)
    refine ⟨σ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro k
      fin_cases k
      · simpa [σ] using inj_of_nodup l0 n0
      · simpa [σ] using inj_of_nodup l1 n1
    · intro j k l hkl
      have := e01 j
      fin_cases k <;> fin_cases l <;> simp [σ] at hkl this ⊢ <;> omega
    · intro i j hij k k'
      have hm : ((i : ℕ), (j : ℕ)) ∈ A := hij
      have ha := arc _ hm
      dsimp only at ha
      fin_cases k <;> fin_cases k' <;> simp [σ] at ha ⊢ <;> omega
    · intro j
      have := e01 j
      have := lt0 j
      have := lt1 j
      have := ge0 j
      have := ge1 j
      change S0.getD j 0 + 1 = S1.getD j 0 ∨ S1.getD j 0 + 1 = S0.getD j 0
      omega
    · calc (Finset.univ.filter fun j : Fin n => w.get j < max (σ 0 j) (σ 1 j) + 1).card
          = ∑ j ∈ Finset.univ.filter fun j : Fin n => w.get j < max (σ 0 j) (σ 1 j) + 1, 1 :=
            Finset.card_eq_sum_ones _
        _ ≤ ∑ j ∈ Finset.univ.filter fun j : Fin n => w.get j < max (σ 0 j) (σ 1 j) + 1,
            P.getD j 0 := Finset.sum_le_sum fun j hj => hlate j (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin n, P.getD j 0 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = P.sum := sum_getD P lP
        _ ≤ K := by
          rw [← hsum, List.sum_append]
          exact Nat.le_add_right _ _

/-! ### Completeness -/

/-- The completion time of job `j`. -/
private def ct {n : ℕ} (σ : Fin 2 → Fin n → ℕ) (j : Fin n) : ℕ := max (σ 0 j) (σ 1 j) + 1

private theorem le_ct0 {n : ℕ} (σ : Fin 2 → Fin n → ℕ) (j : Fin n) : σ 0 j + 1 ≤ ct σ j :=
  Nat.add_le_add_right (le_max_left _ _) 1

private theorem le_ct1 {n : ℕ} (σ : Fin 2 → Fin n → ℕ) (j : Fin n) : σ 1 j + 1 ≤ ct σ j :=
  Nat.add_le_add_right (le_max_right _ _) 1

private theorem ct_le {n : ℕ} {σ : Fin 2 → Fin n → ℕ} {m : ℕ} (h : ∀ k j, σ k j < m)
    (j : Fin n) : ct σ j ≤ m :=
  Nat.succ_le_of_lt (max_lt (h 0 j) (h 1 j))

private theorem ct_nw {n : ℕ} {σ : Fin 2 → Fin n → ℕ} {j : Fin n}
    (h : σ 0 j + 1 = σ 1 j ∨ σ 1 j + 1 = σ 0 j) : ct σ j - 2 ≤ σ 0 j ∧ ct σ j - 2 ≤ σ 1 j := by
  unfold ct
  rw [Nat.max_def]
  split_ifs <;> omega

private theorem ct_pos {n : ℕ} (σ : Fin 2 → Fin n → ℕ) (j : Fin n) : 0 < ct σ j :=
  Nat.succ_pos _

/-- The late flag of job `j`: `1` if it completes after its due date, `0` otherwise. -/
private def lf (w : List ℕ) (σ : Fin 2 → Fin w.length → ℕ) (j : Fin w.length) : ℕ :=
  if w.get j < ct σ j then 1 else 0

private theorem lf_le (w : List ℕ) (σ : Fin 2 → Fin w.length → ℕ) (j : Fin w.length) :
    lf w σ j ≤ 1 := by
  unfold lf
  split_ifs <;> omega

/-- The certificate of a schedule. -/
private def certOf (w : List ℕ) (A : List (ℕ × ℕ)) (K : ℕ) (σ : Fin 2 → Fin w.length → ℕ) :
    Cert :=
  (List.ofFn (σ 0), List.ofFn (σ 1),
    List.ofFn (fun j => List.replicate (ct σ j) (lf w σ j)),
    List.ofFn (fun j => lf w σ j), A.map Prod.fst, A.map Prod.snd,
    K - ∑ j, lf w σ j)

private theorem dR_ok (dj c : ℕ) (hc : 0 < c) :
    (!(decide (dj < (List.replicate c (if dj < c then 1 else 0)).length) &&
      (List.replicate c (if dj < c then 1 else 0)).all fun e => decide (e = 0))) = true := by
  rw [List.length_replicate]
  by_cases h : dj < c
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp [h, List.replicate_succ]
  · simp [h]

private theorem ofFn_getD {n : ℕ} (f : Fin n → ℕ) {j : ℕ} (hj : j < n) :
    (List.ofFn f).getD j 0 = f ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

private theorem check_complete {w : List ℕ} {A : List (ℕ × ℕ)} {K : ℕ}
    (hw : WellFormed ((w, A, K) : Inst)) {σ : Fin 2 → Fin w.length → ℕ}
    (hσ : IsUnitOpenShopSchedule 2 w.length A σ)
    (hnw : ∀ j, σ 0 j + 1 = σ 1 j ∨ σ 1 j + 1 = σ 0 j)
    (hcost : (Finset.univ.filter fun j : Fin w.length =>
      w.get j < max (σ 0 j) (σ 1 j) + 1).card ≤ K) :
    check (w, A, K) (certOf w A K σ) = true := by
  have hne : ∀ j, σ 0 j ≠ σ 1 j :=
    fun j h => absurd (hσ.2.1 j h) (by decide)
  have hsumle : ∑ j, lf w σ j ≤ K :=
    le_trans (le_of_eq (Finset.card_filter _ _).symm) hcost
  simp only [certOf, check, Bool.and_eq_true]
  refine ⟨zipOk_iff.mpr ⟨by simp, fun j _ _ => ?_⟩,
    decide_eq_true (List.nodup_ofFn.mpr (hσ.1 0)), decide_eq_true (List.nodup_ofFn.mpr (hσ.1 1)),
    zipOk_iff.mpr ⟨by simp, fun j _ _ => ?_⟩, zipOk_iff.mpr ⟨by simp, fun j _ _ => ?_⟩,
    zipOk_iff.mpr ⟨by simp, fun j _ _ => ?_⟩, zipOk_iff.mpr ⟨by simp, fun j _ _ => ?_⟩,
    zipOk_iff.mpr ⟨by simp, fun j _ _ => ?_⟩, zipOk_iff.mpr ⟨by simp, fun j _ _ => ?_⟩,
    decide_eq_true ?_, zipOk_iff.mpr ⟨by simp, fun j _ _ => ?_⟩,
    zipOk_iff.mpr ⟨by simp, fun j _ _ => ?_⟩,
    decide_eq_true (List.Nodup.map_on (fun a ha b hb h => hw.2.2.1 a ha b hb h) hw.1),
    decide_eq_true (List.Nodup.map_on (fun a ha b hb h => hw.2.2.2.1 a ha b hb h) hw.1),
    List.all_eq_true.mpr fun a ha => ?_⟩
  · simpa using hne _
  · simp only [List.getElem_ofFn]
    exact dR_ok _ _ (ct_pos σ _)
  · simpa using le_ct0 σ _
  · simpa using le_ct1 σ _
  · simpa using (ct_nw (hnw _)).1
  · simpa using (ct_nw (hnw _)).2
  · simp only [List.getElem_ofFn, List.all_eq_true, decide_eq_true_eq]
    intro e he
    exact List.eq_of_mem_replicate he
  · rw [List.sum_append, List.sum_ofFn]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · simp
  · simp
  · obtain ⟨h₁, h₂⟩ := hw.2.1 a ha
    have hp := hσ.2.2 ⟨a.1, h₁⟩ ⟨a.2, h₂⟩ ha
    simp only [arcOk, ltAll, Bool.and_eq_true, decide_eq_true_eq, ofFn_getD _ h₁,
      ofFn_getD _ h₂]
    refine ⟨h₁, h₂, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> exact hp _ _

/-! ### The certificate is short -/

private theorem size_le_of_le {n N : ℕ} (h : n ≤ N) : n.size ≤ N := by
  have hN : N < 2 ^ N := by
    clear h
    induction N with
    | zero => decide
    | succ N ih => rw [pow_succ]; omega
  exact (Nat.size_le_size h).trans (Nat.size_le.mpr hN)

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem nat_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem list_encode_length_le {α : Type} [BitstringEncoding α] (as : List α) (L : ℕ)
    (h : ∀ a ∈ as, (bitEncode a).length ≤ L) :
    (bitEncode as).length ≤ as.length * (2 * L + 1) := by
  induction as with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode as).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem enc_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α)
    (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem length_certOf_le {x : List Bool} {w : List ℕ} {A : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some ((w, A, K) : Inst)) (hw : WellFormed ((w, A, K) : Inst))
    {σ : Fin 2 → Fin w.length → ℕ} (hb : ∀ k j, σ k j < 3 * w.length) :
    (bitEncode (certOf w A K σ)).length ≤ 200 * (x.length + 1) ^ 3 := by
  obtain ⟨p, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨q, s, rfl, -, hs⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have hn : w.length ≤ (delimit p ++ (delimit q ++ s)).length :=
    Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have hm : A.length ≤ (delimit p ++ (delimit q ++ s)).length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  set N := (delimit p ++ (delimit q ++ s)).length with hN
  have hlen : N = 2 * p.length + 1 + (2 * q.length + 1 + s.length) := by
    simp only [hN, List.length_append, length_delimit]
  have hlf : ∀ j, (bitEncode (lf w σ j)).length ≤ N + 1 := fun j => by
    rw [BinaryNatEncoding.length_bitEncode]
    exact size_le_of_le ((lf_le w σ j).trans (by omega))
  have hK : K.size ≤ N + 1 := by
    have := size_decodeNat_le s
    rw [nat_of_decode hs] at this
    omega
  have hct : ∀ j, ct σ j ≤ 3 * N := fun j => by
    have := ct_le hb j
    omega
  have hS : ∀ k : Fin 2, (bitEncode (List.ofFn (σ k))).length ≤ N * (2 * (3 * N) + 1) := by
    intro k
    have := list_encode_length_le (List.ofFn (σ k)) (3 * N) fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      rw [BinaryNatEncoding.length_bitEncode]
      exact size_le_of_le ((hb k j).le.trans (by omega))
    rw [List.length_ofFn] at this
    exact this.trans (Nat.mul_le_mul_right _ hn)
  have hR : (bitEncode (List.ofFn fun j => List.replicate (ct σ j) (lf w σ j))).length ≤
      N * (2 * (3 * N * (2 * (N + 1) + 1)) + 1) := by
    have := list_encode_length_le (List.ofFn fun j => List.replicate (ct σ j) (lf w σ j))
      (3 * N * (2 * (N + 1) + 1)) fun a ha => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        have hi := list_encode_length_le (List.replicate (ct σ j) (lf w σ j)) (N + 1)
          fun e he => by
            rw [List.eq_of_mem_replicate he]
            exact hlf j
        rw [List.length_replicate] at hi
        exact hi.trans (Nat.mul_le_mul_right _ (hct j))
    rw [List.length_ofFn] at this
    exact this.trans (Nat.mul_le_mul_right _ hn)
  have hP : (bitEncode (List.ofFn fun j => lf w σ j)).length ≤ N * (2 * (N + 1) + 1) := by
    have := list_encode_length_le (List.ofFn fun j => lf w σ j) (N + 1)
      fun a ha => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact hlf j
    rw [List.length_ofFn] at this
    exact this.trans (Nat.mul_le_mul_right _ hn)
  have hF : (bitEncode (A.map Prod.fst)).length ≤ N * (2 * N + 1) := by
    have := list_encode_length_le (A.map Prod.fst) N fun a ha => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      rw [BinaryNatEncoding.length_bitEncode]
      exact size_le_of_le ((hw.2.1 e he).1.le.trans hn)
    rw [List.length_map] at this
    exact this.trans (Nat.mul_le_mul_right _ hm)
  have hG : (bitEncode (A.map Prod.snd)).length ≤ N * (2 * N + 1) := by
    have := list_encode_length_le (A.map Prod.snd) N fun a ha => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      rw [BinaryNatEncoding.length_bitEncode]
      exact size_le_of_le ((hw.2.1 e he).2.le.trans hn)
    rw [List.length_map] at this
    exact this.trans (Nat.mul_le_mul_right _ hm)
  have hsl : (bitEncode (K - ∑ j, lf w σ j)).length ≤ N + 1 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans hK
  have h0 := hS 0
  have h1 := hS 1
  simp only [certOf, enc_pair, List.length_append, length_delimit]
  nlinarith [h0, h1, hR, hP, hF, hG, hsl]

/-! ### Canonical binary payloads -/

private def canonScan : List Bool → List Bool :=
  scan (fun (_ : Option Bool) (b : Bool) => (some b, ([] : List Bool)))
    (fun q => [q != some false]) none

private theorem canonScan_eq (q : Option Bool) (p : List Bool) :
    scan (fun (_ : Option Bool) (b : Bool) => (some b, ([] : List Bool)))
      (fun q => [q != some false]) q p = [(p.getLast?.or q) != some false] := by
  induction p generalizing q with
  | nil => simp [scan]
  | cons b p ih =>
    simp only [scan, ih, List.nil_append]
    cases p with
    | nil => simp
    | cons c p =>
      cases h : (c :: p).getLast? with
      | none => simp at h
      | some z => simp [List.getLast?_cons_cons, h]

/-- A binary payload is canonical: empty or ending with a one bit. -/
private def isCanon (p : List Bool) : Bool := (canonScan p).headD false

private theorem polyIsCanon : IsPolyTime isCanon := polyHead (polyScan _ _ _)

private theorem isCanon_iff (p : List Bool) : isCanon p = true ↔ normalizeNat p = p := by
  unfold isCanon canonScan
  rw [canonScan_eq]
  unfold normalizeNat
  cases h : p.getLast? with
  | none => simp
  | some b => cases b <;> simp

private theorem eq_encode_of_isCanon {p : List Bool} (h : isCanon p = true) :
    p = encodeNat (decodeNat p) := by
  rw [← normalizeNat_eq_encode_decode, (isCanon_iff p).mp h]

private theorem isCanon_encode (n : ℕ) : isCanon (encodeNat n) = true :=
  (isCanon_iff _).mpr (Cslib.Complexity.FramedCNF.normalizeNat_encodeNat n)

/-! ### Sums through the SUBSET-SUM checker -/

private def allTrue : List Bool → List Bool :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [true])) (fun _ => []) ()

private theorem allTrue_eq (p : List Bool) : allTrue p = List.replicate p.length true := by
  unfold allTrue
  induction p with
  | nil => rfl
  | cons b p ih => simp [scan, ih, List.replicate_succ]

/-- `sumEq (encodeSS as t)` tests `as.sum = t`. -/
private def sumEq (s : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck s (allTrue s)

private theorem polySumEq : IsPolyTime sumEq :=
  (polyPair ⟨Turing.idComputableInPolyTime bitEncode⟩ (polyScan _ _ _)).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem pick_replicate (as : List ℕ) (m : ℕ) (h : as.length ≤ m) :
    Cslib.Complexity.Karp.SSVerify.pick as (List.replicate m true) = as := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      simp [Cslib.Complexity.Karp.SSVerify.pick, List.replicate_succ,
        ih m (by simpa using h)]

private theorem sumEq_encodeSS (as : List ℕ) (t : ℕ) :
    sumEq (Cslib.Complexity.Karp.encodeSS as t) = decide (as.sum = t) := by
  have hl : as.length ≤ (Cslib.Complexity.Karp.encodeSS as t).length := by
    have := Cslib.Complexity.Karp.SSVerify.length_le_flatMap as
    simp only [Cslib.Complexity.Karp.encodeSS, List.length_append]
    omega
  have h := Cslib.Complexity.Karp.SSVerify.ssCheck_encode as t
    (List.replicate (Cslib.Complexity.Karp.encodeSS as t).length true)
  rw [pick_replicate _ _ hl] at h
  unfold sumEq
  rw [allTrue_eq]
  by_cases hs : as.sum = t
  · simpa [hs] using h
  · simp only [hs, decide_false]
    cases hc : Cslib.Complexity.Karp.SSVerify.ssCheck (Cslib.Complexity.Karp.encodeSS as t)
      (List.replicate (Cslib.Complexity.Karp.encodeSS as t).length true)
    · rfl
    · exact absurd (h.mp hc) hs

private theorem flatMap_encode (as : List ℕ) :
    (as.flatMap fun a => delimit (encodeNat a)) = bitEncode as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, ih]
    rfl

private theorem sumEq_total (Kr : List Bool) (P : List ℕ) (sl : ℕ) :
    sumEq (delimit (normalizeNat Kr) ++ (bitEncode P ++ delimit (bitEncode sl))) =
      decide ((P ++ [sl]).sum = decodeNat Kr) := by
  rw [← sumEq_encodeSS, Cslib.Complexity.Karp.encodeSS, List.flatMap_append, flatMap_encode,
    normalizeNat_eq_encode_decode]
  simp

/-! ### Loops over encoded lists -/

private theorem blocks_of_decode' {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem allF_encode {α : Type} [BitstringEncoding α]
    (Q : List Bool → List Bool → Bool) (c : List Bool) (as : List α) :
    allF Q c (bitEncode as) = as.all fun a => Q c (bitEncode a) := by
  change allF Q c ((as.map bitEncode).map delimit).flatten = _
  simp only [allF, undelimitBlocks_flatten_delimit, List.all_map]
  rfl

private theorem all2_encode {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (Q : List Bool → List Bool → List Bool → Bool) (c : List Bool) (as : List α)
    (bs : List β) :
    all2 Q c (bitEncode as) (bitEncode bs) =
      (decide (as.length = bs.length) &&
        (as.zip bs).all fun p => Q c (bitEncode p.1) (bitEncode p.2)) := by
  have h := all2_frames Q c (as.map bitEncode) (bs.map bitEncode)
  rw [List.length_map, List.length_map, List.zip_map, List.all_map] at h
  exact h

private theorem cnt_encode (S : List ℕ) :
    countCheck false (bitEncode S) [true, true] = decide S.Nodup := by
  change countCheck false ((S.map bitEncode).map delimit).flatten [true, true] = _
  simp only [countCheck, undelimitBlocks_flatten_delimit]
  have hinj : Function.Injective (bitEncode : ℕ → List Bool) := fun a b h => by
    have := congrArg (bitDecode (α := ℕ)) h
    rwa [bitDecode_bitEncode, bitDecode_bitEncode, Option.some.injEq] at this
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← List.nodup_map_iff hinj]
  generalize S.map bitEncode = L
  rw [List.all_eq_true, List.nodup_iff_count_le_one]
  simp only [List.length_cons, List.length_nil, beq_false, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le]
  constructor
  · intro h a
    by_cases ha : a ∈ L
    · have := h a ha
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro h a _
    have := h a
    omega

private theorem natAt {xs : List Bool} {as : List ℕ} (h : bitDecode xs = some as)
    (j : List Bool) : decodeNat (frameAt j xs) = as.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < as.length
  · rw [nat_of_decode (frameAt_decode h hj), List.getD_eq_getElem _ _ hj]
  · obtain ⟨bs, hb, hf⟩ := blocks_of_decode' h
    have hl := hf.length_eq
    simp only [frameAt, hb]
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem edge_fields {e : List Bool} {ε : ℕ × ℕ} (h : bitDecode e = some ε) :
    decodeNat (firstFrame e) = ε.1 ∧ decodeNat (afterFrame e) = ε.2 := by
  obtain ⟨u, v⟩ := ε
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨nat_of_decode h₁, nat_of_decode h₂⟩

/-! ### The check on raw bit strings -/

private def natEqR (a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)

private def natLtR (a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

private def pNe (_c a b : List Bool) : Bool := !natEqR a b

private def pRepEq (wj e : List Bool) : Bool := natEqR e wj

private def pWR (_c wj r : List Bool) : Bool := allF pRepEq wj r

private def pSR (_c s r : List Bool) : Bool := frameLt s r

private def pNW (_c s r : List Bool) : Bool := !frameLt s (afterFrame (afterFrame r))

private def pDR (_c d r : List Bool) : Bool := !(frameLt d r && allF pRepEq [] r)

private def pFA (_c f a : List Bool) : Bool := natEqR f (firstFrame a)

private def pGA (_c g a : List Bool) : Bool := natEqR g (afterFrame a)

private def ltAllR (u v S0 S1 : List Bool) : Bool :=
  natLtR u (frameAt v S0) && natLtR u (frameAt v S1)

private def arcR (W S0 S1 a : List Bool) : Bool :=
  frameLt (firstFrame a) W && (frameLt (afterFrame a) W &&
    (ltAllR (frameAt (firstFrame a) S0) (afterFrame a) S0 S1 &&
    ltAllR (frameAt (firstFrame a) S1) (afterFrame a) S0 S1))

private def pArc (c a : List Bool) : Bool :=
  arcR (firstFrame c) (firstFrame (afterFrame c)) (afterFrame (afterFrame c)) a

private def cnt (s : List Bool) : Bool := countCheck false s [true, true]

private def xW (x : List Bool) : List Bool := firstFrame x
private def xA (x : List Bool) : List Bool := firstFrame (afterFrame x)
private def xK (x : List Bool) : List Bool := afterFrame (afterFrame x)
private def wS0 (w : List Bool) : List Bool := firstFrame w
private def wS1 (w : List Bool) : List Bool := firstFrame (afterFrame w)
private def wR (w : List Bool) : List Bool := firstFrame (afterFrame (afterFrame w))
private def wP (w : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame w)))
private def wF (w : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))
private def wG (w : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))
private def wSl (w : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))

/-- The check on a raw instance `x` and a raw canonical certificate `w`. -/
private def mainRaw (x w : List Bool) : Bool :=
  all2 pNe [] (wS0 w) (wS1 w) && (cnt (wS0 w) && (cnt (wS1 w) &&
  (all2 pDR [] (xW x) (wR w) && (all2 pSR [] (wS0 w) (wR w) &&
  (all2 pSR [] (wS1 w) (wR w) && (all2 pNW [] (wS0 w) (wR w) &&
  (all2 pNW [] (wS1 w) (wR w) && (all2 pWR [] (wP w) (wR w) &&
  (sumEq (delimit (normalizeNat (xK x)) ++ (wP w ++ delimit (wSl w))) &&
  (all2 pFA [] (wF w) (xA x) && (all2 pGA [] (wG w) (xA x) &&
  (cnt (wF w) && (cnt (wG w) &&
  allF pArc (delimit (xW x) ++ (delimit (wS0 w) ++ wS1 w)) (xA x))))))))))))))

private def pCanon (_c p : List Bool) : Bool := isCanon p

private def canonL (p : List Bool) : Bool := allF pCanon [] p

private def pCanonL (_c r : List Bool) : Bool := canonL r

/-- The numbers of the certificate are written canonically. -/
private def canonRaw (w : List Bool) : Bool :=
  canonL (wS0 w) && (canonL (wS1 w) && (allF pCanonL [] (wR w) &&
    (canonL (wP w) && (canonL (wF w) && (canonL (wG w) && isCanon (wSl w))))))

/-- **The verifier.** The instance and the certificate decode, the certificate is canonical,
and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && ((bitDecode (α := Cert) q.2).isSome &&
    (canonRaw q.2 && mainRaw q.1 q.2))

/-! ### The raw check reads the decoded instance -/

private theorem pNe_eq {xs ys : List Bool} {as bs : List ℕ} (hx : bitDecode xs = some as)
    (hy : bitDecode ys = some bs) :
    all2 pNe [] xs ys = zipOk (fun a b => !decide (a = b)) as bs :=
  all2_decode (Q := fun a b => !decide (a = b)) hx hy fun _ _ _ _ ha hb => by
    simp only [pNe, natEqR, nat_of_decode ha, nat_of_decode hb]

private theorem pWR_eq {xs ys : List Bool} {as : List ℕ} {bs : List (List ℕ)}
    (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs) :
    all2 pWR [] xs ys = zipOk (fun wj rep => rep.all fun e => decide (e = wj)) as bs :=
  all2_decode (Q := fun wj rep => rep.all fun e => decide (e = wj)) hx hy
    fun _ _ a _ ha hb => by
      simp only [pWR]
      exact allF_decode (Q := fun e => decide (e = a)) hb fun _ _ he => by
        simp only [pRepEq, natEqR, nat_of_decode he, nat_of_decode ha]

private theorem pSR_eq {xs ys : List Bool} {as : List ℕ} {bs : List (List ℕ)}
    (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs) :
    all2 pSR [] xs ys = zipOk (fun s rep => decide (s < rep.length)) as bs :=
  all2_decode (Q := fun s rep => decide (s < rep.length)) hx hy fun _ _ _ _ ha hb => by
    simp only [pSR, frameLt_decode hb, nat_of_decode ha]

private theorem afterFrame_two (R : List ℕ) :
    afterFrame (afterFrame (bitEncode R)) = bitEncode (R.drop 2) := by
  match R with
  | [] => rfl
  | [a] =>
    change afterFrame (afterFrame (delimit (bitEncode a) ++ bitEncode ([] : List ℕ))) =
      bitEncode ([] : List ℕ)
    rw [afterFrame_delimit]
    rfl
  | a :: b :: l =>
    change afterFrame (afterFrame (delimit (bitEncode a) ++ (delimit (bitEncode b) ++
      bitEncode l))) = bitEncode l
    rw [afterFrame_delimit, afterFrame_delimit]

private theorem frameLt_enc (j : List Bool) (R : List ℕ) :
    frameLt j (bitEncode R) = decide (decodeNat j < R.length) :=
  frameLt_decode (bitDecode_bitEncode R) j

private theorem decodeNat_enc (s : ℕ) : decodeNat (bitEncode s) = s :=
  nat_of_decode (bitDecode_bitEncode s)

private theorem pNW_eq (S : List ℕ) (R : List (List ℕ)) :
    all2 pNW [] (bitEncode S) (bitEncode R) =
      zipOk (fun s rep => !decide (s < (rep.drop 2).length)) S R := by
  rw [all2_encode]
  simp only [pNW, afterFrame_two, frameLt_enc, decodeNat_enc]
  rfl

private theorem decodeNat_nil : decodeNat [] = 0 := rfl

private theorem pDR_eq {xs ys : List Bool} {as : List ℕ} {bs : List (List ℕ)}
    (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs) :
    all2 pDR [] xs ys =
      zipOk (fun dj rep => !(decide (dj < rep.length) && rep.all fun e => decide (e = 0)))
        as bs :=
  all2_decode (Q := fun dj rep => !(decide (dj < rep.length) && rep.all fun e => decide (e = 0)))
    hx hy fun _ _ _ _ ha hb => by
      simp only [pDR, frameLt_decode hb, nat_of_decode ha]
      rw [allF_decode (Q := fun e => decide (e = 0)) hb fun _ _ he => by
        simp only [pRepEq, natEqR, nat_of_decode he, decodeNat_nil]]

private theorem pFA_eq {xs ys : List Bool} {as : List ℕ} {bs : List (ℕ × ℕ)}
    (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs) :
    all2 pFA [] xs ys = zipOk (fun f a => decide (f = a.1)) as bs :=
  all2_decode (Q := fun f a => decide (f = a.1)) hx hy fun _ _ _ _ ha hb => by
    simp only [pFA, natEqR, nat_of_decode ha, (edge_fields hb).1]

private theorem pGA_eq {xs ys : List Bool} {as : List ℕ} {bs : List (ℕ × ℕ)}
    (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs) :
    all2 pGA [] xs ys = zipOk (fun g a => decide (g = a.2)) as bs :=
  all2_decode (Q := fun g a => decide (g = a.2)) hx hy fun _ _ _ _ ha hb => by
    simp only [pGA, natEqR, nat_of_decode ha, (edge_fields hb).2]

private theorem pArc_eq {Wr S0r S1r Ar : List Bool} {w S0 S1 : List ℕ}
    {A : List (ℕ × ℕ)} (hW : bitDecode Wr = some w) (h0 : bitDecode S0r = some S0)
    (h1 : bitDecode S1r = some S1) (hA : bitDecode Ar = some A) :
    allF pArc (delimit Wr ++ (delimit S0r ++ S1r)) Ar = A.all (arcOk w.length S0 S1) :=
  allF_decode (Q := arcOk w.length S0 S1) hA fun _ _ ha => by
    obtain ⟨ha₁, ha₂⟩ := edge_fields ha
    simp only [pArc, arcR, ltAllR, natLtR, firstFrame_delimit, afterFrame_delimit,
      frameLt_decode hW, natAt h0, natAt h1, ha₁, ha₂, arcOk, ltAll]

private theorem mainRaw_eq {x : List Bool} {w : List ℕ} {A : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some ((w, A, K) : Inst)) (S0 S1 : List ℕ) (R : List (List ℕ))
    (P F G : List ℕ) (sl : ℕ) :
    mainRaw x (bitEncode ((S0, S1, R, P, F, G, sl) : Cert)) =
      check (w, A, K) (S0, S1, R, P, F, G, sl) := by
  obtain ⟨hW, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA, hK⟩ := decode_pair_fields hx₁
  have d0 := bitDecode_bitEncode S0
  have d1 := bitDecode_bitEncode S1
  have dR := bitDecode_bitEncode R
  have dP := bitDecode_bitEncode P
  have dF := bitDecode_bitEncode F
  have dG := bitDecode_bitEncode G
  simp only [mainRaw, check, xW, xA, xK, wS0, wS1, wR, wP, wF, wG, wSl, enc_pair,
    firstFrame_delimit, afterFrame_delimit, cnt, cnt_encode, pNe_eq d0 d1, pDR_eq hW dR,
    pSR_eq d0 dR, pSR_eq d1 dR, pNW_eq, pWR_eq dP dR, sumEq_total, nat_of_decode hK,
    pFA_eq dF hA, pGA_eq dG hA, pArc_eq hW d0 d1 hA]

/-! ### Canonical certificates -/

private theorem canon_list {α : Type} [BitstringEncoding α]
    {Q : List Bool → List Bool → Bool}
    (hQ : ∀ p a, bitDecode (α := α) p = some a → Q [] p = true → p = bitEncode a)
    {x : List Bool} {as : List α} (h : bitDecode (α := List α) x = some as)
    (hc : allF Q [] x = true) : x = bitEncode as := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode' h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  simp only [allF, hb, List.all_eq_true] at hc
  change _ = ((as.map bitEncode).map delimit).flatten
  have hbs : bs = as.map bitEncode := by
    clear h hb
    induction hf with
    | nil => rfl
    | cons hba _ ih =>
      rw [List.map_cons, hQ _ _ hba (hc _ (by simp)), ih fun b hb => hc b (by simp [hb])]
  rw [hbs]

private theorem canon_nat {p : List Bool} {a : ℕ} (h : bitDecode (α := ℕ) p = some a)
    (hc : isCanon p = true) : p = bitEncode a := by
  rw [eq_encode_of_isCanon hc, nat_of_decode h]
  rfl

private theorem canon_natList {x : List Bool} {as : List ℕ} (h : bitDecode x = some as)
    (hc : canonL x = true) : x = bitEncode as :=
  canon_list (fun _ _ hp hq => canon_nat hp hq) h hc

private theorem canon_rows {x : List Bool} {as : List (List ℕ)} (h : bitDecode x = some as)
    (hc : allF pCanonL [] x = true) : x = bitEncode as :=
  canon_list (fun _ _ hp hq => canon_natList hp hq) h hc

private theorem pair_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x : List Bool} {a : α} {b : β} (h : bitDecode x = some (a, b))
    (h₁ : firstFrame x = bitEncode a) (h₂ : afterFrame x = bitEncode b) :
    x = bitEncode (a, b) := by
  obtain ⟨p, r, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  rw [firstFrame_delimit] at h₁
  rw [afterFrame_delimit] at h₂
  rw [h₁, h₂]
  rfl

private theorem canonRaw_sound {w : List Bool} {c : Cert} (hw : bitDecode w = some c)
    (hc : canonRaw w = true) : w = bitEncode c := by
  obtain ⟨S0, S1, R, P, F, G, sl⟩ := c
  simp only [canonRaw, Bool.and_eq_true] at hc
  obtain ⟨c0, c1, cR, cP, cF, cG, cs⟩ := hc
  obtain ⟨e0, w₁⟩ := decode_pair_fields hw
  obtain ⟨e1, w₂⟩ := decode_pair_fields w₁
  obtain ⟨eR, w₃⟩ := decode_pair_fields w₂
  obtain ⟨eP, w₄⟩ := decode_pair_fields w₃
  obtain ⟨eF, w₅⟩ := decode_pair_fields w₄
  obtain ⟨eG, es⟩ := decode_pair_fields w₅
  exact pair_eq hw (canon_natList e0 c0) (pair_eq w₁ (canon_natList e1 c1)
    (pair_eq w₂ (canon_rows eR cR) (pair_eq w₃ (canon_natList eP cP)
    (pair_eq w₄ (canon_natList eF cF) (pair_eq w₅ (canon_natList eG cG) (canon_nat es cs))))))

private theorem canonL_encode (S : List ℕ) : canonL (bitEncode S) = true := by
  rw [canonL, allF_encode, List.all_eq_true]
  intro a _
  exact isCanon_encode a

private theorem canonRaw_encode (c : Cert) : canonRaw (bitEncode c) = true := by
  obtain ⟨S0, S1, R, P, F, G, sl⟩ := c
  simp only [canonRaw, wS0, wS1, wR, wP, wF, wG, wSl, enc_pair, firstFrame_delimit,
    afterFrame_delimit, canonL_encode, Bool.true_and, allF_encode, Bool.and_eq_true,
    List.all_eq_true]
  exact ⟨fun r _ => canonL_encode r, isCanon_encode sl⟩

/-! ### The verifier is polynomial-time -/

private theorem polyAnd {f g : List Bool → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => f s && g s :=
  combine (· && ·) hf hg

private theorem polyNatEqR {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => natEqR (a s) (b s) := polyNatEq ha hb

private theorem polyNatLtR {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => natLtR (a s) (b s) := polyNatLt ha hb

private theorem poly_pNe : IsPolyTime fun s => pNe (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) :=
  polyNotB (polyNatEqR (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame))

private theorem poly_pRepEq : IsPolyTime fun s => pRepEq (firstFrame s) (afterFrame s) :=
  polyNatEqR polyAfterFrame polyFirstFrame

private theorem poly_pWR : IsPolyTime fun s => pWR (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) :=
  polyAllF poly_pRepEq (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)

private theorem poly_pSR : IsPolyTime fun s => pSR (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) :=
  polyFrameLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)

private theorem poly_pNW : IsPolyTime fun s => pNW (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) :=
  polyNotB (polyFrameLt (polyAfterFrame.comp polyFirstFrame)
    (((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame))

private theorem poly_pDR : IsPolyTime fun s => pDR (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) :=
  polyNotB (combine (· && ·)
    (polyFrameLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (polyAllF poly_pRepEq (polyConst []) (polyAfterFrame.comp polyAfterFrame)))

private theorem poly_pFA : IsPolyTime fun s => pFA (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) :=
  polyNatEqR (polyAfterFrame.comp polyFirstFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)

private theorem poly_pGA : IsPolyTime fun s => pGA (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) :=
  polyNatEqR (polyAfterFrame.comp polyFirstFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem polyLtAllR {u v S0 S1 : List Bool → List Bool} (hu : IsPolyTime u)
    (hv : IsPolyTime v) (h0 : IsPolyTime S0) (h1 : IsPolyTime S1) :
    IsPolyTime fun s => ltAllR (u s) (v s) (S0 s) (S1 s) :=
  polyAnd (polyNatLtR hu (polyFrameAt hv h0)) (polyNatLtR hu (polyFrameAt hv h1))

private theorem polyArcR {W S0 S1 a : List Bool → List Bool} (hW : IsPolyTime W)
    (h0 : IsPolyTime S0) (h1 : IsPolyTime S1) (ha : IsPolyTime a) :
    IsPolyTime fun s => arcR (W s) (S0 s) (S1 s) (a s) := by
  have hf := ha.comp polyFirstFrame
  have hg := ha.comp polyAfterFrame
  exact polyAnd (polyFrameLt hf hW) (polyAnd (polyFrameLt hg hW)
    (polyAnd (polyLtAllR (polyFrameAt hf h0) hg h0 h1)
      (polyLtAllR (polyFrameAt hf h1) hg h0 h1)))

private theorem poly_pArc : IsPolyTime fun s => pArc (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyArcR (hF.comp hF) ((hF.comp hA).comp hF) ((hF.comp hA).comp hA) hA

private theorem polyCnt {X : List Bool → List Bool} (hX : IsPolyTime X) :
    IsPolyTime fun s => cnt (X s) :=
  (polyPair hX (polyConst _)).comp (isPolyTime_countCheck false)

private theorem polyMainRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => mainRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hxW := hX.comp hF
  have hxA := (hX.comp hA).comp hF
  have hxK := (hX.comp hA).comp hA
  have h0 := hW.comp hF
  have h1 := (hW.comp hA).comp hF
  have hR := ((hW.comp hA).comp hA).comp hF
  have hP := (((hW.comp hA).comp hA).comp hA).comp hF
  have hFs := ((((hW.comp hA).comp hA).comp hA).comp hA).comp hF
  have hGs := (((((hW.comp hA).comp hA).comp hA).comp hA).comp hA).comp hF
  have hS := (((((hW.comp hA).comp hA).comp hA).comp hA).comp hA).comp hA
  have hc := polyConst []
  unfold mainRaw xW xA xK wS0 wS1 wR wP wF wG wSl
  exact polyAnd (polyAll2 poly_pNe hc h0 h1) (polyAnd (polyCnt h0) (polyAnd (polyCnt h1)
    (polyAnd (polyAll2 poly_pDR hc hxW hR) (polyAnd (polyAll2 poly_pSR hc h0 hR)
    (polyAnd (polyAll2 poly_pSR hc h1 hR) (polyAnd (polyAll2 poly_pNW hc h0 hR)
    (polyAnd (polyAll2 poly_pNW hc h1 hR) (polyAnd (polyAll2 poly_pWR hc hP hR)
    (polyAnd ((polyPack (hxK.comp hn) (polyAppend hP (hS.comp polyDelimit))).comp polySumEq)
    (polyAnd (polyAll2 poly_pFA hc hFs hxA) (polyAnd (polyAll2 poly_pGA hc hGs hxA)
    (polyAnd (polyCnt hFs) (polyAnd (polyCnt hGs)
    (polyAllF poly_pArc (polyPack hxW (polyPack h0 h1)) hxA))))))))))))))

private theorem poly_pCanon : IsPolyTime fun s => pCanon (firstFrame s) (afterFrame s) :=
  polyAfterFrame.comp polyIsCanon

private theorem polyCanonL {X : List Bool → List Bool} (hX : IsPolyTime X) :
    IsPolyTime fun s => canonL (X s) :=
  polyAllF poly_pCanon (polyConst _) hX

private theorem poly_pCanonL : IsPolyTime fun s => pCanonL (firstFrame s) (afterFrame s) :=
  polyCanonL polyAfterFrame

private theorem polyCanonRaw {W : List Bool → List Bool} (hW : IsPolyTime W) :
    IsPolyTime fun s => canonRaw (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h0 := hW.comp hF
  have h1 := (hW.comp hA).comp hF
  have hR := ((hW.comp hA).comp hA).comp hF
  have hP := (((hW.comp hA).comp hA).comp hA).comp hF
  have hFs := ((((hW.comp hA).comp hA).comp hA).comp hA).comp hF
  have hGs := (((((hW.comp hA).comp hA).comp hA).comp hA).comp hA).comp hF
  have hS := (((((hW.comp hA).comp hA).comp hA).comp hA).comp hA).comp hA
  unfold canonRaw wS0 wS1 wR wP wF wG wSl
  exact polyAnd (polyCanonL h0) (polyAnd (polyCanonL h1)
    (polyAnd (polyAllF poly_pCanonL (polyConst _) hR) (polyAnd (polyCanonL hP)
    (polyAnd (polyCanonL hFs) (polyAnd (polyCanonL hGs) (hS.comp polyIsCanon))))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable Inst :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hl := polyDecodable_list polyDecodable_nat
  have hcert : PolyDecodable Cert :=
    polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod (polyDecodable_list hl)
      (polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod hl polyDecodable_nat)))))
  have h := polyAnd (hinst _ hX) (polyAnd (hcert _ hW)
    (polyAnd (polyCanonRaw hW) (polyMainRaw hX hW)))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

end Helpers

/-- **NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|ΣU_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem o2UnitChainsNoWaitLateJobs_mem_NP :
    o2UnitChainsNoWaitLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode (α := Inst) x with
  | none =>
    simp [o2UnitChainsNoWaitLateJobsDec, hx, verify]
  | some i =>
    obtain ⟨w, A, K⟩ := i
    simp only [o2UnitChainsNoWaitLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hσ, hnw, hcost⟩
      obtain ⟨τ, hτ, hτnw, hb, hle⟩ := compress_schedule hσ hnw
      have hcost' : (Finset.univ.filter fun j : Fin w.length =>
          w.get j < max (τ 0 j) (τ 1 j) + 1).card ≤ K := by
        refine le_trans (Finset.card_le_card fun j hj => ?_) hcost
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hj (Nat.add_le_add_right (max_le_max (hle 0 j) (hle 1 j)) 1)
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode (certOf w A K τ), ?_, ?_⟩
      · simpa using length_certOf_le hx hw hb
      · have hc := check_complete hw hτ hτnw hcost'
        generalize certOf w A K τ = c at hc ⊢
        obtain ⟨S0, S1, R, P, F, G, sl⟩ := c
        simp only [verify, hx, Option.isSome_some,
          MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, canonRaw_encode, mainRaw_eq hx,
          hc, Bool.true_and]
    · rintro ⟨c, -, hv⟩
      cases hc : MetaMathlibExt.BitstringEncoding.bitDecode (α := Cert) c with
      | none => simp [verify, hc] at hv
      | some C =>
        simp only [verify, hx, hc, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
        obtain ⟨hcan, hm⟩ := hv
        obtain rfl := canonRaw_sound hc hcan
        obtain ⟨S0, S1, R, P, F, G, sl⟩ := C
        rw [mainRaw_eq hx] at hm
        exact check_sound hm

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitLateJobs
