/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimesDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

/-!
# SAT reduces to sequencing with deadlines and set-up times

We pass through SUBSET-SUM and PARTITION. For positive weights of total `2b`, compiler `i`
has set-up time `wᵢ` and two jobs of length `wᵢ`. An initial unit job forces the first set-up.
The early jobs must finish by `D = 1 + 5b`; the separator of length `D` must finish by `2D`.
Bringing a second job before the separator costs its weight in the first window but saves
that much set-up time overall. The two deadlines force these savings to be exactly `b`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes

open BitstringEncoding ComplexityTheory Computability Cslib.Complexity

private abbrev Job (n : ℕ) := Option (Option (Fin n ⊕ Fin n))
private abbrev early {n : ℕ} (i : Fin n) : Job n := some (some (.inl i))
private abbrev late {n : ℕ} (i : Fin n) : Job n := some (some (.inr i))
private abbrev bar {n : ℕ} : Job n := some none
private abbrev due (b : ℕ) := 1 + 5 * b
private abbrev horizon (b : ℕ) := 2 * due b + 2 * b

private def rows (ws : List ℕ) (d k : ℕ) :=
  List.ofFn fun i : Fin ws.length => (ws.get i, d, i.val + k)

private def gadget (ws : List ℕ) (b : ℕ) : SequencingWithDeadlinesAndSetUpTimesInstance :=
  (0 :: ws, (1, 1, 0) :: (due b, 2 * due b, 0) ::
    (rows ws (due b) 1 ++ rows ws (horizon b) 1))

private def idx (ws : List ℕ) (b : ℕ) : Job ws.length ≃ Task (gadget ws b) :=
  (Equiv.optionCongr ((Equiv.optionCongr finSumFinEquiv).trans (finSuccEquiv _).symm)).trans
    ((finSuccEquiv _).symm.trans (finCongr (by simp [gadget, rows])))

private def data (ws : List ℕ) (b : ℕ) : Job ws.length → ℕ × ℕ × ℕ
  | none => (1, 1, 0)
  | some none => (due b, 2 * due b, 0)
  | some (some (.inl i)) => (ws.get i, due b, i.val + 1)
  | some (some (.inr i)) => (ws.get i, horizon b, i.val + 1)

private theorem get_idx (ws : List ℕ) (b : ℕ) (j : Job ws.length) :
    (gadget ws b).2.get (idx ws b j) = data ws b j := by
  rcases j with _ | (_ | (i | i))
  · rfl
  · rfl
  · change (rows ws (due b) 1 ++ rows ws (horizon b) 1)[i.val]'(by simp [rows]; omega) = _
    rw [List.getElem_append_left (by simp [rows])]
    simp [rows, data]
  · change (rows ws (due b) 1 ++ rows ws (horizon b) 1)[ws.length + i.val]'(by
      simp [rows]) = _
    rw [List.getElem_append_right (by simp [rows])]
    simp [rows, data]

variable {ws : List ℕ} {b : ℕ}

private theorem formed (hp : ∀ i : Fin ws.length, 0 < ws.get i) (b : ℕ) :
    WellFormed (gadget ws b) := by
  intro x hx
  obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := (idx ws b).surjective t
  rw [get_idx]
  rcases j with _ | (_ | (i | i))
  · simp [gadget, data]
  · simp [gadget, data, due]
  all_goals
    have h : 0 < ws[i.val] := hp i
    simp [gadget, data, horizon, due, h]

private abbrev len (ws : List ℕ) (b : ℕ) (j : Job ws.length) := (data ws b j).1
private abbrev ddl (ws : List ℕ) (b : ℕ) (j : Job ws.length) := (data ws b j).2.1
private abbrev key (ws : List ℕ) (b : ℕ) (j : Job ws.length) := (data ws b j).2.2
private abbrev fee (ws : List ℕ) (b : ℕ) (j : Job ws.length) :=
  (0 :: ws).getD (key ws b j) 0

private theorem len_pos (hp : ∀ i : Fin ws.length, 0 < ws.get i) (b : ℕ) (j : Job ws.length) :
    0 < len ws b j := by
  rcases j with _ | (_ | (i | i)) <;> simp only [len, data, due] <;> first | exact hp i | omega

private def Valid (ws : List ℕ) (b : ℕ) (t : Job ws.length → ℕ) : Prop :=
  Function.Injective t ∧
  (∀ i j, t i < t j → t i + len ws b i ≤ t j) ∧
  (∀ i, t i + len ws b i ≤ ddl ws b i) ∧
  ∀ i j, t i < t j → (∀ k, ¬ (t i < t k ∧ t k < t j)) → key ws b i ≠ key ws b j →
    t i + len ws b i + fee ws b j ≤ t j

private theorem feasible_iff (ws : List ℕ) (b : ℕ) :
    SequencingWithDeadlinesAndSetUpTimesFeasible (gadget ws b) ↔ ∃ t, Valid ws b t := by
  let e := idx ws b
  constructor
  · rintro ⟨s, ⟨hi, hl⟩, hd, hf⟩
    refine ⟨s ∘ e, hi.comp e.injective, fun i j h => ?_, fun i => ?_, fun i j h hn hk => ?_⟩
    · simpa only [taskLength, e, get_idx] using! hl (e j) (e i) h
    · simpa only [taskLength, deadline, e, get_idx] using! hd (e i)
    · have hk' : compiler (gadget ws b) (e i) ≠ compiler (gadget ws b) (e j) := by
        simpa only [compiler, e, get_idx] using! hk
      have hh := hf (e i) (e j) h (by intro k; obtain ⟨a, rfl⟩ := e.surjective k; exact hn a) hk'
      simpa only [taskLength, compiler, setUpTime, e, get_idx] using! hh
  · rintro ⟨t, hi, hl, hd, hf⟩
    refine ⟨t ∘ e.symm, ⟨hi.comp e.symm.injective, ?_⟩, ?_, ?_⟩
    · intro i j
      obtain ⟨a, rfl⟩ := e.surjective i
      obtain ⟨c, rfl⟩ := e.surjective j
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, taskLength, e, get_idx] using! hl c a
    · intro i
      obtain ⟨a, rfl⟩ := e.surjective i
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, taskLength, deadline, e, get_idx]
        using hd a
    · intro i j
      obtain ⟨a, rfl⟩ := e.surjective i
      obtain ⟨c, rfl⟩ := e.surjective j
      simp only [Function.comp_apply, Equiv.symm_apply_apply, taskLength, compiler, setUpTime,
        e, get_idx]
      intro h hn
      exact hf a c h fun k => by simpa [e] using hn (e k)

/-! ### Selecting occurrences and placing consecutive blocks -/

private theorem select (xs : List ℕ) (b : ℕ) :
    (∃ s : List ℕ, s.Sublist xs ∧ s.sum = b) ↔
      ∃ p : Fin xs.length → Bool, (∑ i, if p i then xs.get i else 0) = b := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases List.sublist_cons_iff.mp hs with h | ⟨r, rfl, h⟩
      · obtain ⟨p, hp⟩ := (ih s.sum).mp ⟨s, h, rfl⟩
        refine ⟨Fin.cons false p, ?_⟩
        erw [Fin.sum_univ_succ (n := xs.length)]; simpa using hp
      · obtain ⟨p, hp⟩ := (ih r.sum).mp ⟨r, h, rfl⟩
        refine ⟨Fin.cons true p, ?_⟩
        erw [Fin.sum_univ_succ (n := xs.length)]; simpa using hp
    · rintro ⟨p, rfl⟩
      erw [Fin.sum_univ_succ (n := xs.length)]
      obtain ⟨s, hs, he⟩ := (ih _).mpr ⟨fun i => p i.succ, rfl⟩
      by_cases h : p 0
      · exact ⟨x :: s, hs.cons_cons x, by simp [h, he]⟩
      · exact ⟨s, hs.cons x, by simp [h, he]⟩

private def prior {n : ℕ} (f : Fin n → ℕ) (i : Fin n) := ∑ j ∈ Finset.Iio i, f j

private theorem prior_le {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    prior f i + f i ≤ ∑ j, f j := by
  rw [add_comm, prior, ← Finset.sum_insert (by simp : i ∉ Finset.Iio i)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem prior_mono {n : ℕ} (f : Fin n → ℕ) {i j : Fin n} (h : i < j) :
    prior f i + f i ≤ prior f j := by
  rw [add_comm, prior, ← Finset.sum_insert (by simp : i ∉ Finset.Iio i)]
  exact Finset.sum_le_sum_of_subset (Finset.insert_subset (Finset.mem_Iio.mpr h)
    (Finset.Iio_subset_Iio h.le))

private theorem total_get (ws : List ℕ) : ∑ i, ws.get i = ws.sum := Fin.sum_univ_getElem ws

private def plan (ws : List ℕ) (b : ℕ) (p : Fin ws.length → Bool)
    (u v : Fin ws.length → ℕ) : Job ws.length → ℕ
  | none => 0
  | some none => due b
  | some (some (.inl i)) => u i + ws.get i
  | some (some (.inr i)) => if p i then u i + 2 * ws.get i else v i + ws.get i

private theorem place (hp : ∀ i : Fin ws.length, 0 < ws.get i) (p : Fin ws.length → Bool)
    (u v : Fin ws.length → ℕ)
    (hu : ∀ i, 1 ≤ u i ∧ u i + 2 * ws.get i + (if p i then ws.get i else 0) ≤ due b)
    (hv : ∀ i, 2 * due b ≤ v i ∧ (¬p i → v i + 2 * ws.get i ≤ horizon b))
    (hu' : ∀ i j, i < j → u i + 2 * ws.get i + (if p i then ws.get i else 0) ≤ u j)
    (hv' : ∀ i j, i < j → ¬p i → v i + 2 * ws.get i ≤ v j) :
    Valid ws b (plan ws b p u v) := by
  let t := plan ws b p u v
  let before (x y : Job ws.length) := t x + len ws b x +
    (if key ws b x = key ws b y then 0 else fee ws b y) ≤ t y
  have sep : ∀ x y, x ≠ y → before x y ∨ before y x := by
    rintro (_ | (_ | (i | i))) (_ | (_ | (j | j))) h
    all_goals try exact (h rfl).elim
    all_goals try have ui := hu i; have vi := hv i
    all_goals try have uj := hu j; have vj := hv j
    all_goals try have uij := hu' i j; have uji := hu' j i; have vij := hv' i j; have vji := hv' j i
    all_goals
      simp only [before, t, plan, fee, len, key, data, List.getD_cons_zero, List.getD_cons_succ,
        List.getD_eq_getElem _ _ (Fin.isLt _), List.get_eq_getElem, Nat.add_right_cancel_iff,
        Fin.val_inj, Nat.succ_ne_zero, Ne.symm (Nat.succ_ne_zero _), ↓reduceIte] at *
    all_goals try omega
    all_goals try by_cases hi : p i <;>
      simp only [hi, ↓reduceIte, Bool.false_eq_true, not_false_eq_true, true_implies,
        not_true_eq_false, false_implies] at *
    all_goals try by_cases hj : p j <;>
      simp only [hj, ↓reduceIte, Bool.false_eq_true, not_false_eq_true, true_implies,
        not_true_eq_false, false_implies] at *
    all_goals try omega
    all_goals rcases lt_trichotomy i j with hij | rfl | hij
    all_goals try exact (h rfl).elim
    all_goals try simp only [↓reduceIte]; omega
    all_goals simp only [hij.ne, hij.ne', ↓reduceIte]
    all_goals first | (have := uij hij; have := vij hij; omega) |
      (have := uji hij; have := vji hij; omega)
  have lt {x y} (h : before x y) : t x < t y := by
    have := len_pos hp b x
    unfold before at h
    omega
  have ord {x y} (h : t x < t y) : before x y := by
    rcases sep x y (fun e => h.ne (congrArg t e)) with h' | h'
    · exact h'
    · exact (h.asymm (lt h')).elim
  refine ⟨?_, fun x y h => le_trans (Nat.le_add_right _ _) (ord h), ?_, ?_⟩
  · intro x y h
    by_contra ne
    exact (sep x y ne).elim (fun a => (lt a).ne h) (fun a => (lt a).ne h.symm)
  · rintro (_ | (_ | (i | i)))
    all_goals simp only [plan, len, ddl, data]
    · omega
    · omega
    · have := hu i; omega
    · have h := hu i
      have h' := hv i
      unfold horizon at *
      split
      · omega
      · rename_i hn; have := h'.2 hn; omega
  · intro x y h _ hk
    simpa only [before, ite_eq_right hk] using ord (x := x) (y := y) h

private theorem forward (hp : ∀ i : Fin ws.length, 0 < ws.get i) (hs : ws.sum = 2 * b)
    (h : ∃ s : List ℕ, s.Sublist ws ∧ s.sum = b) : ∃ t, Valid ws b t := by
  obtain ⟨p, he⟩ := (select ws b).mp h
  let f i := 2 * ws.get i + (if p i then ws.get i else 0)
  let g i := if p i then 0 else 2 * ws.get i
  have hf : ∑ i, f i = 5 * b := by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, total_get, hs, he]; omega
  have hg : ∑ i, g i = 2 * b := by
    have aux : (∑ i, g i) + 2 * (∑ i, if p i then ws.get i else 0) = 2 * ∑ i, ws.get i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; simp [g]; split <;> simp
    rw [total_get, he, hs] at aux
    omega
  refine ⟨_, place hp p (fun i => 1 + prior f i) (fun i => 2 * due b + prior g i) ?_ ?_ ?_ ?_⟩
  · intro i
    have h := prior_le f i; rw [hf] at h; unfold f at h ⊢; unfold due; omega
  · intro i
    refine ⟨by omega, fun hi => ?_⟩
    have h := prior_le g i; rw [hg, show g i = 2 * ws.get i from ite_eq_right hi] at h
    unfold horizon; omega
  · intro i j hij
    have h := prior_mono f hij; unfold f at h ⊢; omega
  · intro i j hij hi
    have h := prior_mono g hij; rw [show g i = 2 * ws.get i from ite_eq_right hi] at h; omega

/-! ### Counting the set-ups forced by a schedule -/

-- A set-up charged to a job belongs to the gap immediately before it. Thus the bound
-- holds even for a subset of jobs and without assuming a non-idling schedule.
private theorem capacity {α : Type} {t l c : α → ℕ} (hi : Function.Injective t)
    (hz : ∀ j, c j ≤ t j) (hg : ∀ i j, t i < t j → t i + l i + c j ≤ t j)
    (s : Finset α) (d : ℕ) (hd : ∀ i ∈ s, t i + l i ≤ d) : (∑ i ∈ s, (l i + c i)) ≤ d := by
  classical
  induction s using Finset.strongInductionOn generalizing d with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨j, hj, hm⟩ := s.exists_max_image t hs
    have h := ih (s.erase j) (Finset.erase_ssubset hj) (t j - c j) (by
      intro i h
      obtain ⟨hne, hin⟩ := Finset.mem_erase.mp h
      have := hg i j (lt_of_le_of_ne (hm i hin) (hi.ne hne))
      omega)
    rw [← Finset.sum_erase_add _ _ hj]
    have := hd j hj
    have := hz j
    omega

private def charge (ws : List ℕ) (t : Job ws.length → ℕ) : Job ws.length → ℕ
  | none | some none => 0
  | some (some (.inl i)) => if t (early i) < t (late i) then ws.get i else 0
  | some (some (.inr i)) =>
    if t (late i) < t (early i) ∨ t bar < t (late i) then ws.get i else 0

private theorem bounds (hp : ∀ i : Fin ws.length, 0 < ws.get i) {t : Job ws.length → ℕ}
    (ht : Valid ws b t) :
    (∀ i, t (early i) < t bar) ∧
    (∀ s : Finset (Job ws.length), ∀ d, (∀ i ∈ s, t i + len ws b i ≤ d) →
      (∑ i ∈ s, (len ws b i + charge ws t i)) ≤ d) := by
  obtain ⟨hi, hl, hd, hf⟩ := ht
  have ha : t none = 0 := by have h := hd none; change t none + 1 ≤ 1 at h; omega
  have he (i : Fin ws.length) : t (early i) < t bar := by
    rcases lt_or_gt_of_ne (hi.ne (by simp [early, bar] : early i ≠ bar)) with h | h
    · exact h
    have h₁ := hl _ _ h
    have h₂ := hd (early i)
    change t bar + due b ≤ t (early i) at h₁
    change t (early i) + ws.get i ≤ due b at h₂
    have := hp i
    omega
  have gap (x y : Job ws.length) (h : t x < t y) :
      t x + len ws b x + charge ws t y ≤ t y := by
    let s := Finset.univ.filter fun j => t j < t y
    obtain ⟨z, hz, hm⟩ := s.exists_max_image t ⟨x, by simp [s, h]⟩
    have hy := (Finset.mem_filter.mp hz).2
    have hn : ∀ k, ¬ (t z < t k ∧ t k < t y) := fun k hk =>
      hk.1.not_ge (hm k (by simp [s, hk.2]))
    have hx : t x + len ws b x ≤ t z + len ws b z := by
      rcases (hm x (by simp [s, h])).eq_or_lt with e | lt
      · rw [hi e]
      · exact le_trans (hl _ _ lt) (Nat.le_add_right _ _)
    apply le_trans (Nat.add_le_add_right hx _)
    by_cases hk : key ws b z = key ws b y
    · have hc : charge ws t y = 0 := by
        rcases y with _ | (_ | (i | i))
        · rfl
        · rfl
        all_goals
          rcases z with _ | (_ | (j | j)) <;>
            simp only [key, data, Nat.add_right_cancel_iff, Ne.symm (Nat.succ_ne_zero _)] at hk
          all_goals have he' := he i
          all_goals have hn' := hn bar
          all_goals have eq : j = i := Fin.ext hk
          all_goals subst j
          all_goals simp only [charge, early, late] at *
          all_goals split <;> omega
      rw [hc, Nat.add_zero]; exact hl _ _ hy
    · have hc : charge ws t y ≤ fee ws b y := by
        rcases y with _ | (_ | (i | i)) <;>
          simp [charge, fee, key, data] <;> split <;> simp
      exact le_trans (Nat.add_le_add_left hc _) (hf _ _ hy hn hk)
  refine ⟨he, capacity hi ?_ gap⟩
  intro j
  by_cases hj : j = none
  · subst j; exact Nat.zero_le _
  · have h := gap none j (lt_of_le_of_ne (show t none ≤ t j by rw [ha]; omega) (hi.ne (Ne.symm hj)))
    omega

private theorem backward (hp : ∀ i : Fin ws.length, 0 < ws.get i) (hs : ws.sum = 2 * b)
    {t : Job ws.length → ℕ} (ht : Valid ws b t) : ∃ s : List ℕ, s.Sublist ws ∧ s.sum = b := by
  obtain ⟨he, cap⟩ := bounds hp ht
  obtain ⟨hi, hl, hd, _⟩ := ht
  let p (i : Fin ws.length) := decide (t (late i) < t bar)
  let cost j := len ws b j + charge ws t j
  let saved (i : Fin ws.length) := if p i then ws.get i else 0
  have pair (i : Fin ws.length) :
      cost (early i) + (if p i then cost (late i) else 0) = 2 * ws.get i + saved i ∧
      cost (early i) + cost (late i) + saved i = 4 * ws.get i := by
    have h := he i
    have h₁ := hi.ne (by simp [early, late] : early i ≠ late i)
    have h₂ := hi.ne (by simp [late, bar] : late i ≠ bar)
    simp only [cost, saved, p, decide_eq_true_eq, early, late, len, data, charge] at *
    split_ifs <;> omega
  have hd' := hd bar
  change t bar + due b ≤ 2 * due b at hd'
  have small := cap (Finset.univ.filter fun j => t j < t bar) (due b) (by
    intro j hj
    have := hl j bar (Finset.mem_filter.mp hj).2
    omega)
  have big := cap Finset.univ (horizon b) (by
    intro j _
    apply le_trans (hd j)
    rcases j with _ | (_ | (i | i)) <;> simp only [ddl, data, due, horizon] <;> omega)
  have h0 : t none < t bar := by
    have h := hd none
    change t none + 1 ≤ 1 at h
    have := hi.ne (by simp [bar] : (none : Job ws.length) ≠ bar)
    omega
  change (∑ j ∈ Finset.univ.filter fun j => t j < t bar, cost j) ≤ due b at small
  change (∑ j, cost j) ≤ horizon b at big
  rw [Finset.sum_filter, Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type] at small
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type] at big
  have h₁ := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (pair i).1)
  have h₂ := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (pair i).2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, total_get, hs] at h₁ h₂
  simp only [p, decide_eq_true_eq] at h₁
  simp only [h0, show cost none = 1 from rfl, lt_self_iff_false, he, ↓reduceIte,
    ← show bar = (some none : Job ws.length) from rfl, early, late] at small h₁ h₂ big
  have hc : cost bar = due b := rfl
  refine (select ws b).mpr ⟨p, ?_⟩
  change (∑ i, saved i) = b
  unfold horizon due at *
  omega

/-! ### Emitting the indexed rows in polynomial time

An iteration stores a reserve, the common deadline, the unprocessed weights, a unary
compiler number, the output so far and a clock word. When appending a row would grow the
state too much, we grow the reserve by one bit instead. A successful step clears the
reserve. Thus even on arbitrary strings the step has constant additive growth.
-/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)

private theorem polySelf : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def frame (a d j : Bits) := delimit (delimit a ++ (delimit d ++ j))

private theorem polyFrame {a d j : Bits → Bits} (ha : IsPolyTime a) (hd : IsPolyTime d)
    (hj : IsPolyTime j) : IsPolyTime (fun x => frame (a x) (d x) (j x)) :=
  (polyPack ha (polyPack hd hj)).comp polyDelimit

private def state (reserve d xs i acc clock : Bits) :=
  delimit reserve ++ (delimit d ++ (delimit xs ++ (delimit i ++ (delimit acc ++ clock))))

private def rest (s : Bits) := firstFrame (afterFrame (afterFrame s))
private def counter (s : Bits) := firstFrame (afterFrame (afterFrame (afterFrame s)))
private def tailState (s : Bits) := afterFrame (afterFrame (afterFrame (afterFrame s)))

private def advance (s : Bits) :=
  let d := firstFrame (afterFrame s)
  let row := frame (firstFrame (rest s)) d (encodeNat (counter s).length)
  state [] d (afterFrame (rest s)) (false :: counter s)
    (firstFrame (tailState s) ++ row) (afterFrame (tailState s))

private def step (s : Bits) : Bits :=
  if (rest s).isEmpty then s
  else if decide ((advance s).length ≤ (s ++ [false, false]).length) then advance s
  else [true, false] ++ s

private theorem polyAdvance : IsPolyTime advance := by
  have ha := polyAfterFrame
  have hf := polyFirstFrame
  have hx : IsPolyTime rest := (ha.comp ha).comp hf
  have hi : IsPolyTime counter := ((ha.comp ha).comp ha).comp hf
  have ht : IsPolyTime tailState := ((ha.comp ha).comp ha).comp ha
  have hj : IsPolyTime (fun s => encodeNat (counter s).length) := by
    -- Count the unary marks by summing a list of ones with the PARTITION machine.
    have ones : IsPolyTime (fun x : Bits => bitEncode (List.replicate x.length (1 : ℕ))) := by
      convert polyScan (fun (_ : Unit) _ => ((), delimit (encodeNat 1))) (fun _ => []) ()
        using 2 with x
      induction x with
      | nil => rfl
      | cons a x ih =>
        rw [List.length_cons, List.replicate_succ, scan, ← ih]
        rfl
    convert ((hi.comp ones).comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp hf
      using 2 with s
    simp only [Function.comp_apply, Partition.reduceToSubsetSum, bitDecode_bitEncode, encodeSS,
      firstFrame_delimit, List.sum_replicate, smul_eq_mul, mul_one]
  have hr := polyFrame (hx.comp hf) (ha.comp hf) hj
  exact polyPack (polyConst []) (polyPack (ha.comp hf) (polyPack (hx.comp ha)
    (polyPack (polyAppend (polyConst [false]) hi) (polyPack (polyAppend (ht.comp hf) hr)
      (ht.comp ha)))))

private theorem polyStep : IsPolyTime step := by
  have hx : IsPolyTime rest := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (hx.comp polyIsEmpty) polySelf (polyIte
    ((polyPair (polyAppend polySelf (polyConst [false, false])) polyAdvance).comp polyLengthLe)
    polyAdvance (polyAppend (polyConst [true, false]) polySelf))

private theorem polyRun : IsPolyTime (fun s : Bits => step^[(bitEncode s).length + 1] s) := by
  apply IsPolyTime.iterate polyStep 6
  intro s
  rw [length_bitEncode_bits, length_bitEncode_bits]
  unfold step
  split_ifs with h h'
  · omega
  · simp at h'; omega
  · simp; omega

private theorem list_cons_bits (a : ℕ) (xs : List ℕ) :
    bitEncode (a :: xs) = delimit (encodeNat a) ++ bitEncode xs := rfl

private theorem advance_state (r d i acc c : Bits) (a : ℕ) (ws : List ℕ) :
    advance (state r d (bitEncode (a :: ws)) i acc c) =
      state [] d (bitEncode ws) (false :: i)
        (acc ++ frame (encodeNat a) d (encodeNat i.length)) c := by
  simp only [advance, state, rest, counter, tailState, firstFrame_delimit, afterFrame_delimit,
    list_cons_bits]

private theorem run_one (d i acc c : Bits) (a : ℕ) (ws : List ℕ) (m : ℕ) (r : Bits)
    (hm : (frame (encodeNat a) d (encodeNat i.length)).length ≤ r.length + m) :
    ∃ k ≤ m + 1, step^[k] (state r d (bitEncode (a :: ws)) i acc c) =
      state [] d (bitEncode ws) (false :: i)
        (acc ++ frame (encodeNat a) d (encodeNat i.length)) c := by
  have hn (u : Bits) : (rest (state u d (bitEncode (a :: ws)) i acc c)).isEmpty = false := by
    simp only [rest, state, afterFrame_delimit, firstFrame_delimit, list_cons_bits]
    cases encodeNat a <;> rfl
  induction m generalizing r with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    simp only [Function.iterate_one, step, hn, Bool.false_eq_true, ↓reduceIte, advance_state,
      decide_eq_true_eq]
    rw [ite_eq_left_iff]
    simp only [state, list_cons_bits, List.length_append, length_delimit, List.length_cons,
      List.length_nil]
    omega
  | succ m ih =>
    by_cases h : (advance (state r d (bitEncode (a :: ws)) i acc c)).length ≤
        (state r d (bitEncode (a :: ws)) i acc c ++ [false, false]).length
    · refine ⟨1, by omega, ?_⟩
      simp only [Function.iterate_one, step, hn, Bool.false_eq_true, ↓reduceIte, h, decide_true]
      exact advance_state _ _ _ _ _ _ _
    · obtain ⟨k, hk, he⟩ := ih (false :: r) (by simp; omega)
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      simp only [step, hn, Bool.false_eq_true, ↓reduceIte, h, decide_false]
      exact he

private theorem run_rows (d : ℕ) (c : Bits) (ws : List ℕ) (i acc : Bits) (n N : ℕ)
    (hN : (encodeNat d).length + (bitEncode ws).length + i.length ≤ N)
    (hn : ws.length * (10 * N + 10) ≤ n) :
    firstFrame (tailState (step^[n] (state [] (encodeNat d) (bitEncode ws) i acc c))) =
      acc ++ bitEncode (rows ws d i.length) := by
  induction ws generalizing i acc n with
  | nil =>
    have h : step (state [] (encodeNat d) [] i acc c) = state [] (encodeNat d) [] i acc c := by
      simp only [step, rest, state, afterFrame_delimit, firstFrame_delimit, List.isEmpty_nil,
        ↓reduceIte]
    rw [show bitEncode ([] : List ℕ) = [] from rfl, Function.iterate_fixed h]
    simp only [tailState, state, afterFrame_delimit, firstFrame_delimit]
    exact (List.append_nil acc).symm
  | cons a ws ih =>
    rw [list_cons_bits, List.length_append, length_delimit] at hN
    obtain ⟨k, hk, he⟩ := run_one (encodeNat d) i acc c a ws (10 * N + 9) [] (by
      have := EmitSS.encodeNat_length_le i.length
      simp only [frame, length_delimit, List.length_append, List.length_nil]; omega)
    rw [List.length_cons, Nat.succ_mul] at hn
    rw [← Nat.sub_add_cancel (show k ≤ n by omega), Function.iterate_add_apply, he,
      ih (false :: i) _ (n - k) (by simp only [List.length_cons]; omega) (by omega)]
    have hr : rows (a :: ws) d i.length = (a, d, i.length) :: rows ws d (false :: i).length := by
      unfold rows
      erw [List.ofFn_succ (n := ws.length)]
      simp [Nat.add_comm, Nat.add_left_comm]
    rw [hr, List.append_assoc]
    rfl

private def start (s : Bits) :=
  state [] (firstFrame s) (afterFrame s) [false] []
    (List.replicate (s.length * (10 * (s.length + 1) + 10)) false)

private def table (s : Bits) :=
  firstFrame (tailState (step^[(bitEncode (start s)).length + 1] (start s)))

private theorem polyTable : IsPolyTime table := by
  have hc : IsPolyTime (fun s : Bits =>
      List.replicate (s.length * (10 * (s.length + 1) + 10)) false) := by
    open Polynomial in
      convert polySize (X * (C 10 * (X + 1) + C 10)) using 2 with s
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_one]
  have hs : IsPolyTime start := polyPack (polyConst []) (polyPack polyFirstFrame
    (polyPack polyAfterFrame (polyPack (polyConst [false]) (polyPack (polyConst []) hc))))
  have ht : IsPolyTime tailState :=
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  exact ((hs.comp polyRun).comp ht).comp polyFirstFrame

private theorem table_eq (d : ℕ) (ws : List ℕ) :
    table (delimit (encodeNat d) ++ bitEncode ws) = bitEncode (rows ws d 1) := by
  have hlen : ws.length ≤ (bitEncode ws).length := by
    induction ws with
    | nil => simp
    | cons a ws ih =>
      rw [list_cons_bits, List.length_append, length_delimit, List.length_cons]
      omega
  let s := delimit (encodeNat d) ++ bitEncode ws
  have hs : s.length = 2 * (encodeNat d).length + 1 + (bitEncode ws).length := by
    simp [s, length_delimit]
  unfold table start
  simp only [firstFrame_delimit, afterFrame_delimit, length_bitEncode_bits]
  refine run_rows d _ ws [false] [] _ (s.length + 1) ?_ ?_
  · simp only [List.length_cons, List.length_nil]; omega
  have hm := Nat.mul_le_mul_right (10 * (s.length + 1) + 10) (show ws.length ≤ s.length by omega)
  simp only [state, List.length_append, List.length_replicate]
  simp only [s, List.length_append] at hm ⊢
  omega

/-! ### From the canonical output of the SUBSET-SUM reduction to the gadget -/

-- The PARTITION membership map already computes the total and doubles every weight.
-- Omit empty payloads so that every emitted job has strictly positive length.
private def positiveWeights := blocks [] (fun b => [true, b])
  (fun z => if z.isSome then [false] else [])

private def positive (xs : List ℕ) := xs.filter (· != 0)

private theorem positive_bits (xs : List ℕ) :
    positiveWeights (bitEncode xs) = bitEncode (positive xs) := by
  induction xs with
  | nil => exact blocks_nil _ _ _
  | cons a xs ih =>
    rw [list_cons_bits]
    unfold positiveWeights at *
    rw [blocks_frame, ih]
    by_cases h : a = 0
    · subst a
      simp [positive, show encodeNat 0 = [] from rfl]
    · have hn := mt Emit3.encodeNat_eq_nil.mp h
      simp [positive, h, hn, list_cons_bits, Emit3.delimit_eq]

private theorem sum_positive (xs : List ℕ) : (positive xs).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = 0 <;> simp [positive, h] at ih ⊢

private theorem chosen_positive (xs : List ℕ) (b : ℕ) :
    (∃ s : List ℕ, s.Sublist (positive xs) ∧ s.sum = b) ↔
      ∃ s : List ℕ, s.Sublist xs ∧ s.sum = b := by
  constructor
  · rintro ⟨s, h, hs⟩; exact ⟨s, h.trans List.filter_sublist, hs⟩
  · rintro ⟨s, h, hs⟩; exact ⟨positive s, h.filter _, (sum_positive s).trans hs⟩

private theorem parts (xs : List ℕ) : Partition.reduceToSubsetSum (bitEncode xs) =
    delimit (encodeNat xs.sum) ++ bitEncode (xs.map (· * 2)) := by
  rw [Partition.reduceToSubsetSum, bitDecode_bitEncode]
  change encodeSS _ _ = _
  unfold encodeSS
  congr 1
  generalize xs.map (· * 2) = ys
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [List.flatMap_cons, list_cons_bits, ih]

private def plus (x y : Bits) := firstFrame (Partition.reduceToSubsetSum (delimit x ++ delimit y))

private theorem plus_eq (x y : ℕ) : plus (encodeNat x) (encodeNat y) = encodeNat (x + y) := by
  have h : delimit (encodeNat x) ++ delimit (encodeNat y) = bitEncode [x, y] := by
    rw [list_cons_bits, list_cons_bits, show bitEncode ([] : List ℕ) = [] from rfl, List.append_nil]
  rw [plus, h, parts, firstFrame_delimit]
  simp

private theorem polyPlus {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => plus (f s) (g s)) :=
  ((polyPack hf (hg.comp polyDelimit)).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame

private def emit (s : Bits) :=
  let x := firstFrame s
  let w := positiveWeights (afterFrame s)
  let two := plus x x
  let d := plus (encodeNat 1) (plus (plus two two) x)
  let dd := plus d d
  let h := plus dd two
  delimit (delimit [] ++ w) ++ (frame (encodeNat 1) (encodeNat 1) [] ++
    (frame d dd [] ++ (table (delimit d ++ w) ++ table (delimit h ++ w))))

private theorem polyTableOf {d w : Bits → Bits} (hd : IsPolyTime d) (hw : IsPolyTime w) :
    IsPolyTime (fun s => table (delimit (d s) ++ w s)) :=
  (polyPack hd hw).comp polyTable

private theorem polyEmit : IsPolyTime emit := by
  have hw : IsPolyTime (fun s => positiveWeights (afterFrame s)) :=
    polyAfterFrame.comp (polyBlocks _ _ _)
  have h₂ := polyPlus polyFirstFrame polyFirstFrame
  have hd := polyPlus (polyConst (encodeNat 1)) (polyPlus (polyPlus h₂ h₂) polyFirstFrame)
  have hdd := polyPlus hd hd
  have hh := polyPlus hdd h₂
  exact polyPack (polyPack (polyConst []) hw) (polyAppend
    (polyConst (frame (encodeNat 1) (encodeNat 1) [])) (polyAppend (polyFrame hd hdd (polyConst []))
      (polyAppend (polyTableOf hd hw) (polyTableOf hh hw))))

private theorem emit_eq (xs : List ℕ) :
    emit (Partition.reduceToSubsetSum (bitEncode xs)) =
      bitEncode (gadget (positive (xs.map (· * 2))) xs.sum) := by
  have hd : 1 + (xs.sum + xs.sum + (xs.sum + xs.sum) + xs.sum) = due xs.sum := by
    unfold due; omega
  simp only [emit, parts, firstFrame_delimit, afterFrame_delimit, positive_bits, plus_eq, hd,
    table_eq]
  rw [← two_mul (due xs.sum), ← two_mul xs.sum]
  have ha (ys zs : List (ℕ × ℕ × ℕ)) : bitEncode (ys ++ zs) = bitEncode ys ++ bitEncode zs := by
    change (((ys ++ zs).map bitEncode).map delimit).flatten =
      (ys.map bitEncode |>.map delimit).flatten ++ (zs.map bitEncode |>.map delimit).flatten
    simp
  rw [← ha]
  rfl

private def reduction (x : Bits) :=
  emit (Partition.reduceToSubsetSum (Partition.reduceFromSubsetSum x))

private theorem correct (x : Bits) : subsetSumDec x = sequencingWithDeadlinesAndSetUpTimesDec
    (reduction x) := by
  obtain ⟨xs, hx⟩ : ∃ xs : List ℕ, Partition.reduceFromSubsetSum x = bitEncode xs := by
    unfold Partition.reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  let ws := positive (xs.map (· * 2))
  have hp (i : Fin ws.length) : 0 < ws.get i := by
    have h := (List.mem_filter.mp (List.get_mem ws i)).2
    exact Nat.pos_of_ne_zero (by simpa using h)
  have hs : ws.sum = 2 * xs.sum := by
    rw [show ws = _ from rfl, sum_positive, Nat.mul_comm]
    simpa using List.sum_map_mul_right xs id 2
  rw [Partition.reduceFromSubsetSum_correct, reduction, hx, emit_eq, Bool.eq_iff_iff,
    Partition.partitionDec_bitEncode, Partition.feasible_iff_doubled_sublist,
    ← chosen_positive, sequencingWithDeadlinesAndSetUpTimesDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, feasible_iff]
  exact ⟨fun h => ⟨formed hp _, forward hp hs h⟩, fun ⟨_, _, ht⟩ => backward hp hs ht⟩

/-- **SAT reduces to SEQUENCING WITH DEADLINES AND SET-UP TIMES.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS6]; Bruno and Downey (1978).
-/
public theorem satDec_polyManyOneRed_sequencingWithDeadlinesAndSetUpTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sequencingWithDeadlinesAndSetUpTimesDec := by
  apply PolyManyOneRed.trans (subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP)
  exact ⟨reduction, (Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyEmit, correct⟩

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes
