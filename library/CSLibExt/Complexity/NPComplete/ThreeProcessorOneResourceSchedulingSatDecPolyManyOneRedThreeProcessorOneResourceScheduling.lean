/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeProcessorOneResourceSchedulingDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# SAT reduces to scheduling on three processors with one resource

The theorem `satDec_polyManyOneRed_threeProcessorOneResourceScheduling` reduces SAT to
three-processor, one-resource scheduling through graph 3-coloring and exact cover.
The cover selects one color per vertex and one missing color per edge. Each edge and its two
endpoints must then use all three colors.

A row of the cover gives a cycle of tasks. Matching the first two task types by the
identity skips the row, and matching them by a cyclic shift selects it. The third task
type supplies the tokens for these matches, with one selected occurrence per column.
The processor limit and total demand force three tasks and a full resource load in
every slot. A polynomial-time emitter writes the resulting binary instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceScheduling

open BitstringEncoding ResourceConstrainedScheduling
open scoped BigOperators

private def scheduleInstance {α : Type} {m : ℕ} (e : α ≃ Fin m)
    (w : α → ℕ) (bound deadline : ℕ) : ResourceConstrainedSchedulingInstance :=
  (3, 1, [bound], List.ofFn fun j => [w (e.symm j)], deadline)

private theorem scheduleInstance_spec {α : Type} [Fintype α]
    {m b n : ℕ} (e : α ≃ Fin m) (w : α → ℕ)
    (hb : 0 < b) (hn : 0 < n) (hw : ∀ a, w a ≤ b) :
    threeProcessorOneResourceSchedulingDec (bitEncode (scheduleInstance e w b n)) = true ↔
      ∃ σ : α → Fin n, (∀ u, (Finset.univ.filter (fun a => σ a = u)).card ≤ 3) ∧
        ∀ u, ∑ a ∈ Finset.univ.filter (fun a => σ a = u), w a ≤ b := by
  classical
  let i := scheduleInstance e w b n
  have hlen : i.2.2.2.1.length = m := List.length_ofFn
  let et : α ≃ Task i := e.trans (finCongr hlen.symm)
  have hreq (a : α) : req i (et a) 0 = w a := by
    change (((List.ofFn fun j => [w (e.symm j)]).getD (e a).val []).getD 0 0) = w a
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  have hproc : i.1 = 3 := rfl
  have hbound : bound i 0 = b := rfl
  have hform : ThreeProcessorOneResourceScheduling.WellFormed i := by
    refine ⟨⟨show 0 < 3 by decide, show 0 < 1 by decide, rfl,
      by simpa [i, scheduleInstance], ?_, hn⟩, rfl, rfl⟩
    intro row hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨rfl, fun k hk => ?_⟩
    have : k = 0 := by change k < 1 at hk; omega
    subst k
    exact hw _
  have hmem (s : Task i → ℕ) (u : ℕ) (a : α) :
      et a ∈ running i s u ↔ s (et a) = u := by
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hmap (s : Task i → ℕ) (u : ℕ) :
      (Finset.univ.filter (fun a => s (et a) = u)).map et.toEmbedding = running i s u := by
    ext t
    obtain ⟨a, rfl⟩ := et.surjective t
    rw [hmem]
    simp
  have hc (s : Task i → ℕ) (u : ℕ) :
      (running i s u).card = (Finset.univ.filter (fun a => s (et a) = u)).card := by
    rw [← hmap, Finset.card_map]
  have hs (s : Task i → ℕ) (u : ℕ) :
      ∑ a ∈ running i s u, req i a 0 =
        ∑ a ∈ Finset.univ.filter (fun a => s (et a) = u), w a := by
    rw [← hmap, Finset.sum_map]
    simp only [Equiv.toEmbedding_apply, hreq]
  simp only [threeProcessorOneResourceSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq]
  change (_ ∧ ResourceConstrainedSchedulingFeasible i) ↔ _
  rw [and_iff_right hform]
  constructor
  · rintro ⟨s, hd, hp, hr⟩
    refine ⟨fun a => ⟨s (et a), Nat.lt_of_succ_le (hd (et a))⟩, fun u => ?_, fun u => ?_⟩
    · simpa only [← Fin.val_inj, ← hc, hproc] using hp u.val
    · simpa only [← Fin.val_inj, ← hs, hbound] using hr u.val 0 Nat.zero_lt_one
  · rintro ⟨σ, hp, hr⟩
    let s (t : Task i) : ℕ := (σ (et.symm t)).val
    have he (a : α) : s (et a) = (σ a).val := by simp [s]
    have hd (t : Task i) : s t < n := (σ (et.symm t)).isLt
    have hout (u : ℕ) (hu : ¬ u < n) : running i s u = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨a, rfl⟩ := et.surjective t
      have := (hmem s u a).mp ht
      have := hd (et a)
      omega
    refine ⟨s, hd, fun u => ?_, fun u k hk => ?_⟩
    · by_cases hu : u < n
      · rw [hc]
        simpa only [he, ← Fin.val_inj, hproc] using hp ⟨u, hu⟩
      · simp [hout u hu]
    · have : k = 0 := by change k < 1 at hk; omega
      subst k
      by_cases hu : u < n
      · rw [hs]
        simpa only [he, ← Fin.val_inj, hbound] using hr ⟨u, hu⟩
      · simp [hout u hu]

private theorem sum_over_slots {α : Type} [Fintype α] {n : ℕ} (σ : α → Fin n) (f : α → ℕ) :
    ∑ u : Fin n, ∑ a ∈ Finset.univ.filter (fun a => σ a = u), f a = ∑ a, f a := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

-- Full slots with a full resource load force a task of each of three types.
private theorem full_slot {α : Type} (s : Finset α)
    (tag : α → Fin 3) (w : α → ℕ) {base b : ℕ}
    (hbase : 0 < base)
    (hlo : ∀ a, base * (2 ^ (tag a).val) ≤ w a)
    (hhi : ∀ a, 3 * w a < 3 * base * (2 ^ (tag a).val) + base)
    (hb : 7 * base ≤ b ∧ b < 8 * base)
    (hcard : s.card = 3) (hsum : ∑ a ∈ s, w a = b) :
    ∀ c : Fin 3, ∃! a, a ∈ s ∧ tag a = c := by
  classical
  obtain ⟨a, d, e, had, hae, hde, rfl⟩ := Finset.card_eq_three.mp hcard
  rw [Finset.sum_insert (by simp [had, hae]), Finset.sum_insert (by simp [hde]),
    Finset.sum_singleton] at hsum
  have ha := hlo a
  have hd := hlo d
  have he := hlo e
  have ha' := hhi a
  have hd' := hhi d
  have he' := hhi e
  have htags : tag a ≠ tag d ∧ tag a ≠ tag e ∧ tag d ≠ tag e := by
    generalize tag a = i at ha ha' ⊢
    generalize tag d = j at hd hd' ⊢
    generalize tag e = k at he he' ⊢
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num at ha hd he ha' hd' he' ⊢ <;> omega
  have cover : ∀ i j k c : Fin 3, i ≠ j → i ≠ k → j ≠ k → i = c ∨ j = c ∨ k = c :=
    by decide
  intro c
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases cover _ _ _ c htags.1 htags.2.1 htags.2.2 with hc | hc | hc
  · refine ⟨a, ⟨Or.inl rfl, hc⟩, ?_⟩
    rintro x ⟨rfl | rfl | rfl, hx⟩
    · rfl
    · exact (htags.1 (hc.trans hx.symm)).elim
    · exact (htags.2.1 (hc.trans hx.symm)).elim
  · refine ⟨d, ⟨Or.inr (Or.inl rfl), hc⟩, ?_⟩
    rintro x ⟨rfl | rfl | rfl, hx⟩
    · exact (htags.1 (hx.trans hc.symm)).elim
    · rfl
    · exact (htags.2.2 (hc.trans hx.symm)).elim
  · refine ⟨e, ⟨Or.inr (Or.inr rfl), hc⟩, ?_⟩
    rintro x ⟨rfl | rfl | rfl, hx⟩
    · exact (htags.2.1 (hx.trans hc.symm)).elim
    · exact (htags.2.2 (hx.trans hc.symm)).elim
    · rfl

private theorem filled_slots {α : Type} [Fintype α] {n : ℕ}
    (σ : α → Fin n) (w : α → ℕ) (b : ℕ)
    (hn : Fintype.card α = n * 3) (ht : (∑ a, w a) = n * b)
    (hp : ∀ u, (Finset.univ.filter (fun a => σ a = u)).card ≤ 3)
    (hr : ∀ u, ∑ a ∈ Finset.univ.filter (fun a => σ a = u), w a ≤ b) :
    (∀ u, (Finset.univ.filter (fun a => σ a = u)).card = 3) ∧
    ∀ u, ∑ a ∈ Finset.univ.filter (fun a => σ a = u), w a = b := by
  have tight (f : Fin n → ℕ) (c : ℕ) (h : ∀ i, f i ≤ c) (hs : (∑ i, f i) = n * c) :
      ∀ i, f i = c := by
    intro i
    by_contra! hi
    have hlt : (∑ i, f i) < ∑ _ : Fin n, c :=
      Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) hi⟩
    simp [hs] at hlt
  constructor
  · apply tight _ _ hp
    simpa using (sum_over_slots σ (fun _ => 1)).trans (by simpa using hn)
  · exact tight _ _ hr ((sum_over_slots σ w).trans ht)

private theorem triple_schedule {J : Type} [Fintype J]
    {n b base : ℕ} (e : J ≃ Fin n) (w : Fin 3 × J → ℕ)
    (hb : 7 * base ≤ b ∧ b < 8 * base)
    (hn : 0 < n) (hbase : 0 < base)
    (hlo : ∀ c j, base * 2 ^ (c : Fin 3).val ≤ w (c, j))
    (hhi : ∀ c j, 3 * w (c, j) < 3 * base * 2 ^ (c : Fin 3).val + base)
    (ht : ∑ t, w t = n * b) :
    threeProcessorOneResourceSchedulingDec (bitEncode (scheduleInstance
        ((Equiv.prodCongr (Equiv.refl _) e).trans finProdFinEquiv) w b n)) = true ↔
      ∃ p q : Equiv.Perm J, ∀ j, w (0, j) + w (1, p j) + w (2, q j) = b := by
  classical
  have hw (t : Fin 3 × J) : w t ≤ b := by
    obtain ⟨c, j⟩ := t
    have h := hhi c j
    fin_cases c <;> norm_num at h ⊢ <;> omega
  rw [scheduleInstance_spec _ _ (by omega) hn hw]
  have hJ : Fintype.card J = n := by simpa using Fintype.card_congr e
  constructor
  · rintro ⟨σ, hp, hr⟩
    have hn' : Fintype.card (Fin 3 × J) = n * 3 := by
      simp [hJ, Nat.mul_comm]
    obtain ⟨hc, hs⟩ := filled_slots σ w b hn' ht hp hr
    have uniq (c : Fin 3) (u : Fin n) : ∃! j, σ (c, j) = u := by
      obtain ⟨a, ⟨ha, hac⟩, hu⟩ := full_slot
        (Finset.univ.filter fun a => σ a = u) Prod.fst w hbase
        (fun a => hlo a.1 a.2) (fun a => hhi a.1 a.2) hb (hc u) (hs u) c
      obtain ⟨d, j⟩ := a
      change d = c at hac
      subst d
      refine ⟨j, by simpa using ha, fun k hk => ?_⟩
      exact congrArg Prod.snd (hu (c, k) ⟨by simpa using hk, rfl⟩)
    let E (c : Fin 3) : J ≃ Fin n := Equiv.ofBijective (fun j => σ (c, j))
      ⟨fun j k h => by
        obtain ⟨l, _, hl⟩ := uniq c (σ (c, j))
        exact (hl j rfl).trans (hl k h.symm).symm,
        fun u => (uniq c u).exists⟩
    let p := (E 0).trans (E 1).symm
    let q := (E 0).trans (E 2).symm
    refine ⟨p, q, fun j => ?_⟩
    have h₁ : σ (1, p j) = σ (0, j) := (E 1).apply_symm_apply _
    have h₂ : σ (2, q j) = σ (0, j) := (E 2).apply_symm_apply _
    have hset : Finset.univ.filter (fun a => σ a = σ (0, j)) =
        {(0, j), (1, p j), (2, q j)} := by
      ext a
      obtain ⟨c, k⟩ := a
      fin_cases c <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;>
        norm_num <;>
        first
        | exact (E 0).injective.eq_iff
        | rw [← h₁]; exact (E 1).injective.eq_iff
        | rw [← h₂]; exact (E 2).injective.eq_iff
    have hh := hs (σ (0, j))
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton] at hh
    simpa [add_assoc] using hh
  · rintro ⟨p, q, h⟩
    let σ : Fin 3 × J → Fin n := fun (c, j) =>
      if c = 0 then e j else if c = 1 then e (p.symm j) else e (q.symm j)
    have hset (j : J) : Finset.univ.filter (fun a => σ a = e j) =
        {(0, j), (1, p j), (2, q j)} := by
      ext a
      obtain ⟨c, k⟩ := a
      fin_cases c <;> simp [σ, Equiv.symm_apply_eq]
    refine ⟨σ, fun u => ?_, fun u => ?_⟩ <;>
      obtain ⟨j, rfl⟩ := e.surjective u
    · rw [hset, Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    · rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton, ← add_assoc, h]

-- Each column has two consecutive positions. The last position closes the cycle.
private abbrev Pos (q : ℕ) := Fin (2 * q + 1)

private abbrev Job (r q : ℕ) := Fin r × Pos q

private inductive Token (q : ℕ)
  | idle
  | wrap
  | digit (j : Fin (2 * q)) (b : Bool)
  deriving DecidableEq

private def bitAt {q : ℕ} (f : Fin q → Bool) (d : ℕ) : Bool :=
  if h : d < q then f ⟨d, h⟩ else false

private def scale (q : ℕ) : ℤ := 8 * (q : ℤ) + 8

private def label (d : ℕ) (b : Bool) : ℤ := 2 * (d : ℤ) + 1 + b.toNat

private def phase {q : ℕ} : Token q → ℤ
  | .idle => 0
  | .wrap => 2 * (q : ℤ)
  | .digit _ _ => -1

private def residue {q : ℕ} : Token q → ℤ
  | .idle | .wrap => 0
  | .digit j b => if j.val % 2 = 0 then -label (j.val / 2) b else label (j.val / 2) b

private def tokenWeight {q : ℕ} (t : Token q) : ℤ := scale q * phase t + residue t

private def marker {q : ℕ} (f : Fin q → Bool) (j : Pos q) : ℤ :=
  if j.val % 2 = 0 then 0 else label (j.val / 2) (bitAt f (j.val / 2))

-- The gap between rows prevents a step from matching tasks in different rows.
private def stamp {r q : ℕ} (a : Job r q) : ℤ :=
  2 * (2 * (q : ℤ) + 1) * a.1.val + a.2.val

private def key {r q : ℕ} (f : Fin r → Fin q → Bool) (a : Job r q) : ℤ :=
  scale q * stamp a + marker (f a.1) a.2

private def nextPos {q : ℕ} (j : Pos q) : Pos q :=
  if h : j.val < 2 * q then ⟨j.val + 1, by omega⟩ else 0

private theorem nextPos_injective (q : ℕ) : Function.Injective (@nextPos q) := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  unfold nextPos at h
  split at h <;> split at h <;> simp only [Fin.ext_iff, Fin.val_zero] at h <;> omega

private theorem nextPos_ne {q : ℕ} (hq : 0 < q) (j : Pos q) : nextPos j ≠ j := by
  intro h
  have hj := j.isLt
  unfold nextPos at h
  split at h <;> simp only [Fin.ext_iff, Fin.val_zero] at h <;> omega

private def takeToken {q : ℕ} (f : Fin q → Bool) (j : Pos q) : Token q :=
  if h : j.val < 2 * q then .digit ⟨j.val, h⟩ (bitAt f (j.val / 2)) else .wrap

private theorem label_bounds {q d : ℕ} (hd : d < q) (b : Bool) :
    0 < label d b ∧ label d b ≤ 2 * (q : ℤ) := by
  cases b <;> simp [label] <;> omega

private theorem marker_bounds {q : ℕ} (f : Fin q → Bool) (j : Pos q) :
    0 ≤ marker f j ∧ marker f j ≤ 2 * (q : ℤ) := by
  have hj := j.isLt
  unfold marker
  split
  · omega
  · have h := label_bounds (show j.val / 2 < q by omega) (bitAt f (j.val / 2))
    omega

private theorem residue_bounds {q : ℕ} (t : Token q) :
    -(2 * (q : ℤ)) ≤ residue t ∧ residue t ≤ 2 * (q : ℤ) := by
  cases t with
  | idle | wrap => simp [residue]
  | digit j b =>
    have hj := j.isLt
    have h := label_bounds (show j.val / 2 < q by omega) b
    by_cases hj' : j.val % 2 = 0 <;> simp only [residue, hj', ite_true, ite_false] <;> omega

private theorem small_residue {M k e : ℤ} (hM : 0 < M) (he : -M < e ∧ e < M)
    (h : M * k + e = 0) : k = 0 := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hle : k ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left hle hM.le
    linarith
  · have hle : 1 ≤ k := by omega
    have := mul_le_mul_of_nonneg_left hle hM.le
    linarith

private theorem tokenWeight_injective {q : ℕ} (hq : 0 < q) :
    Function.Injective (@tokenWeight q) := by
  intro t u h
  have ht := residue_bounds t
  have hu := residue_bounds u
  have hm : 0 < scale q := by unfold scale; omega
  have hphase : phase t = phase u := by
    have hz := small_residue (k := phase t - phase u) hm
      (e := residue t - residue u) (by unfold scale; omega) (by
        unfold tokenWeight at h
        linarith only [h, mul_sub (scale q) (phase t) (phase u)])
    omega
  have hres : residue t = residue u := by simpa [tokenWeight, hphase] using h
  cases t <;> cases u <;> simp only [phase] at hphase
  all_goals try first | rfl | omega
  case digit.digit j b k c =>
    have hj := j.isLt
    have hk := k.isLt
    have h1 := label_bounds (show j.val / 2 < q by omega) b
    have h2 := label_bounds (show k.val / 2 < q by omega) c
    have hp : j.val % 2 = k.val % 2 := by
      by_cases hje : j.val % 2 = 0 <;> by_cases hke : k.val % 2 = 0 <;>
        simp only [residue, hje, hke, ite_true, ite_false] at hres <;> omega
    have hl : label (j.val / 2) b = label (k.val / 2) c := by
      by_cases hje : j.val % 2 = 0
      · have hke : k.val % 2 = 0 := hp.symm.trans hje
        simpa only [residue, hje, hke, ite_true, neg_inj] using hres
      · have hke : ¬ k.val % 2 = 0 := fun he => hje (hp.trans he)
        simpa only [residue, hje, hke, ite_false] using hres
    have he : j.val / 2 = k.val / 2 ∧ b = c := by
      cases b <;> cases c <;> simp [label] at hl ⊢ <;> omega
    have hjk : j = k := Fin.ext (by omega)
    rw [hjk, he.2]

private theorem stamp_step {r q : ℕ} (f : Fin r → Fin q → Bool) (a : Job r q) :
    key f a - key f (a.1, nextPos a.2) = tokenWeight (takeToken (f a.1) a.2) := by
  obtain ⟨i, j⟩ := a
  have hj := j.isLt
  unfold nextPos takeToken
  by_cases h : j.val < 2 * q
  · simp only [h, dite_true, key, stamp, tokenWeight, phase, residue, marker]
    by_cases hp : j.val % 2 = 0
    · have hp' : ¬ (j.val + 1) % 2 = 0 := by omega
      have hd : (j.val + 1) / 2 = j.val / 2 := by omega
      simp only [hp, hp', ite_true, ite_false, hd]
      push_cast
      ring
    · have hp' : (j.val + 1) % 2 = 0 := by omega
      simp only [hp, hp', ite_true, ite_false]
      push_cast
      ring
  · have he : j.val = 2 * q := by omega
    simp [he, key, stamp, tokenWeight, phase, residue, marker]
    ring

private theorem token_match {r q : ℕ} (hq : 0 < q) (f : Fin r → Fin q → Bool)
    {a b : Job r q} {t : Token q} (h : key f a - key f b = tokenWeight t) :
    (b = a ∧ t = .idle) ∨ (b = (a.1, nextPos a.2) ∧ t = takeToken (f a.1) a.2) := by
  have ha := marker_bounds (f a.1) a.2
  have hb := marker_bounds (f b.1) b.2
  have ht := residue_bounds t
  have hc : stamp a - stamp b = phase t := by
    have he := small_residue (k := stamp a - stamp b - phase t)
      (M := scale q) (by unfold scale; omega)
      (e := marker (f a.1) a.2 - marker (f b.1) b.2 - residue t)
      (by unfold scale; omega) (by simp only [key, tokenWeight] at h; linear_combination h)
    omega
  have hj := a.2.isLt
  have hk := b.2.isLt
  have he : a.1 = b.1 := by
    apply Fin.ext
    by_contra hne
    have hphase : -1 ≤ phase t ∧ phase t ≤ 2 * (q : ℤ) := by
      cases t <;> simp [phase] <;> omega
    have hn : (a.1.val : ℤ) ≠ (b.1.val : ℤ) := by exact_mod_cast hne
    unfold stamp at hc
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hl : (a.1.val : ℤ) + 1 ≤ (b.1.val : ℤ) := by omega
      nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * (2 * (q : ℤ) + 1) by positivity)]
    · have hl : (b.1.val : ℤ) + 1 ≤ (a.1.val : ℤ) := by omega
      nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * (2 * (q : ℤ) + 1) by positivity)]
  have hjk : (a.2.val : ℤ) - b.2.val = phase t := by
    simpa [stamp, he] using hc
  cases t with
  | idle =>
    simp [phase] at hjk
    left
    exact ⟨Prod.ext he.symm (Fin.ext (by omega)), rfl⟩
  | wrap =>
    have hj' : a.2.val = 2 * q := by simp [phase] at hjk; omega
    have hk' : b.2.val = 0 := by simp [phase] at hjk; omega
    exact Or.inr ⟨Prod.ext he.symm (Fin.ext (by simp [nextPos, hj', hk'])),
      by simp [takeToken, hj']⟩
  | digit j v =>
    have hj' : a.2.val < 2 * q := by simp [phase] at hjk; omega
    have hnext : b = (a.1, nextPos a.2) := by
      refine Prod.ext he.symm (Fin.ext ?_)
      simp [nextPos, hj']
      simp [phase] at hjk
      omega
    right
    refine ⟨hnext, tokenWeight_injective hq ?_⟩
    rw [← h, hnext, stamp_step]

-- At each column the stock contains a true token for one row and false tokens
-- for the other selected rows. The remaining tasks supply idle tokens.
private def stock {q r : ℕ} (g : ℕ) (a : Job r q) : Token q :=
  if a.1.val < g then takeToken (fun _ => a.1.val == 0) a.2 else .idle

private def picked {q r : ℕ} (f : Fin r → Fin q → Bool) (act : Fin r → Bool)
    (a : Job r q) : Token q :=
  if act a.1 then takeToken (f a.1) a.2 else .idle

private def shifted {q r : ℕ} (act : Fin r → Bool) (a : Job r q) : Job r q :=
  (a.1, if act a.1 then nextPos a.2 else a.2)

private theorem shifted_injective {q r : ℕ} (act : Fin r → Bool) :
    Function.Injective (@shifted q r act) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have he : i = i' := congrArg Prod.fst h
  subst i'
  have ht := congrArg Prod.snd h
  by_cases hi : act i = true
  · exact Prod.ext rfl (nextPos_injective q (by simpa [shifted, hi] using ht))
  · exact Prod.ext rfl (by simpa [shifted, hi] using ht)

private theorem choice_constant {q r : ℕ} (hq : 0 < q) (p : Equiv.Perm (Job r q))
    (h : ∀ a, p a = a ∨ p a = (a.1, nextPos a.2)) :
    ∃ act : Fin r → Bool, ∀ a, p a = shifted act a := by
  let moves (i : Fin r) (j : Pos q) := p (i, j) = (i, nextPos j)
  classical
  let act (i : Fin r) := decide (moves i 0)
  have prop (i : Fin r) (j : Pos q) (hj : moves i j) : moves i (nextPos j) := by
    rcases h (i, nextPos j) with hf | hm
    · have he := congrArg Prod.snd (p.injective (hj.trans hf.symm))
      exact False.elim (nextPos_ne hq j he.symm)
    · exact hm
  have later (i : Fin r) (j k : Pos q) (hle : j.val ≤ k.val) (hj : moves i j) :
      moves i k := by
    let P (v : ℕ) := ∀ hv : v < 2 * q + 1, moves i ⟨v, hv⟩
    have hstart : P j.val := fun _ => hj
    have hstep (v : ℕ) (_ : j.val ≤ v) (hprev : P v) : P (v + 1) := by
      intro hv
      have hs : v < 2 * q := by omega
      simpa [nextPos, hs] using prop i ⟨v, by omega⟩ (hprev (by omega))
    exact Nat.le_induction (motive := fun v _ => P v) hstart hstep k.val hle k.isLt
  have iff_move (i : Fin r) (j : Pos q) : moves i j ↔ moves i 0 := by
    refine ⟨fun hj => ?_, fun h0 => later i 0 j (Nat.zero_le _) h0⟩
    let k : Pos q := ⟨2 * q, by omega⟩
    have hk : j.val ≤ k.val := by have := j.isLt; dsimp [k]; omega
    simpa [nextPos, k] using prop i k (later i j k hk hj)
  refine ⟨act, fun a => ?_⟩
  by_cases hm : moves a.1 0
  · simpa [shifted, act, hm] using (iff_move a.1 a.2).mpr hm
  · rcases h a with hf | ha
    · simpa [shifted, act, hm] using hf
    · exact (hm ((iff_move a.1 a.2).mp ha)).elim

private theorem match_fibers {α β : Type} [Fintype α] [DecidableEq β] (f g : α → β) :
    (∃ p : Equiv.Perm α, ∀ a, g (p a) = f a) ↔
      ∀ t, Fintype.card {a // f a = t} = Fintype.card {a // g a = t} := by
  constructor
  · rintro ⟨p, hp⟩ t
    exact Fintype.card_congr (Equiv.subtypeEquiv p fun a => by rw [hp])
  · intro h
    let d (t : β) := Fintype.equivOfCardEq (h t)
    exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight d).trans (Equiv.sigmaFiberEquiv g)),
      fun a => (d (f a) ⟨a, rfl⟩).property⟩

private theorem card_at_pos {r q : ℕ} (p : Fin r → Prop) [DecidablePred p]
    (j : Pos q) :
    Fintype.card {a : Job r q // a.2 = j ∧ p a.1} = (Finset.univ.filter p).card := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun a => ⟨a.val.1, a.property.2⟩
      invFun := fun i => ⟨(i, j), rfl, i.property⟩
      left_inv := fun a => Subtype.ext (Prod.ext rfl a.property.1.symm)
      right_inv := fun _ => rfl }

private theorem picked_wrap_card {q r : ℕ} (f : Fin r → Fin q → Bool) (a : Fin r → Bool) :
    Fintype.card {j // picked f a j = .wrap} = (Finset.univ.filter (fun i => a i)).card := by
  let j : Pos q := ⟨2 * q, by omega⟩
  rw [← card_at_pos (fun i => a i = true) j]
  apply Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) _)
  intro x
  change picked f a x = .wrap ↔ x.2 = j ∧ a x.1 = true
  have hx := x.2.isLt
  unfold picked takeToken
  cases a x.1 <;> simp [j, Fin.ext_iff]
  omega

private theorem picked_digit_card {q r : ℕ} (f : Fin r → Fin q → Bool)
    (a : Fin r → Bool) (j : Fin (2 * q)) (b : Bool) :
    Fintype.card {x // picked f a x = .digit j b} =
      (Finset.univ.filter (fun i => a i = true ∧ bitAt (f i) (j.val / 2) = b)).card := by
  rw [← card_at_pos (fun i => a i = true ∧ bitAt (f i) (j.val / 2) = b) j.castSucc]
  apply Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) _)
  intro x
  change picked f a x = .digit j b ↔
    x.2 = j.castSucc ∧ a x.1 = true ∧ bitAt (f x.1) (j.val / 2) = b
  have hj := j.isLt
  unfold picked takeToken
  cases a x.1
  · simp
  simp only [↓reduceIte, true_and]
  split
  · simp only [Token.digit.injEq, Fin.ext_iff, Fin.val_castSucc]
    constructor <;> rintro ⟨he, hb⟩ <;> exact ⟨he, by simpa only [he] using hb⟩
  · simp only [reduceCtorEq, false_iff]
    intro hx
    exact ‹¬ x.2.val < 2 * q› (by simpa only [hx.1, Fin.val_castSucc] using hj)

private theorem picked_idle_card {q r : ℕ} (f : Fin r → Fin q → Bool) (a : Fin r → Bool) :
    Fintype.card {x // picked f a x = .idle} =
      (Finset.univ.filter fun i => ¬ a i = true).card * (2 * q + 1) := by
  rw [← Fintype.card_subtype]
  suffices Fintype.card {x // picked f a x = .idle} =
      Fintype.card ({i : Fin r // ¬ a i = true} × Pos q) by simpa using this
  apply Fintype.card_congr
  have h (x : Job r q) : picked f a x = .idle ↔ ¬ a x.1 = true := by
    unfold picked takeToken
    cases a x.1 <;> simp
    split <;> simp
  exact { toFun := fun x => (⟨x.val.1, (h x.val).mp x.property⟩, x.val.2)
          invFun := fun x => ⟨(x.1.val, x.2), (h _).mpr x.1.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

private def IsCover {q r : ℕ} (f : Fin r → Fin q → Bool) (g : ℕ) (a : Fin r → Bool) : Prop :=
  (Finset.univ.filter (fun i => a i)).card = g ∧
    ∀ d, (Finset.univ.filter (fun i => a i = true ∧ f i d = true)).card = 1

private theorem stock_matches {q r g : ℕ} (hg : 0 < g) (hgr : g ≤ r)
    (f : Fin r → Fin q → Bool) (a : Fin r → Bool) :
    (∃ p : Equiv.Perm (Job r q), ∀ j, stock g (p j) = picked f a j) ↔ IsCover f g a := by
  let act (i : Fin r) := decide (i.val < g)
  let values (i : Fin r) (_ : Fin q) := i.val == 0
  have hstock : (stock g : Job r q → _) = picked values act := by
    funext j; simp [stock, picked, act, values]
  have hact : (Finset.univ.filter fun i => act i).card = g := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr (β := Fin g)
      { toFun := fun i => ⟨i.val.val, by simpa [act] using i.property⟩
        invFun := fun i => ⟨⟨i.val, i.isLt.trans_le hgr⟩, by simp [act, i.isLt]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans (Fintype.card_fin _)
  have hvalues (d : Fin q) :
      (Finset.univ.filter (fun i => act i = true ∧ values i d = true)).card = 1 := by
    have hr : 0 < r := hg.trans_le hgr
    have he : Finset.univ.filter (fun i => act i = true ∧ values i d = true) =
        {⟨0, hr⟩} := by
      ext i
      simp [act, values, Fin.ext_iff]
      omega
    rw [he, Finset.card_singleton]
  rw [match_fibers, hstock]
  constructor
  · intro h
    refine ⟨?_, fun d => ?_⟩
    · simpa only [picked_wrap_card, hact] using h Token.wrap
    · let j : Fin (2 * q) := ⟨2 * d.val, by have := d.isLt; omega⟩
      have hd : j.val / 2 = d.val := by dsimp [j]; omega
      simpa [picked_digit_card, hd, bitAt, d.isLt, hvalues] using h (Token.digit j true)
  · rintro ⟨hc, h⟩ t
    cases t with
    | idle =>
      rw [picked_idle_card, picked_idle_card]
      have h₁ := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
        (fun i => a i = true)
      have h₂ := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
        (fun i => act i = true)
      rw [hc] at h₁
      rw [hact] at h₂
      congr 1
      omega
    | wrap => simp only [picked_wrap_card, hc, hact]
    | digit j b =>
      have hd : j.val / 2 < q := by have := j.isLt; omega
      let d : Fin q := ⟨j.val / 2, hd⟩
      rw [picked_digit_card, picked_digit_card]
      simp only [bitAt, dite_eq_left hd]
      change (Finset.univ.filter (fun i => a i = true ∧ f i d = b)).card =
        (Finset.univ.filter (fun i => act i = true ∧ values i d = b)).card
      cases b
      · have split_count (z : Fin r → Bool) (v : Fin r → Bool) :
            (Finset.univ.filter (fun i => z i = true ∧ v i = true)).card +
            (Finset.univ.filter (fun i => z i = true ∧ v i = false)).card =
            (Finset.univ.filter (fun i => z i)).card := by
          rw [← Finset.filter_filter, ← Finset.filter_filter]
          simpa using Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter (fun i => z i)) (fun i => v i = true)
        have h₁ := split_count a (fun i => f i d)
        have h₂ := split_count act (fun i => values i d)
        rw [hc, h d] at h₁
        rw [hact, hvalues d] at h₂
        omega
      · rw [h d, hvalues d]

private theorem stock_sum {q r : ℕ} (g : ℕ) : ∑ a : Job r q, tokenWeight (stock g a) = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i.val < g
  · let f : Fin r → Fin q → Bool := fun i _ => i.val == 0
    let p : Equiv.Perm (Pos q) := Equiv.ofBijective nextPos
      ⟨nextPos_injective q, Finite.surjective_of_injective (nextPos_injective q)⟩
    simp only [stock, ite_eq_left hi]
    change (∑ j, tokenWeight (takeToken (f i) j)) = 0
    simp only [show ∀ j, tokenWeight (takeToken (f i) j) =
      key f (i, j) - key f (i, nextPos j) from fun j => (stamp_step f (i, j)).symm,
      Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp p (fun j => key f (i, j))).symm
  · simp [stock, hi, tokenWeight, phase, residue]

private theorem arithmetic_matching {q r g : ℕ} (hq : 0 < q) (hg : 0 < g) (hgr : g ≤ r)
    (f : Fin r → Fin q → Bool) :
    (∃ p c : Equiv.Perm (Job r q), ∀ a,
      key f a - key f (p a) = tokenWeight (stock g (c a))) ↔
      ∃ act, IsCover f g act := by
  constructor
  · rintro ⟨p, c, h⟩
    have hs (a : Job r q) := token_match hq f (h a)
    obtain ⟨act, ha⟩ := choice_constant hq p fun a => (hs a).imp And.left And.left
    refine ⟨act, (stock_matches hg hgr f act).mp ⟨c, fun a => ?_⟩⟩
    apply tokenWeight_injective hq
    rw [← h, ha]
    cases hh : act a.1
    · simp [picked, shifted, hh, tokenWeight, phase, residue]
    · simpa [picked, shifted, hh] using stamp_step f a
  · rintro ⟨act, ha⟩
    obtain ⟨c, hc⟩ := (stock_matches hg hgr f act).mpr ha
    let p : Equiv.Perm (Job r q) := Equiv.ofBijective (shifted act)
      ⟨shifted_injective act, Finite.surjective_of_injective (shifted_injective act)⟩
    refine ⟨p, c, fun a => ?_⟩
    rw [hc]
    change key f a - key f (shifted act a) = tokenWeight (picked f act a)
    cases hh : act a.1
    · simp [picked, shifted, hh, tokenWeight, phase, residue]
    · simpa [picked, shifted, hh] using stamp_step f a

private def lowEnd (r q : ℕ) : ℕ := (8 * q + 8) * (2 * (2 * q + 1) * r + 1)

private def tokenOffset (q : ℕ) : ℕ := 10 * q + 8

private def tagBase (r q : ℕ) : ℕ :=
  3 * (lowEnd r q + tokenOffset q + (8 * q + 8) * (2 * q) + 1)

private def loadBound (r q : ℕ) : ℕ := 7 * tagBase r q + lowEnd r q + tokenOffset q

private def keyNat (q i j : ℕ) (b : Bool) : ℕ :=
  (8 * q + 8) * (2 * (2 * q + 1) * i + j) +
    if j % 2 = 0 then 0 else 2 * (j / 2) + 1 + b.toNat

private def demand (r q g c i j : ℕ) (b : Bool) : ℕ :=
  let base := tagBase r q
  if c = 0 then base + lowEnd r q - keyNat q i j b
  else if c = 1 then 2 * base + keyNat q i j b
  else if g ≤ i then 4 * base + tokenOffset q
  else if 2 * q ≤ j then 4 * base + tokenOffset q + (8 * q + 8) * (2 * q)
  else
    let d := 2 * (j / 2) + 1 + (i == 0).toNat
    if j % 2 = 0 then 4 * base + 2 * q - d else 4 * base + 2 * q + d

private def weight {q r : ℕ} (g : ℕ) (f : Fin r → Fin q → Bool) (a : Fin 3 × Job r q) : ℕ :=
  demand r q g a.1.val a.2.1.val a.2.2.val (bitAt (f a.2.1) (a.2.2.val / 2))

private theorem key_bounds {q r : ℕ} (f : Fin r → Fin q → Bool) (a : Job r q) :
    0 ≤ key f a ∧ key f a ≤ lowEnd r q := by
  have hr : (a.1.val : ℤ) + 1 ≤ r := by have := a.1.isLt; omega
  have hq : (a.2.val : ℤ) ≤ 2 * (q : ℤ) := by have := a.2.isLt; omega
  have h := marker_bounds (f a.1) a.2
  have hstamp : stamp a + 1 ≤ 2 * (2 * (q : ℤ) + 1) * r := by
    unfold stamp
    nlinarith [mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 2 * (2 * (q : ℤ) + 1) by positivity)]
  have hn : 0 ≤ stamp a := by unfold stamp; positivity
  have hm : 0 ≤ scale q := by unfold scale; positivity
  have hc : 2 * (q : ℤ) ≤ scale q := by unfold scale; omega
  constructor
  · exact add_nonneg (mul_nonneg hm hn) h.1
  · unfold key
    push_cast [lowEnd]
    change scale q * stamp a + marker (f a.1) a.2 ≤
      scale q * (2 * (2 * (q : ℤ) + 1) * r + 1)
    nlinarith [mul_le_mul_of_nonneg_left hstamp hm]

private theorem token_bounds {q : ℕ} (t : Token q) :
    -(tokenOffset q : ℤ) ≤ tokenWeight t ∧
      tokenWeight t ≤ scale q * (2 * (q : ℤ)) := by
  have hr := residue_bounds t
  have hscale : 0 ≤ scale q * (2 * (q : ℤ)) := by unfold scale; positivity
  have hoff : (tokenOffset q : ℤ) = scale q + 2 * (q : ℤ) := by
    push_cast [tokenOffset, scale]
    ring
  cases t with
  | idle =>
    simp only [tokenWeight, phase, residue, mul_zero, add_zero, neg_nonpos]
    exact ⟨by positivity, hscale⟩
  | wrap =>
    simp only [tokenWeight, phase, residue, add_zero]
    exact ⟨by have : (0 : ℤ) ≤ tokenOffset q := by positivity
              omega, le_rfl⟩
  | digit j b =>
    simp only [tokenWeight, phase, mul_neg, mul_one, hoff]
    have h := hr.2
    have hs : 2 * (q : ℤ) ≤ scale q := by unfold scale; omega
    constructor <;> linarith [hr.1]

private theorem weight_cast {q r : ℕ} (g : ℕ) (f : Fin r → Fin q → Bool) (a : Job r q) :
    (weight g f (0, a) : ℤ) = tagBase r q + lowEnd r q - key f a ∧
    (weight g f (1, a) : ℤ) = 2 * (tagBase r q : ℤ) + key f a ∧
    (weight g f (2, a) : ℤ) = 4 * (tagBase r q : ℤ) + tokenOffset q + tokenWeight (stock g a) := by
  have hk : (keyNat q a.1.val a.2.val (bitAt (f a.1) (a.2.val / 2)) : ℤ) = key f a := by
    simp only [keyNat, key, stamp, scale, marker, label]
    split <;> push_cast <;> ring
  have hh := key_bounds f a
  have hle : keyNat q a.1.val a.2.val (bitAt (f a.1) (a.2.val / 2)) ≤
      tagBase r q + lowEnd r q := by
    zify
    rw [hk]
    have : (0 : ℤ) ≤ tagBase r q := by positivity
    omega
  refine ⟨?_, ?_, ?_⟩
  · change (↑(tagBase r q + lowEnd r q -
        keyNat q a.1.val a.2.val (bitAt (f a.1) (a.2.val / 2))) : ℤ) = _
    rw [Int.ofNat_sub hle, hk]
    push_cast
    rfl
  · norm_num [weight, demand]
    rw [hk]
  · have hj := a.2.isLt
    by_cases hi : a.1.val < g
    · by_cases hj' : a.2.val < 2 * q
      · have hl := label_bounds (show a.2.val / 2 < q by omega) (a.1.val == 0)
        have hbit : bitAt (fun _ : Fin q => a.1.val == 0) (a.2.val / 2) = (a.1.val == 0) := by
          simp [bitAt, show a.2.val / 2 < q by omega]
        have hle' : 2 * (a.2.val / 2) + 1 + (a.1.val == 0).toNat ≤
            4 * tagBase r q + 2 * q := by
          unfold label at hl
          omega
        norm_num [weight, demand, stock, hi, Nat.not_le.mpr hi, takeToken, hj',
          Nat.not_le.mpr hj', tokenWeight, phase, residue, hbit]
        split <;> simp [*, Int.ofNat_sub hle', scale, tokenOffset, label] <;> ring
      · norm_num [weight, demand, stock, hi, Nat.not_le.mpr hi, takeToken, hj',
          Nat.le_of_not_gt hj', tokenWeight, phase, residue, scale, tokenOffset]
    · norm_num [weight, demand, stock, hi, Nat.le_of_not_gt hi, tokenWeight, phase, residue]

private def coverInstance {q r : ℕ} (g : ℕ) (f : Fin r → Fin q → Bool) :
    ResourceConstrainedSchedulingInstance :=
  scheduleInstance ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
    (weight g f) (loadBound r q) (r * (2 * q + 1))

private theorem coverInstance_correct {q r g : ℕ} (hq : 0 < q) (hg : 0 < g) (hgr : g ≤ r)
    (f : Fin r → Fin q → Bool) :
    threeProcessorOneResourceSchedulingDec (bitEncode (coverInstance g f)) = true ↔
      ∃ act, IsCover f g act := by
  let base := tagBase r q
  have hb : 7 * base ≤ loadBound r q ∧ loadBound r q < 8 * base := by
    unfold loadBound
    dsimp [base]
    have : lowEnd r q + tokenOffset q < tagBase r q := by
      unfold tagBase
      have := Nat.zero_le ((8 * q + 8) * (2 * q))
      omega
    omega
  have hbase : 0 < base := by unfold base tagBase; positivity
  have hn : 0 < r * (2 * q + 1) := Nat.mul_pos (hg.trans_le hgr) (by omega)
  have hlo (c : Fin 3) (a : Job r q) :
      base * 2 ^ c.val ≤ weight g f (c, a) := by
    obtain ⟨h0, h1, h2⟩ := weight_cast g f a
    have hk := key_bounds f a
    have hs := token_bounds (stock g a)
    fin_cases c <;> zify <;> norm_num [base] <;> omega
  have hhi (c : Fin 3) (a : Job r q) :
      3 * weight g f (c, a) < 3 * base * 2 ^ c.val + base := by
    obtain ⟨h0, h1, h2⟩ := weight_cast g f a
    have hk := key_bounds f a
    have hs := token_bounds (stock g a)
    have h := Nat.zero_le ((8 * q + 8) * (2 * q))
    have hl := Nat.zero_le (lowEnd r q)
    have hv := Nat.zero_le (tokenOffset q)
    fin_cases c <;> zify at h hl hv ⊢ <;> norm_num [base] <;>
      push_cast [tagBase] at h0 h1 h2 ⊢ <;>
      simp only [scale] at hs <;> nlinarith
  have ht : ∑ a, weight g f a = (r * (2 * q + 1)) * loadBound r q := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Fintype.sum_prod_type, Fin.sum_univ_three, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ a : Job r q, ((loadBound r q : ℤ) + tokenWeight (stock g a)) := by
        apply Finset.sum_congr rfl
        intro a _
        obtain ⟨h0, h1, h2⟩ := weight_cast g f a
        rw [h0, h1, h2]
        push_cast [loadBound]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, stock_sum, add_zero]
        simp [Fintype.card_prod, mul_assoc, mul_comm]
  rw [coverInstance, triple_schedule finProdFinEquiv (base := base) _ hb hn hbase hlo hhi ht]
  rw [← arithmetic_matching hq hg hgr f]
  refine exists_congr fun p => exists_congr fun c => forall_congr' fun a => ?_
  obtain ⟨h0,-,-⟩ := weight_cast g f a
  obtain ⟨-,h1,-⟩ := weight_cast g f (p a)
  obtain ⟨-,-,h2⟩ := weight_cast g f (c a)
  rw [← Int.ofNat_inj]
  push_cast [loadBound]
  rw [h0, h1, h2]
  omega

open Cslib.Complexity.Karp

private def groups (n m : ℕ) := n + m + 1
private def columns (n m : ℕ) := groups n m + 3 * m

-- The first columns choose one option per group. The remaining columns require
-- one occurrence of each color among an edge's endpoints and its missing color.
private def graphBit (n m : ℕ) (edge : ℕ → ℕ × ℕ) (i d : ℕ) : Bool :=
  if d < groups n m then i / 3 == d
  else
    let k := (d - groups n m) / 3
    let c := (d - groups n m) % 3
    let e := edge k
    i % 3 == c && (i / 3 == n + k || i / 3 == e.1 || i / 3 == e.2)

private def graphMatrix (n : ℕ) (es : List (ℕ × ℕ)) :
    Fin (groups n es.length * 3) → Fin (columns n es.length) → Bool :=
  fun i d => graphBit n es.length (fun j => es.getD j (0, 0)) i.val d.val

private theorem card_filter_one {α : Type} [Fintype α] {p : α → Prop} [DecidablePred p] :
    (Finset.univ.filter p).card = 1 ↔ ∃! a, p a := by
  classical
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have he (i : α) : p i ↔ i = a := by
      simpa using Finset.ext_iff.mp ha i
    exact ⟨a, (he a).mpr rfl, fun i => (he i).mp⟩
  · rintro ⟨a, ha, hu⟩
    exact ⟨a, by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]; exact ⟨hu i, fun h => h ▸ ha⟩⟩

private theorem graphMatrix_correct (n : ℕ) (es : List (ℕ × ℕ))
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ a, IsCover (graphMatrix n es) (groups n es.length) a) ↔ ∃ c, ColProper c es := by
  let G := groups n es.length
  let Q := columns n es.length
  let idx (g : Fin G) (c : Fin 3) : Fin (G * 3) :=
    ⟨3 * g.val + c.val, by have := g.isLt; have := c.isLt; omega⟩
  let group (i : Fin (G * 3)) : Fin G := ⟨i.val / 3, by have := i.isLt; omega⟩
  let color (i : Fin (G * 3)) : Fin 3 := ⟨i.val%3, by omega⟩
  have inv (i : Fin (G * 3)) : idx (group i) (color i) = i := by
    apply Fin.ext; dsimp [idx, group, color]; omega
  have pidx (g : Fin G) (c : Fin 3) : group (idx g c) = g ∧ color (idx g c) = c := by
    have := c.isLt
    constructor <;> apply Fin.ext <;> dsimp [idx, group, color] <;> omega
  let gd (g : Fin G) : Fin Q := ⟨g.val, by have := g.isLt; unfold Q columns; omega⟩
  let ed (j : Fin es.length) (c : Fin 3) : Fin Q :=
    ⟨G + 3 * j.val + c.val, by unfold Q columns; have := j.isLt; have := c.isLt; omega⟩
  let edgeGroup (j : Fin es.length) : Fin G := ⟨n + j.val, by
    unfold G groups; have := j.isLt; omega⟩
  have gspec (i : Fin (G * 3)) (g : Fin G) :
      graphMatrix n es i (gd g) = true ↔ group i = g := by
    simp [graphMatrix, graphBit, gd, show g.val < groups n es.length from g.isLt,
      group, Fin.ext_iff]
  have endpts (j : Fin es.length) :
      es[j.val].1 < n ∧ es[j.val].2 < n ∧ es[j.val].1 ≠ es[j.val].2 :=
    he _ (List.getElem_mem _)
  let u (j : Fin es.length) : Fin G := ⟨es[j.val].1, by
    have := (endpts j).1; unfold G groups; omega⟩
  let v (j : Fin es.length) : Fin G := ⟨es[j.val].2, by
    have := (endpts j).2.1; unfold G groups; omega⟩
  have espec (i : Fin (G * 3)) (j : Fin es.length) (c : Fin 3) :
      graphMatrix n es i (ed j c) = true ↔ color i = c ∧
        (group i = edgeGroup j ∨ group i = u j ∨ group i = v j) := by
    have hc := c.isLt
    have hn : ¬ G + 3 * j.val + c.val < G := by omega
    have h₁ : (G + 3 * j.val + c.val - G) / 3 = j.val := by omega
    have h₂ : (G + 3 * j.val + c.val - G) % 3 = c.val := by omega
    simp [graphMatrix, graphBit, ed, ← show G = groups n es.length from rfl,
      hn, h₁, h₂, group, color, edgeGroup, u, v,
      Fin.ext_iff, or_assoc]
  have digit_cases (d : Fin Q) : (∃ g, d = gd g) ∨ ∃ j c, d = ed j c := by
    by_cases hd : d.val < G
    · exact Or.inl ⟨⟨d.val, hd⟩, rfl⟩
    · right
      let j : Fin es.length := ⟨(d.val - G) / 3, by
        have := d.isLt; unfold Q columns at this; change d.val < G + 3 * es.length at this
        omega⟩
      exact ⟨j, ⟨(d.val - G)%3, by omega⟩, Fin.ext (by dsimp [ed, j]; omega)⟩
  constructor
  · rintro ⟨a, -, ha⟩
    have unique (g : Fin G) : ∃! i, a i = true ∧ group i = g := by
      simpa [gspec] using card_filter_one.mp (ha (gd g))
    let chosen (g : Fin G) := Classical.choose (unique g).exists
    have hc (g : Fin G) : a (chosen g) = true ∧ group (chosen g) = g :=
      Classical.choose_spec (unique g).exists
    let tint (k : ℕ) : Fin 3 := if h : k < G then color (chosen ⟨k, h⟩) else 0
    refine ⟨tint, fun e hem hsame => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hem
    have esame : color (chosen (u j)) = color (chosen (v j)) := by
      simpa [tint, u, v, List.get_eq_getElem, (u j).isLt, (v j).isLt] using hsame
    have h := card_filter_one.mp (ha (ed j (color (chosen (u j)))))
    obtain ⟨i, _, hui⟩ := h
    have hu := hui (chosen (u j))
      ⟨(hc _).1, (espec ..).mpr ⟨rfl, Or.inr (Or.inl (hc _).2)⟩⟩
    have hv := hui (chosen (v j))
      ⟨(hc _).1, (espec ..).mpr ⟨esame.symm, Or.inr (Or.inr (hc _).2)⟩⟩
    have hsame' := congrArg group (hu.trans hv.symm)
    rw [(hc (u j)).2, (hc (v j)).2] at hsame'
    exact (endpts j).2.2 (congrArg Fin.val hsame')
  · rintro ⟨c, hc⟩
    have third : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, x ≠ z ∧ y ≠ z := by decide
    let extra (j : Fin es.length) : Fin 3 := Classical.choose
      (third (c es[j.val].1) (c es[j.val].2) (hc _ (List.getElem_mem _)))
    have hthird (j : Fin es.length) :
        c es[j.val].1 ≠ extra j ∧ c es[j.val].2 ≠ extra j :=
      Classical.choose_spec (third _ _ (hc _ (List.getElem_mem _)))
    let pick (g : Fin G) : Fin 3 :=
      if h : n ≤ g.val ∧ g.val < n + es.length then extra ⟨g.val - n, by omega⟩ else c g.val
    have hpu (j) : pick (u j) = c es[j.val].1 := by
      simp [pick, u, show ¬ n ≤ es[j.val].1 from Nat.not_le.mpr (endpts j).1]
    have hpv (j) : pick (v j) = c es[j.val].2 := by
      simp [pick, v, show ¬ n ≤ es[j.val].2 from Nat.not_le.mpr (endpts j).2.1]
    have hpe (j) : pick (edgeGroup j) = extra j := by
      simp [pick, edgeGroup, j.isLt]
    let a (i : Fin (G * 3)) := decide (color i = pick (group i))
    have same (i : Fin (G * 3)) (hi : a i = true) : idx (group i) (pick (group i)) = i := by
      have h : color i = pick (group i) := of_decide_eq_true hi
      rw [← h, inv]
    refine ⟨a, ?_, fun d => ?_⟩
    · rw [← Fintype.card_subtype]
      exact (Fintype.card_congr (β := Fin G)
        { toFun := fun i => group i.val
          invFun := fun g => ⟨idx g (pick g), by simp [a, (pidx g (pick g)).1,
            (pidx g (pick g)).2]⟩
          left_inv := fun i => Subtype.ext (same i.val i.property)
          right_inv := fun g => (pidx g (pick g)).1 }).trans (Fintype.card_fin _)
    · rw [card_filter_one]
      rcases digit_cases d with ⟨g, rfl⟩ | ⟨j, k, rfl⟩
      · refine ⟨idx g (pick g), ⟨?_, (gspec ..).mpr (pidx g (pick g)).1⟩, fun i hi => ?_⟩
        · simp [a, (pidx g (pick g)).1, (pidx g (pick g)).2]
        · simpa [(gspec ..).mp hi.2] using (same i hi.1).symm
      · have permutations : ∀ x y z k : Fin 3, x ≠ y → x ≠ z → y ≠ z →
            ∃! p : Fin 3, (![x, y, z] : Fin 3 → Fin 3) p = k := by
          intro x y z l hxy hxz hyz
          let f : Fin 3 → Fin 3 := ![x, y, z]
          have inj : Function.Injective f := by
            intro i j
            fin_cases i <;> fin_cases j <;> simp [f, hxy, hxz, hyz, Ne.symm hxy,
              Ne.symm hxz, Ne.symm hyz]
          obtain ⟨p, hp⟩ := Finite.surjective_of_injective inj l
          exact ⟨p, hp, fun p' hp' => inj (hp'.trans hp.symm)⟩
        let pool : Fin 3 → Fin G := ![u j, v j, edgeGroup j]
        have poolColor : (fun p => pick (pool p)) =
            ![c es[j.val].1, c es[j.val].2, extra j] := by
          funext p; fin_cases p <;> simp [pool, hpu, hpv, hpe]
        obtain ⟨p, hp, huniq⟩ := permutations _ _ _ k
          (hc _ (List.getElem_mem _)) (hthird j).1 (hthird j).2
        have hp' : pick (pool p) = k := by simpa [← poolColor] using hp
        have in_pool (r : Fin G) : (r = edgeGroup j ∨ r = u j ∨ r = v j) ↔ ∃ p, r = pool p := by
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨2, rfl⟩
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          · rintro ⟨p, rfl⟩
            fin_cases p <;> simp [pool]
        refine ⟨idx (pool p) k, ⟨?_, (espec ..).mpr ⟨(pidx _ _).2, ?_⟩⟩, fun i hi => ?_⟩
        · simp [a, (pidx (pool p) k).1, (pidx (pool p) k).2, hp']
        · exact (in_pool _).mpr ⟨p, (pidx _ _).1⟩
        · obtain ⟨hcolor, hgroup⟩ := (espec ..).mp hi.2
          obtain ⟨p', hp'⟩ := (in_pool _).mp hgroup
          have hci : color i = pick (group i) := of_decide_eq_true hi.1
          have heq : p' = p := huniq p' (by
            change (![c es[j.val].1, c es[j.val].2, extra j] : Fin 3 → Fin 3) p' = k
            rw [← poolColor]
            change pick (pool p') = k
            rw [← hp', ← hci, hcolor])
          rw [← inv i, hcolor, hp', heq]

open ComplexityTheory Computability Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Bits := List Bool

private def unary (n : ℕ) : Bits := List.replicate n false

private abbrev Unary (f : Bits → ℕ) : Prop := IsPolyTime (fun x => unary (f x))

private theorem polyCongr {f g : Bits → Bits} (h : IsPolyTime f) (he : ∀ x, f x = g x) :
    IsPolyTime g := (funext he) ▸ h

private theorem unaryLength {f : Bits → Bits} (h : IsPolyTime f) :
    Unary (fun x => (f x).length) := by
  simpa [Unary, Function.comp_def, unary] using h.comp (polySize Polynomial.X)

private theorem Unary.const (n : ℕ) : Unary (fun _ => n) := polyConst _

private theorem Unary.add {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary (fun x => f x + g x) := by
  simpa only [Unary, unary, List.replicate_append_replicate] using polyAppend hf hg

private theorem Unary.ite {c : Bits → Bool} {f g : Bits → ℕ}
    (hc : IsPolyTime c) (hf : Unary f) (hg : Unary g) :
    Unary (fun x => if c x then f x else g x) := by
  unfold Unary
  apply polyCongr (polyIte hc hf hg)
  intro x
  by_cases h : c x = true <;> simp [h]

private theorem Unary.binary {f : Bits → ℕ} (hf : Unary f) :
    IsPolyTime (fun x => encodeNat (f x)) := by
  suffices he : IsPolyTime (fun x : Bits => encodeNat x.length) by
    simpa only [Function.comp_def, unary, List.length_replicate] using hf.comp he
  apply Host.isPolyTime_reduction (c := UnaryNat.component false)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let machineState := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (List.replicate x.length EmitSS.U)
  obtain ⟨v, out, run, hout, -⟩ := UnaryNat.run_raw x.length [] false machineState
    (by simp [machineState, TM2Program.cnt]) (by simp [machineState]) (by simp [machineState])
    (by simp [machineState]) (by simp [machineState])
  exact ⟨v, out, by simpa [UnaryNat.component, machineState] using run,
    by change out .O = List.map id _; simpa using hout⟩

private theorem Unary.lt {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    IsPolyTime (fun x => decide (f x < g x)) := by
  simpa only [decode_encodeNat] using polyNatLt hf.binary hg.binary

private theorem Unary.eq {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    IsPolyTime (fun x => f x == g x) := by
  have he : (fun x => f x == g x) = (fun x => decide (f x = g x)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
  rw [he]
  simpa only [decode_encodeNat] using polyNatEq hf.binary hg.binary

private theorem Unary.iteProp {p : Bits → Prop} [DecidablePred p] {f g : Bits → ℕ}
    (hp : IsPolyTime (fun x => decide (p x))) (hf : Unary f) (hg : Unary g) :
    Unary (fun x => if p x then f x else g x) := by
  simpa only [decide_eq_true_eq] using Unary.ite hp hf hg

private theorem Unary.decEq {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    IsPolyTime (fun x => decide (f x = g x)) := by
  simpa only [decode_encodeNat] using polyNatEq hf.binary hg.binary

private theorem Unary.ofBool {b : Bits → Bool} (h : IsPolyTime b) :
    Unary (fun x => (b x).toNat) := by
  convert Unary.ite h (Unary.const 1) (Unary.const 0) using 2 with x
  cases b x <;> rfl

private def trimStep (x : Bits) : Bits :=
  if (firstFrame x).isEmpty then x
  else delimit (firstFrame x).tail ++ (afterFrame x).tail

private theorem Unary.sub {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary (fun x => f x - g x) := by
  have hs : IsPolyTime trimStep := polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := hs.iterate 0 (by
    intro x
    simp only [length_bitEncode_bits, Nat.add_zero]
    have hb := length_frames x
    unfold trimStep
    split
    · omega
    · simp only [List.length_append, length_delimit, List.length_tail]
      have hne : 0 < (firstFrame x).length := by
        cases h : firstFrame x with
        | nil => simp [h] at *
        | cons a r => simp
      omega)
  have hr (g f k : ℕ) (hk : g ≤ k) :
      afterFrame (trimStep^[k] (delimit (unary g) ++ unary f)) = unary (f - g) := by
    induction g generalizing f k with
    | zero =>
      rw [Function.iterate_fixed (f := trimStep) (by simp [trimStep, unary])]
      simp
    | succ g ih =>
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply]
        have ht : trimStep (delimit (unary (g + 1)) ++ unary f) =
            delimit (unary g) ++ unary (f - 1) := by
          rw [trimStep, firstFrame_delimit, afterFrame_delimit]
          cases f <;> simp [unary, List.replicate_succ]
        rw [ht, ih _ _ (by omega), Nat.sub_sub]
        congr 2
        omega
  unfold Unary
  apply polyCongr (polyPack hg hf |>.comp hi |>.comp polyAfterFrame)
  intro x
  exact hr _ _ _ (by simp [length_bitEncode_bits, length_delimit, unary]; omega)

private def divStep (k : ℕ) (rem : Bool) (i : Fin (k + 1)) (_ : Bool) : Fin (k + 1) × Bits :=
  if h : i.val < k then (⟨i.val + 1, by omega⟩, []) else (0, if rem then [] else [false])

private theorem divScan (k : ℕ) (rem : Bool) (i : Fin (k + 1)) (x : Bits) :
    scan (divStep k rem) (fun i => if rem then unary i.val else []) i x =
      unary (if rem then (i.val + x.length) % (k + 1) else (i.val + x.length) / (k + 1)) := by
  induction x generalizing i with
  | nil =>
    simp [scan, unary, Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt]
    split <;> rfl
  | cons b x ih =>
    have hi := i.isLt
    by_cases h : i.val < k
    · simp only [scan, divStep, h, dite_true, List.nil_append, ih, List.length_cons]
      rw [show i.val + 1 + x.length = i.val + (x.length + 1) by omega]
    · have he : i.val = k := by omega
      have he' : k + (x.length + 1) = x.length + (k + 1) := by omega
      simp only [scan, divStep, ih, List.length_cons, he, he', Nat.add_mod_right,
        Nat.add_div_right _ (by omega : 0 < k + 1)]
      cases rem <;> simp [unary, List.replicate_succ]

private theorem Unary.div {f : Bits → ℕ} (hf : Unary f) (k : ℕ) :
    Unary (fun x => f x / (k + 1)) := by
  apply polyCongr (hf.comp (polyScan (divStep k false)
    (fun i => if false then unary i.val else []) (0 : Fin (k + 1))))
  intro x
  simpa [Function.comp_def, unary] using divScan k false 0 (unary (f x))

private theorem Unary.mod {f : Bits → ℕ} (hf : Unary f) (k : ℕ) :
    Unary (fun x => f x % (k + 1)) := by
  apply polyCongr (hf.comp (polyScan (divStep k true)
    (fun i => if true then unary i.val else []) (0 : Fin (k + 1))))
  intro x
  simpa [Function.comp_def, unary] using divScan k true 0 (unary (f x))

private def emitState (x : Bits) (i remaining : ℕ) (out : Bits) : Bits :=
  delimit (unary remaining) ++ (delimit (unary i) ++ (delimit x ++ out))

private def emitTick (body : Bits → Bits) (s : Bits) : Bits :=
  let r := firstFrame s
  let t := afterFrame s
  let i := firstFrame t
  let x := firstFrame (afterFrame t)
  if r.isEmpty then s else
    delimit r.tail ++ (delimit (false :: i) ++ (delimit x ++
      (afterFrame (afterFrame t) ++ body (delimit i ++ x))))

private theorem polyEmitTick {body : Bits → Bits} (h : IsPolyTime body) :
    IsPolyTime (emitTick body) := by
  have i := polyAfterFrame.comp polyFirstFrame
  have x := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have out := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  exact polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyFirstFrame.comp polyTail)
      (polyPack (polyAppend (polyConst [false]) i)
        (polyPack x (polyAppend out ((polyPack i x).comp h)))))

private def clipState (n : ℕ) (s : Bits) : Bits :=
  let framed := delimit s
  if n < framed.length then unary n
  else framed ++ unary (n - framed.length)

private theorem clipState_length (n : ℕ) (s : Bits) : (clipState n s).length = n := by
  simp only [clipState]
  split
  · simp [unary]
  · simp only [List.length_append, unary, List.length_replicate]
    omega

private theorem readState {n : ℕ} {s : Bits} (h : 2 * s.length + 1 ≤ n) :
    firstFrame (clipState n s) = s := by
  have hn : (delimit s).length ≤ n := by rw [length_delimit]; omega
  simp only [clipState, Nat.not_lt.mpr hn, ite_false, firstFrame_delimit]

private theorem polyClipState {n : Bits → ℕ} {f : Bits → Bits} (hn : Unary n)
    (hf : IsPolyTime f) : IsPolyTime (fun x => clipState (n x) (f x)) := by
  have hfr := hf.comp polyDelimit
  have hlen := unaryLength hfr
  simpa only [clipState, decide_eq_true_eq, Function.comp_def] using
    polyIte (hn.lt hlen) hn (polyAppend hfr (hn.sub hlen))

set_option maxHeartbeats 800000 in
-- Elaborating the bounded iteration and its polynomial buffer estimate needs extra heartbeats.
private theorem polyEmitRange {n : Bits → ℕ} (hn : Unary n) {body : Bits → Bits}
    (hb : IsPolyTime body) :
    IsPolyTime (fun x => (List.range (n x)).flatMap (fun i => body (delimit (unary i) ++ x))) := by
  obtain ⟨p, hp⟩ := IsPolyTime.length_bound hn
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hb
  let P := Polynomial.C 2 * (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * p +
    Polynomial.C 3 + p * q.comp (Polynomial.C 2 * p + Polynomial.X + Polynomial.C 1)) +
    Polynomial.C 1
  let bound (x : Bits) := P.eval x.length
  let advance (s : Bits) := clipState s.length (emitTick body (firstFrame s))
  let out (s : Bits) := afterFrame (afterFrame (afterFrame (firstFrame s)))
  have ha : IsPolyTime advance := polyClipState (unaryLength isPolyTime_id)
    (polyFirstFrame.comp (polyEmitTick hb))
  have hi := ha.iterate 0 (by simp [advance, length_bitEncode_bits, clipState_length])
  have init : IsPolyTime (fun x => emitState x 0 (n x) []) :=
    polyPack hn (polyPack (polyConst []) (polyPack isPolyTime_id (polyConst [])))
  have comp := ((polyClipState (polySize P) init).comp hi).comp
    (polyFirstFrame.comp (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)))
  apply polyCongr comp
  intro x
  let emit (i : ℕ) := body (delimit (unary i) ++ x)
  let emitted (i : ℕ) := (List.range i).flatMap emit
  let s (i : ℕ) := emitState x i (n x - i) (emitted i)
  let cap := bound x
  have hn' : n x ≤ p.eval x.length := by simpa [unary] using hp x
  have hchunk (i : ℕ) (hi : i ≤ n x) :
      (emit i).length ≤ q.eval (2 * p.eval x.length + x.length + 1) := by
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp [length_delimit, unary]
    omega
  have hpre (i : ℕ) (hi : i ≤ n x) :
      (emitted i).length ≤ i * q.eval (2 * p.eval x.length + x.length + 1) := by
    induction i with
    | zero => simp [emitted]
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := hchunk i (by omega)
      simpa [emitted, List.range_succ, Nat.succ_mul] using Nat.add_le_add h₁ h₂
  have hfit (i : ℕ) (hi : i ≤ n x) : 2 * (s i).length + 1 ≤ cap := by
    have h := (hpre i hi).trans (Nat.mul_le_mul_right _ (hi.trans hn'))
    have he : i + (n x - i) = n x := Nat.add_sub_of_le hi
    simp [cap, bound, P, s, emitState, unary, length_delimit, Polynomial.eval_comp]
    omega
  have hcount (i : ℕ) (hi : i ≤ n x) (k : ℕ) :
      advance^[k] (clipState cap (s i)) = clipState cap (s (min (i + k) (n x))) := by
    induction k generalizing i with
    | zero => simp [min_eq_left hi]
    | succ k ih =>
      rw [Function.iterate_succ_apply, show advance (clipState cap (s i)) =
          clipState cap (emitTick body (s i)) by
        change clipState (clipState cap (s i)).length
          (emitTick body (firstFrame (clipState cap (s i)))) = _
        rw [clipState_length, readState (hfit i hi)]]
      by_cases hn : i < n x
      · have hsucc : emitTick body (s i) = s (i + 1) := by
          have hrem : n x - i = (n x - (i + 1)) + 1 := by omega
          simp [s, emitState, emitTick, emitted, emit, List.range_succ, hrem,
            unary, List.replicate_succ]
        rw [hsucc, ih _ (by omega)]
        rw [show i + 1 + k = i + (k + 1) by omega]
      · have he : i = n x := by omega
        subst i
        have hfix : emitTick body (s (n x)) = s (n x) := by
          simp [emitTick, s, emitState, unary]
        rw [hfix, ih _ le_rfl, min_eq_right (show n x ≤ n x + k by omega),
          min_eq_right (show n x ≤ n x + (k + 1) by omega)]
  have hk : n x ≤ 3 * cap + 1 := by
    have h := hfit 0 (Nat.zero_le _)
    simp [s, emitState, unary, length_delimit] at h
    omega
  have hinit : emitState x 0 (n x) [] = s 0 := by simp [s, emitted]
  change out (advance^[((bitEncode (clipState cap (emitState x 0 (n x) []))).length + 1)]
    (clipState cap (emitState x 0 (n x) []))) = _
  rw [hinit, length_bitEncode_bits, clipState_length, hcount _ (Nat.zero_le _),
    show min (0 + (3 * cap + 1)) (n x) = n x by omega]
  dsimp only [out]
  rw [readState (hfit (n x) le_rfl)]
  simp [s, emitState, emitted, emit]

private theorem Unary.mul {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    Unary (fun x => f x * g x) := by
  have h := polyEmitRange hf (polyAfterFrame.comp hg)
  have he (n m : ℕ) : (List.range n).flatMap (fun _ => unary m) = unary (n * m) := by
    induction n with
    | zero => simp [unary]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      simp only [unary, Nat.succ_mul, List.replicate_append_replicate]
  apply polyCongr h
  intro x
  simp only [Function.comp_apply, afterFrame_delimit]
  exact he _ _

private theorem Unary.times {f : Bits → ℕ} (k : ℕ) (hf : Unary f) :
    Unary (fun x => k * f x) := by
  apply polyCongr (hf.comp (polySize (Polynomial.C k * Polynomial.X)))
  intro x
  change unary ((Polynomial.C k * Polynomial.X).eval (unary (f x)).length) = unary (k * f x)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  simp [unary]

private theorem Unary.ge {f g : Bits → ℕ} (hf : Unary f) (hg : Unary g) :
    IsPolyTime (fun x => decide (g x ≤ f x)) := by
  simpa only [← decide_not, not_lt] using polyNotB (hf.lt hg)

private theorem polyGroups {n m : Bits → ℕ} (hn : Unary n) (hm : Unary m) :
    Unary (fun x => groups (n x) (m x)) :=
  (hn.add hm).add (Unary.const 1)

private theorem polyColumns {n m : Bits → ℕ} (hn : Unary n) (hm : Unary m) :
    Unary (fun x => columns (n x) (m x)) :=
  (polyGroups hn hm).add (Unary.times 3 hm)

private theorem polyLowEnd {r q : Bits → ℕ} (hr : Unary r) (hq : Unary q) :
    Unary (fun x => lowEnd (r x) (q x)) :=
  ((Unary.times 8 hq).add (Unary.const 8)).mul
    (((Unary.times 2 ((Unary.times 2 hq).add (Unary.const 1))).mul hr).add (Unary.const 1))

private theorem polyBase {r q : Bits → ℕ} (hr : Unary r) (hq : Unary q) :
    Unary (fun x => tagBase (r x) (q x)) :=
  Unary.times 3 ((((polyLowEnd hr hq).add ((Unary.times 10 hq).add (Unary.const 8))).add
    (((Unary.times 8 hq).add (Unary.const 8)).mul (Unary.times 2 hq))).add (Unary.const 1))

private theorem polyBound {r q : Bits → ℕ} (hr : Unary r) (hq : Unary q) :
    Unary (fun x => loadBound (r x) (q x)) :=
  ((Unary.times 7 (polyBase hr hq)).add (polyLowEnd hr hq)).add
    ((Unary.times 10 hq).add (Unary.const 8))

private theorem polyDemand {r q g c i j : Bits → ℕ} {b : Bits → Bool}
    (hr : Unary r) (hq : Unary q) (hg : Unary g) (hc : Unary c) (hi : Unary i) (hj : Unary j)
    (hb : IsPolyTime b) : Unary (fun x => demand (r x) (q x) (g x) (c x) (i x) (j x) (b x)) := by
  have hS := (Unary.times 8 hq).add (Unary.const 8)
  have hK := (Unary.times 2 hq).add (Unary.const 1)
  have hV := (Unary.times 10 hq).add (Unary.const 8)
  have hB := polyBase hr hq
  have even := (hj.mod 1).decEq (Unary.const 0)
  have hL := (Unary.times 2 (hj.div 1)).add (Unary.const 1)
  have keyPoly : Unary (fun x => keyNat (q x) (i x) (j x) (b x)) := by
    unfold keyNat
    exact (hS.mul (((Unary.times 2 hK).mul hi).add hj)).add
      (Unary.iteProp even (Unary.const 0)
        (hL.add (Unary.ofBool hb)))
  let d (x : Bits) := 2 * (j x / 2) + 1 + (i x == 0).toNat
  have hd : Unary d := hL.add (Unary.ofBool (hi.eq (Unary.const 0)))
  have h₀ := (hB.add (polyLowEnd hr hq)).sub keyPoly
  have h₁ := (Unary.times 2 hB).add keyPoly
  have h₂ := (Unary.times 4 hB).add hV
  have h₃ := h₂.add (hS.mul (Unary.times 2 hq))
  have h₄ := (Unary.times 4 hB).add (Unary.times 2 hq)
  unfold demand
  exact Unary.iteProp (hc.decEq (Unary.const 0)) h₀ <|
    Unary.iteProp (hc.decEq (Unary.const 1)) h₁ <|
    Unary.iteProp (hi.ge hg) h₂ <| Unary.iteProp (hj.ge (Unary.times 2 hq)) h₃ <|
    Unary.iteProp even (h₄.sub hd) (h₄.add hd)

private def graphScan : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then [true, false] else [false])) (fun _ => []) ()

private def endpoints (es : List (ℕ × ℕ)) : List Bits :=
  es.flatMap fun e => [unary e.1, unary e.2]

private theorem graphScan_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    graphScan (encodeE n es) = delimit (unary n) ++ (endpoints es).flatMap delimit := by
  have frame (n : ℕ) (r : Bits) :
      graphScan (List.replicate n true ++ false :: r) = delimit (unary n) ++ graphScan r := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa only [List.replicate_succ, List.cons_append, graphScan, scan, unary, delimit,
        ite_true, List.nil_append] using congrArg (fun s => true :: false :: s) ih
  unfold encodeE
  rw [frame]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, endpoints, List.append_assoc, List.cons_append, List.nil_append]
    rw [frame, frame]
    congr 2

private theorem endpoints_get (es : List (ℕ × ℕ)) (j : ℕ) :
    ((endpoints es).getD (2 * j) []).length = (es.getD j (0, 0)).1 ∧
    ((endpoints es).getD (2 * j + 1) []).length = (es.getD j (0, 0)).2 := by
  induction es generalizing j with
  | nil => simp [endpoints, List.getD]
  | cons e es ih =>
    cases j with
    | zero => simp [endpoints, unary]
    | succ j =>
      convert ih j using 1 <;>
        simp [endpoints, show 2 * (j + 1) = 2 * j + 2 by omega, List.getD]

private def graphN (y : Bits) : ℕ := (firstFrame y).length

private def graphM (y : Bits) : ℕ := (marks [false] (afterFrame y)).length / 2

private def graphEdge (y : Bits) (k : ℕ) : ℕ × ℕ :=
  ((frameAt (encodeNat (2 * k)) (afterFrame y)).length,
    (frameAt (encodeNat (2 * k + 1)) (afterFrame y)).length)

private theorem graphFields (n : ℕ) (es : List (ℕ × ℕ)) :
    graphN (graphScan (encodeE n es)) = n ∧ graphM (graphScan (encodeE n es)) = es.length ∧
    ∀ k, graphEdge (graphScan (encodeE n es)) k = es.getD k (0, 0) := by
  rw [graphScan_spec]
  have hm : (endpoints es).length = 2 * es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      change (unary e.1 :: unary e.2 :: endpoints es).length = _
      simp only [List.length_cons, ih]
      omega
  refine ⟨by simp [graphN, unary], ?_, fun k => ?_⟩
  · simp only [graphM, afterFrame_delimit, List.flatMap_def, marks_frames]
    simp [hm]
  · unfold graphEdge frameAt
    rw [afterFrame_delimit]
    have hd : undelimitBlocks ((endpoints es).flatMap delimit) = some (endpoints es) := by
      simpa [List.flatMap_def] using undelimitBlocks_flatten_delimit (endpoints es)
    rw [hd]
    simp only [decode_encodeNat]
    exact Prod.ext (endpoints_get es k).1 (endpoints_get es k).2

private theorem polyGraphM {y : Bits → Bits} (hy : IsPolyTime y) :
    Unary (fun x => graphM (y x)) :=
  (unaryLength ((hy.comp polyAfterFrame).comp
    (polyBlocks [] (fun _ => []) (fun _ => [false])))).div 1

private theorem polyGraphN {y : Bits → Bits} (hy : IsPolyTime y) :
    Unary (fun x => graphN (y x)) := unaryLength (hy.comp polyFirstFrame)

private theorem polyGraphBit {y : Bits → Bits} (hy : IsPolyTime y) {i d : Bits → ℕ}
    (hi : Unary i) (hd : Unary d) :
    IsPolyTime (fun x => graphBit (graphN (y x)) (graphM (y x)) (graphEdge (y x)) (i x) (d x)) := by
  have n := polyGraphN hy
  have g := polyGroups n (polyGraphM hy)
  have k := (hd.sub g).div 2
  have c := (hd.sub g).mod 2
  have u := unaryLength (polyFrameAt (Unary.times 2 k).binary (hy.comp polyAfterFrame))
  have v := unaryLength (polyFrameAt ((Unary.times 2 k).add (Unary.const 1)).binary
    (hy.comp polyAfterFrame))
  have ig := hi.div 2
  simpa only [graphBit, graphEdge, decide_eq_true_eq, Bool.or_assoc, Function.comp_apply,
    show 2 + 1 = 3 by rfl] using
    polyIteB (hd.lt g) (ig.eq hd)
      (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and ((hi.mod 2).eq c)
        (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.or (ig.eq (n.add k))
          (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.or (ig.eq u) (ig.eq v))))

private def graphG (y : Bits) : ℕ := groups (graphN y) (graphM y)
private def graphQ (y : Bits) : ℕ := columns (graphN y) (graphM y)
private def graphR (y : Bits) : ℕ := graphG y * 3

private def graphDemand (y : Bits) (c i j : ℕ) : ℕ :=
  demand (graphR y) (graphQ y) (graphG y) c i j
    (graphBit (graphN y) (graphM y) (graphEdge y) i (j / 2))

private def rowsBits (y : Bits) : Bits :=
  (List.range 3).flatMap fun c =>
    (List.range (graphR y)).flatMap fun i =>
      (List.range (2 * graphQ y + 1)).flatMap fun j =>
        delimit (delimit (encodeNat (graphDemand y c i j)))

private theorem polyRowsBits : IsPolyTime rowsBits := by
  let rest (x : Bits) := afterFrame (afterFrame (afterFrame x))
  let j (x : Bits) := (firstFrame x).length
  let i (x : Bits) := (firstFrame (afterFrame x)).length
  let c (x : Bits) := (firstFrame (afterFrame (afterFrame x))).length
  have ha : IsPolyTime rest := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  have hj : Unary j := unaryLength polyFirstFrame
  have hi : Unary i := unaryLength (polyAfterFrame.comp polyFirstFrame)
  have hc : Unary c := unaryLength (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))
  have q {f : Bits → Bits} (hf : IsPolyTime f) : Unary (fun x => graphQ (f x)) :=
    polyColumns (polyGraphN hf) (polyGraphM hf)
  have g {f : Bits → Bits} (hf : IsPolyTime f) : Unary (fun x => graphG (f x)) :=
    polyGroups (polyGraphN hf) (polyGraphM hf)
  have r {f : Bits → Bits} (hf : IsPolyTime f) : Unary (fun x => graphR (f x)) := by
    simpa only [Unary, graphR, Nat.mul_comm 3] using Unary.times 3 (g hf)
  have hd : IsPolyTime (fun x => delimit (delimit
      (encodeNat (graphDemand (rest x) (c x) (i x) (j x))))) :=
    (polyDemand (r ha) (q ha) (g ha) hc hi hj (polyGraphBit ha hi (hj.div 1))).binary.comp
      (polyDelimit.comp polyDelimit)
  have h := polyEmitRange (Unary.const 3)
    (polyEmitRange (r polyAfterFrame) (polyEmitRange
      ((Unary.times 2 (q (polyAfterFrame.comp polyAfterFrame))).add (Unary.const 1)) hd))
  change IsPolyTime (fun y =>
    (List.range 3).flatMap fun c => (List.range (graphR y)).flatMap fun i =>
      (List.range (2 * graphQ y + 1)).flatMap fun j =>
        delimit (delimit (encodeNat (graphDemand y c i j))))
  simpa [rest, c, i, j, unary, firstFrame_delimit, afterFrame_delimit] using h

private def packSchedule (y : Bits) : Bits :=
  delimit (encodeNat 3) ++ (delimit (encodeNat 1) ++
    (delimit (delimit (encodeNat (loadBound (graphR y) (graphQ y)))) ++
      (delimit (rowsBits y) ++ encodeNat (graphR y * (2 * graphQ y + 1)))))

private theorem polyPackSchedule : IsPolyTime packSchedule := by
  have hG : Unary graphG := polyGroups (polyGraphN isPolyTime_id) (polyGraphM isPolyTime_id)
  have hQ : Unary graphQ := polyColumns (polyGraphN isPolyTime_id) (polyGraphM isPolyTime_id)
  have hR : Unary graphR := by
    simpa only [Unary, graphR, Nat.mul_comm 3] using Unary.times 3 hG
  exact polyPack (polyConst _) (polyPack (polyConst _)
    (polyPack ((polyBound hR hQ).binary.comp polyDelimit)
      (polyPack polyRowsBits (hR.mul ((Unary.times 2 hQ).add (Unary.const 1))).binary)))

private theorem ofFn_product {a b : ℕ} {X : Type} (f : Fin a × Fin b → X) :
    (List.ofFn fun i => f (finProdFinEquiv.symm i)) =
      (List.finRange a).flatMap fun i => (List.finRange b).map fun j => f (i, j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    let e : Fin (a + 1) × Fin b ≃ Fin ((a + 1) * b) := finProdFinEquiv
    let hsize : a * b + b = (a + 1) * b := (Nat.succ_mul a b).symm
    let F (i : Fin (a * b + b)) := f (e.symm (Fin.cast hsize i))
    have he : (List.ofFn fun i => f (e.symm i)) = List.ofFn F := by
      apply List.ext_getElem
      · simp [Nat.succ_mul]
      · intro i hi hj
        simp only [List.getElem_ofFn]
        rfl
    change (List.ofFn fun i => f (e.symm i)) = _
    rw [he, List.ofFn_add, List.finRange_succ_last, List.flatMap_append]
    simp only [List.flatMap_map, List.flatMap_singleton]
    rw [← ih (fun p => f (p.1.castSucc, p.2)), ← List.ofFn_eq_map]
    congr 1
    apply congrArg List.ofFn
    funext i
    apply congrArg f
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change a * b + i.val = i.val + b * a
    ac_rfl

private theorem range_as_fin (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem packSchedule_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    packSchedule (graphScan (encodeE n es)) =
      bitEncode (coverInstance (groups n es.length) (graphMatrix n es)) := by
  let y := graphScan (encodeE n es)
  obtain ⟨hN, hM, hE⟩ := graphFields n es
  change graphN y = n at hN
  change graphM y = es.length at hM
  have hEdge : graphEdge y = fun k => es.getD k (0, 0) := funext hE
  change packSchedule y = _
  have hn : graphG y = groups n es.length := by simp [graphG, hN, hM]
  have hq : graphQ y = columns n es.length := by simp [graphQ, hN, hM]
  have hr : graphR y = groups n es.length * 3 := congrArg (· * 3) hn
  have row (c : Fin 3) (i : Fin (groups n es.length * 3)) (j : Pos (columns n es.length)) :
      graphDemand y c.val i.val j.val =
        weight (groups n es.length) (graphMatrix n es) (c, i, j) := by
    have hj := j.isLt
    by_cases hd : j.val < 2 * columns n es.length
    · simp [graphDemand, graphMatrix, weight, bitAt, hr, hq, hn, hN, hM, hEdge,
        show j.val / 2 < columns n es.length by omega]
    · have he : j.val = 2 * columns n es.length := by omega
      simp [graphDemand, weight, demand, keyNat, hr, hq, hn, he]
  let R := groups n es.length * 3
  let Q := columns n es.length
  let w := weight (groups n es.length) (graphMatrix n es)
  let E : Fin 3 × Job R Q ≃ Fin (3 * (R * (2 * Q + 1))) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  have hrows : (List.ofFn fun i => [w (E.symm i)]) =
      (List.finRange 3).flatMap (fun c =>
        (List.finRange R).flatMap (fun i => (List.finRange (2 * Q + 1)).map
          (fun j => [w (c, i, j)]))) := by
    change (List.ofFn fun i =>
      (fun a : Fin 3 × Fin (R * (2 * Q + 1)) =>
        [w (a.1, finProdFinEquiv.symm a.2)]) (finProdFinEquiv.symm i)) = _
    rw [ofFn_product (fun a : Fin 3 × Fin (R * (2 * Q + 1)) =>
      [w (a.1, finProdFinEquiv.symm a.2)])]
    apply congrArg (fun h => (List.finRange 3).flatMap h)
    funext c
    rw [← List.ofFn_eq_map]
    exact ofFn_product (fun a : Job R Q => [w (c, a)])
  have hbits : rowsBits y = bitEncode (List.ofFn fun i => [w (E.symm i)]) := by
    rw [hrows]
    unfold rowsBits
    rw [hr, hq]
    simp only [range_as_fin, List.flatMap_map, bitEncode_eq_flatMap,
      List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      BinaryNatEncoding.bitEncode_nat, row]
    rfl
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  have single (k : ℕ) : bitEncode [k] = delimit (encodeNat k) := by
    simp [bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]
  unfold packSchedule
  rw [hbits, hr, hq]
  simp only [coverInstance, scheduleInstance, pair, single, BinaryNatEncoding.bitEncode_nat]
  rfl

/-- **SAT reduces to RESOURCE CONSTRAINED SCHEDULING for one resource and three processors.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS10], comment; Garey and
Johnson (1975). -/
public theorem satDec_polyManyOneRed_threeProcessorOneResourceScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorOneResourceSchedulingDec
    := by
  refine ⟨(packSchedule ∘ graphScan) ∘ reduceCol,
    isPolyTime_reduceCol.comp ((polyScan _ _ _ : IsPolyTime graphScan).comp polyPackSchedule),
    fun x => ?_⟩
  obtain ⟨n, es, hx, he⟩ := GraphColoring.Hardness.reduceCol_range x
  have ends : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(he e h).1, (he e h).2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx,
    packSchedule_spec, col3Dec_encodeE_eq_true, and_iff_right ends,
    colorable_iff_exists_colProper he, coverInstance_correct, graphMatrix_correct n es he]
  · unfold columns groups; omega
  · unfold groups; omega
  · omega

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceScheduling
