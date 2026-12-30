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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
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
  have hc := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun u _ => hp u).mp
    (by rw [← Finset.card_eq_sum_card_fiberwise (by simp)]; simpa using hn)
  have hw := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun u _ => hr u).mp
    (by rw [Finset.sum_fiberwise]; simpa using ht)
  exact ⟨fun u => hc u (Finset.mem_univ u), fun u => hw u (Finset.mem_univ u)⟩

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

private def nextPos {q : ℕ} : Equiv.Perm (Pos q) := finRotate (2 * q + 1)

private theorem nextPos_val {q : ℕ} (j : Pos q) :
    (nextPos j).val = if j.val < 2 * q then j.val + 1 else 0 := by
  rcases eq_or_ne j (Fin.last _) with rfl | h
  · simp [nextPos]
  · rw [nextPos, coe_finRotate_of_ne_last h, ite_eq_left (Fin.val_lt_last h)]

private theorem nextPos_ne {q : ℕ} (hq : 0 < q) (j : Pos q) : nextPos j ≠ j := by
  intro h
  have hj := nextPos_val j
  rw [h] at hj
  split at hj <;> omega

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
  have hz := Int.eq_zero_of_abs_lt_dvd (m := M) ⟨-k, by linarith⟩ (abs_lt.mpr he)
  simpa [hz, hM.ne'] using h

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
  unfold takeToken
  by_cases h : j.val < 2 * q
  · simp only [h, dite_true, ite_true, nextPos_val, key, stamp, tokenWeight, phase, residue,
      marker]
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
    simp [he, nextPos_val, key, stamp, tokenWeight, phase, residue, marker]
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
    exact Or.inr ⟨Prod.ext he.symm (Fin.ext (by simp [nextPos_val, hj', hk'])),
      by simp [takeToken, hj']⟩
  | digit j v =>
    have hj' : a.2.val < 2 * q := by simp [phase] at hjk; omega
    have hnext : b = (a.1, nextPos a.2) := by
      refine Prod.ext he.symm (Fin.ext ?_)
      simp [nextPos_val, hj']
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

private def shifted {q r : ℕ} (act : Fin r → Bool) : Equiv.Perm (Job r q) :=
  Equiv.prodShear (Equiv.refl _) fun i => if act i then nextPos else Equiv.refl _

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
      have hn : nextPos (⟨v, by omega⟩ : Pos q) = ⟨v + 1, hv⟩ := Fin.ext (by simp [nextPos_val, hs])
      exact hn ▸ prop i ⟨v, by omega⟩ (hprev (by omega))
    exact Nat.le_induction (motive := fun v _ => P v) hstart hstep k.val hle k.isLt
  have iff_move (i : Fin r) (j : Pos q) : moves i j ↔ moves i 0 := by
    refine ⟨fun hj => ?_, fun h0 => later i 0 j (Nat.zero_le _) h0⟩
    let k : Pos q := ⟨2 * q, by omega⟩
    have hk : j.val ≤ k.val := by have := j.isLt; dsimp [k]; omega
    have hn : nextPos k = 0 := finRotate_last
    exact hn ▸ prop i k (later i j k hk hj)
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
    exact ⟨Equiv.ofFiberEquiv fun t => Fintype.equivOfCardEq (h t), Equiv.ofFiberEquiv_map _⟩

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
    simp only [stock, ite_eq_left hi]
    change (∑ j, tokenWeight (takeToken (f i) j)) = 0
    simp only [show ∀ j, tokenWeight (takeToken (f i) j) =
      key f (i, j) - key f (i, nextPos j) from fun j => (stamp_step f (i, j)).symm,
      Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp nextPos fun j => key f (i, j)).symm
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
    refine ⟨shifted act, c, fun a => ?_⟩
    rw [hc]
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

private theorem graphMatrix_correct (n : ℕ) (es : List (ℕ × ℕ))
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ a, IsCover (graphMatrix n es) (groups n es.length) a) ↔ ∃ c, ColProper c es := by
  let G := groups n es.length
  let Q := columns n es.length
  let idx (g : Fin G) (c : Fin 3) : Fin (G * 3) := finProdFinEquiv (g, c)
  let group (i : Fin (G * 3)) : Fin G := i.divNat
  let color (i : Fin (G * 3)) : Fin 3 := i.modNat
  have inv (i : Fin (G * 3)) : idx (group i) (color i) = i := finProdFinEquiv.apply_symm_apply i
  have pidx (g : Fin G) (c : Fin 3) : group (idx g c) = g ∧ color (idx g c) = c :=
    Prod.ext_iff.mp (finProdFinEquiv.symm_apply_apply (g, c))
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
      simpa [gspec] using (Fintype.existsUnique_iff_card_one _).mpr (ha (gd g))
    let chosen (g : Fin G) := Classical.choose (unique g).exists
    have hc (g : Fin G) : a (chosen g) = true ∧ group (chosen g) = g :=
      Classical.choose_spec (unique g).exists
    let tint (k : ℕ) : Fin 3 := if h : k < G then color (chosen ⟨k, h⟩) else 0
    refine ⟨tint, fun e hem hsame => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hem
    have esame : color (chosen (u j)) = color (chosen (v j)) := by
      simpa [tint, u, v, List.get_eq_getElem, (u j).isLt, (v j).isLt] using hsame
    have h := (Fintype.existsUnique_iff_card_one _).mpr (ha (ed j (color (chosen (u j)))))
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
    · rw [← Fintype.existsUnique_iff_card_one]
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

open ComplexityTheory Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open StreamScan

private abbrev Bits := List Bool

private def unary (n : ℕ) : Bits := List.replicate n false

-- An encoded graph is a sequence of unary numbers, each a run of ones closed by a zero.
-- The scan writes the canonical encoding of the list of these numbers as strings of zeros.
private def graphScan : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then [true, true, true, false, true, false] else [false]))
    (fun _ => []) ()

private def endpoints (es : List (ℕ × ℕ)) : List Bits :=
  es.flatMap fun e => [unary e.1, unary e.2]

private theorem graphScan_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    graphScan (encodeE n es) = bitEncode (unary n :: endpoints es) := by
  have run (n : ℕ) (r : Bits) :
      graphScan (List.replicate n true ++ false :: r) =
        delimit (bitEncode (unary n)) ++ graphScan r := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [graphScan, scan, unary, List.replicate_succ, PolyRaw.encode_cons,
        PolyRaw.encode_bool, delimit] using ih
  rw [PolyRaw.encode_cons, encodeE, run]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih => simp [run, ih, endpoints, PolyRaw.encode_cons]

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

-- The number of tasks of each type, which is also the deadline.
private def taskCount (n m : ℕ) : ℕ := groups n m * 3 * (2 * columns n m + 1)

-- The schedule of a graph listed as its number of vertices and then the endpoints of each edge,
-- all in unary. The type of task `k` is `k / taskCount n m`, and the remainder gives its row and
-- position.
private def emit (L : List Bits) : ResourceConstrainedSchedulingInstance :=
  let n := (L.headD []).length
  let m := L.length / 2
  let q := columns n m
  let t := taskCount n m
  (3, 1, [loadBound (groups n m * 3) q], (List.range (3 * t)).map fun k =>
    let i := k % t / (2 * q + 1)
    let j := k % t % (2 * q + 1)
    [demand (groups n m * 3) q (groups n m) (k / t) i j (graphBit n m (fun e =>
      ((L.getD (2 * e + 1) []).length, (L.getD (2 * e + 2) []).length)) i (j / 2))], t)

attribute [local fun_prop] BinaryNatGcd.mod2 BinaryNatGcd.le2

@[local fun_prop]
private theorem polyBeq {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun a => f a == g a := hf.decide_eq hg

@[local fun_prop]
private theorem polyToNat {α : Type} [BitstringEncoding α] {b : α → Bool} (hb : PolyRaw b) :
    PolyRaw fun a => (b a).toNat :=
  (hb.ite (.const 1) (.const 0)).congr fun a => by cases b a <;> rfl

private theorem polyEmit : PolyRaw emit := by
  have ht : PolyRaw fun L : List Bits => 3 * taskCount (L.headD []).length (L.length / 2) := by
    unfold taskCount columns groups
    fun_prop
  have hr := ht.range (.C 9 * ((.C 2 * .X + 1) * (.C 10 * .X + 3))) fun L => by
    have hL := PolyRaw.length_le_encode_list L
    have hn : (L.headD []).length ≤ (bitEncode L).length := by
      cases L with
      | nil => simp
      | cons u L =>
        have := PolyRaw.length_le_encode_list u
        simp only [List.headD_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
        omega
    simp only [taskCount, columns, groups, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    generalize (bitEncode L).length = N at *
    calc
      _ = 9 * (((L.headD []).length + L.length / 2 + 1) *
          (2 * ((L.headD []).length + L.length / 2 + 1 + 3 * (L.length / 2)) + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 9 (Nat.mul_le_mul (by omega) (by omega))
  unfold emit
  simp only
  refine .pair (.const _) (.pair (.const _) (.pair ?_ (.pair (.listMap hr ?_) ?_)))
  · unfold loadBound tagBase lowEnd tokenOffset columns groups
    fun_prop
  · unfold demand keyNat tagBase lowEnd tokenOffset graphBit taskCount columns groups
    fun_prop
  · unfold taskCount columns groups
    fun_prop

private theorem emit_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    emit (unary n :: endpoints es) =
      coverInstance (groups n es.length) (graphMatrix n es) := by
  have hm : (unary n :: endpoints es).length / 2 = es.length := by
    simp [endpoints, List.length_flatMap]
    omega
  have hn : ((unary n :: endpoints es).headD []).length = n := by simp [unary]
  have he (e : ℕ) : (((unary n :: endpoints es).getD (2 * e + 1) []).length,
      ((unary n :: endpoints es).getD (2 * e + 2) []).length) = es.getD e (0, 0) :=
    Prod.ext (endpoints_get es e).1 (endpoints_get es e).2
  unfold emit coverInstance scheduleInstance
  simp only [hm, hn, he, Prod.mk.injEq, true_and]
  refine ⟨?_, rfl⟩
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun k _ => congrArg (fun d => [d]) ?_
  let a := (((Equiv.refl (Fin 3)).prodCongr finProdFinEquiv).trans finProdFinEquiv).symm k
  change demand _ _ _ a.1.val a.2.1.val a.2.2.val
    (graphBit n es.length _ a.2.1.val (a.2.2.val / 2)) = weight _ _ a
  have hj := a.2.2.isLt
  by_cases hd : a.2.2.val / 2 < columns n es.length
  · simp [weight, bitAt, hd, graphMatrix]
  · have hj' : a.2.2.val = 2 * columns n es.length := by omega
    simp [weight, demand, keyNat, hj']

/-- **SAT reduces to RESOURCE CONSTRAINED SCHEDULING for one resource and three processors.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS10], comment; Garey and
Johnson (1975). -/
public theorem satDec_polyManyOneRed_threeProcessorOneResourceScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorOneResourceSchedulingDec
    := by
  obtain ⟨F, hF, hFe⟩ := polyEmit
  refine ⟨F ∘ graphScan ∘ reduceCol,
    (isPolyTime_reduceCol.comp (polyScan _ _ _)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, he⟩ := GraphColoring.Hardness.reduceCol_range x
  have ends : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(he e h).1, (he e h).2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx,
    graphScan_spec, hFe, emit_spec, col3Dec_encodeE_eq_true, and_iff_right ends,
    colorable_iff_exists_colProper he, coverInstance_correct, graphMatrix_correct n es he]
  · unfold columns groups; omega
  · unfold groups; omega
  · omega

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorOneResourceScheduling
