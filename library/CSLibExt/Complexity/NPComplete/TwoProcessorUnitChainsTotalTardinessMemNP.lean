/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two parallel machines, unit chains and total tardiness: NP membership

The certificate tabulates completion times, tardiness and prefix sums. A column of indices
lets the verifier quantify over jobs using only loops over frames. It checks that the indices
include the job count and are closed under predecessors. Lookups use positions, not labels,
so repeated labels cannot give conflicting answers. The short witness ranks occupied time
slots in increasing order, preserving ties and never increasing a completion time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardiness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests
open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessInstance Prec)
open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline)
open ChainsUnitTaskTardiness (IsChainLike ImmediatePredecessor)

private abbrev Word := List Bool

/-! ### The certificate check -/

private abbrev Instance := PrecedenceUnitTaskTardinessInstance
private abbrev Table := List (ℕ × ℕ × ℕ × ℕ)

private def finish (w : Table) (j : ℕ) := (w.getD j (0, 0, 0, 0)).2.1
private def late (w : Table) (j : ℕ) := (w.getD j (0, 0, 0, 0)).2.2.1
private def total (w : Table) (j : ℕ) := (w.getD j (0, 0, 0, 0)).2.2.2
private def due (i : Instance) (j : ℕ) := (i.1.1.getD j (0, 0, 0)).2.2

-- Each positive label points back to a predecessor, with a checked addition between them.
private def Accounting (i : Instance) (w : Table) : Prop :=
  total w 0 = 0 ∧
  (∃ r ∈ w, i.1.1.length = r.1 ∧ ¬ i.1.2 < total w r.1) ∧
  ∀ r ∈ w, r.1 = 0 ∨ ∃ q ∈ w, q.1 + 1 = r.1 ∧ total w q.1 + late w q.1 = total w r.1

private def Jobs (i : Instance) (w : Table) (p : ℕ → Prop) : Prop :=
  ∀ r ∈ w, r.1 < i.1.1.length → p r.1

private def Cover (i : Instance) (w : Table) (a b : ℕ) : Prop :=
  (a, b) ∈ i.2 ∧ Jobs i w fun c => ¬ ((a, c) ∈ i.2 ∧ (c, b) ∈ i.2)

private def OrderCheck (i : Instance) (w : Table) : Prop :=
  (∀ x ∈ i.1.1, x.1 = 1 ∧ x.2.1 = 1) ∧
  (∀ p ∈ i.2, p.1 < i.1.1.length ∧ p.2 < i.1.1.length) ∧
  (Jobs i w fun a => ¬ (a, a) ∈ i.2) ∧
  (Jobs i w fun a => Jobs i w fun b => Jobs i w fun c =>
    (a, b) ∈ i.2 → (b, c) ∈ i.2 → (a, c) ∈ i.2) ∧
  (Jobs i w fun t => Jobs i w fun a => Jobs i w fun b =>
    Cover i w a t → Cover i w b t → a = b) ∧
  (Jobs i w fun t => Jobs i w fun a => Jobs i w fun b =>
    Cover i w t a → Cover i w t b → a = b)

private def ScheduleCheck (i : Instance) (w : Table) : Prop :=
  (Jobs i w fun a => 0 < finish w a ∧
    ((¬ due i a < finish w a) ∧ late w a = 0 ∨ due i a + late w a = finish w a)) ∧
  (Jobs i w fun a => Jobs i w fun b => (a, b) ∈ i.2 → finish w a < finish w b) ∧
  (Jobs i w fun a => Jobs i w fun b => Jobs i w fun c =>
    finish w a = finish w b → finish w a = finish w c → a = b ∨ a = c ∨ b = c)

private def Check (i : Instance) (w : Table) : Prop :=
  Accounting i w ∧ OrderCheck i w ∧ ScheduleCheck i w

private theorem tests_check : Checks (fun z : Instance × Table => Check z.1 z.2) := by
  unfold Check Accounting OrderCheck ScheduleCheck Cover Jobs finish late total due
  repeat' first
    | apply Checks.all
    | apply Checks.any
    | apply Checks.and
    | apply Checks.or
    | apply Checks.not
    | apply Checks.imp
    | apply Checks.lengthEq
    | apply Checks.edge
    | apply Checks.eq
    | apply Checks.lt
    | exact Reads.self
    | apply Reads.const
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Readable.get
    | apply Decoded.Readable.len
    | apply Decoded.Readable.add

/-! ### Semantics of the check -/

private theorem labelled {i : Instance} {w : Table} (h : Accounting i w)
    {j : ℕ} (hj : j ≤ i.1.1.length) : ∃ r ∈ w, r.1 = j := by
  induction hj using Nat.decreasingInduction with
  | self =>
    obtain ⟨r, hr, he, -⟩ := h.2.1
    exact ⟨r, hr, he.symm⟩
  | of_succ k _ ih =>
    obtain ⟨r, hr, he⟩ := ih
    obtain hz | ⟨q, hq, hs, -⟩ := h.2.2 r hr
    · omega
    · exact ⟨q, hq, by omega⟩

private theorem jobs_iff {i : Instance} {w : Table} (h : Accounting i w) (p : ℕ → Prop) :
    Jobs i w p ↔ ∀ t : Task i.1, p t.val := by
  constructor
  · intro hp t
    obtain ⟨r, hr, he⟩ := labelled h t.isLt.le
    exact he ▸ hp r hr (by rw [he]; exact t.isLt)
  · exact fun hp r _ hr => hp ⟨r.1, hr⟩

private theorem sum_le {i : Instance} {w : Table} (h : Accounting i w) :
    ∑ t : Task i.1, late w t.val ≤ i.1.2 := by
  have pref (j : ℕ) (hj : j ≤ i.1.1.length) : ∑ k ∈ Finset.range j, late w k = total w j := by
    induction j with
    | zero => simpa using h.1.symm
    | succ j ih =>
      obtain ⟨r, hr, he⟩ := labelled h hj
      obtain hz | ⟨q, -, hs, ha⟩ := h.2.2 r hr
      · omega
      · rw [Finset.sum_range_succ, ih (by omega)]
        rwa [he, show q.1 = j by omega] at ha
  obtain ⟨r, -, he, hb⟩ := h.2.1
  rw [Fin.sum_univ_eq_sum_range (late w), pref _ le_rfl, he]
  exact not_lt.mp hb

private theorem order_iff {i : Instance} {w : Table} (h : Accounting i w) :
    OrderCheck i w ↔ WellFormed i := by
  simp only [OrderCheck, Cover, jobs_iff h, Fin.val_inj]
  constructor
  · rintro ⟨ha, hb, hirr, htr, hp, hs⟩
    exact ⟨ha, hb, { irrefl := hirr, trans := htr }, hp, hs⟩
  · rintro ⟨ha, hb, ho, hp, hs⟩
    exact ⟨ha, hb, ho.irrefl, ho.trans, hp, hs⟩

-- With unit lengths, capacity fails exactly when three distinct jobs finish together.
private def Fits {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ a b c, f a = f b → f a = f c → a = b ∨ a = c ∨ b = c

private theorem fits_iff {n : ℕ} (σ : Fin n → ℕ) :
    Fits (fun t => σ t + 1) ↔
      ∀ u, (Finset.univ.filter fun t => σ t ≤ u ∧ u < σ t + 1).card ≤ 2 := by
  simp only [Fits, ← not_lt, Finset.two_lt_card_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro h u ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    exact (h a b c (by omega) (by omega)).elim hab (fun e => e.elim hac hbc)
  · intro h a b c hab hac
    by_contra! hn
    exact h (σ a) ⟨a, b, c, by omega, by omega, by omega, hn⟩

private def Schedule (i : Instance) (f : Task i.1 → ℕ) : Prop :=
  (∀ t, 0 < f t) ∧ (∀ a b, Prec i a b → f a < f b) ∧ Fits f ∧
  ∑ t, (f t - deadline i.1 t) ≤ i.1.2

private theorem feasible_iff {i : Instance} (hw : WellFormed i) :
    TwoProcessorUnitChainsTotalTardinessFeasible i ↔ ∃ f, Schedule i f := by
  have hl (t : Task i.1) : taskLength i.1 t = 1 := (hw.1 _ (List.get_mem _ t)).1
  have hw' (t : Task i.1) : weight i.1 t = 1 := (hw.1 _ (List.get_mem _ t)).2
  have hs (σ : Task i.1 → ℕ) :
      ∑ t ∈ Finset.univ.filter (fun t => deadline i.1 t < σ t + 1), (σ t + 1 - deadline i.1 t) =
      ∑ t, (σ t + 1 - deadline i.1 t) :=
    Finset.sum_filter_of_ne fun t _ ht => by omega
  simp only [TwoProcessorUnitChainsTotalTardinessFeasible, hl, hw', mul_one, hs, ← fits_iff]
  constructor
  · rintro ⟨σ, hc, hp, hk⟩
    exact ⟨fun t => σ t + 1, fun _ => Nat.succ_pos _, fun a b h => Nat.lt_succ_of_le (hp a b h),
      hc, hk⟩
  · rintro ⟨f, hf, hp, hc, hk⟩
    refine ⟨fun t => f t - 1, ?_⟩
    have he (t) : f t - 1 + 1 = f t := Nat.sub_add_cancel (hf t)
    simp only [he]
    exact ⟨hc, fun a b h => by have := hp a b h; omega, hk⟩

private theorem due_eq (i : Instance) (t : Task i.1) : due i t.val = deadline i.1 t := by
  rw [due, List.getD_eq_getElem _ _ t.isLt]
  rfl

private theorem sound {i : Instance} {w : Table} (h : Check i w) :
    WellFormed i ∧ TwoProcessorUnitChainsTotalTardinessFeasible i := by
  obtain ⟨ha, ho, hs⟩ := h
  have hw := (order_iff ha).mp ho
  simp only [ScheduleCheck, jobs_iff ha, Fin.val_inj, due_eq] at hs
  obtain ⟨hrow, hp, hc⟩ := hs
  refine ⟨hw, (feasible_iff hw).mpr ⟨fun t => finish w t.val, fun t => (hrow t).1, hp, hc, ?_⟩⟩
  refine le_trans (Finset.sum_le_sum fun t _ => ?_) (sum_le ha)
  have := (hrow t).2
  dsimp only
  omega

/-! ### A short certificate -/

private theorem compress {i : Instance} {f : Task i.1 → ℕ} (h : Schedule i f) :
    ∃ g, Schedule i g ∧ ∀ t, g t ≤ i.1.1.length := by
  let s := Finset.univ.image f
  let slots := fun t => s.filter fun u => u ≤ f t
  let g := fun t => (slots t).card
  have mem (t) : f t ∈ slots t := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
    (Finset.mem_univ t), le_rfl⟩
  have mono (a b) (hab : f a < f b) : g a < g b := by
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun _ _ hu => hu.trans hab.le), fun hsub => ?_⟩
    exact hab.not_ge (Finset.mem_filter.mp (hsub (mem b))).2
  have reflect (a b) (he : g a = g b) : f a = f b := by
    rcases lt_trichotomy (f a) (f b) with hl | heq | hg
    · exact ((mono _ _ hl).ne he).elim
    · exact heq
    · exact ((mono _ _ hg).ne he.symm).elim
  refine ⟨g, ⟨fun t => Finset.card_pos.mpr ⟨_, mem t⟩, fun a b hp => mono _ _ (h.2.1 a b hp),
    fun a b c hab hac => h.2.2.1 a b c (reflect _ _ hab) (reflect _ _ hac), ?_⟩, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun t _ => Nat.sub_le_sub_right ?_ _) h.2.2.2
    have sub : slots t ⊆ Finset.Icc 1 (f t) := by
      intro u hu
      obtain ⟨hs, hle⟩ := Finset.mem_filter.mp hu
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_Icc.mpr ⟨h.1 v, hle⟩
    simpa [Nat.card_Icc] using Finset.card_le_card sub
  · intro t
    exact (Finset.card_filter_le s _).trans (Finset.card_image_le.trans (Finset.card_fin _).le)

private def penalty (i : Instance) (f : ℕ → ℕ) (j : ℕ) := f j - due i j

private def pref (i : Instance) (f : ℕ → ℕ) (j : ℕ) :=
  ∑ k ∈ Finset.range j, penalty i f k

private def recordAt (i : Instance) (f : ℕ → ℕ) (j : ℕ) :=
  (j, f j, penalty i f j, pref i f j)

private def table (i : Instance) (f : ℕ → ℕ) : Table :=
  (List.range (i.1.1.length + 1)).map (recordAt i f)

private theorem table_get (i : Instance) (f : ℕ → ℕ) {j : ℕ} (hj : j ≤ i.1.1.length) :
    (table i f).getD j (0, 0, 0, 0) = recordAt i f j := by
  unfold table
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]

private theorem table_accounting (i : Instance) (f : ℕ → ℕ) (hk : pref i f i.1.1.length ≤ i.1.2) :
    Accounting i (table i f) := by
  have hm (j : ℕ) (hj : j ≤ i.1.1.length) : recordAt i f j ∈ table i f :=
    List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨?_, ⟨_, hm _ le_rfl, rfl, ?_⟩, ?_⟩
  · rw [total, table_get i f (Nat.zero_le _)]
    simp [recordAt, pref]
  · change ¬ i.1.2 < total (table i f) i.1.1.length
    rw [total, table_get i f le_rfl]
    exact not_lt.mpr hk
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have hj' := Nat.le_of_lt_succ (List.mem_range.mp hj)
    cases j with
    | zero => exact Or.inl rfl
    | succ j =>
      have hj : j ≤ i.1.1.length := by omega
      refine Or.inr ⟨_, hm _ hj, rfl, ?_⟩
      simp only [total, late, recordAt, table_get i f hj, table_get i f hj', pref,
        Finset.sum_range_succ]

private theorem table_check {i : Instance} (hw : WellFormed i) (f : ℕ → ℕ)
    (hs : Schedule i (fun t => f t.val)) : Check i (table i f) := by
  have hsum : pref i f i.1.1.length ≤ i.1.2 := by
    rw [pref, ← Fin.sum_univ_eq_sum_range]
    simpa only [penalty, due_eq] using hs.2.2.2
  have ha := table_accounting i f hsum
  refine ⟨ha, (order_iff ha).mpr hw, ?_⟩
  have hfin (t : Task i.1) : finish (table i f) t.val = f t.val := by
    rw [finish, table_get i f t.isLt.le]; rfl
  simp only [ScheduleCheck, jobs_iff ha, Fin.val_inj, hfin]
  refine ⟨fun t => ⟨hs.1 t, ?_⟩, hs.2.1, hs.2.2.1⟩
  rw [late, table_get i f t.isLt.le]
  simp only [recordAt, penalty]
  omega

-- The first three fields are at most n; each prefix sum is at most n². Bounding binary
-- lengths by values already gives a cubic bound, including all delimiters.
private theorem short {x : Word} {i : Instance} (hx : bitDecode x = some i)
    (f : ℕ → ℕ) (hf : ∀ j, f j ≤ i.1.1.length) :
    (bitEncode (table i f)).length ≤
      (x.length + 1) * (2 * (6 * x.length + x.length * x.length + 3) + 1) := by
  have hn : i.1.1.length ≤ x.length := by
    apply (decoded_fst_list_length_le (decode_pair_fields hx).1).trans
    have := length_frames x
    omega
  refine le_trans (length_bitEncode_list_le (l := table i f)
    (m := 6 * x.length + x.length * x.length + 3) ?_) ?_
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have hj' := (Nat.le_of_lt_succ (List.mem_range.mp hj)).trans hn
    have hlate (k) : penalty i f k ≤ x.length := (Nat.sub_le _ _).trans ((hf k).trans hn)
    have hp : pref i f j ≤ x.length * x.length := by
      have h := Finset.sum_le_card_nsmul (Finset.range j) (penalty i f) x.length
        (fun k _ => hlate k)
      rw [Finset.card_range, smul_eq_mul] at h
      exact h.trans (Nat.mul_le_mul_right _ hj')
    have h₁ := (size_le_self j).trans hj'
    have h₂ := (size_le_self (f j)).trans ((hf j).trans hn)
    have h₃ := (size_le_self _).trans (hlate j)
    have h₄ := (size_le_self _).trans hp
    simp only [recordAt, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  · exact Nat.mul_le_mul_right _ (by simpa [table] using hn)

private theorem complete {x : Word} {i : Instance} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hs : TwoProcessorUnitChainsTotalTardinessFeasible i) :
    ∃ w, (bitEncode w).length ≤
      (x.length + 1) * (2 * (6 * x.length + x.length * x.length + 3) + 1) ∧ Check i w := by
  obtain ⟨_, h⟩ := (feasible_iff hw).mp hs
  obtain ⟨g, hg, hb⟩ := compress h
  let f (j : ℕ) := if hj : j < i.1.1.length then g ⟨j, hj⟩ else 0
  have hfg : (fun t : Task i.1 => f t.val) = g := funext fun t => by simp [f]
  refine ⟨table i f, short hx f ?_, table_check hw f (by rwa [hfg])⟩
  intro j
  unfold f
  split
  · exact hb _
  · exact Nat.zero_le _

/-- **TWO PARALLEL MACHINES, UNIT CHAINS, TOTAL TARDINESS `P2|chains;p_i=1|ΣT_i` belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitChainsTotalTardiness_mem_NP :
    twoProcessorUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP := by
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have ht := polyDecodable_prod polyDecodable_nat hp
  have hi : PolyDecodable Instance := polyDecodable_prod
    (polyDecodable_prod (polyDecodable_list ht) polyDecodable_nat) (polyDecodable_list hp)
  have hw : PolyDecodable Table := polyDecodable_list (polyDecodable_prod polyDecodable_nat ht)
  let X := Polynomial.X (R := ℕ)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧
    TwoProcessorUnitChainsTotalTardinessFeasible i) (check := Check) hi hw
    ((X + 1) * (Polynomial.C 2 * (Polynomial.C 6 * X + X * X + Polynomial.C 3) + 1))
    (fun x => ?_) tests_check (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [twoProcessorUnitChainsTotalTardinessDec, hx]
  · obtain ⟨t, ht, hc⟩ := complete hx hg.1 hg.2
    exact ⟨t, hc, by simpa [X] using ht⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardiness
