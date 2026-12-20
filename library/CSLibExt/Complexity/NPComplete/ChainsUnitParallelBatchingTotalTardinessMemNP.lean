/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

/-!
# NP membership for parallel batching with chain precedence and total tardiness

Compress occupied slots to consecutive times. This bounds both completion times and delays by
the number of jobs. A certificate gives each job a lane in its batch and accounts for delay
with a running total. Unary lists witness the small additions by concatenation; a large binary
due date never needs to be written out in unary when the job is on time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline)
open PrecedenceUnitTaskTardiness (Prec)

/-! ### Interpreting checks on decoded rows

The context is the input paired with the rows bound by the surrounding loops. The raw maps need
only agree with the projections and tests on successful decodes, not just canonical encodings.
-/

section

variable {Γ α β : Type} [BitstringEncoding Γ] [BitstringEncoding α] [BitstringEncoding β]

private def Reads (f : Γ → α) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → bitDecode (g s) = some (f x)

private def Checks (P : Γ → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → (g s = true ↔ P x)

private theorem Reads.input : Reads (fun x : Γ => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.fixed (a : α) : Reads (fun _ : Γ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Reads.fst {f : Γ → α × β} (h : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s x hx => (decode_pair_fields (he s x hx)).1⟩

private theorem Reads.snd {f : Γ → α × β} (h : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s x hx => (decode_pair_fields (he s x hx)).2⟩

private theorem Reads.append {f g : Γ → List α} (hf : Reads f) (hg : Reads g) :
    Reads (fun x => f x ++ g x) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  refine ⟨_, polyAppend ha hb, fun s x hx => ?_⟩
  have h₁ := ea s x hx
  have h₂ := eb s x hx
  change (undelimitBlocks (a s)).bind (List.mapM bitDecode) = _ at h₁
  change (undelimitBlocks (b s)).bind (List.mapM bitDecode) = _ at h₂
  obtain ⟨u, hu, eu⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨v, hv, ev⟩ := Option.bind_eq_some_iff.mp h₂
  change (undelimitBlocks (a s ++ b s)).bind (List.mapM bitDecode) = _
  rw [blocks_decode_sound hu, blocks_decode_sound hv, ← List.flatten_append, ← List.map_append,
    undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, eu, ev]
  rfl

private theorem Reads.get {f : Γ → List α} {j : Γ → ℕ} (hf : Reads f) (hj : Reads j) (d : α) :
    Reads (fun x => (f x).getD (j x) d) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hb ha) (polyFrameAt hb ha) (polyConst (bitEncode d)),
    fun s x hx => ?_⟩
  have e : decodeNat (b s) = j x := Option.some.inj (eb s x hx)
  dsimp only
  rw [frameLt_decode (ea s x hx), ← e, List.getD_eq_getElem?_getD]
  by_cases h : decodeNat (b s) < (f x).length
  · simpa [h, List.getElem?_eq_getElem h] using frameAt_decode (j := b s) (ea s x hx) h
  · simp [h]

variable {P Q : Γ → Prop}

private theorem Checks.and (hp : Checks P) (hq : Checks Q) : Checks (fun x => P x ∧ Q x) := by
  obtain ⟨a, ha, ea⟩ := hp
  obtain ⟨b, hb, eb⟩ := hq
  exact ⟨_, combine Bool.and ha hb, fun s x hx => by simp [ea s x hx, eb s x hx]⟩

private theorem Checks.not (hp : Checks P) : Checks (fun x => ¬P x) := by
  obtain ⟨a, ha, ea⟩ := hp
  exact ⟨_, polyNotB ha, fun s x hx => by simp [← ea s x hx]⟩

private theorem Checks.imp (hp : Checks P) (hq : Checks Q) : Checks (fun x => P x → Q x) := by
  simpa only [not_and, not_not] using (hp.and hq.not).not

private theorem Checks.all {f : Γ → List α} {R : Γ → α → Prop} (hf : Reads f)
    (hr : Checks (fun y : Γ × α => R y.1 y.2)) : Checks (fun x => ∀ a ∈ f x, R x a) := by
  classical
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨r, hr, er⟩ := hr
  refine ⟨_, polyAllF (P := fun c b => r (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hr)
    (show IsPolyTime (id : Bits → Bits) from ⟨Turing.idComputableInPolyTime bitEncode⟩) hg,
    fun s x hx => ?_⟩
  rw [allF_decode (Q := fun a => decide (R x a)) (eg s x hx) ?_]
  · simp
  intro b a ha
  apply Bool.eq_iff_iff.mpr
  rw [er _ (x, a) (by simp [bitDecode_prod_eq, hx, ha]), decide_eq_true_eq]

private theorem Checks.some {f : Γ → List α} {R : Γ → α → Prop} (hf : Reads f)
    (hr : Checks (fun y : Γ × α => R y.1 y.2)) : Checks (fun x => ∃ a ∈ f x, R x a) := by
  simpa only [not_forall, exists_prop, not_not] using
    (Checks.all (R := fun x a => ¬R x a) hf hr.not).not

private theorem Reads.eq {f g : Γ → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun x => f x = g x) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  refine ⟨_, polyNatEq ha hb, fun s x hx => ?_⟩
  have e₁ : decodeNat (a s) = f x := Option.some.inj (ea s x hx)
  have e₂ : decodeNat (b s) = g x := Option.some.inj (eb s x hx)
  simp [e₁, e₂]

private theorem Reads.lt {f g : Γ → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun x => f x < g x) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hg
  refine ⟨_, polyNatLt ha hb, fun s x hx => ?_⟩
  have e₁ : decodeNat (a s) = f x := Option.some.inj (ea s x hx)
  have e₂ : decodeNat (b s) = g x := Option.some.inj (eb s x hx)
  simp [e₁, e₂]

private theorem Reads.count {f : Γ → List α} {j : Γ → ℕ} (hf : Reads f) (hj : Reads j) :
    Checks (fun x => (f x).length = j x) := by
  obtain ⟨a, ha, ea⟩ := hf
  obtain ⟨b, hb, eb⟩ := hj
  refine ⟨_, polyFrameCountEq hb ha, fun s x hx => ?_⟩
  have e : decodeNat (b s) = j x := Option.some.inj (eb s x hx)
  rw [frameCountEq_decode (ea s x hx), e, decide_eq_true_eq]

private theorem Reads.add {f g : Γ → Bits} {j : Γ → ℕ} (hf : Reads f) (hg : Reads g)
    (hj : Reads j) : Checks (fun x => (f x).length + (g x).length = j x) := by
  simpa only [List.length_append] using (hf.append hg).count hj

private theorem Reads.next {f : Γ → Bits} {j : Γ → ℕ} (hf : Reads f) (hj : Reads j) :
    Checks (fun x => (f x).length + 1 = j x) :=
  hf.add (Reads.fixed [false]) hj

private theorem Reads.edge {e : Γ → List (ℕ × ℕ)} {a b : Γ → ℕ}
    (he : Reads e) (ha : Reads a) (hb : Reads b) : Checks (fun x => (a x, b x) ∈ e x) := by
  have h : Checks (fun x => ∃ p ∈ e x, p.1 = a x ∧ p.2 = b x) := by
    apply Checks.some he
    obtain ⟨f, hf, ef⟩ := ha
    obtain ⟨g, hg, eg⟩ := hb
    refine Checks.and (Reads.eq Reads.input.snd.fst ?_) (Reads.eq Reads.input.snd.snd ?_)
    · exact ⟨_, polyFirstFrame.comp hf, fun s y hy => ef _ _ (decode_pair_fields hy).1⟩
    · exact ⟨_, polyFirstFrame.comp hg, fun s y hy => eg _ _ (decode_pair_fields hy).1⟩
  convert h using 1
  funext x
  exact propext ⟨fun hx => ⟨_, hx, rfl, rfl⟩, by rintro ⟨⟨_, _⟩, hm, rfl, rfl⟩; exact hm⟩

end

/-! ### Certificate and local checks -/

private abbrev Instance := ChainsUnitParallelBatchingTotalTardinessInstance
private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := (ℕ × ℕ × ℕ × ℕ) × Bits × Bits × Bits × Bits
private abbrev Cert := ℕ × List Row

-- The four numbers are job index, completion, lane and cumulative charge. The four lists
-- witness index, due date (only if late), delay and charge before this job, respectively.
private abbrev idx (r : Row) := r.1.1
private abbrev finish (r : Row) := r.1.2.1
private abbrev lane (r : Row) := r.1.2.2.1
private abbrev total (r : Row) := r.1.2.2.2
private abbrev ticks (r : Row) := r.2.1
private abbrev due (r : Row) := r.2.2.1
private abbrev delay (r : Row) := r.2.2.2.1
private abbrev spent (r : Row) := r.2.2.2.2

private def Direct (E : Edges) (p : ℕ × ℕ) : Prop :=
  ¬ ∃ q ∈ E, q.1 = p.1 ∧ (q.2, p.2) ∈ E

private def Shape (E : Edges) (n : ℕ) : Prop :=
  ∀ p ∈ E, p.1 < n ∧ p.2 < n ∧ ¬p.1 = p.2 ∧ ∀ q ∈ E,
    (p.2 = q.1 → (p.1, q.2) ∈ E) ∧
    (Direct E p → Direct E q → (p.2 = q.2 → p.1 = q.1) ∧ (p.1 = q.1 → p.2 = q.2))

private def InputOk (i : Instance) (n : ℕ) : Prop :=
  i.1.1.1.length = n ∧ 0 < i.2 ∧ i.2 < n ∧ 0 < i.1.1.2 ∧
  (∀ j ∈ i.1.1.1, j.1 = 1 ∧ j.2.1 = 1 ∧ 0 < j.2.2) ∧ Shape i.1.2 n

private abbrev date (i : Instance) (k : ℕ) := (i.1.1.1.getD k (0, 0, 0)).2.2

private def RowOk (i : Instance) (r : Row) : Prop :=
  (ticks r).length = idx r ∧ 0 < finish r ∧ lane r < i.2 ∧ ¬i.1.1.2 < total r ∧
  (spent r).length + (delay r).length = total r ∧
  (date i (idx r) < finish r → (due r).length = date i (idx r) ∧
    (due r).length + (delay r).length = finish r)

private def Compatible (E : Edges) (r s : Row) : Prop :=
  (finish r = finish s → lane r = lane s → idx r = idx s) ∧
  ((idx r, idx s) ∈ E → finish r < finish s) ∧
  ((ticks r).length + 1 = idx s → (spent s).length = total r)

private def Valid (i : Instance) (c : Cert) : Prop :=
  InputOk i c.1 ∧ (∃ r ∈ c.2, idx r = 0) ∧ ∀ r ∈ c.2,
    RowOk i r ∧ (¬(ticks r).length + 1 = c.1 → ∃ s ∈ c.2, (ticks r).length + 1 = idx s) ∧
    ∀ s ∈ c.2, Compatible i.1.2 r s

private theorem checks_valid : Checks (fun y : Instance × Cert => Valid y.1 y.2) := by
  unfold Valid InputOk Shape Direct RowOk Compatible date
  unfold idx finish lane total ticks due delay spent
  repeat'
    first
    | apply Checks.and
    | apply Checks.not
    | apply Checks.imp
    | apply Checks.all
    | apply Checks.some
    | apply Reads.edge
    | apply Reads.count
    | apply Reads.next
    | apply Reads.add
    | apply Reads.eq
    | apply Reads.lt
    | apply Reads.get
    | exact Reads.input
    | apply Reads.fst
    | apply Reads.snd
    | exact Reads.fixed _

/-! ### Relating the checks to the model -/

variable {i : Instance} {c : Cert}

private theorem direct_iff (hb : ∀ p ∈ i.1.2, p.1 < i.1.1.1.length ∧ p.2 < i.1.1.1.length)
    {a b : Task i.1.1} (h : Prec i.1 a b) :
    Direct i.1.2 (a.val, b.val) ↔ ChainsUnitTaskTardiness.ImmediatePredecessor i.1 a b := by
  constructor
  · exact fun hd => ⟨h, fun t ht => hd ⟨(a, t), ht.1, rfl, ht.2⟩⟩
  · rintro ⟨-, hd⟩ ⟨⟨u, v⟩, hp, he, hq⟩
    change u = a.val at he
    subst u
    exact hd ⟨v, (hb _ hp).2⟩ ⟨hp, hq⟩

private theorem input_iff {n : ℕ} : InputOk i n ↔ i.1.1.1.length = n ∧ WellFormed i := by
  constructor
  · rintro ⟨rfl, hpos, hcap, hk, hj, hs⟩
    have hb := fun p hp => And.intro (hs p hp).1 (hs p hp).2.1
    refine ⟨rfl, ⟨⟨⟨⟨fun j h => ?_, hk⟩, fun j h => ?_, hb,
      { irrefl := ?_, trans := ?_ }⟩, ?_, ?_⟩, hpos, hcap⟩⟩
    · obtain ⟨hl, hw, hd⟩ := hj j h
      exact ⟨hl.symm ▸ Nat.one_pos, hw.symm ▸ Nat.one_pos, hd⟩
    · exact ⟨(hj j h).1, (hj j h).2.1⟩
    · exact fun a h => (hs (a, a) h).2.2.1 rfl
    · exact fun a b d h g => ((hs (a, b) h).2.2.2 (b, d) g).1 rfl
    · intro t a b ha hb'
      exact Fin.ext ((((hs (a, t) ha.1).2.2.2 (b, t) hb'.1).2
        ((direct_iff (i := i) hb ha.1).mpr ha) ((direct_iff (i := i) hb hb'.1).mpr hb')).1 rfl)
    · intro t a b ha hb'
      exact Fin.ext ((((hs (t, a) ha.1).2.2.2 (t, b) hb'.1).2
        ((direct_iff (i := i) hb ha.1).mpr ha) ((direct_iff (i := i) hb hb'.1).mpr hb')).2 rfl)
  · rintro ⟨rfl, ⟨⟨⟨⟨hj, hk⟩, hu, hb, ho⟩, hpred, hsucc⟩, hpos, hcap⟩⟩
    refine ⟨rfl, hpos, hcap, hk, fun j h => ⟨(hu j h).1, (hu j h).2, (hj j h).2.2⟩, ?_⟩
    intro p hp
    let a : Task i.1.1 := ⟨p.1, (hb p hp).1⟩
    let b : Task i.1.1 := ⟨p.2, (hb p hp).2⟩
    have hab : Prec i.1 a b := hp
    refine ⟨a.isLt, b.isLt, fun h => ?_, ?_⟩
    · have he : a = b := Fin.ext h
      exact ho.irrefl a (he.symm ▸ hab)
    intro q hq
    let d : Task i.1.1 := ⟨q.1, (hb q hq).1⟩
    let e : Task i.1.1 := ⟨q.2, (hb q hq).2⟩
    have hde : Prec i.1 d e := hq
    refine ⟨fun h => ?_, fun h₁ h₂ => ?_⟩
    · have he : b = d := Fin.ext h
      exact ho.trans a b e hab (he.symm ▸ hde)
    have h₁' := (direct_iff (i := i) hb hab).mp h₁
    have h₂' := (direct_iff (i := i) hb hde).mp h₂
    constructor
    · intro h
      have he : b = e := Fin.ext h
      exact congrArg Fin.val (hpred b a d h₁' (he.symm ▸ h₂'))
    · intro h
      have he : a = d := Fin.ext h
      exact congrArg Fin.val (hsucc a b e h₁' (he.symm ▸ h₂'))

private theorem units (hw : WellFormed i) (t : Task i.1.1) :
    taskLength i.1.1 t = 1 ∧ weight i.1.1 t = 1 :=
  hw.1.1.2.1 _ (List.get_mem _ t)

private theorem date_eq (i : Instance) (t : Task i.1.1) : date i t.val = deadline i.1.1 t := by
  simp [date, List.getD_eq_getElem?_getD, deadline]

private theorem charge_eq (hw : WellFormed i) (σ : Task i.1.1 → ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t => deadline i.1.1 t < σ t + taskLength i.1.1 t),
      (σ t + taskLength i.1.1 t - deadline i.1.1 t) * weight i.1.1 t) =
    ∑ t, (σ t + 1 - deadline i.1.1 t) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(units hw t).1, (units hw t).2, Nat.mul_one]
  split <;> omega

private theorem covered (h : Valid i c) (k : ℕ) (hk : k < c.1) : ∃ r ∈ c.2, idx r = k := by
  induction k with
  | zero => exact h.2.1
  | succ k ih =>
    obtain ⟨r, hr, he⟩ := ih (by omega)
    obtain ⟨ho, hn, -⟩ := h.2.2 r hr
    rw [ho.1, he] at hn
    obtain ⟨s, hs, hidx⟩ := hn (by omega)
    exact ⟨s, hs, hidx.symm⟩

private theorem sound (h : Valid i c) :
    WellFormed i ∧ ChainsUnitParallelBatchingTotalTardinessFeasible i := by
  obtain ⟨hn, hw⟩ := input_iff.mp h.1
  have rows (t : Task i.1.1) := covered h t.val (hn ▸ t.isLt)
  choose r hr he using rows
  have ok (t) := (h.2.2 (r t) (hr t)).1
  have pair (t u) := (h.2.2 (r t) (hr t)).2.2 (r u) (hr u)
  let σ (t : Task i.1.1) := finish (r t) - 1
  have hf (t) : σ t + 1 = finish (r t) := Nat.sub_add_cancel (ok t).2.1
  refine ⟨hw, σ, fun u => ?_, fun t u hp => ?_, ?_⟩
  · rw [← Finset.card_range i.2]
    apply Finset.card_le_card_of_injOn (fun t => lane (r t))
    · exact fun t _ => Finset.mem_range.mpr (ok t).2.2.1
    intro t ht v hv hl
    have eq : finish (r t) = finish (r v) := by
      rw [← hf, ← hf, (Finset.mem_filter.mp ht).2, (Finset.mem_filter.mp hv).2]
    exact Fin.ext ((he t).symm.trans (((pair t v).1 eq hl).trans (he v)))
  · have hlt := (pair t u).2.1 (by rw [he, he]; exact hp)
    rw [(units hw t).1, hf]
    rw [← hf u] at hlt
    exact Nat.le_of_lt_succ hlt
  rw [charge_eq hw]
  let f (k : ℕ) := if hk : k < i.1.1.1.length then
    finish (r ⟨k, hk⟩) - date i k else 0
  have fe (t : Task i.1.1) : σ t + 1 - deadline i.1.1 t = f t.val := by
    rw [hf, ← date_eq i t]
    simp only [f, dite_eq_left t.isLt]
  simp only [fe, Fin.sum_univ_eq_sum_range]
  have step (k : ℕ) (hk : k < i.1.1.1.length) :
      (spent (r ⟨k, hk⟩)).length + f k ≤ total (r ⟨k, hk⟩) := by
    let t : Task i.1.1 := ⟨k, hk⟩
    obtain ⟨-, -, -, -, hadd, hd⟩ := ok t
    rw [he t] at hd
    change (spent (r t)).length + f k ≤ total (r t)
    rw [← hadd]
    apply Nat.add_le_add_left
    simp only [f, dite_eq_left hk]
    change finish (r t) - date i t.val ≤ (delay (r t)).length
    by_cases hl : date i t.val < finish (r t)
    · obtain ⟨h₁, h₂⟩ := hd hl
      omega
    · omega
  have bound (k : ℕ) (hk : k < i.1.1.1.length) :
      ∑ j ∈ Finset.range (k + 1), f j ≤ total (r ⟨k, hk⟩) := by
    rw [Finset.sum_range_succ]
    induction k with
    | zero => simpa using (Nat.le_add_left _ _).trans (step 0 hk)
    | succ k ih =>
      have hk' := Nat.lt_of_succ_lt hk
      have link := (pair ⟨k, hk'⟩ ⟨k + 1, hk⟩).2.2
        (by rw [(ok _).1, he, he])
      rw [Finset.sum_range_succ]
      apply le_trans _ (step _ hk)
      rw [link]
      exact Nat.add_le_add_right (ih hk') _
  have hn' : 0 < i.1.1.1.length := lt_trans hw.2.1 hw.2.2
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
  have hlt : k < i.1.1.1.length := by omega
  have hsum := bound k hlt
  rw [Nat.succ_eq_add_one] at hk
  rw [← hk] at hsum
  exact hsum.trans (not_lt.mp (ok ⟨k, hlt⟩).2.2.2.1)

/-! ### Constructing a short certificate -/

-- Deleting empty slots preserves both strict precedence and the batches. Number the lanes
-- independently in each batch so that no two jobs there use the same lane.
private theorem compress (hw : WellFormed i)
    (hf : ChainsUnitParallelBatchingTotalTardinessFeasible i) :
    ∃ C L : Task i.1.1 → ℕ,
      (∀ t, 0 < C t ∧ C t ≤ i.1.1.1.length ∧ L t < i.2) ∧
      (∀ t u, C t = C u → L t = L u → t = u) ∧
      (∀ t u, Prec i.1 t u → C t < C u) ∧
      ∑ t, (C t - deadline i.1.1 t) ≤ i.1.1.2 := by
  obtain ⟨σ, hcap, hp, hsum⟩ := hf
  let slots := Finset.univ.image σ
  let earlier (t) := slots.filter (· < σ t)
  let C (t) := (earlier t).card + 1
  have hs (t) : σ t ∈ slots := Finset.mem_image_of_mem σ (Finset.mem_univ t)
  have mono (t u) (h : σ t < σ u) : C t < C u := by
    apply Nat.succ_lt_succ
    apply Finset.card_lt_card
    refine ⟨fun v hv => ?_, fun hsub => ?_⟩
    · obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hmem, lt_trans hlt h⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hs t, h⟩))).2
  let batch (v) := Finset.univ.filter fun t => σ t = v
  let seats (v) := (batch v).equivFin
  let L (t) := (seats (σ t) ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩).val
  have inj (v) (t u : batch v) (h : (seats v t).val = (seats v u).val) : t.val = u.val :=
    congrArg Subtype.val ((seats v).injective (Fin.ext h))
  refine ⟨C, L, fun t => ⟨Nat.succ_pos _, ?_, lt_of_lt_of_le (Fin.isLt _) (hcap _)⟩,
    fun t u he hl => ?_, fun t u h => mono t u ?_, ?_⟩
  · have h : earlier t ⊂ slots := ⟨Finset.filter_subset _ _,
      fun hsub => lt_irrefl _ (Finset.mem_filter.mp (hsub (hs t))).2⟩
    have hc : slots.card ≤ i.1.1.1.length := by
      simpa [SequencingToMinimizeWeightedTardiness.Task] using
        (Finset.card_image_le (s := Finset.univ) (f := σ))
    exact (Finset.card_lt_card h).trans_le hc
  · have eq : σ t = σ u := le_antisymm (le_of_not_gt fun h => (mono u t h).ne he.symm)
      (le_of_not_gt fun h => (mono t u h).ne he)
    have seat (j) (v) (h : σ j = v) :
        L j = (seats v ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩).val := by
      subst v
      rfl
    rw [seat t _ eq, seat u _ rfl] at hl
    exact inj (σ u) _ _ hl
  · simpa [(units hw t).1] using hp t u h
  · rw [charge_eq hw] at hsum
    refine (Finset.sum_le_sum fun t _ => Nat.sub_le_sub_right ?_ _).trans hsum
    have h : earlier t ⊆ Finset.range (σ t) :=
      fun _ ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    exact Nat.succ_le_succ (by simpa using Finset.card_le_card h)

private def makeRow (k C L d P : ℕ) : Row :=
  ((k, C, L, P + (C - d)), List.replicate k false, List.replicate (min d C) false,
    List.replicate (C - d) false, List.replicate P false)

private theorem row_length (k C L d P n : ℕ) (hk : k < n) (hc : C ≤ n) (hl : L < n)
    (hp : P ≤ n * n) : (bitEncode (makeRow k C L d P)).length ≤ 40 * (n * n + n + 1) := by
  have small (m : ℕ) : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
    change (delimit (bitEncode a) ++ bitEncode b).length = _
    rw [List.length_append, length_delimit]
  simp only [makeRow, pair, BinaryNatEncoding.length_bitEncode, length_bitEncode_bits,
    List.length_replicate]
  have := small (P + (C - d))
  have := small k
  have := small C
  have := small L
  omega

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  C 2 * X + 1 + X * (C 80 * (X * X + X + 1) + 1)

private theorem cert_length {n m : ℕ} (r : Fin n → Row) (hn : n ≤ m)
    (hr : ∀ t, (bitEncode (r t)).length ≤ 40 * (m * m + m + 1)) :
    (bitEncode (n, List.ofFn r)).length ≤ budget.eval m := by
  have rows (rs : List Row) (h : ∀ a ∈ rs, (bitEncode a).length ≤ 40 * (m * m + m + 1)) :
      (bitEncode rs).length ≤ rs.length * (80 * (m * m + m + 1) + 1) := by
    induction rs with
    | nil => exact Nat.zero_le _
    | cons a rs ih =>
      have ha := h a List.mem_cons_self
      have ht := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      change (delimit (bitEncode a) ++ bitEncode rs).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hl := rows (List.ofFn r) (by
    intro a ha
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
    exact hr t)
  rw [List.length_ofFn] at hl
  have hle := hl.trans (Nat.mul_le_mul_right _ hn)
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  change (delimit (bitEncode n) ++ bitEncode (List.ofFn r)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  omega

private theorem complete {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : ChainsUnitParallelBatchingTotalTardinessFeasible i) :
    ∃ c, (bitEncode c).length ≤ budget.eval x.length ∧ Valid i c := by
  obtain ⟨C, L, hCL, hinj, hp, hsum⟩ := compress hw hf
  let n := i.1.1.1.length
  have hn : n ≤ x.length := by
    have hj := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).1).1).1
    apply (decoded_list_length_le hj).trans
    have := length_frames x
    have := length_frames (firstFrame x)
    have := length_frames (firstFrame (firstFrame x))
    omega
  let f (k : ℕ) := if hk : k < n then C ⟨k, hk⟩ - date i k else 0
  have fe (t : Fin n) : f t.val = C t - date i t.val := by simp [f]
  let P (k) := ∑ j ∈ Finset.range k, f j
  have step (t : Fin n) : P (t.val + 1) = P t.val + (C t - date i t.val) := by
    rw [show P (t.val + 1) = P t.val + f t.val from Finset.sum_range_succ f t.val, fe]
  have le (k : ℕ) (h : k ≤ n) : P k ≤ P n :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hK : P n ≤ i.1.1.2 := by
    unfold P
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [fe, date_eq] using hsum
  have hB : P n ≤ x.length * x.length := by
    apply le_trans _ (Nat.mul_le_mul hn hn)
    have hb := Finset.sum_le_card_nsmul (Finset.range n) f n fun j hj => by
      have hj' := Finset.mem_range.mp hj
      simp only [f, dite_eq_left hj']
      exact (Nat.sub_le _ _).trans (hCL ⟨j, hj'⟩).2.1
    simpa [P] using hb
  let r (t : Fin n) := makeRow t.val (C t) (L t) (date i t.val) (P t.val)
  have mem (t : Fin n) : r t ∈ List.ofFn r := List.mem_ofFn.mpr ⟨t, rfl⟩
  have pos : 0 < n := lt_trans hw.2.1 hw.2.2
  refine ⟨(n, List.ofFn r), cert_length r hn (fun t => ?_), input_iff.mpr ⟨rfl, hw⟩,
    ⟨_, mem ⟨0, pos⟩, rfl⟩, ?_⟩
  · exact row_length _ _ _ _ _ _ (lt_of_lt_of_le t.isLt hn) ((hCL t).2.1.trans hn)
      (lt_trans (hCL t).2.2 (lt_of_lt_of_le hw.2.2 hn)) ((le _ t.isLt.le).trans hB)
  intro a ha
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
  refine ⟨?_, ?_, ?_⟩
  · simp only [RowOk, r, makeRow, ticks, idx, finish, lane, total, spent, delay, due,
      List.length_replicate]
    refine ⟨trivial, (hCL t).1, (hCL t).2.2, ?_, trivial, fun h => ?_⟩
    · rw [← step]
      exact not_lt.mpr ((le _ t.isLt).trans hK)
    · exact ⟨min_eq_left h.le, by omega⟩
  · intro h
    have hne : t.val + 1 ≠ n := by simpa [ticks, r, makeRow] using h
    refine ⟨_, mem ⟨t.val + 1, by omega⟩, ?_⟩
    simp [ticks, idx, r, makeRow]
  · intro b hb
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hb
    simp only [Compatible, r, makeRow, finish, lane, idx, ticks, spent, total,
      List.length_replicate]
    refine ⟨fun e l => congrArg Fin.val (hinj t u e l), hp t u, fun h => ?_⟩
    rw [← h, step]

/-! ### Checking both raw inputs -/

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w,
    V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Valid i c := by
  obtain ⟨check, hc, ec⟩ := checks_valid
  have dec : PolyDecodable (Instance × Cert) := by
    unfold Instance ChainsUnitParallelBatchingTotalTardinessInstance
      PrecedenceUnitTaskTardiness.PrecedenceUnitTaskTardinessInstance
      SequencingToMinimizeWeightedTardiness.SequencingToMinimizeWeightedTardinessInstance
      Cert Row Bits
    repeat'
      first
      | apply polyDecodable_prod
      | apply polyDecodable_list
      | exact polyDecodable_nat
      | exact polyDecodable_bool
  let V (q : Bits × Bits) :=
    let s := delimit q.1 ++ q.2
    (bitDecode (α := Instance × Cert) s).isSome && check s
  refine ⟨V, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have h := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    refine polyFromRaw (combine Bool.and (dec _ h) (h.comp hc)) ?_
    rintro ⟨x, w⟩
    have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, V]
  · have hd := bitDecode_prod_eq (α := Instance) (β := Cert) (delimit x ++ w)
    rw [undelimit_delimit] at hd
    cases hi : bitDecode (α := Instance) x with
    | none => simp [V, hd, hi]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hd, hi, hw]
      | some c =>
        have e : bitDecode (delimit x ++ w) = some (i, c) := by rw [hd]; simp [hi, hw]
        simp [V, e, ec _ _ e]

/-- **PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣT_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsUnitParallelBatchingTotalTardiness_mem_NP :
    chainsUnitParallelBatchingTotalTardinessDec ∈ Cslib.Complexity.NP := by
  obtain ⟨V, hv, spec⟩ := verifier
  refine ⟨budget, V, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [chainsUnitParallelBatchingTotalTardinessDec, hx, spec]
  | some i =>
    simp only [chainsUnitParallelBatchingTotalTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hlen, hc⟩ := complete hx hw hf
      exact ⟨bitEncode c, hlen, (spec _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, c, hj, -, hc⟩ := (spec _ _).mp h
      exact Option.some.inj (hj.symm.trans hx) ▸ sound hc

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingTotalTardiness
