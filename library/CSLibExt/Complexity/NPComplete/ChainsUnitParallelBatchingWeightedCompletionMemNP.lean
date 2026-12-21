/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# NP membership for unit parallel batching with chains

Rank the occupied slots to remove idle time, and number the jobs in each slot injectively
below the capacity. To verify the weighted cost without multiplying binary numbers, the
certificate lists one copy of a job's weight per unit of its completion time. The target
field of the PARTITION reduction computes both the row sums and their grand total.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open TwoProcessorTreePrecedenceCompletionTime (Task Prec toParent IsInTree IsOutTree
  TwoProcessorTreePrecedenceCompletionTimeInstance TwoProcessorTreePrecedenceCompletionTimeFeasible)
open SchedulingToMinimizeWeightedCompletionTime (weight running taskLength weightedCompletionTime)

private abbrev Inst := TwoProcessorTreePrecedenceCompletionTimeInstance
private abbrev Row := ℕ × ℕ × List ℕ

-- Job count, indices to quantify over, rows in job order and the cost of each job.
-- The verifier checks coverage rather than trusting the order or uniqueness of the indices.
private abbrev Cert := ℕ × List ℕ × List Row × List ℕ

/-! ### Evaluating the scheduling checks on arbitrary decodings -/

section
variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

-- A raw computation need not return a canonical representation. In particular, projections
-- can just return the original fields even when the input uses noncanonical numerals.
private def Reads (f : A → B) : Prop :=
  ∃ r : List Bool → List Bool, IsPolyTime r ∧
    ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

private def Checks (P : A → Prop) : Prop :=
  ∃ r : List Bool → Bool, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → (r x = true ↔ P a)

private theorem Reads.input : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ _ h => h⟩

private theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : A → B × D} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun x a hx => (decode_pair_fields (e x a hx)).1⟩

private theorem Reads.snd {f : A → B × D} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun x a hx => (decode_pair_fields (e x a hx)).2⟩

private theorem Reads.up {f : A → B} (h : Reads f) : Reads (fun z : A × D => f z.1) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, polyFirstFrame.comp hr, fun _ _ hx => e _ _ (decode_pair_fields hx).1⟩

private theorem Reads.get {f : A → List B} {g : A → ℕ} (h : Reads f) (k : Reads g) (d : B) :
    Reads (fun a => (f a).getD (g a) d) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, u⟩ := k
  refine ⟨_, polyIte (polyFrameLt hs hr) (polyFrameAt hs hr) (polyConst (bitEncode d)), ?_⟩
  intro x a hx
  have he : decodeNat (s x) = g a := Option.some.inj (u x a hx)
  simp only [frameLt_decode (e x a hx), ← he, decide_eq_true_eq]
  split
  · rename_i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact frameAt_decode (e x a hx) hi
  · rename_i hi
    simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_gt hi), bitDecode_bitEncode]

private theorem Reads.sum {f : A → List ℕ} (h : Reads f) : Reads (fun a => (f a).sum) := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨_, (hr.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, ?_⟩
  intro x a hx
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, e x a hx,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode _

private theorem Reads.succ {f : A → ℕ} (h : Reads f) : Reads (fun a => f a + 1) := by
  have hl : Reads (fun a => [f a, 1]) := by
    obtain ⟨r, hr, e⟩ := h
    refine ⟨_, polyPack hr (polyConst (bitEncode [1])), fun x a hx => ?_⟩
    rw [decode_list_delimit, e x a hx, bitDecode_bitEncode]
    rfl
  simpa using hl.sum

private theorem Reads.lt {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Checks (fun a => f a < g a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, u⟩ := k
  exact ⟨_, polyNatLt hr hs, fun x a hx => by
    rw [decide_eq_true_eq, Option.some.inj (e x a hx), Option.some.inj (u x a hx)]⟩

private theorem Reads.eq {f g : A → ℕ} (h : Reads f) (k : Reads g) :
    Checks (fun a => f a = g a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, u⟩ := k
  exact ⟨_, polyNatEq hr hs, fun x a hx => by
    rw [decide_eq_true_eq, Option.some.inj (e x a hx), Option.some.inj (u x a hx)]⟩

private theorem Reads.count {f : A → List B} {g : A → ℕ} (h : Reads f) (k : Reads g) :
    Checks (fun a => (f a).length = g a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, u⟩ := k
  exact ⟨_, polyFrameCountEq hs hr, fun x a hx => by
    rw [frameCountEq_decode (e x a hx), decide_eq_true_eq, Option.some.inj (u x a hx)]⟩

private theorem Checks.and {P Q : A → Prop} (h : Checks P) (k : Checks Q) :
    Checks (fun a => P a ∧ Q a) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, u⟩ := k
  exact ⟨_, IsPolyTime.combine Bool.and hr hs, fun x a hx => by
    rw [Bool.and_eq_true, e x a hx, u x a hx]⟩

private theorem Checks.not {P : A → Prop} (h : Checks P) : Checks (fun a => ¬ P a) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨_, polyNotB hr, fun x a hx => by simp [← e x a hx]⟩

private theorem Checks.imp {P Q : A → Prop} (h : Checks P) (k : Checks Q) :
    Checks (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (h.and k.not).not

private theorem Checks.onPair {P : A × B → Prop} (h : Checks P) :
    ∃ r : List Bool → Bool, IsPolyTime r ∧ ∀ x y a b, bitDecode x = some a →
      bitDecode y = some b → (r (delimit x ++ y) = true ↔ P (a, b)) := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨r, hr, fun x y a b hx hy => ?_⟩
  have hsome : (bitDecode (α := A × B) (delimit x ++ y)).isSome := by
    simp [decode_pair_isSome, undelimit_delimit, hx, hy]
  obtain ⟨⟨a', b'⟩, hd⟩ := Option.isSome_iff_exists.mp hsome
  have hab := decode_pair_fields hd
  simp only [firstFrame_delimit, afterFrame_delimit, hx, hy, Option.some.injEq] at hab
  obtain ⟨rfl, rfl⟩ := hab
  exact e _ _ hd

private theorem Reads.all {f : A → List B} {P : A × B → Prop} (h : Reads f) (k : Checks P) :
    Checks (fun a => ∀ b ∈ f a, P (a, b)) := by
  classical
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, u⟩ := k.onPair
  have hi : IsPolyTime (id : List Bool → List Bool) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, polyAllF (P := fun c b => s (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hs) hi hr, ?_⟩
  intro x a hx
  rw [allF_decode (e x a hx) (Q := fun b => decide (P (a, b))) ?_]
  · simp
  intro y b hy
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact u _ _ _ _ hx hy

private theorem Reads.mem {f : A → List ℕ} {g : A → ℕ} (h : Reads f) (k : Reads g) :
    Checks (fun a => g a ∈ f a) := by
  simpa using (h.all (Reads.input.snd.eq k.up).not).not

private theorem Reads.edge {f : A → List (ℕ × ℕ)} {g j : A → ℕ}
    (h : Reads f) (k : Reads g) (l : Reads j) : Checks (fun a => (g a, j a) ∈ f a) := by
  have hc := (h.all ((Reads.input.snd.fst.eq k.up).and (Reads.input.snd.snd.eq l.up)).not).not
  simpa [← Prod.ext_iff] using hc

end

/-! ### The verifier on decoded inputs -/

private def Covers (n : ℕ) (js : List ℕ) : Prop :=
  0 ∈ js ∧ ∀ j ∈ js, j < n ∧ (j + 1 < n → j + 1 ∈ js)

private def Direct (js : List ℕ) (es : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  (a, b) ∈ es ∧ ∀ d ∈ js, ¬ ((a, d) ∈ es ∧ (d, b) ∈ es)

private def Chains (js : List ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ js, ¬ (a, a) ∈ es) ∧
    ∀ a ∈ js, ∀ b ∈ js, ∀ d ∈ js,
      ((a, b) ∈ es → (b, d) ∈ es → (a, d) ∈ es) ∧
      (Direct js es a b → Direct js es a d → b = d) ∧
      (Direct js es b a → Direct js es d a → b = d)

-- A row holds the start, the position within the batch and the weight copies.
private def row (c : Cert) (a : ℕ) : Row := c.2.2.1.getD a (0, 0, [])

private def Valid (i : Inst) (c : Cert) : Prop :=
  i.2.1.length = c.1 ∧ Covers c.1 c.2.1 ∧ 0 < i.1 ∧ i.1 < c.1 ∧
  (∀ p ∈ i.2.1, p.1 = 1) ∧ (∀ p ∈ i.2.2.2, p.1 < c.1 ∧ p.2 < c.1) ∧
  Chains c.2.1 i.2.2.2 ∧ c.2.2.2.length = c.1 ∧ ¬ i.2.2.1 < c.2.2.2.sum ∧
  ∀ a ∈ c.2.1,
    (row c a).2.1 < i.1 ∧ (row c a).2.2.length = (row c a).1 + 1 ∧
    (∀ w ∈ (row c a).2.2, w = (i.2.1.getD a (0, 0)).2) ∧
    (row c a).2.2.sum = c.2.2.2.getD a 0 ∧
    ∀ b ∈ c.2.1, ((a, b) ∈ i.2.2.2 → (row c a).1 < (row c b).1) ∧
      ((row c a).1 = (row c b).1 → (row c a).2.1 = (row c b).2.1 → a = b)

section
variable {A : Type} [BitstringEncoding A] {js : A → List ℕ} {es : A → List (ℕ × ℕ)}

private theorem checksDirect {a b : A → ℕ} (j : Reads js) (e : Reads es)
    (x : Reads a) (y : Reads b) : Checks (fun z => Direct (js z) (es z) (a z) (b z)) :=
  (e.edge x y).and (j.all ((e.up.edge x.up Reads.input.snd).and
    (e.up.edge Reads.input.snd y.up)).not)

private theorem checksChains (j : Reads js) (e : Reads es) :
    Checks (fun z => Chains (js z) (es z)) := by
  have e' := e.up (D := ℕ) |>.up (D := ℕ) |>.up (D := ℕ)
  have j' := j.up (D := ℕ) |>.up (D := ℕ) |>.up (D := ℕ)
  have ctx := Reads.input (A := ((A × ℕ) × ℕ) × ℕ)
  have a := ctx.fst.fst.snd
  have b := ctx.fst.snd
  have d := ctx.snd
  have h := (e'.edge a b).imp ((e'.edge b d).imp (e'.edge a d))
  have hin := (checksDirect j' e' a b).imp ((checksDirect j' e' a d).imp (b.eq d))
  have hout := (checksDirect j' e' b a).imp ((checksDirect j' e' d a).imp (b.eq d))
  exact (j.all (e.up.edge Reads.input.snd Reads.input.snd).not).and
    (j.all (j.up.all (j.up.up.all (h.and (hin.and hout)))))

end

private theorem checksValid : Checks (fun q : Inst × Cert => Valid q.1 q.2) := by
  have ctx := Reads.input (A := Inst × Cert)
  have m := ctx.fst.fst
  have jobs := ctx.fst.snd.fst
  have es := ctx.fst.snd.snd.snd
  have n := ctx.snd.fst
  have js := ctx.snd.snd.fst
  have rows := ctx.snd.snd.snd.fst
  have costs := ctx.snd.snd.snd.snd
  have a := (Reads.input (A := (Inst × Cert) × ℕ)).snd
  have b := (Reads.input (A := ((Inst × Cert) × ℕ) × ℕ)).snd
  have ha := rows.up.get a (0, 0, [])
  have hb := rows.up.up.get b (0, 0, [])
  have hv := (js.mem (.const 0)).and (js.all ((a.lt n.up).and
    ((a.succ.lt n.up).imp (js.up.mem a.succ))))
  have p := (Reads.input (A := (Inst × Cert) × (ℕ × ℕ))).snd
  have hE := es.all ((p.fst.lt n.up).and (p.snd.lt n.up))
  have hp := (es.up.up.edge a.up b).imp (ha.fst.up.lt hb.fst)
  have hu := (ha.fst.up.eq hb.fst).imp ((ha.snd.fst.up.eq hb.snd.fst).imp (a.up.eq b))
  have hw := ha.snd.snd.all (b.eq (jobs.up.get a (0, 0)).snd.up)
  have ht := js.all ((ha.snd.fst.lt m.up).and ((ha.snd.snd.count ha.fst.succ).and
    (hw.and ((ha.snd.snd.sum.eq (costs.up.get a 0)).and (js.up.all (hp.and hu))))))
  exact (jobs.count n).and (hv.and (((Reads.const 0).lt m).and ((m.lt n).and
    ((jobs.all (p.fst.eq (.const 1))).and (hE.and ((checksChains js es).and
      ((costs.count n).and ((ctx.fst.snd.snd.fst.lt costs.sum).not.and ht))))))))

/-! ### Correctness of the checks -/

private theorem Covers.forall_iff {n : ℕ} {js : List ℕ} (h : Covers n js) (P : ℕ → Prop) :
    (∀ j ∈ js, P j) ↔ ∀ j : Fin n, P j := by
  rw [Fin.forall_iff]
  refine ⟨fun hp j hj => hp j ?_, fun hp j hj => hp j (h.2 j hj).1⟩
  induction j with
  | zero => exact h.1
  | succ j ih => exact (h.2 j (ih (by omega))).2 hj

private theorem chains_iff {i : Inst} {js : List ℕ} (h : Covers i.2.1.length js) :
    Chains js i.2.2.2 ↔ IsStrictOrder (Task i) (Prec i) ∧ IsInTree i ∧ IsOutTree i := by
  simp only [Chains, Direct, h.forall_iff, ← Fin.ext_iff]
  constructor
  · rintro ⟨hir, hc⟩
    exact ⟨@IsStrictOrder.mk _ _ ⟨hir⟩ ⟨fun a b d => (hc a b d).1⟩,
      fun a b d => (hc a b d).2.1, fun a b d => (hc a b d).2.2⟩
  · rintro ⟨ho, hin, hout⟩
    exact ⟨ho.toIrrefl.irrefl, fun a b d => ⟨ho.toIsTrans.trans a b d, hin a b d, hout a b d⟩⟩

private theorem unit_length {i : Inst} (h : WellFormed i) (a : Task i) :
    taskLength (toParent i) a = 1 := h.1.2.1 _ (List.get_mem _ a)

private theorem running_iff {i : Inst} (h : WellFormed i) (s : Task i → ℕ) (u : ℕ)
    (a : Task i) : a ∈ running (toParent i) s u ↔ s a = u := by
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, unit_length h]
  omega

private theorem sound {i : Inst} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i := by
  obtain ⟨n, js, rows, costs⟩ := c
  obtain ⟨hn, hc, hm, hn', hj, he, hch, hl, hk, hr⟩ := h
  dsimp only at hn hc hn' he hch hl hk hr
  subst n
  have hw : WellFormed i := ⟨⟨rfl, hj, he, (chains_iff hc).mp hch⟩, hm, hn'⟩
  simp only [hc.forall_iff] at hr
  let r := row (i.2.1.length, js, rows, costs)
  let s : Task i → ℕ := fun a => (r a).1
  refine ⟨hw, s, fun u => ?_, fun a b hab => ?_, ?_⟩
  · rw [← Finset.card_range i.1]
    refine Finset.card_le_card_of_injOn (fun a => (r a).2.1)
      (fun a _ => Finset.mem_range.mpr (hr a).1) ?_
    intro a ha b hb hab
    have heq := ((running_iff hw s u a).mp ha).trans ((running_iff hw s u b).mp hb).symm
    exact Fin.ext (((hr a).2.2.2.2 b).2 heq hab)
  · rw [unit_length hw]
    exact ((hr a).2.2.2.2 b).1 hab
  · have hcost : costs = List.ofFn (fun a : Task i =>
        (s a + taskLength (toParent i) a) * weight (toParent i) a) := by
      apply List.ext_getElem (by simpa using hl)
      intro a ha ha'
      let t : Task i := ⟨a, hl ▸ ha⟩
      obtain ⟨_, hlen, hwts, hsum, _⟩ := hr t
      have hrep := List.eq_replicate_iff.mpr ⟨hlen, hwts⟩
      rw [hrep, List.sum_replicate, smul_eq_mul, List.getD_eq_getElem _ _ t.isLt,
        List.getD_eq_getElem _ _ (show t.val < costs.length from ha)] at hsum
      rw [List.getElem_ofFn, unit_length hw]
      exact hsum.symm
    rw [hcost, List.sum_ofFn] at hk
    exact le_of_not_gt hk

-- A slot assignment needs one distinct position per simultaneous job.
private def Placed (i : Inst) (s p : Task i → ℕ) : Prop :=
  (∀ a, s a < i.2.1.length) ∧ (∀ a, p a < i.1) ∧
  (∀ a b, s a = s b → p a = p b → a = b) ∧
  (∀ a b, Prec i a b → s a < s b) ∧ weightedCompletionTime (toParent i) s ≤ i.2.2.1

private theorem place {i : Inst} (hw : WellFormed i)
    (hf : TwoProcessorTreePrecedenceCompletionTimeFeasible i) : ∃ s p, Placed i s p := by
  classical
  obtain ⟨σ, hcap, hprec, hcost⟩ := hf
  let times := Finset.univ.image σ
  let before (a : Task i) := times.filter (· < σ a)
  let s (a : Task i) := (before a).card
  have ht (a : Task i) : σ a ∈ times := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hs (a b : Task i) (h : σ a < σ b) : s a < s b := by
    apply Finset.card_lt_card
    refine ⟨fun t ht' => ?_, fun hsub => ?_⟩
    · obtain ⟨hm, hl⟩ := Finset.mem_filter.mp ht'
      exact Finset.mem_filter.mpr ⟨hm, hl.trans h⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨ht a, h⟩))).2
  let slots := running (toParent i) σ
  have hm (a : Task i) : a ∈ slots (σ a) := (running_iff hw σ _ a).mpr rfl
  let pos (u : ℕ) (a : slots u) := (slots u).equivFin a
  let p (a : Task i) := (pos (σ a) ⟨a, hm a⟩).val
  refine ⟨s, p, fun a => ?_, fun a => (pos (σ a) ⟨a, hm a⟩).isLt.trans_le (hcap _),
    fun a b he hp => ?_, fun a b hab => hs a b ?_, le_trans ?_ hcost⟩
  · have hlt : before a ⊂ times := ⟨Finset.filter_subset _ _, fun hsub =>
      lt_irrefl _ (Finset.mem_filter.mp (hsub (ht a))).2⟩
    exact (Finset.card_lt_card hlt).trans_le
      (Finset.card_image_le.trans (by simp [TwoProcessorTreePrecedenceCompletionTime.Task]))
  · have heq : σ a = σ b := by
      rcases lt_trichotomy (σ a) (σ b) with h | h | h
      · exact (ne_of_lt (hs a b h) he).elim
      · exact h
      · exact (ne_of_lt (hs b a h) he.symm).elim
    have inj (u v : ℕ) (hu : a ∈ slots u) (hv : b ∈ slots v) (e : u = v)
        (eq : (pos u ⟨a, hu⟩).val = (pos v ⟨b, hv⟩).val) : a = b := by
      subst v
      exact congrArg Subtype.val ((slots u).equivFin.injective (Fin.ext eq))
    exact inj _ _ (hm a) (hm b) heq hp
  · have hab' := hprec a b hab
    rw [unit_length hw] at hab'
    exact hab'
  · apply Finset.sum_le_sum
    intro a _
    have hle : s a ≤ σ a := by
      rw [← Finset.card_range (σ a)]
      exact Finset.card_le_card fun t ht' => Finset.mem_range.mpr (Finset.mem_filter.mp ht').2
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hle _)

private def entry (i : Inst) (s p : Task i → ℕ) (a : Task i) : Row :=
  (s a, p a, List.replicate (s a + 1) (weight (toParent i) a))

private def cost (i : Inst) (s : Task i → ℕ) (a : Task i) : ℕ :=
  (s a + 1) * weight (toParent i) a

private def certificate (i : Inst) (s p : Task i → ℕ) : Cert :=
  (i.2.1.length, List.range i.2.1.length, List.ofFn (entry i s p), List.ofFn (cost i s))

private theorem total {i : Inst} (hw : WellFormed i) (s : Task i → ℕ) :
    (List.ofFn (cost i s)).sum = weightedCompletionTime (toParent i) s := by
  simp only [List.sum_ofFn, weightedCompletionTime, unit_length hw, cost]

private theorem complete {i : Inst} (hw : WellFormed i) {s p : Task i → ℕ} (hp : Placed i s p) :
    Valid i (certificate i s p) := by
  have hc : Covers i.2.1.length (List.range i.2.1.length) :=
    ⟨List.mem_range.mpr (hw.2.1.trans hw.2.2), fun _ h => ⟨List.mem_range.mp h, List.mem_range.mpr⟩⟩
  have hr (a : Task i) : row (certificate i s p) a = entry i s p a := by
    simp [row, certificate, List.getD, a.isLt]
  refine ⟨rfl, hc, hw.2.1, hw.2.2, hw.1.2.1, hw.1.2.2.1, (chains_iff hc).mpr hw.1.2.2.2,
    List.length_ofFn, not_lt.mpr ((total hw s).le.trans hp.2.2.2.2), ?_⟩
  have hjs : (certificate i s p).2.1 = List.range i.2.1.length := rfl
  simp only [hjs, hc.forall_iff, hr]
  intro a
  refine ⟨hp.2.1 a, List.length_replicate, ?_, ?_, ?_⟩
  · intro w h
    rw [List.getD_eq_getElem _ _ a.isLt]
    exact (List.mem_replicate.mp h).2
  · simp [entry, certificate, List.getD, a.isLt, List.sum_replicate, cost]
  · intro b
    exact ⟨hp.2.2.2.1 a b, fun h e => congrArg Fin.val (hp.2.2.1 a b h e)⟩

/-! ### Size of a packed schedule -/

private theorem short {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) {s p : Task i → ℕ} (hp : Placed i s p) :
    (bitEncode (certificate i s p)).length ≤ 64 * (x.length + 1) ^ 3 := by
  have hn : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hsize : i.2.1.length.size ≤ x.length :=
    Nat.size_le.mpr (hn.trans_lt (Nat.lt_two_pow_self))
  have hk : i.2.2.1.size ≤ x.length + 1 := by
    obtain ⟨m, r, rfl, _, h₁⟩ := decoded_pair_parts hx
    obtain ⟨j, t, rfl, _, h₂⟩ := decoded_pair_parts h₁
    obtain ⟨k, e, rfl, h₃, _⟩ := decoded_pair_parts h₂
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj h₃] at h
    refine h.trans ?_
    simp only [List.length_append, length_delimit]
    omega
  have hcost (a : Task i) : (cost i s a).size ≤ x.length + 1 := by
    have hc : cost i s a ≤ (List.ofFn (cost i s)).sum :=
      List.le_sum_of_mem (List.mem_ofFn.mpr ⟨a, rfl⟩)
    rw [total hw] at hc
    exact (Nat.size_le_size (hc.trans hp.2.2.2.2)).trans hk
  have hj := bounded_nat_list_encode_length_le (List.range i.2.1.length) i.2.1.length
    (by simp) (fun _ h => List.mem_range.mp h)
  have hc := list_nat_encode_length_le (List.ofFn (cost i s)) (x.length + 1) (by
    intro c h
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h
    exact hcost a)
  have hrow (a : Task i) : (delimit (bitEncode (entry i s p a))).length ≤
      2 * (4 * x.length + 2 + x.length * (2 * (x.length + 1) + 1)) + 1 := by
    have h₁ := (Nat.size_le_size (hp.1 a).le).trans hsize
    have h₂ := (Nat.size_le_size ((hp.2.1 a).trans hw.2.2).le).trans hsize
    have h₃ : (weight (toParent i) a).size ≤ x.length + 1 :=
      (Nat.size_le_size (Nat.le_mul_of_pos_left _ (Nat.succ_pos (s a)))).trans (hcost a)
    have h₄ := list_nat_encode_length_le (List.replicate (s a + 1) (weight (toParent i) a))
      (x.length + 1) (fun _ h => (List.mem_replicate.mp h).2 ▸ h₃)
    rw [List.length_replicate] at h₄
    have h₅ := h₄.trans (Nat.mul_le_mul_right _ ((hp.1 a).trans_le hn : s a + 1 ≤ x.length))
    change (delimit (delimit (bitEncode (s a)) ++ (delimit (bitEncode (p a)) ++
      bitEncode (List.replicate (s a + 1) (weight (toParent i) a))))).length ≤ _
    simp only [length_delimit, List.length_append, BinaryNatEncoding.length_bitEncode]
    omega
  have hr : (bitEncode (List.ofFn (entry i s p))).length ≤ i.2.1.length *
      (2 * (4 * x.length + 2 + x.length * (2 * (x.length + 1) + 1)) + 1) := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.length_flatMap]
    refine (List.sum_le_length_nsmul _
      (2 * (4 * x.length + 2 + x.length * (2 * (x.length + 1) + 1)) + 1) ?_).trans (by simp)
    intro k hk'
    obtain ⟨r, h, rfl⟩ := List.mem_map.mp hk'
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp h
    exact hrow a
  rw [List.length_ofFn] at hc
  change (delimit (bitEncode i.2.1.length) ++ (delimit (bitEncode (List.range i.2.1.length)) ++
    (delimit (bitEncode (List.ofFn (entry i s p))) ++ bitEncode (List.ofFn (cost i s))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hj' := hj.trans (Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 1))
  have hr' := hr.trans (Nat.mul_le_mul_right _ hn)
  have hc' := hc.trans (Nat.mul_le_mul_right _ hn)
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|Σw_iC_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsUnitParallelBatchingWeightedCompletion_mem_NP :
    chainsUnitParallelBatchingWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨r, hr, hvalid⟩ := checksValid.onPair
  let test (q : List Bool × List Bool) :=
    (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
      r (delimit q.1 ++ q.2)
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, test, ?_, fun x => ?_⟩
  · have hn := polyDecodable_nat
    have pairs := polyDecodable_list (polyDecodable_prod hn hn)
    have hi : PolyDecodable Inst :=
      polyDecodable_prod hn (polyDecodable_prod pairs (polyDecodable_prod hn pairs))
    have ns := polyDecodable_list hn
    have rows := polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn ns))
    have hc : PolyDecodable Cert :=
      polyDecodable_prod hn (polyDecodable_prod ns (polyDecodable_prod rows ns))
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have left := polyFirstFrame.comp hu
    have right := polyAfterFrame.comp hu
    refine polyFromRaw (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (hi _ left) (hc _ right)) ((polyPack left right).comp hr)) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, test]
  · cases hx : bitDecode (α := Inst) x with
    | none => simp [chainsUnitParallelBatchingWeightedCompletionDec, hx, test]
    | some i =>
      simp only [chainsUnitParallelBatchingWeightedCompletionDec, hx, decide_eq_true_eq,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      constructor
      · rintro ⟨hw, hf⟩
        obtain ⟨s, p, hp⟩ := place hw hf
        refine ⟨bitEncode (certificate i s p), short hx hw hp, ?_⟩
        simp only [test, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (hvalid _ _ _ _ hx (bitDecode_bitEncode _)).mpr (complete hw hp)
      · rintro ⟨w, _, h⟩
        simp only [test, Bool.and_eq_true] at h
        obtain ⟨⟨_, hd⟩, ht⟩ := h
        obtain ⟨c, hw⟩ := Option.isSome_iff_exists.mp hd
        exact sound ((hvalid _ _ i c hx hw).mp ht)

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingWeightedCompletion
