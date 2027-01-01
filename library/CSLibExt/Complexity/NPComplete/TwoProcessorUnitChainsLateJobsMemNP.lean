/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Two processors, unit chains and a bound on the number of late jobs

A certificate lists the job count `n`, the indices `0, …, n - 1`, a list covering the late
jobs, and the start times in job order. Comparing the index list with the positions of the
deadlines lets the verifier quantify over jobs using bounded list tests. The verifier checks
transitivity, uniqueness of immediate neighbours and processor capacity on triples of jobs.
Precedence forces irreflexivity. All numerical comparisons use decoded values, even for
noncanonical binary inputs.

Replacing each occupied slot by the number of earlier occupied slots preserves strict order
and can only improve completion times. Thus a schedule with arbitrarily large gaps gives a
certificate of quadratic bit length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs

open TardyTasksUnitChains (TardyTasksUnitChainsInstance Task deadline Prec ImmediatePredecessor)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_le_self)
open DecodedInputTests (Checks mem_NP_of_checks)

private abbrev Certificate := ℕ × List ℕ × List ℕ × List ℕ

/-! ### The conditions on a schedule -/

private def triple (i : TardyTasksUnitChainsInstance) (σ : Task i → ℕ) (a b c : Task i) : Prop :=
  (Prec i a b → σ a < σ b) ∧
  (Prec i a b → Prec i b c → Prec i a c) ∧
  (ImmediatePredecessor i b a → ImmediatePredecessor i c a → b = c) ∧
  (ImmediatePredecessor i a b → ImmediatePredecessor i a c → b = c) ∧
  (σ a = σ b → σ a = σ c → a = b ∨ a = c ∨ b = c)

private def late (i : TardyTasksUnitChainsInstance) (σ : Task i → ℕ) : Finset (Task i) :=
  Finset.univ.filter fun t => deadline i t < σ t + 1

private def valid (i : TardyTasksUnitChainsInstance) (σ : Task i → ℕ) (l : List ℕ) : Prop :=
  (∀ p ∈ i.2.1, p.1 < i.1.length ∧ p.2 < i.1.length) ∧
  l.length ≤ i.2.2 ∧ (∀ a, σ a < deadline i a ∨ a.val ∈ l) ∧
  ∀ a b c, triple i σ a b c

private theorem valid_sound {i : TardyTasksUnitChainsInstance} {σ : Task i → ℕ} {l : List ℕ}
    (h : valid i σ l) : WellFormed i ∧ TwoProcessorUnitChainsLateJobsFeasible i := by
  obtain ⟨he, hl, hd, ht⟩ := h
  have hp (a b : Task i) := (ht a b b).1
  have ho : IsStrictOrder (Task i) (Prec i) :=
    { irrefl := fun a ha => lt_irrefl _ (hp a a ha)
      trans := fun a b c => (ht a b c).2.1 }
  refine ⟨⟨he, ho,
    fun a b c => (ht a b c).2.2.1, fun a b c => (ht a b c).2.2.2.1⟩,
    σ, fun u => ?_, hp, ?_⟩
  · by_contra! hcard
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
    exact (ht a b c).2.2.2.2 (ha.trans hb.symm) (ha.trans hc.symm) |>.elim hab
      (Or.elim · hac hbc)
  · change (late i σ).card ≤ _
    rw [← Finset.card_image_of_injective _ (Fin.val_injective (n := i.1.length))]
    refine (Finset.card_le_card ?_).trans ((List.toFinset_card_le l).trans hl)
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr ((hd a).resolve_left (by
      have := (Finset.mem_filter.mp ha).2
      omega))

private theorem valid_complete {i : TardyTasksUnitChainsInstance} (h : WellFormed i)
    (hf : TwoProcessorUnitChainsLateJobsFeasible i) :
    ∃ (τ : Task i → ℕ) (l : List ℕ), valid i τ l ∧ (∀ a, τ a < i.1.length) ∧
      l.length ≤ i.1.length ∧ ∀ x ∈ l, x < i.1.length := by
  obtain ⟨σ, hcap, hp, hd⟩ := hf
  let slots := Finset.univ.image σ
  let before := fun a => slots.filter fun u => u < σ a
  let τ := fun a => (before a).card
  have hmem (a : Task i) : σ a ∈ slots := Finset.mem_image_of_mem σ (Finset.mem_univ a)
  have hbound (a : Task i) : τ a < i.1.length := by
    have hs : before a ⊂ slots := ⟨Finset.filter_subset _ _, fun hsub =>
      lt_irrefl _ (Finset.mem_filter.mp (hsub (hmem a))).2⟩
    exact (Finset.card_lt_card hs).trans_le
      (Finset.card_image_le.trans (by simp [TardyTasksUnitChains.Task]))
  have hle (a : Task i) : τ a ≤ σ a := by
    have hs : before a ⊆ Finset.range (σ a) := fun _ hx =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    simpa using Finset.card_le_card hs
  have hlt (a b : Task i) (hab : σ a < σ b) : τ a < τ b := by
    apply Finset.card_lt_card
    refine ⟨fun u hu => ?_, fun hsub => ?_⟩
    · obtain ⟨hu, hua⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hu, hua.trans hab⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hmem a, hab⟩))).2
  have heq (a b : Task i) (hab : τ a = τ b) : σ a = σ b :=
    le_antisymm (le_of_not_gt fun hba => (hlt b a hba).ne hab.symm)
      (le_of_not_gt fun hab' => (hlt a b hab').ne hab)
  refine ⟨τ, (late i σ).toList.map Fin.val, ⟨h.1, by simpa [late] using hd, ?_, ?_⟩,
    hbound, ?_, ?_⟩
  · intro a
    by_cases ha : τ a < deadline i a
    · exact Or.inl ha
    · refine Or.inr (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hle a; omega⟩
  · intro a b c
    refine ⟨fun hab => hlt a b (hp a b hab), h.2.1.trans a b c, h.2.2.1 a b c,
      h.2.2.2 a b c, fun hab hac => ?_⟩
    by_contra! hne
    apply (not_lt.mpr (hcap (σ a)))
    exact Finset.two_lt_card_iff.mpr ⟨a, b, c, by simp, by simp [heq a b hab],
      by simp [heq a c hac], hne⟩
  · simpa [TardyTasksUnitChains.Task] using Finset.card_le_univ (late i σ)
  · intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact a.isLt

/-! ### Checks over the certified list of job indices -/

private def immediate (es : List (ℕ × ℕ)) (js : List ℕ) (a b : ℕ) : Prop :=
  (a, b) ∈ es ∧ ∀ t ∈ js, ¬ ((a, t) ∈ es ∧ (t, b) ∈ es)

private def check (i : TardyTasksUnitChainsInstance) (c : Certificate) : Prop :=
  let (n, js, l, s) := c
  let es := i.2.1
  let start := fun a => s.getD a 0
  i.1.length = n ∧ js = List.range i.1.length ∧ s.length = n ∧
  (∀ p ∈ es, p.1 < i.1.length ∧ p.2 < i.1.length) ∧ l.length ≤ i.2.2 ∧
  (∀ a ∈ js, start a < i.1.getD a 0 ∨ a ∈ l) ∧
  ∀ a ∈ js, ∀ b ∈ js, ∀ d ∈ js,
    ((a, b) ∈ es → start a < start b) ∧
    ((a, b) ∈ es → (b, d) ∈ es → (a, d) ∈ es) ∧
    (immediate es js b a → immediate es js d a → b = d) ∧
    (immediate es js a b → immediate es js a d → b = d) ∧
    (start a = start b → start a = start d → a = b ∨ a = d ∨ b = d)

-- Executable form of the same predicate for the bit-string tests.
private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode (α := TardyTasksUnitChainsInstance) q.1, bitDecode (α := Certificate) q.2 with
  | some i, some (n, js, l, s) =>
    @decide (check i (n, js, l, s)) (by
      dsimp only [check, immediate]
      repeat' first
        | refine @instDecidableAnd _ _ ?_ ?_
        | refine @List.decidableBAll _ _ (fun _ => ?_) _
        | infer_instance)
  | _, _ => false

private theorem check_iff (i : TardyTasksUnitChainsInstance) (n : ℕ) (js l s : List ℕ) :
    check i (n, js, l, s) ↔ i.1.length = n ∧ js = List.range i.1.length ∧ s.length = n ∧
      valid i (fun a => s.getD a.val 0) l := by
  dsimp only [check]
  refine and_congr_right fun _ => and_congr_right fun hjs => and_congr_right fun _ => ?_
  rw [hjs]
  simp only [valid, triple, immediate, ImmediatePredecessor, Prec, deadline, ← List.getD_eq_get _ 0,
    TardyTasksUnitChains.Task, Fin.forall_iff, Fin.mk.injEq, List.mem_range]

private theorem testImmediate {α : Type} [enc : BitstringEncoding α]
    {es : α → List (ℕ × ℕ)} {js : α → List ℕ} {a b : α → ℕ}
    (he : Readable es) (hj : Readable js) (ha : Readable a) (hb : Readable b) :
    Test (fun x => immediate (es x) (js x) (a x) (b x)) := by
  unfold immediate
  apply Test.and (Checks.edge he ha hb)
  apply Test.all hj
  exact (Test.and (Checks.edge he.lift ha.lift Readable.input.snd)
    (Checks.edge he.lift Readable.input.snd hb.lift)).not

private theorem checkPoly : Test (fun z : TardyTasksUnitChainsInstance × Certificate =>
    check z.1 z.2) := by
  have h : Readable (fun z : TardyTasksUnitChainsInstance × Certificate => z) := Readable.input
  have hd := h.fst.fst
  have he := h.fst.snd.fst
  have hn := h.snd.fst
  have hj := h.snd.snd.fst
  have hl := h.snd.snd.snd.fst
  have hs := h.snd.snd.snd.snd
  dsimp only [check]
  apply Test.and (Test.eq hd.len hn)
  apply Test.and
  · have hr : PolyRaw (fun p : List ℕ × List ℕ => decide (p.2 = List.range p.1.length)) :=
      PolyRaw.decide_eq .snd (PolyRaw.range_length_comp .fst)
    have hc := polyCanonical_list polyCanonical_nat
    have hl := polyDecodable_list polyDecodable_nat
    obtain ⟨_, hf, he⟩ := hd.pair hj
    refine ⟨_, hf.comp (hr.decodeElim (polyCanonical_prod hc hc) (polyDecodable_prod hl hl)
      false), fun _ _ h => ?_⟩
    simp [he _ _ h]
  apply Test.and (Test.eq hs.len hn)
  apply Test.and
  · apply Test.all he
    exact (Test.lt Readable.input.snd.fst hd.len.lift).and
      (Test.lt Readable.input.snd.snd hd.len.lift)
  apply Test.and (Test.le hl.len h.fst.snd.snd)
  apply Test.and
  · apply Test.all hj
    exact (Test.lt (hs.lift.get Readable.input.snd 0) (hd.lift.get Readable.input.snd 0)).or
      (Test.mem Readable.input.snd hl.lift)
  apply Test.all hj
  apply Test.all hj.lift
  apply Test.all hj.lift.lift
  let Γ := ((TardyTasksUnitChainsInstance × Certificate) × ℕ) × ℕ
  have t : Readable (fun z : Γ × ℕ => z) := Readable.input
  have a := t.fst.fst.snd
  have b := t.fst.snd
  have d := t.snd
  have e : Readable (fun z : Γ × ℕ => z.1.1.1.1.2.1) := he.lift.lift.lift
  have j : Readable (fun z : Γ × ℕ => z.1.1.1.2.2.1) := hj.lift.lift.lift
  have sa := hs.lift.lift.lift.get a 0
  have sb := hs.lift.lift.lift.get b 0
  have sd := hs.lift.lift.lift.get d 0
  apply Test.and (Test.imp (Checks.edge e a b) (Test.lt sa sb))
  apply Test.and (Test.imp (Checks.edge e a b) (Test.imp (Checks.edge e b d) (Checks.edge e a d)))
  apply Test.and ((testImmediate e j b a).imp ((testImmediate e j d a).imp (Test.eq b d)))
  apply Test.and ((testImmediate e j a b).imp ((testImmediate e j a d).imp (Test.eq b d)))
  exact (Test.eq sa sb).imp ((Test.eq sa sd).imp
    ((Test.eq a b).or ((Test.eq a d).or (Test.eq b d))))

/-! ### The certificate bound and the decision problem -/

private theorem certificate_length {x : List Bool} {i : TardyTasksUnitChainsInstance}
    (hx : bitDecode x = some i) {τ : Task i → ℕ} {l : List ℕ}
    (ht : ∀ a, τ a < i.1.length) (hl : l.length ≤ i.1.length)
    (hb : ∀ j ∈ l, j < i.1.length) :
    (bitEncode (i.1.length, List.range i.1.length, l, List.ofFn τ)).length ≤
      10 * (x.length + 1) ^ 2 := by
  let n := i.1.length
  have hn : n ≤ x.length := decoded_fst_list_length_le hx
  have hsize := (size_le_self n).trans hn
  have hlist (ys : List ℕ) (hy : ys.length ≤ n) (h : ∀ y ∈ ys, y < n) :=
    bounded_nat_list_encode_length_le ys x.length (hy.trans hn) fun y hm => (h y hm).trans_le hn
  have hj := hlist (List.range n) (by simp) fun _ hm => List.mem_range.mp hm
  have hlate := hlist l hl hb
  have hs := hlist (List.ofFn τ) (by simp [n]) fun y hy => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hy
    exact ht a
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **TWO PARALLEL MACHINES, UNIT CHAINS, NUMBER OF LATE JOBS `P2|chains;p_i=1|ΣU_i` belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitChainsLateJobs_mem_NP :
    twoProcessorUnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable TardyTasksUnitChainsInstance := polyDecodable_prod hl
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have hc : PolyDecodable Certificate := polyDecodable_prod hn
    (polyDecodable_prod hl (polyDecodable_prod hl hl))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ TwoProcessorUnitChainsLateJobsFeasible i)
    (check := check) hi hc (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    checkPoly (fun i c h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := TardyTasksUnitChainsInstance) x <;>
      simp [twoProcessorUnitChainsLateJobsDec, hx]
  · exact valid_sound ((check_iff i c.1 c.2.1 c.2.2.1 c.2.2.2).mp h).2.2.2
  · obtain ⟨τ, l, hv, ht, hl, hb⟩ := valid_complete hg.1 hg.2
    refine ⟨(i.1.length, List.range i.1.length, l, List.ofFn τ), ?_,
      by simpa using certificate_length hx ht hl hb⟩
    refine (check_iff ..).mpr ⟨rfl, rfl, List.length_ofFn, ?_⟩
    have he : (fun a : Task i => (List.ofFn τ).getD a.val 0) = τ := by
      funext a
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    rw [he]
    exact hv

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs
