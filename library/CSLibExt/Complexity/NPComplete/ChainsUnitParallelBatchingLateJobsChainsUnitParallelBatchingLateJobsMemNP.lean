/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobsDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn

/-!
# NP membership for unit-time parallel batching with chains and late jobs

The theorem `chainsUnitParallelBatchingLateJobs_mem_NP` ranks occupied batches by start time.
A certificate records each job's batch rank and completion bound, using zero to mark late jobs.
A unary copy of the capacity lets the verifier check how often any batch rank occurs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobs

open TardyTasksUnitChains (Task deadline Prec ImmediatePredecessor)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open DecodedInputTests (Checks mem_NP_of_checks)

private abbrev Instance := ChainsUnitParallelBatchingLateJobsInstance

private def slot {i : Instance} (s : List ℕ) (t : Task i.1) : ℕ := s[t.val]?.getD 0

private def Fits (i : Instance) (s d : List ℕ) : Prop :=
  s.length = i.1.1.length ∧ d.length = i.1.1.length ∧
  (∀ u, s.count u ≤ i.2) ∧
  (∀ t t', Prec i.1 t t' → slot (i := i) s t < slot (i := i) s t') ∧
  (∀ t : Task i.1, let b := d[t.val]?.getD 0
    b ≤ deadline i.1 t ∧ (b = 0 ∨ slot (i := i) s t < b)) ∧
  d.count 0 ≤ i.1.2.2

private theorem count_slots {n : ℕ} (f : Fin n → ℕ) (v : ℕ) :
    (List.ofFn f).count v = (Finset.univ.filter fun t => f t = v).card := by
  rw [List.count_ofFn]

private theorem ofFn_slot {i : Instance} {s : List ℕ} (hs : s.length = i.1.1.length) :
    List.ofFn (slot (i := i) s) = s := by
  apply List.ext_getElem
  · simpa using hs.symm
  · intro j hj hj'
    simp [slot, hj']

private theorem fits_feasible {i : Instance} {s d : List ℕ} (h : Fits i s d) :
    ChainsUnitParallelBatchingLateJobsFeasible i := by
  obtain ⟨hs, hd, hcap, hp, htime, hlate⟩ := h
  refine ⟨slot (i := i) s, ?_, fun t t' he => hp t t' he, ?_⟩
  · intro u
    rw [← count_slots, ofFn_slot (i := i) hs]
    exact hcap u
  · have hsub : (Finset.univ.filter fun t : Task i.1 =>
        deadline i.1 t < slot (i := i) s t + 1) ⊆
        Finset.univ.filter (fun t : Task i.1 => slot (i := i) d t = 0) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨hb, hz | hlt⟩ := htime t
      · exact hz
      · exact False.elim (by omega)
    have hc := Finset.card_le_card hsub
    rw [← count_slots, ofFn_slot (i := i) hd] at hc
    exact hc.trans hlate

private theorem bounded_schedule {i : Instance} (h : ChainsUnitParallelBatchingLateJobsFeasible i) :
    ∃ σ : Task i.1 → ℕ, (∀ t, σ t < i.1.1.length) ∧
      (∀ u, (Finset.univ.filter fun t => σ t = u).card ≤ i.2) ∧
      (∀ t t', Prec i.1 t t' → σ t < σ t') ∧
      (Finset.univ.filter fun t => deadline i.1 t < σ t + 1).card ≤ i.1.2.2 := by
  obtain ⟨σ, hcap, hp, hl⟩ := h
  let times := Finset.univ.image σ
  let before := fun u => times.filter (· < u)
  let rank := fun t : Task i.1 => (before (σ t)).card
  have mem (t : Task i.1) : σ t ∈ times := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have smaller (u v : ℕ) (hu : u ∈ times) (huv : u < v) : before u ⊂ before v := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun a ha => ?_, fun he => ?_⟩
    · obtain ⟨ha₁, ha₂⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha₁, ha₂.trans huv⟩
    · have hu' : u ∈ before v := Finset.mem_filter.mpr ⟨hu, huv⟩
      rw [← he] at hu'
      exact (lt_irrefl u) (Finset.mem_filter.mp hu').2
  have strict (a b : Task i.1) (hab : σ a < σ b) : rank a < rank b :=
    Finset.card_lt_card (smaller _ _ (mem a) hab)
  have le_start (t : Task i.1) : rank t ≤ σ t := by
    calc
      rank t ≤ (Finset.range (σ t)).card :=
        Finset.card_le_card fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      _ = σ t := Finset.card_range _
  refine ⟨rank, ?_, ?_, fun a b he => strict a b (hp a b he), ?_⟩
  · intro t
    have hproper : before (σ t) ⊂ times := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun he => ?_⟩
      have ht : σ t ∈ before (σ t) := he.symm ▸ mem t
      exact (lt_irrefl (σ t)) (Finset.mem_filter.mp ht).2
    exact (Finset.card_lt_card hproper).trans_le
      (Finset.card_image_le.trans (by simp))
  · intro u
    by_cases hex : ∃ t, rank t = u
    · obtain ⟨t, ht⟩ := hex
      apply (Finset.card_le_card ?_).trans (hcap (σ t))
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2.trans ht.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases lt_trichotomy (σ a) (σ t) with hlt | he | hgt
      · exact False.elim ((strict a t hlt).ne ha')
      · exact he
      · exact False.elim ((strict t a hgt).ne ha'.symm)
    · rw [Finset.filter_false_of_mem fun t _ ht => hex ⟨t, ht⟩]
      simp
  · apply (Finset.card_le_card ?_).trans hl
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp ht).2.trans_le (Nat.add_le_add_right (le_start t) 1)⟩

private theorem fits_certificate {i : Instance} (h : ChainsUnitParallelBatchingLateJobsFeasible i) :
    ∃ s d, Fits i s d ∧ (∀ v ∈ s, v < i.1.1.length + 1) ∧
      ∀ v ∈ d, v < i.1.1.length + 1 := by
  obtain ⟨σ, hσ, hc, hp, hl⟩ := bounded_schedule h
  let bound := fun t : Task i.1 =>
    if deadline i.1 t < σ t + 1 then 0 else σ t + 1
  have hbound (t : Task i.1) : bound t < i.1.1.length + 1 := by
    have ht := hσ t
    dsimp [bound]
    split <;> omega
  have hs (t : Task i.1) : slot (i := i) (List.ofFn σ) t = σ t := by simp [slot, t.isLt]
  have hd (t : Task i.1) : (List.ofFn bound)[t.val]?.getD 0 = bound t := by simp [t.isLt]
  refine ⟨List.ofFn σ, List.ofFn bound, ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [count_slots] using hc
  · simpa only [hs] using hp
  · intro t
    simp only [hs, hd, bound]
    split <;> omega
  · rw [count_slots]
    apply (Finset.card_le_card ?_).trans hl
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    by_contra hnot
    change (if deadline i.1 t < σ t + 1 then 0 else σ t + 1) = 0 at ht
    simp only [hnot, ↓reduceIte] at ht
    omega
  · simpa only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] using
      fun t => (hσ t).trans (Nat.lt_succ_self _)
  · simpa only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] using hbound

/-! ### Testing the chain order on the list of edges -/

private def Cover (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : Prop :=
  ¬ ∃ f ∈ E, e.1 = f.1 ∧ (f.2, e.2) ∈ E

private def OrderPairs (E : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E,
    (e.2 = f.1 → (e.1, f.2) ∈ E) ∧
    (Cover E e → Cover E f → (e.1 = f.1 ↔ e.2 = f.2))

private theorem cover_iff {i : Instance}
    (hends : ∀ e ∈ i.1.2.1, e.1 < i.1.1.length ∧ e.2 < i.1.1.length)
    {a b : Task i.1} (hab : Prec i.1 a b) :
    Cover i.1.2.1 (a.val, b.val) ↔ ImmediatePredecessor i.1 a b := by
  simp only [Cover, ImmediatePredecessor, hab, true_and]
  constructor
  · intro hc c ⟨hac, hcb⟩
    exact hc ⟨(a.val, c.val), hac, rfl, hcb⟩
  · rintro hc ⟨⟨u, v⟩, huv, h, hv⟩
    change a.val = u at h
    subst u
    exact hc ⟨v, (hends _ huv).2⟩ ⟨huv, hv⟩

private theorem order_correct {i : Instance} {s : List ℕ}
    (hends : ∀ e ∈ i.1.2.1, e.1 < i.1.1.length ∧ e.2 < i.1.1.length)
    (hs : ∀ t t', Prec i.1 t t' → slot (i := i) s t < slot (i := i) s t') :
    OrderPairs i.1.2.1 ↔ IsStrictOrder (Task i.1) (Prec i.1) ∧
      (∀ t a b, ImmediatePredecessor i.1 a t → ImmediatePredecessor i.1 b t → a = b) ∧
        ∀ t a b, ImmediatePredecessor i.1 t a → ImmediatePredecessor i.1 t b → a = b := by
  constructor
  · intro h
    refine ⟨{ irrefl := fun a e => (lt_irrefl _) (hs a a e), trans := ?_ }, ?_, ?_⟩
    · intro a b c e f
      exact (h _ e _ f).1 rfl
    · intro t a b ha hb
      exact Fin.ext (((h _ ha.1 _ hb.1).2 ((cover_iff (i := i) hends ha.1).mpr ha)
        ((cover_iff (i := i) hends hb.1).mpr hb)).mpr rfl)
    · intro t a b ha hb
      exact Fin.ext (((h _ ha.1 _ hb.1).2 ((cover_iff (i := i) hends ha.1).mpr ha)
        ((cover_iff (i := i) hends hb.1).mpr hb)).mp rfl)
  · rintro ⟨ho, hin, hout⟩ ⟨a, b⟩ he ⟨c, d⟩ hf
    let u : Task i.1 := ⟨a, (hends _ he).1⟩
    let v : Task i.1 := ⟨b, (hends _ he).2⟩
    let z : Task i.1 := ⟨c, (hends _ hf).1⟩
    let w : Task i.1 := ⟨d, (hends _ hf).2⟩
    have huv : Prec i.1 u v := he
    have hzw : Prec i.1 z w := hf
    refine ⟨fun e => ?_, fun h₁ h₂ => ?_⟩
    · have h : v = z := Fin.ext e
      exact ho.trans u v w huv (h.symm ▸ hzw)
    · have h₁ := (cover_iff (i := i) hends huv).mp h₁
      have h₂ := (cover_iff (i := i) hends hzw).mp h₂
      constructor
      · intro e
        have h : u = z := Fin.ext e
        exact congrArg Fin.val (hout u v w h₁ (h.symm ▸ h₂))
      · intro e
        have h : v = w := Fin.ext e
        exact congrArg Fin.val (hin v u z h₁ (h.symm ▸ h₂))

/-! ### Scheduling checks on decoded inputs -/

private abbrev Certificate := List ℕ × List ℕ × List ℕ

private def check (i : Instance) (c : Certificate) : Prop :=
  let ds := i.1.1
  let es := i.1.2.1
  let k := i.1.2.2
  let (s, t, u) := c
  (∀ d ∈ ds, 0 < d) ∧ 0 < k ∧ k ≤ ds.length ∧ 0 < i.2 ∧ i.2 < ds.length ∧
  (∀ e ∈ es, e.1 < ds.length ∧ e.2 < ds.length ∧ s.getD e.1 0 < s.getD e.2 0) ∧
  OrderPairs es ∧ s.length = ds.length ∧ t.length = ds.length ∧ u.length = i.2 ∧
  (∀ v ∈ s, s.count v ≤ u.length) ∧
  (∀ j ∈ List.range ds.length, t.getD j 0 ≤ ds.getD j 0 ∧
    (t.getD j 0 = 0 ∨ s.getD j 0 < t.getD j 0)) ∧ t.count 0 ≤ k

private theorem check_iff (i : Instance) (s t u : List ℕ) :
    check i (s, t, u) ↔ WellFormed i ∧ Fits i s t ∧ u.length = i.2 := by
  have times : (∀ j ∈ List.range i.1.1.length, t.getD j 0 ≤ i.1.1.getD j 0 ∧
      (t.getD j 0 = 0 ∨ s.getD j 0 < t.getD j 0)) ↔
      ∀ j : Task i.1, let b := t[j.val]?.getD 0
        b ≤ deadline i.1 j ∧ (b = 0 ∨ slot (i := i) s j < b) := by
    simp only [slot, deadline, ← List.getD_eq_get _ 0, ← List.getD_eq_getElem?_getD,
      TardyTasksUnitChains.Task, Fin.forall_iff, List.mem_range]
  dsimp only [check]
  rw [times]
  constructor
  · rintro ⟨hd, hk, hk', hb, hb', he, ho, hs, ht, hu, hcap, htime, hl⟩
    have hends : ∀ e ∈ i.1.2.1, e.1 < i.1.1.length ∧ e.2 < i.1.1.length :=
      fun e h => ⟨(he e h).1, (he e h).2.1⟩
    have hp : ∀ a b, Prec i.1 a b → slot (i := i) s a < slot (i := i) s b :=
      fun _ _ h => (he _ h).2.2
    refine ⟨⟨⟨hd, hk, hk', hends, (order_correct (i := i) hends hp).mp ho⟩, hb, hb'⟩,
      ⟨hs, ht, ?_, hp, htime, hl⟩, hu⟩
    intro v
    by_cases hv : v ∈ s
    · exact (hcap v hv).trans_eq hu
    · rw [List.count_eq_zero_of_not_mem hv]
      exact Nat.zero_le _
  · rintro ⟨⟨⟨hd, hk, hk', hends, ho⟩, hb, hb'⟩, ⟨hs, ht, hcap, hp, htime, hl⟩, hu⟩
    refine ⟨hd, hk, hk', hb, hb', ?_, (order_correct (i := i) hends hp).mpr ho, hs, ht, hu,
      fun v _ => (hcap v).trans_eq hu.symm, htime, hl⟩
    intro e he
    obtain ⟨ha, hb⟩ := hends e he
    exact ⟨ha, hb, hp ⟨e.1, ha⟩ ⟨e.2, hb⟩ he⟩

/-! ### Polynomial time on arbitrary successful decodings -/

-- Canonicalize just the argument of a raw list operation, not the whole input.
private theorem readRaw {α β γ : Type} [encA : BitstringEncoding α] [encB : BitstringEncoding β]
    [encC : BitstringEncoding γ] {f : α → β} {g : β → γ} (hf : Readable f)
    (hc : PolyCanonical β) (hg : PolyRaw g) : Readable (fun x => g (f x)) := by
  obtain ⟨_, hF, h⟩ := hf
  obtain ⟨_, hC, e⟩ := hc
  obtain ⟨_, hG, r⟩ := hg
  refine ⟨_, (hF.comp hC).comp hG, fun _ _ hx => ?_⟩
  simp only [Function.comp_apply, e _ _ (h _ _ hx), r, bitDecode_bitEncode]

private theorem readCount {α : Type} [enc : BitstringEncoding α] {l : α → List ℕ} {a : α → ℕ}
    (hl : Readable l) (ha : Readable a) : Readable (fun x => (l x).count (a x)) := by
  have hf : PolyRaw (fun p : List ℕ × ℕ => p.1.filter fun v => decide (v = p.2)) :=
    PolyRaw.filter_comp (p := fun p v => decide (v = p.2)) .fst
      (PolyRaw.decide_eq .snd (PolyRaw.snd_comp .fst))
  have hc := polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat
  simpa only [List.count_eq_length_filter, beq_eq_decide] using (readRaw (hl.pair ha) hc hf).len

private theorem testCover {α : Type} [enc : BitstringEncoding α] {es : α → List (ℕ × ℕ)}
    {e : α → ℕ × ℕ} (he : Readable es) (ha : Readable e) : Test fun x => Cover (es x) (e x) := by
  unfold Cover
  apply Test.not
  apply Test.ex he
  exact (Test.eq ha.fst.lift Readable.input.snd.fst).and
    (Checks.edge he.lift Readable.input.snd.snd ha.snd.lift)

private theorem testOrder {α : Type} [enc : BitstringEncoding α] {es : α → List (ℕ × ℕ)}
    (he : Readable es) : Test (fun x => OrderPairs (es x)) := by
  simp only [OrderPairs, iff_iff_implies_and_implies]
  apply Test.all he
  apply Test.all he.lift
  have h : Readable (fun z : (α × (ℕ × ℕ)) × (ℕ × ℕ) => z) := Readable.input
  have a := h.fst.snd
  have b := h.snd
  have hs := Test.eq a.fst b.fst
  have ht := Test.eq a.snd b.snd
  apply Test.and ((Test.eq a.snd b.fst).imp (Checks.edge he.lift.lift a.fst b.snd))
  exact (testCover he.lift.lift a).imp ((testCover he.lift.lift b).imp
    ((hs.imp ht).and (ht.imp hs)))

private theorem checkPoly : Test (fun z : Instance × Certificate => check z.1 z.2) := by
  have h : Readable (fun z : Instance × Certificate => z) := Readable.input
  have hd := h.fst.fst.fst
  have he := h.fst.fst.snd.fst
  have hk := h.fst.fst.snd.snd
  have hb := h.fst.snd
  have hs := h.snd.fst
  have ht := h.snd.snd.fst
  have hu := h.snd.snd.snd
  dsimp only [check]
  apply Test.and (Test.all hd (Test.lt (.const 0) Readable.input.snd))
  apply Test.and (Test.lt (.const 0) hk)
  apply Test.and (Test.le hk hd.len)
  apply Test.and (Test.lt (.const 0) hb)
  apply Test.and (Test.lt hb hd.len)
  apply Test.and
  · apply Test.all he
    apply Test.and (Test.lt Readable.input.snd.fst hd.len.lift)
    apply Test.and (Test.lt Readable.input.snd.snd hd.len.lift)
    exact Test.lt (hs.lift.get Readable.input.snd.fst 0) (hs.lift.get Readable.input.snd.snd 0)
  apply Test.and (testOrder he)
  apply Test.and (Test.eq hs.len hd.len)
  apply Test.and (Test.eq ht.len hd.len)
  apply Test.and (Test.eq hu.len hb)
  apply Test.and
  · apply Test.all hs
    exact Test.le (readCount hs.lift Readable.input.snd) hu.len.lift
  apply Test.and _ (Test.le (readCount ht (.const 0)) hk)
  apply Test.all (readRaw hd (polyCanonical_list polyCanonical_nat) PolyRaw.rangeLength)
  have j : Readable (fun z : (Instance × Certificate) × ℕ => z.2) := Readable.input.snd
  have b := ht.lift.get j 0
  exact (Test.le b (hd.lift.get j 0)).and ((Test.eq b (.const 0)).or (Test.lt (hs.lift.get j 0) b))

/-! ### Certificate size and membership -/

private theorem input_size {x : List Bool} {i : Instance} (h : bitDecode x = some i) :
    i.1.1.length ≤ x.length := by
  rcases i with ⟨r, b⟩
  obtain ⟨p, q, rfl, hp, _⟩ := decoded_pair_parts h
  have hr := decoded_fst_list_length_le hp
  simp only [List.length_append, length_delimit]
  omega

private theorem certificate_size {x : List Bool} {i : Instance} {s t : List ℕ}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : Fits i s t)
    (hs : ∀ v ∈ s, v < i.1.1.length + 1) (ht : ∀ v ∈ t, v < i.1.1.length + 1) :
    (bitEncode (s, t, List.replicate i.2 (0 : ℕ))).length ≤ 20 * (x.length + 1) ^ 2 := by
  let m := x.length + 1
  have hn : i.1.1.length < m := Nat.lt_succ_of_le (input_size hx)
  have h₁ := bounded_nat_list_encode_length_le s m (hf.1 ▸ hn.le) fun v hv =>
    (hs v hv).trans_le (by omega)
  have h₂ := bounded_nat_list_encode_length_le t m (hf.2.1 ▸ hn.le) fun v hv =>
    (ht v hv).trans_le (by omega)
  have h₃ := bounded_nat_list_encode_length_le (List.replicate i.2 0) m
    (by simpa only [List.length_replicate] using (hw.2.2.trans hn).le)
    (fun v hv => by rw [List.eq_of_mem_replicate hv]; exact Nat.zero_lt_succ _)
  simp only [length_bitEncode_prod]
  dsimp [m] at h₁ h₂ h₃
  nlinarith

/-- **PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣU_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsUnitParallelBatchingLateJobs_mem_NP :
    chainsUnitParallelBatchingLateJobsDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have he := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_prod hl (polyDecodable_prod he hn)) hn
  have hc : PolyDecodable Certificate := polyDecodable_prod hl (polyDecodable_prod hl hl)
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧
    ChainsUnitParallelBatchingLateJobsFeasible i) (check := check) hi hc
    (Polynomial.C 20 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun i c h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [chainsUnitParallelBatchingLateJobsDec, hx]
  · obtain ⟨hw, hf, -⟩ := (check_iff i c.1 c.2.1 c.2.2).mp h
    exact ⟨hw, fits_feasible hf⟩
  · obtain ⟨s, t, hf, hs, ht⟩ := fits_certificate hg.2
    exact ⟨(s, t, List.replicate i.2 0), (check_iff ..).mpr ⟨hg.1, hf, List.length_replicate⟩,
      by simpa using certificate_size hx hg.1 hf hs ht⟩

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobs
