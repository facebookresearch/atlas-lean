/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.EquivFin

/-!
# NP membership for the unit-time MPT open shop with release dates and late jobs

The certificate reserves distinct tickets below the budget for jobs we may postpone.
The other jobs give just their start times, all below their due dates. Postponed jobs
can run serially after every release and due date. A checked list of indices lets the
verifier quantify over positions, even for identical jobs and empty machine sets.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (UnitJobs)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)

private abbrev Shop := MultiprocessorTaskOpenShopReleaseLateJobsInstance

-- An upper bound on both dimensions, the positive indices below it in descending order,
-- one ticket per job and one row of slots per job. A ticket at least K means the job must
-- finish on time. Missing tickets and slots default to zero, subject to the same checks.
private abbrev Plan := ℕ × List ℕ × List ℕ × List (List ℕ)

/-! ### Checking predicates directly on decoded data

A reader need not write the canonical encoding: a payload that decodes to the right
value suffices. This also lets us quantify over lists with noncanonical payloads.
-/

private def Reads {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Tests {A : Type} [BitstringEncoding A] (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

section
variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private theorem input : Reads (fun a : A => a) :=
  ⟨_, polyDecode polyEncode, fun _ _ h => h⟩

private theorem fixed (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.left {f : A → B × C} (hf : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun x a ha => (decode_pair_fields (h x a ha)).1⟩

private theorem Reads.right {f : A → B × C} (hf : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun x a ha => (decode_pair_fields (h x a ha)).2⟩

private theorem Reads.get {f : A → List B} {j : A → ℕ} (hf : Reads f) (hj : Reads j) (d : B) :
    Reads (fun a => (f a).getD (j a) d) := by
  obtain ⟨g, hg, h⟩ := hf
  obtain ⟨k, hk, e⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hg) (polyFrameAt hk hg) (polyConst (bitEncode d)), ?_⟩
  intro x a ha
  have he : decodeNat (k x) = j a := Option.some.inj (e x a ha)
  simp only [frameLt_decode (h x a ha), decide_eq_true_eq, ← he]
  split
  · rename_i hl
    rw [List.getD_eq_getElem _ _ hl]
    exact frameAt_decode (h x a ha) hl
  · rename_i hl
    rw [List.getD_eq_default _ _ (not_lt.mp hl)]
    exact bitDecode_bitEncode _

private theorem Reads.lt {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a < g a) := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hg
  refine ⟨_, polyNatLt hu hv, fun x a ha => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (u x) = f a from Option.some.inj (h x a ha),
    show decodeNat (v x) = g a from Option.some.inj (k x a ha)]

private theorem Reads.eq {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hg
  refine ⟨_, polyNatEq hu hv, fun x a ha => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (u x) = f a from Option.some.inj (h x a ha),
    show decodeNat (v x) = g a from Option.some.inj (k x a ha)]

private theorem Reads.index {j : A → ℕ} {f : A → List B} (hj : Reads j) (hf : Reads f) :
    Tests (fun a => j a < (f a).length) := by
  obtain ⟨g, hg, h⟩ := hf
  obtain ⟨k, hk, e⟩ := hj
  refine ⟨_, polyFrameLt hk hg, fun x a ha => ?_⟩
  rw [frameLt_decode (h x a ha), decide_eq_true_eq,
    show decodeNat (k x) = j a from Option.some.inj (e x a ha)]

private theorem Reads.count {j : A → ℕ} {f : A → List B} (hf : Reads f) (hj : Reads j) :
    Tests (fun a => (f a).length = j a) := by
  obtain ⟨g, hg, h⟩ := hf
  obtain ⟨k, hk, e⟩ := hj
  refine ⟨_, polyFrameCountEq hk hg, fun x a ha => ?_⟩
  rw [frameCountEq_decode (h x a ha), decide_eq_true_eq,
    show decodeNat (k x) = j a from Option.some.inj (e x a ha)]

private theorem Reads.cons {j : A → B} {f : A → List B} (hj : Reads j) (hf : Reads f) :
    Reads (fun a => j a :: f a) := by
  obtain ⟨g, hg, h⟩ := hf
  obtain ⟨k, hk, e⟩ := hj
  refine ⟨_, polyPack hk hg, fun x a ha => ?_⟩
  rw [decode_list_delimit, e x a ha, h x a ha]; rfl

variable {P Q : A → Prop}

private theorem Tests.both (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨u, hu, h⟩ := hp
  obtain ⟨v, hv, k⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hu hv, fun x a ha => by
    rw [Bool.and_eq_true, h x a ha, k x a ha]⟩

private theorem Tests.neg (hp : Tests P) : Tests (fun a => ¬ P a) := by
  obtain ⟨u, hu, h⟩ := hp
  exact ⟨_, polyNotB hu, fun x a ha => by simp [← h x a ha]⟩

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (hp.both hq.neg).neg

private theorem Tests.congr (hp : Tests P) (h : ∀ a, P a ↔ Q a) : Tests Q :=
  (funext fun a => propext (h a) : P = Q) ▸ hp

private theorem Reads.each {f : A → List B} {p : A → B → Prop} (hf : Reads f)
    (hp : Tests (fun q : A × B => p q.1 q.2)) : Tests (fun a => ∀ b ∈ f a, p a b) := by
  classical
  obtain ⟨g, hg, h⟩ := hf
  obtain ⟨t, ht, e⟩ := hp
  refine ⟨_, polyAllF (P := fun x y => t (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht)
    (show IsPolyTime (fun x : Bits => x) from polyDecode polyEncode) hg, ?_⟩
  intro x a ha
  rw [allF_decode (Q := fun b => decide (p a b)) (h x a ha) ?_]
  · simp
  intro y b hb
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  apply e _ (a, b)
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  simp [ha, hb]

private theorem Reads.up {f : A → B} (hf : Reads f) : Reads (fun q : A × C => f q.1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hg, fun x q hq => h _ _ (decode_pair_fields hq).1⟩

private theorem Reads.sameLength {f : A → List B} {g : A → List C} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => (f a).length = (g a).length) := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, e⟩ := hg
  refine ⟨_, polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hu hv,
    fun x a ha => ?_⟩
  rw [all2_decode (Q := fun _ _ => true) (h x a ha) (e x a ha) (by intros; rfl)]
  simp

private def over (ns : List ℕ) (xs : List B) (p : ℕ → Prop) :=
  ∀ j ∈ ns, j < xs.length → p j

private theorem Reads.over {ns : A → List ℕ} {f : A → List B} {p : A → ℕ → Prop}
    (hn : Reads ns) (hf : Reads f) (hp : Tests (fun q : A × ℕ => p q.1 q.2)) :
    Tests (fun a => over (ns a) (f a) (p a)) := by
  unfold MultiprocessorTaskOpenShopReleaseLateJobs.over
  apply hn.each
  exact (input.right.index hf.up).imp hp

private theorem Reads.mem {f : A → List ℕ} {j : A → ℕ} (hj : Reads j) (hf : Reads f) :
    Tests (fun a => j a ∈ f a) := by
  have h : Tests (fun a => ∀ k ∈ f a, ¬ j a = k) := by
    apply hf.each
    exact (hj.up.eq input.right).neg
  exact h.neg.congr fun a => by simp

private theorem Reads.subset {f g : A → List ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => (f a).toFinset ⊆ (g a).toFinset) := by
  have h : Tests (fun a => ∀ k ∈ f a, k ∈ g a) := by
    apply hf.each
    exact input.right.mem hg.up
  exact h.congr fun a => by simp [Finset.subset_iff]

private theorem Reads.setEq {f g : A → List ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => (f a).toFinset = (g a).toFinset) :=
  ((hf.subset hg).both (hg.subset hf)).congr fun _ => le_antisymm_iff.symm

private theorem Reads.meet {f g : A → List ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => ∃ k, k ∈ f a ∧ k ∈ g a) := by
  have h : Tests (fun a => ∀ k ∈ f a, k ∉ g a) := by
    apply hf.each
    exact (input.right.mem hg.up).neg
  exact h.neg.congr fun a => by simp

end

/-! ### A list covering all job and stage indices

For a list of length `n - 1`, the chain `n > x₁ > ⋯ > xₙ₋₁ > 0` forces every
intervening integer to occur. The two lists in the zip differ by a shift of one frame.
-/

private def falls (n : ℕ) (xs : List ℕ) :=
  ∀ p ∈ (n :: xs).zip (xs ++ [0]), p.2 < p.1

private theorem testsFalls {A : Type} [BitstringEncoding A] {n : A → ℕ} {f : A → List ℕ}
    (hn : Reads n) (hf : Reads f) : Tests (fun a => falls (n a) (f a)) := by
  obtain ⟨u, hu, h⟩ := hn.cons hf
  obtain ⟨v, hv, k⟩ := hf
  refine ⟨_, polyAll2 (P := fun _ s t => decide (decodeNat t < decodeNat s))
    (polyNatLt (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyConst []) hu (polyAppend hv (polyConst (delimit []))), fun x a ha => ?_⟩
  have hv' : bitDecode (v x ++ delimit []) = some (f a ++ [0]) := by
    have hk := k x a ha
    rw [decode_list_nat] at hk ⊢
    obtain ⟨bs, hb, he⟩ := Option.map_eq_some_iff.mp hk
    rw [blocks_decode_sound hb, ← he]
    have heq : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by
      simp
    rw [heq, undelimitBlocks_flatten_delimit]
    simp [show decodeNat [] = 0 by rfl]
  rw [all2_decode (Q := fun i j => decide (j < i)) (h x a ha) hv' ?_]
  · simp [falls]
  intro s t i j hi hj
  rw [show decodeNat s = i from Option.some.inj hi, show decodeNat t = j from Option.some.inj hj]

private def down : ℕ → List ℕ
  | 0 => []
  | m + 1 => (m + 1) :: down m

private theorem down_spec (m : ℕ) : (down m).length = m ∧ falls (m + 1) (down m) ∧
    ∀ k ∈ down m, k ≤ m := by
  induction m with
  | zero => simp [down, falls]
  | succ m ih =>
    refine ⟨by simp [down, ih.1], ?_, ?_⟩
    · simpa [down, falls] using ih.2.1
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | ht
      · exact le_rfl
      · exact Nat.le_succ_of_le (ih.2.2 k ht)

private theorem covers {n : ℕ} {xs : List ℕ} (hf : falls n xs) :
    xs.length < n ∧ (xs.length + 1 = n → ∀ k < n, k ∈ 0 :: xs) := by
  induction xs generalizing n with
  | nil =>
    refine ⟨by simpa [falls] using hf, ?_⟩
    intro hn k hk
    exact List.mem_cons.mpr (.inl (by simp only [List.length_nil] at hn; omega))
  | cons a xs ih =>
    have h : a < n ∧ falls a xs := by simpa [falls] using hf
    obtain ⟨hl, hi⟩ := ih h.2
    rw [List.length_cons]
    refine ⟨by omega, fun hn k hk => ?_⟩
    by_cases he : k = a
    · simp [he]
    · have := hi (by omega) k (by omega)
      simp_all only [List.mem_cons]; tauto

private def keys (w : Plan) := 0 :: w.2.1

private def ticket (w : Plan) (j : ℕ) := w.2.2.1.getD j 0

private def slot (w : Plan) (j s : ℕ) := (w.2.2.2.getD j []).getD s 0

private def listed (i : Shop) (w : Plan) :=
  (keys w).length = w.1 ∧ falls w.1 w.2.1 ∧ ¬ w.1 < i.2.1.length ∧ ¬ w.1 < i.2.2.1.length

private def shape (i : Shop) (w : Plan) :=
  0 < i.2.1.length ∧ (∀ M ∈ i.2.1, ∀ k ∈ M, k < i.1) ∧
  (over (keys w) i.2.1 fun s => over (keys w) i.2.1 fun t =>
    (i.2.1.getD s []).toFinset = (i.2.1.getD t []).toFinset → s = t) ∧
  ∀ row ∈ i.2.2.1, row.1.length = i.2.1.length ∧ ∀ p ∈ row.1, p = 1

private def reserved (i : Shop) (w : Plan) (j : ℕ) := ticket w j < i.2.2.2

private def budget (i : Shop) (w : Plan) :=
  over (keys w) i.2.2.1 fun j => reserved i w j → over (keys w) i.2.2.1 fun k =>
    ticket w j = ticket w k → j = k

private def timely (i : Shop) (w : Plan) :=
  over (keys w) i.2.2.1 fun j => ¬ reserved i w j → over (keys w) i.2.1 fun s =>
    ¬ slot w j s < (i.2.2.1.getD j default).2.1 ∧ slot w j s < (i.2.2.1.getD j default).2.2

private def compatible (i : Shop) (w : Plan) :=
  over (keys w) i.2.2.1 fun j => ¬ reserved i w j →
  over (keys w) i.2.2.1 fun k => ¬ reserved i w k →
  over (keys w) i.2.1 fun s => over (keys w) i.2.1 fun t =>
    slot w j s = slot w k t → (j = k → s = t) ∧
      ((∃ m, m ∈ i.2.1.getD s [] ∧ m ∈ i.2.1.getD t []) → j = k)

private def accepts (i : Shop) (w : Plan) :=
  listed i w ∧ shape i w ∧ budget i w ∧ timely i w ∧ compatible i w

private theorem testsShape : Tests (fun q : Shop × Plan => shape q.1 q.2) := by
  have hi := (input (A := Shop × Plan)).left
  have hs := hi.right.left
  have hn := (fixed 0).cons (input (A := Shop × Plan)).right.right.left
  unfold shape
  refine ((fixed 0).index hs).both (Tests.both ?_ (Tests.both ?_ ?_))
  · apply hs.each
    apply input.right.each
    exact input.right.lt hi.left.up.up
  · apply hn.over hs
    apply hn.up.over hs.up
    have hj := (input (A := ((Shop × Plan) × ℕ) × ℕ)).left.right
    exact ((hs.up.up.get hj []).setEq (hs.up.up.get input.right [])).imp (hj.eq input.right)
  · apply hi.right.right.left.each
    refine (input.right.left.sameLength hs.up).both ?_
    apply input.right.left.each
    exact input.right.eq (fixed 1)

private theorem testsAccepts : Tests (fun q : Shop × Plan => accepts q.1 q.2) := by
  have hi := (input (A := Shop × Plan)).left
  have hw := (input (A := Shop × Plan)).right
  have hn := (fixed 0).cons hw.right.left
  have hs := hi.right.left
  have hj := hi.right.right.left
  have ha := hw.right.right.left
  have hr := hw.right.right.right
  have hd := (ha.up.get (input (A := (Shop × Plan) × ℕ)).right 0).lt hi.right.right.right.up
  unfold accepts
  refine Tests.both ?_ (testsShape.both (Tests.both ?_ (Tests.both ?_ ?_)))
  · exact (hn.count hw.left).both ((testsFalls hw.left hw.right.left).both
      ((hw.left.index hs).neg.both (hw.left.index hj).neg))
  · unfold budget
    apply hn.over hj
    apply hd.imp
    apply hn.up.over hj.up
    exact ((ha.up.up.get input.left.right 0).eq (ha.up.up.get input.right 0)).imp
      (input.left.right.eq input.right)
  · unfold timely
    apply hn.over hj
    apply hd.neg.imp
    apply hn.up.over hs.up
    have q := input (A := ((Shop × Plan) × ℕ) × ℕ)
    have ht := (hr.up.up.get q.left.right []).get q.right 0
    have row := (hj.up.up.get q.left.right default).right
    exact (ht.lt row.left).neg.both (ht.lt row.right)
  · unfold compatible
    apply hn.over hj
    apply hd.neg.imp
    apply hn.up.over hj.up
    apply ((ha.up.up.get input.right 0).lt hi.right.right.right.up.up).neg.imp
    apply hn.up.up.over hs.up.up
    apply hn.up.up.up.over hs.up.up.up
    have q := input (A := ((((Shop × Plan) × ℕ) × ℕ) × ℕ) × ℕ)
    have j := q.left.left.left.right
    have k := q.left.left.right
    have s := q.left.right
    have t := q.right
    have r := q.left.left.left.left.right.right.right.right
    have u := (r.get j []).get s 0
    have v := (r.get k []).get t 0
    exact (u.eq v).imp (((j.eq k).imp (s.eq t)).both
      (((hs.up.up.up.up.get s []).meet (hs.up.up.up.up.get t [])).imp (j.eq k)))

/-! ### Interpreting a certificate -/

private abbrev Job (i : Shop) := Fin i.2.2.1.length
private abbrev Stage (i : Shop) := Fin i.2.1.length

private def valid (i : Shop) (a : Job i → ℕ) (u : Job i → Stage i → ℕ) :=
  (∀ j, a j < i.2.2.2 → ∀ k, a j = a k → j = k) ∧
  (∀ j, ¬ a j < i.2.2.2 → ∀ s, releaseDate i j ≤ u j s ∧ u j s < dueDate i j) ∧
  ∀ j, ¬ a j < i.2.2.2 → ∀ k, ¬ a k < i.2.2.2 → ∀ s t,
    u j s = u k t → (j = k → s = t) ∧ ((∃ m, m ∈ i.2.1.get s ∧ m ∈ i.2.1.get t) → j = k)

private theorem over_iff {i : Shop} {w : Plan} (hl : listed i w) {B : Type} {xs : List B}
    (h : ¬ w.1 < xs.length) (p : ℕ → Prop) :
    over (keys w) xs p ↔ ∀ j : Fin xs.length, p j := by
  refine ⟨fun hp j => hp _ ?_ j.isLt, fun hp j _ hj => hp ⟨j, hj⟩⟩
  exact (covers hl.2.1).2 hl.1 _ (lt_of_lt_of_le j.isLt (not_lt.mp h))

private theorem shape_iff {i : Shop} {w : Plan} (hl : listed i w) : shape i w ↔ WellFormed i := by
  have hn : (i.2.1.map List.toFinset).Nodup ↔
      ∀ s t : Stage i, (i.2.1.get s).toFinset = (i.2.1.get t).toFinset → s = t := by
    rw [List.nodup_iff_injective_getElem]
    simp only [Function.Injective, Stage, Fin.forall_iff, List.length_map, List.getElem_map,
      List.get_eq_getElem, Fin.mk.injEq]
  simp only [shape, over_iff hl hl.2.2.1, List.getD_eq_get, Fin.val_inj, WellFormed,
    StagesWellFormed, UnitJobs, hn, List.length_pos_iff, List.forall_mem_map, and_assoc]

private theorem accepts_iff {i : Shop} {w : Plan} (hl : listed i w) :
    accepts i w ↔ WellFormed i ∧ valid i (fun j => ticket w j) (fun j s => slot w j s) := by
  simp only [accepts, hl, true_and, shape_iff hl, budget, timely, compatible, reserved,
    over_iff hl hl.2.2.1, over_iff hl hl.2.2.2, List.getD_eq_get, Fin.val_inj, valid,
    releaseDate, dueDate, not_lt]

private theorem sound {i : Shop} {a : Job i → ℕ} {u : Job i → Stage i → ℕ} (hv : valid i a u) :
    MultiprocessorTaskOpenShopReleaseLateJobsFeasible i := by
  classical
  obtain ⟨ha, hu, hc⟩ := hv
  let b := Finset.univ.sup fun j => max (releaseDate i j) (dueDate i j)
  have hb (j : Job i) : max (releaseDate i j) (dueDate i j) ≤ b :=
    Finset.le_sup (f := fun j => max (releaseDate i j) (dueDate i j)) (Finset.mem_univ j)
  let e := Fintype.equivFin (Job i × Stage i)
  let σ (j : Job i) (s : Stage i) := if a j < i.2.2.2 then b + (e (j, s)).val else u j s
  have agree (j k : Job i) (s t : Stage i) (he : σ j s = σ k t) :
      (j = k → s = t) ∧ ((∃ m, m ∈ i.2.1.get s ∧ m ∈ i.2.1.get t) → j = k) := by
    dsimp only [σ] at he
    split at he <;> split at he
    · have h := e.injective (Fin.ext (Nat.add_left_cancel he))
      exact ⟨fun _ => (Prod.mk.inj h).2, fun _ => (Prod.mk.inj h).1⟩
    · rename_i _ hk
      have := (hu k hk t).2.trans_le ((le_max_right _ _).trans (hb k))
      omega
    · rename_i hj _
      have := (hu j hj s).2.trans_le ((le_max_right _ _).trans (hb j))
      omega
    · exact hc j ‹_› k ‹_› s t he
  refine ⟨σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j s t h
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    exact fun he => h ((agree j j s t he).1 rfl)
  · intro j s k t h hm
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    intro he
    obtain ⟨hs, hj⟩ := agree j k s t he
    exact h (Prod.ext (hj hm) (hs (hj hm)))
  · intro j s
    dsimp only [σ]
    split
    · exact ((le_max_left _ _).trans (hb j)).trans (Nat.le_add_right _ _)
    · exact (hu j ‹_› s).1
  · have late (j : Job i) (hj : dueDate i j < completionTime (fun _ _ => 1) σ j) :
        a j < i.2.2.2 := by
      by_contra hn
      apply not_le.mpr hj
      apply Finset.sup_le
      intro s _
      simpa only [σ, hn, ↓reduceIte] using Nat.succ_le_of_lt (hu j hn s).2
    rw [← Finset.card_range i.2.2.2]
    exact Finset.card_le_card_of_injOn a
      (fun j hj => Finset.mem_range.mpr (late j (Finset.mem_filter.mp hj).2))
      (fun j hj k _ => ha j (late j (Finset.mem_filter.mp hj).2) k)

private def plan (i : Shop) (a : Job i → ℕ) (u : Job i → Stage i → ℕ) : Plan :=
  let m := max i.2.1.length i.2.2.1.length
  (m + 1, down m, List.ofFn a, List.ofFn fun j => List.ofFn (u j))

private theorem plan_accepted {i : Shop} (hw : WellFormed i) {a : Job i → ℕ}
    {u : Job i → Stage i → ℕ} (hv : valid i a u) : accepts i (plan i a u) := by
  have hl : listed i (plan i a u) := by
    unfold listed keys plan
    dsimp only [List.length_cons]
    exact ⟨congrArg Nat.succ (down_spec _).1, (down_spec _).2.1, by omega, by omega⟩
  rw [accepts_iff hl]
  have lookup {n : ℕ} {α : Type} (f : Fin n → α) (j : Fin n) (d : α) :
      (List.ofFn f).getD j d = f j := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simpa only [ticket, slot, plan, lookup] using And.intro hw hv

private theorem complete {i : Shop} (hf : MultiprocessorTaskOpenShopReleaseLateJobsFeasible i) :
    ∃ (a : Job i → ℕ) (u : Job i → Stage i → ℕ), valid i a u ∧
      (∀ j, a j ≤ i.2.2.2) ∧ ∀ j s, u j s ≤ dueDate i j := by
  classical
  obtain ⟨σ, hs, hr, hk⟩ := hf
  let L := Finset.univ.filter fun j => dueDate i j < completionTime (fun _ _ => 1) σ j
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥L ≤ Fintype.card (Fin i.2.2.2) by simpa only [Fintype.card_coe,
      Fintype.card_fin] using hk)
  let a (j : Job i) := if hj : j ∈ L then (e ⟨j, hj⟩).val else i.2.2.2
  let u (j : Job i) (s : Stage i) := if j ∈ L then 0 else σ j s
  have ha (j : Job i) : a j < i.2.2.2 ↔ j ∈ L := by
    by_cases h : j ∈ L <;> simp [a, h]
  have onTime (j : Job i) (hj : j ∉ L) (s : Stage i) : σ j s < dueDate i j := by
    have he : completionTime (fun _ _ => 1) σ j ≤ dueDate i j := by
      simpa [L] using hj
    exact (Finset.sup_le_iff.mp he) s (Finset.mem_univ s)
  refine ⟨a, u, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj k he
    have hj' := (ha j).mp hj
    have hk' := (ha k).mp (he ▸ hj)
    simp only [a, hj', hk', ↓reduceDIte] at he
    exact congrArg Subtype.val (e.injective (Fin.ext he))
  · intro j hj s
    have h := mt (ha j).mpr hj
    simpa [u, h] using And.intro (hr j s) (onTime j h s)
  · intro j hj k hk' s t he
    simp only [u, mt (ha j).mpr hj, mt (ha k).mpr hk', ↓reduceIte] at he
    constructor
    · rintro rfl
      by_contra hne
      have h := hs.1 j s t hne
      rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton] at h
      exact h he
    · intro hm
      by_contra hne
      have h := hs.2 j s k t (fun h => hne (Prod.mk.inj h).1) hm
      rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton] at h
      exact h he
  · intro j
    dsimp only [a]
    split
    · exact Nat.le_of_lt (Fin.isLt _)
    · exact le_rfl
  · intro j s
    dsimp only [u]
    split
    · exact Nat.zero_le _
    · exact (onTime j ‹_› s).le

/-! ### Bounding the length in bits -/

-- The delimiter of the first field pays for the possible extra bit in normalization.
private theorem lastSize {A : Type} [BitstringEncoding A] {x : Bits} {a : A} {n : ℕ}
    (hx : bitDecode x = some (a, n)) : n.size ≤ x.length := by
  obtain ⟨p, q, rfl, _, hq⟩ := decoded_pair_parts hx
  have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le q
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, show decodeNat q = n from Option.some.inj hq] at h
  rw [List.length_append, length_delimit]
  omega

private theorem inputBounds {x : Bits} {i : Shop} (hx : bitDecode x = some i) :
    max i.2.1.length i.2.2.1.length ≤ x.length ∧ i.2.2.2.size ≤ x.length ∧
    ∀ j, (dueDate i j).size ≤ x.length := by
  obtain ⟨m, r, rfl, _, h⟩ := decoded_pair_parts hx
  obtain ⟨st, y, rfl, hst, hy⟩ := decoded_pair_parts h
  have hk := lastSize hy
  obtain ⟨jobs, k, rfl, hj, _⟩ := decoded_pair_parts hy
  have hs := decoded_list_length_le hst
  have ht := decoded_list_length_le hj
  have hd := sum_le_of_decode (fun row : List ℕ × ℕ × ℕ => row.2.2.size) (by
    intro b row hb
    obtain ⟨p, q, rfl, _, hq⟩ := decoded_pair_parts hb
    exact (lastSize hq).trans (by simp)) hj
  simp only [List.length_append, length_delimit] at hk ⊢
  refine ⟨max_le (hs.trans (by omega)) (ht.trans (by omega)), hk.trans (by omega), fun j => ?_⟩
  have he : (dueDate i j).size ≤ jobs.length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun row : List ℕ × ℕ × ℕ => row.2.2.size)
      (List.get_mem _ j))).trans hd
  omega

private noncomputable def bound : Polynomial ℕ :=
  let n := Polynomial.X + 1
  let row := n * (2 * n + 1)
  2 * n + 1 + (2 * row + 1 + (2 * row + 1 + n * (2 * row + 1)))

private theorem plan_length {x : Bits} {i : Shop} (hx : bitDecode x = some i)
    {a : Job i → ℕ} {u : Job i → Stage i → ℕ} (ha : ∀ j, a j ≤ i.2.2.2)
    (hu : ∀ j s, u j s ≤ dueDate i j) :
    (bitEncode (plan i a u)).length ≤ bound.eval x.length := by
  obtain ⟨hm, hk, hd⟩ := inputBounds hx
  let m := max i.2.1.length i.2.2.1.length
  let n := x.length + 1
  let row := n * (2 * n + 1)
  have hm' : m < n := Nat.lt_succ_of_le hm
  have hj : i.2.2.1.length ≤ n := (le_max_right _ _).trans hm'.le
  have hs : i.2.1.length ≤ n := (le_max_left _ _).trans hm'.le
  have h₀ : (bitEncode (m + 1)).length ≤ n := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (lt_of_le_of_lt hm' n.lt_two_pow_self)
  have h₁ : (bitEncode (down m)).length ≤ row :=
    bounded_nat_list_encode_length_le _ n ((down_spec m).1.le.trans hm'.le)
      fun k h => lt_of_le_of_lt ((down_spec m).2.2 k h) hm'
  have h₂ : (bitEncode (List.ofFn a)).length ≤ row := by
    apply (list_nat_encode_length_le _ n ?_).trans
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_right _ hj
    · rw [List.forall_mem_ofFn_iff]
      exact fun j => (Nat.size_le_size (ha j)).trans (hk.trans (Nat.le_succ _))
  let rows := List.ofFn fun j => List.ofFn (u j)
  have h₃ : (bitEncode rows).length ≤ n * (2 * row + 1) := by
    change ((rows.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten]
    apply (List.sum_le_length_nsmul _ (2 * row + 1) ?_).trans
    · simp only [List.length_map, rows, List.length_ofFn, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hj
    · simp only [List.forall_mem_map, rows, List.forall_mem_ofFn_iff, length_delimit]
      intro j
      have hj' : (bitEncode (List.ofFn (u j))).length ≤ row := by
        apply (list_nat_encode_length_le _ n ?_).trans
        · rw [List.length_ofFn]
          exact Nat.mul_le_mul_right _ hs
        · rw [List.forall_mem_ofFn_iff]
          exact fun s => (Nat.size_le_size (hu j s)).trans ((hd j).trans (Nat.le_succ _))
      omega
  have hval : bound.eval x.length =
      2 * n + 1 + (2 * row + 1 + (2 * row + 1 + n * (2 * row + 1))) := by
    simp [bound, row, n]
  rw [hval]
  change (delimit (bitEncode (m + 1)) ++ (delimit (bitEncode (down m)) ++
    (delimit (bitEncode (List.ofFn a)) ++ bitEncode rows))).length ≤ _
  simp only [List.length_append, length_delimit]
  omega

/-! ### The verifier on arbitrary input strings -/

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x y,
    V (x, y) = true ↔ ∃ (i : Shop) (w : Plan),
      bitDecode x = some i ∧ bitDecode y = some w ∧ accepts i w := by
  obtain ⟨t, ht, spec⟩ := testsAccepts
  let V (q : Bits × Bits) := (bitDecode (α := Shop) q.1).isSome &&
    (bitDecode (α := Plan) q.2).isSome && t (delimit q.1 ++ q.2)
  refine ⟨V, ?_, ?_⟩
  · have ns := polyDecodable_list polyDecodable_nat
    have matrix := polyDecodable_list ns
    have shop : PolyDecodable Shop := polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod matrix (polyDecodable_prod (polyDecodable_list
        (polyDecodable_prod ns (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
        polyDecodable_nat))
    have plan' : PolyDecodable Plan := polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod ns (polyDecodable_prod ns matrix))
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hy := polyAfterFrame.comp hu
    apply polyFromRaw (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (shop _ hx) (plan' _ hy)) ((polyPack hx hy).comp ht))
    rintro ⟨x, y⟩
    rw [show bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y from rfl]
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, V]
  · intro x y
    simp only [V, Bool.and_eq_true, Option.isSome_iff_exists]
    have he (i : Shop) (w : Plan) (hi : bitDecode x = some i) (hw : bitDecode y = some w) :
        t (delimit x ++ y) = true ↔ accepts i w := by
      apply spec _ (i, w)
      rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
      simp [hi, hw]
    constructor
    · rintro ⟨⟨⟨i, hi⟩, ⟨w, hw⟩⟩, h⟩
      exact ⟨i, w, hi, hw, (he i w hi hw).mp h⟩
    · rintro ⟨i, w, hi, hw, h⟩
      exact ⟨⟨⟨i, hi⟩, ⟨w, hw⟩⟩, (he i w hi hw).mpr h⟩

/-- **`OMPT|r_i; p_ij = 1|∑ U_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopReleaseLateJobs_mem_NP :
    multiprocessorTaskOpenShopReleaseLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, spec⟩ := verifier
  refine ⟨bound, V, hV, fun x => ?_⟩
  constructor
  · intro h
    unfold multiprocessorTaskOpenShopReleaseLateJobsDec at h
    split at h
    · rename_i i hi
      obtain ⟨hw, hf⟩ := of_decide_eq_true h
      obtain ⟨a, u, hv, ha, hu⟩ := complete hf
      exact ⟨bitEncode (plan i a u), plan_length hi ha hu,
        (spec _ _).mpr ⟨i, _, hi, bitDecode_bitEncode _, plan_accepted hw hv⟩⟩
    · contradiction
  · rintro ⟨y, _, h⟩
    obtain ⟨i, w, hi, _, hw⟩ := (spec x y).mp h
    obtain ⟨hf, hv⟩ := (accepts_iff hw.1).mp hw
    simp only [multiprocessorTaskOpenShopReleaseLateJobsDec, hi, decide_eq_true_eq]
    exact ⟨hf, sound hv⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs
