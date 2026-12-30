/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolyTime.Combinators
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
open DecodedInputTests
open Decoded.Reads (getD ltLen cons)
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

section
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

private def over (ns : List ℕ) (xs : List B) (p : ℕ → Prop) :=
  ∀ j ∈ ns, j < xs.length → p j

private theorem Checks.over {ns : A → List ℕ} {f : A → List B} {p : A → ℕ → Prop}
    (hn : Reads ns) (hf : Reads f) (hp : Checks (fun q : A × ℕ => p q.1 q.2)) :
    Checks (fun a => over (ns a) (f a) (p a)) := by
  unfold MultiprocessorTaskOpenShopReleaseLateJobs.over
  apply Checks.all hn
  exact Checks.imp (ltLen Reads.self.snd hf.lift) hp

private theorem Checks.setEq {f g : A → List ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun a => (f a).toFinset = (g a).toFinset) := by
  simp only [le_antisymm_iff, Finset.subset_iff, List.mem_toFinset]
  apply Checks.and
  · apply Checks.all hf
    exact Checks.mem Reads.self.snd hg.lift
  · apply Checks.all hg
    exact Checks.mem Reads.self.snd hf.lift

end

/-! ### A list covering all job and stage indices

For a list of length `n - 1`, the chain `n > x₁ > ⋯ > xₙ₋₁ > 0` forces every
intervening integer to occur. The two lists in the zip differ by a shift of one frame.
-/

private def falls (n : ℕ) (xs : List ℕ) :=
  ∀ p ∈ (n :: xs).zip (xs ++ [0]), p.2 < p.1

private theorem testsFalls {A : Type} [BitstringEncoding A] {n : A → ℕ} {f : A → List ℕ}
    (hn : Reads n) (hf : Reads f) : Checks (fun a => falls (n a) (f a)) := by
  obtain ⟨u, hu, h⟩ := cons hn hf
  obtain ⟨v, hv, k⟩ := hf
  refine ⟨_, polyAll2 (P := fun _ s t => decide (decodeNat t < decodeNat s))
    (polyNatLt (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame))
    (PolyTime.const []) hu (polyAppend hv (PolyTime.const (delimit []))), ?_⟩
  intro x a ha
  have hv' : bitDecode (v x ++ delimit []) = some (f a ++ [0]) := by
    have hk := k ha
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

private theorem testsShape : Checks (fun q : Shop × Plan => shape q.1 q.2) := by
  have q := Reads.self (α := Shop × Plan)
  have hi := q.fst
  have hs := hi.snd.fst
  have hn : Reads (fun q : Shop × Plan => keys q.2) := cons (Reads.const 0) q.snd.snd.fst
  unfold shape
  refine Checks.and (ltLen (Reads.const 0) hs) (Checks.and ?_ (Checks.and ?_ ?_))
  · apply Checks.all hs
    apply Checks.all Reads.self.snd
    exact Checks.lt Reads.self.snd hi.fst.lift.lift
  · apply Checks.over hn hs
    apply Checks.over hn.lift hs.lift
    have hj := (Reads.self (α := ((Shop × Plan) × ℕ) × ℕ)).fst.snd
    exact (Checks.setEq (getD hs.lift.lift hj []) (getD hs.lift.lift Reads.self.snd [])).imp
      (Checks.eq hj Reads.self.snd)
  · apply Checks.all hi.snd.snd.fst
    apply Checks.and (Checks.lengthEq Reads.self.snd.fst (Decoded.Readable.len hs.lift))
    apply Checks.all Reads.self.snd.fst
    exact Checks.eq Reads.self.snd (.const 1)

private theorem testsAccepts : Checks (fun q : Shop × Plan => accepts q.1 q.2) := by
  have hi := (Reads.self (α := Shop × Plan)).fst
  have hw := (Reads.self (α := Shop × Plan)).snd
  have hn : Reads (fun q : Shop × Plan => keys q.2) := cons (Reads.const 0) hw.snd.fst
  have hs := hi.snd.fst
  have hj := hi.snd.snd.fst
  have ha := hw.snd.snd.fst
  have hr := hw.snd.snd.snd
  have hd := Checks.lt (getD ha.lift (Reads.self (α := (Shop × Plan) × ℕ)).snd 0)
    hi.snd.snd.snd.lift
  unfold accepts
  refine Checks.and ?_ (testsShape.and (Checks.and ?_ (Checks.and ?_ ?_)))
  · exact (Checks.lengthEq hn hw.fst).and ((testsFalls hw.fst hw.snd.fst).and
      ((Checks.not (ltLen hw.fst hs)).and (Checks.not (ltLen hw.fst hj))))
  · unfold budget
    apply Checks.over hn hj
    apply hd.imp
    apply Checks.over hn.lift hj.lift
    exact (Checks.eq (getD ha.lift.lift Reads.self.fst.snd 0)
      (getD ha.lift.lift Reads.self.snd 0)).imp (Checks.eq Reads.self.fst.snd Reads.self.snd)
  · unfold timely
    apply Checks.over hn hj
    apply hd.not.imp
    apply Checks.over hn.lift hs.lift
    have q := Reads.self (α := ((Shop × Plan) × ℕ) × ℕ)
    have ht := getD (getD hr.lift.lift q.fst.snd []) q.snd 0
    have row := Reads.snd (getD hj.lift.lift q.fst.snd default)
    exact (Checks.lt ht row.fst).not.and (Checks.lt ht row.snd)
  · unfold compatible
    apply Checks.over hn hj
    apply hd.not.imp
    apply Checks.over hn.lift hj.lift
    apply (Checks.lt (getD ha.lift.lift Reads.self.snd 0) hi.snd.snd.snd.lift.lift).not.imp
    apply Checks.over hn.lift.lift hs.lift.lift
    apply Checks.over hn.lift.lift.lift hs.lift.lift.lift
    have q := Reads.self (α := ((((Shop × Plan) × ℕ) × ℕ) × ℕ) × ℕ)
    have j := q.fst.fst.fst.snd
    have k := q.fst.fst.snd
    have s := q.fst.snd
    have t := q.snd
    have r := q.fst.fst.fst.fst.snd.snd.snd.snd
    have u := getD (getD r j []) s 0
    have v := getD (getD r k []) t 0
    apply (Checks.eq u v).imp
    apply Checks.and ((Checks.eq j k).imp (Checks.eq s t))
    refine Checks.imp ?_ (Checks.eq j k)
    apply Checks.any (getD hs.lift.lift.lift.lift s [])
    exact Checks.mem Reads.self.snd (Reads.lift (getD hs.lift.lift.lift.lift t []))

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
private theorem lastSize {A : Type} [BitstringEncoding A] {x : List Bool} {a : A} {n : ℕ}
    (hx : bitDecode x = some (a, n)) : n.size ≤ x.length := by
  obtain ⟨p, q, rfl, _, hq⟩ := decoded_pair_parts hx
  have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le q
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, show decodeNat q = n from Option.some.inj hq] at h
  rw [List.length_append, length_delimit]
  omega

private theorem inputBounds {x : List Bool} {i : Shop} (hx : bitDecode x = some i) :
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

private theorem plan_length {x : List Bool} {i : Shop} (hx : bitDecode x = some i)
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
    refine Decoded.list_bound (m := n) (a := row) (by simpa [rows] using hj) ?_
    rw [List.forall_mem_ofFn_iff]
    intro j
    refine (list_nat_encode_length_le _ n ?_).trans (Nat.mul_le_mul_right _ (by simpa using hs))
    rw [List.forall_mem_ofFn_iff]
    exact fun s => (Nat.size_le_size (hu j s)).trans ((hd j).trans (Nat.le_succ _))
  have hval : bound.eval x.length =
      2 * n + 1 + (2 * row + 1 + (2 * row + 1 + n * (2 * row + 1))) := by
    simp [bound, row, n]
  rw [hval]
  exact Decoded.pair_bound h₀ (Decoded.pair_bound h₁ (Decoded.pair_bound h₂ h₃))

/-- **`OMPT|r_i; p_ij = 1|∑ U_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopReleaseLateJobs_mem_NP :
    multiprocessorTaskOpenShopReleaseLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable Shop := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hc : PolyDecodable Plan := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  refine mem_NP_of_checks
    (good := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopReleaseLateJobsFeasible i)
    (check := accepts) hi hc bound (fun x => ?_) testsAccepts (fun i w hw => ?_)
    (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Shop) x <;> simp [multiprocessorTaskOpenShopReleaseLateJobsDec, hx]
  · obtain ⟨hf, hv⟩ := (accepts_iff hw.1).mp hw
    exact ⟨hf, sound hv⟩
  · obtain ⟨a, u, hv, ha, hu⟩ := complete hg.2
    exact ⟨plan i a u, plan_accepted hg.1 hv, plan_length hx ha hu⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs
