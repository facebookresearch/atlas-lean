/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Ring

/-!
# NP membership for two-processor unit no-wait job-shop completion time with chains

A certificate records one start per job, job lengths, and running completion-time totals.
Task starts are the job start plus the task position. A list of indices supports bounded
checks of all tasks and arcs. The verifier uses polynomial-time operations on binary payloads.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open JobShopScheduling (Task taskLength taskProcessor)

private abbrev Input := TwoProcessorUnitNoWaitJobShopChainsCompletionTimeInstance
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ

/-- A payload computation, together with its complexity and decoding contract. -/
private structure Reader {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    (f : A → B) where
  code : Bits → Bits
  poly : IsPolyTime code
  dec : ∀ x a, bitDecode x = some a → bitDecode (code x) = some (f a)

/-- A Boolean computation with a specification on successfully decoded payloads. -/
private structure Tester {A : Type} [BitstringEncoding A] (P : A → Prop) where
  code : Bits → Bool
  poly : IsPolyTime code
  spec : ∀ x a, bitDecode x = some a → (code x = true ↔ P a)

section Compiler
variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

private theorem decode_join {x y : Bits} {a : A} {b : B}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, q) => match bitDecode (α := A) p, bitDecode (α := B) q with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  simp [undelimit_delimit, hx, hy]

private def selfReader : Reader (id : A → A) where
  code := id
  poly := ⟨Turing.idComputableInPolyTime bitEncode⟩
  dec _ _ h := h

private def constantReader (b : B) : Reader (fun _ : A => b) where
  code := fun _ => bitEncode b
  poly := polyConst _
  dec _ _ _ := bitDecode_bitEncode _

private def firstReader {f : A → B × D} (r : Reader f) : Reader (fun a => (f a).1) where
  code := fun x => firstFrame (r.code x)
  poly := r.poly.comp polyFirstFrame
  dec x a h := (decode_pair_fields (r.dec x a h)).1

private def secondReader {f : A → B × D} (r : Reader f) : Reader (fun a => (f a).2) where
  code := fun x => afterFrame (r.code x)
  poly := r.poly.comp polyAfterFrame
  dec x a h := (decode_pair_fields (r.dec x a h)).2

private def entryReader {f : A → List B} {n : A → ℕ}
    (r : Reader f) (k : Reader n) (d : B) : Reader (fun a => (f a).getD (n a) d) where
  code x := if frameLt (k.code x) (r.code x) then frameAt (k.code x) (r.code x)
    else bitEncode d
  poly := polyIte (polyFrameLt k.poly r.poly) (polyFrameAt k.poly r.poly) (polyConst _)
  dec x a h := by
    have hn : decodeNat (k.code x) = n a := Option.some.inj (k.dec x a h)
    simp only [frameLt_decode (r.dec x a h), hn, decide_eq_true_eq]
    split
    next hk =>
      rw [List.getD_eq_getElem _ _ hk]
      simpa only [hn] using frameAt_decode (r.dec x a h) (j := k.code x) (by rwa [hn])
    next hk => rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk), bitDecode_bitEncode]

private def plusReader {f g : A → ℕ} (r : Reader f) (s : Reader g) :
    Reader (fun a => f a + g a) where
  code x := encodeNat (decodeNat (r.code x) + decodeNat (s.code x))
  poly := polyEncodeAdd r.poly s.poly
  dec x a h := by
    have hr := Option.some.inj (r.dec x a h)
    have hs := Option.some.inj (s.dec x a h)
    rw [hr, hs]
    exact bitDecode_bitEncode (f a + g a)

private def successorReader {f : A → ℕ} (r : Reader f) :
    Reader (fun a => (f a).succ) := plusReader r (constantReader 1)

private def relationTester {f g : A → ℕ} (r : Reader f) (s : Reader g) (eq : Bool) :
    Tester (fun a => if eq then f a = g a else f a < g a) where
  code x := if eq then decide (decodeNat (r.code x) = decodeNat (s.code x))
    else decide (decodeNat (r.code x) < decodeNat (s.code x))
  poly := by
    cases eq with
    | false => exact polyNatLt r.poly s.poly
    | true => exact polyNatEq r.poly s.poly
  spec x a h := by
    have hr := Option.some.inj (r.dec x a h)
    have hs := Option.some.inj (s.dec x a h)
    cases eq <;> simp [hr, hs]

private def indexTester {f : A → List B} {n : A → ℕ}
    (r : Reader f) (k : Reader n) : Tester (fun a => n a < (f a).length) where
  code x := frameLt (k.code x) (r.code x)
  poly := polyFrameLt k.poly r.poly
  spec x a h := by
    rw [frameLt_decode (r.dec x a h), Option.some.inj (k.dec x a h), decide_eq_true_eq]

private def lengthTester {f : A → List B} {n : A → ℕ}
    (r : Reader f) (k : Reader n) : Tester (fun a => (f a).length = n a) where
  code x := frameCountEq (k.code x) (r.code x)
  poly := polyFrameCountEq k.poly r.poly
  spec x a h := by
    rw [frameCountEq_decode (r.dec x a h), Option.some.inj (k.dec x a h), decide_eq_true_eq]

private def notTester {P : A → Prop} (t : Tester P) : Tester (fun a => ¬ P a) where
  code x := !t.code x
  poly := polyNotB t.poly
  spec x a h := by simp [← t.spec x a h]

private def andTester {P Q : A → Prop} (t : Tester P) (u : Tester Q) :
    Tester (fun a => P a ∧ Q a) where
  code x := t.code x && u.code x
  poly := IsPolyTime.combine Bool.and t.poly u.poly
  spec x a h := by rw [Bool.and_eq_true, t.spec x a h, u.spec x a h]

private def impTester {P Q : A → Prop} (t : Tester P) (u : Tester Q) :
    Tester (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using notTester (andTester t (notTester u))

private def leTester {f g : A → ℕ} (r : Reader f) (s : Reader g) :
    Tester (fun a => f a ≤ g a) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, not_lt] using
    notTester (relationTester s r false)

private def allTester {f : A → List B} {P : A → B → Prop}
    (r : Reader f) (t : Tester (fun q : A × B => P q.1 q.2)) :
    Tester (fun a => ∀ b ∈ f a, P a b) where
  code x := allF (fun c y => t.code (delimit c ++ y)) x (r.code x)
  poly := polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp t.poly)
    (selfReader (A := Bits)).poly r.poly
  spec x a h := by
    classical
    rw [allF_decode (r.dec x a h) (Q := fun b => decide (P a b))]
    · simp [List.all_eq_true]
    intro y b hb
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    apply t.spec _ (a, b)
    exact decode_join h hb

private def existsTester {f : A → List B} {P : A → B → Prop}
    (r : Reader f) (t : Tester (fun q : A × B => P q.1 q.2)) :
    Tester (fun a => ∃ b ∈ f a, P a b) := by
  simpa only [not_forall, not_not, exists_prop] using
    notTester (allTester (P := fun a b => ¬ P a b) r (notTester t))

end Compiler

private def jobAt (i : Input) (j : ℕ) := i.1.2.1.getD j []
private def opAt (i : Input) (j k : ℕ) := (jobAt i j).getD k (0, 0)
private def count (w : Cert) (j : ℕ) := w.2.2.1.getD j 0
private def total (w : Cert) (j : ℕ) := w.2.2.2.getD j 0

private def Valid (i : Input) (w : Cert) : Prop :=
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧ (∃ z ∈ w.1, z = 0) ∧
  (∀ j ∈ w.1, j < i.1.2.1.length →
    0 < count w j ∧ (jobAt i j).length = count w j ∧
    (∃ u ∈ w.1, j + 1 = u ∧
      total w j + (w.2.1.getD j 0 + count w j) = total w u ∧ total w u ≤ i.1.2.2) ∧
    ∀ k ∈ w.1, k < count w j →
      (∃ v ∈ w.1, k + 1 = v) ∧ (opAt i j k).1 = 1 ∧
      1 ≤ (opAt i j k).2 ∧ (opAt i j k).2 ≤ 2 ∧
      (∀ v ∈ w.1, v < count w j → k + 1 = v → (opAt i j k).2 ≠ (opAt i j v).2) ∧
      ∀ j' ∈ w.1, j' < i.1.2.1.length → ∀ k' ∈ w.1, k' < count w j' →
        (opAt i j k).2 = (opAt i j' k').2 →
        w.2.1.getD j 0 + k = w.2.1.getD j' 0 + k' → j = j' ∧ k = k') ∧
  (∀ a ∈ i.2, a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length ∧
    w.2.1.getD a.1 0 + count w a.1 ≤ w.2.1.getD a.2 0) ∧
  ∀ a ∈ i.2, ∀ b ∈ i.2,
    (a.1 = b.1 → a.2 = b.2) ∧ (a.2 = b.2 → a.1 = b.1)

private noncomputable def validTester : Tester (fun q : Input × Cert => Valid q.1 q.2) := by
  unfold Valid opAt jobAt count total
  repeat' first
    | apply andTester
    | apply allTester
    | apply existsTester
    | apply notTester
    | apply impTester
    | apply indexTester
    | apply lengthTester
    | apply leTester
    | apply relationTester (eq := true)
    | exact selfReader
    | apply firstReader
    | apply secondReader
    | apply entryReader
    | apply successorReader
    | apply plusReader
    | exact constantReader _

/-- Successor closure supplies every index up to the requested boundary. -/
private theorem covers {I : List ℕ} {n : ℕ} (hz : 0 ∈ I)
    (hs : ∀ j ∈ I, j < n → ∃ u ∈ I, j + 1 = u) : ∀ j ≤ n, j ∈ I := by
  intro j hj
  induction j with
  | zero => exact hz
  | succ j ih =>
    obtain ⟨u, hu, he⟩ := hs j (ih (by omega)) (by omega)
    simpa only [← he] using hu

private theorem jobAt_fin (i : Input) (j : Fin i.1.2.1.length) :
    jobAt i j = i.1.2.1.get j := by
  exact List.getD_eq_getElem _ _ j.isLt

private theorem opAt_fin (i : Input) (t : Task i.1) :
    opAt i t.1 t.2 = (i.1.2.1.get t.1).get t.2 := by
  unfold opAt
  rw [jobAt_fin]
  exact List.getD_eq_getElem _ _ t.2.isLt

private theorem valid_sound {i : Input} {w : Cert} (h : Valid i w) :
    WellFormed i ∧ TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible i := by
  obtain ⟨hm, hK, ⟨z, hz, rfl⟩, hj, ha, hu⟩ := h
  have jobs := covers hz (fun j hI hn => by
    obtain ⟨u, h, he, -⟩ := (hj j hI hn).2.2.1
    exact ⟨u, h, he⟩)
  have job (j : Fin i.1.2.1.length) := hj j (jobs j j.isLt.le) j.isLt
  have len (j : Fin i.1.2.1.length) : (i.1.2.1.get j).length = count w j := by
    simpa only [jobAt_fin] using (job j).2.1
  have tasks (j : Fin i.1.2.1.length) := covers hz
    (fun k hI hn => ((job j).2.2.2 k hI hn).1)
  have op (t : Task i.1) := (job t.1).2.2.2 t.2
    (tasks t.1 t.2 (by rw [← len]; exact t.2.isLt.le)) (by rw [← len]; exact t.2.isLt)
  have unit (t : Task i.1) : taskLength i.1 t = 1 := by
    simpa only [opAt_fin, taskLength] using (op t).2.1
  have positive (j : Fin i.1.2.1.length) : 0 < (i.1.2.1.get j).length := by
    rw [len]; exact (job j).1
  let σ (t : Task i.1) := w.2.1.getD t.1 0 + t.2.val
  let C (j : Fin i.1.2.1.length) := w.2.1.getD j 0 + count w j
  have arc (j j' : Fin i.1.2.1.length) (he : Arc i j j') : C j ≤ w.2.1.getD j' 0 :=
    (ha _ he).2.2
  have strict (j j' : Fin i.1.2.1.length) (he : Arc i j j') :
      w.2.1.getD j 0 < w.2.1.getD j' 0 := by
    have := arc j j' he
    have := (job j).1
    dsimp [C] at *
    omega
  have path (j j' : Fin i.1.2.1.length) (he : Relation.TransGen (Arc i) j j') :
      w.2.1.getD j 0 < w.2.1.getD j' 0 := by
    induction he with
    | single he => exact strict _ _ he
    | tail _ he ih => exact ih.trans (strict _ _ he)
  have budget : ∑ j, C j ≤ i.1.2.2 := by
    have step (r : ℕ) (hr : r ≤ i.1.2.1.length) :
        (∑ j ∈ Finset.range r, (w.2.1.getD j 0 + count w j)) ≤ total w r ∧
        (∑ j ∈ Finset.range r, (w.2.1.getD j 0 + count w j)) ≤ i.1.2.2 := by
      induction r with
      | zero => simp
      | succ r ih =>
        obtain ⟨hb, -⟩ := ih (by omega)
        obtain ⟨u, _, he, ht, hk⟩ := (job ⟨r, by omega⟩).2.2.1
        rw [Finset.sum_range_succ]
        have e := (Nat.add_le_add_right hb (w.2.1.getD r 0 + count w r)).trans_eq ht
        exact ⟨by simpa only [← he] using e, e.trans hk⟩
    have hb := (step _ le_rfl).2
    rw [← Fin.sum_univ_eq_sum_range] at hb
    exact hb
  constructor
  · refine ⟨⟨by omega, ?_, ?_, ?_, hK⟩, hm, ?_,
      fun a h => ⟨(ha a h).1, (ha a h).2.1⟩,
      fun a h b h' he => Prod.ext he ((hu a h b h').1 he),
      fun a h b h' he => Prod.ext ((hu a h b h').2 he) he,
      fun j he => (lt_irrefl _ (path j j he))⟩
    · intro row hr
      obtain ⟨j, rfl⟩ := List.get_of_mem hr
      exact List.ne_nil_of_length_pos (positive j)
    · intro row hr t ht
      obtain ⟨j, rfl⟩ := List.get_of_mem hr
      obtain ⟨k, rfl⟩ := List.get_of_mem ht
      have hp := (op ⟨j, k⟩).2.2
      rw [opAt_fin] at hp
      exact ⟨hp.1, by rw [hm]; exact hp.2.1⟩
    · intro row hr
      obtain ⟨j, rfl⟩ := List.get_of_mem hr
      rw [List.isChain_iff_getElem]
      intro k hk
      have h := (op ⟨j, ⟨k, by omega⟩⟩).2.2.2.2.1 (k + 1)
        (tasks j _ (by rw [← len]; omega)) (by rw [← len]; omega) rfl
      change (opAt i j k).2 ≠ (opAt i j (k + 1)).2 at h
      simpa only [opAt_fin i ⟨j, ⟨k, by omega⟩⟩,
        opAt_fin i ⟨j, ⟨k + 1, hk⟩⟩, List.get_eq_getElem] using h
    · intro row hr t ht
      obtain ⟨j, rfl⟩ := List.get_of_mem hr
      obtain ⟨k, rfl⟩ := List.get_of_mem ht
      exact unit ⟨j, k⟩
  · refine ⟨σ, ?_, ?_, ?_, ?_, C, ?_, budget⟩
    · intro t t' hp hs
      have he := (op t).2.2.2.2.2 t'.1 (jobs _ t'.1.isLt.le) t'.1.isLt
        t'.2 (tasks t'.1 _ (by rw [← len]; exact t'.2.isLt.le))
        (by rw [← len]; exact t'.2.isLt)
        (by simpa only [opAt_fin, taskProcessor] using hp) hs
      rcases t with ⟨j, k⟩
      rcases t' with ⟨j', k'⟩
      have hje : j = j' := Fin.ext he.1
      subst j'
      exact congrArg (Sigma.mk j) (Fin.ext he.2)
    · intro t t' _ ht
      rw [unit]
      exact ht
    · intro j k k' he
      rw [unit]
      dsimp [σ]
      omega
    · intro j j' he k k' hk hk'
      rw [unit]
      have := arc j j' he
      have := len j
      dsimp [σ, C] at *
      omega
    · intro j k hk
      rw [unit]
      have := len j
      dsimp [C, σ]
      omega

private theorem input_sizes {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧
    (∀ j : Fin i.1.2.1.length, (i.1.2.1.get j).length ≤ x.length) ∧
    i.1.2.2.size ≤ x.length + 1 := by
  rcases i with ⟨⟨M, J, K⟩, A⟩
  obtain ⟨p, a, rfl, hp, _⟩ := decoded_pair_parts hx
  obtain ⟨m, j, rfl, _, hj⟩ := decoded_pair_parts hp
  obtain ⟨js, k, rfl, hjs, hk⟩ := decoded_pair_parts hj
  have hn := decoded_list_length_le hjs
  have hs := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hjs
  have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, Option.some.inj hk] at hb
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, ?_, by omega⟩
  intro j
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem _ j))
  omega

private theorem ofFn_entry {A : Type} {n : ℕ} (f : Fin n → A) (d : A)
    (j : ℕ) (hj : j < n) : (List.ofFn f).getD j d = f ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

private theorem valid_complete {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 40 * (x.length + 1) ^ 2 ∧ Valid i w := by
  obtain ⟨⟨_, hne, hp, hchain, hK⟩, hm, hl, ha, htail, hhead, _⟩ := hw
  obtain ⟨σ, hinj, _, hstep, harc, C, hC, hsum⟩ := hf
  obtain ⟨hn, hlen, hbits⟩ := input_sizes hx
  have unit (t : Task i.1) : taskLength i.1 t = 1 :=
    hl _ (List.get_mem _ _) _ (List.get_mem _ _)
  have pos (j : Fin i.1.2.1.length) : 0 < (i.1.2.1.get j).length :=
    List.length_pos_of_ne_nil (hne _ (List.get_mem _ j))
  let s (j : Fin i.1.2.1.length) := σ ⟨j, ⟨0, pos j⟩⟩
  have times (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) :
      σ ⟨j, k⟩ = s j + k.val := by
    obtain ⟨k, hk⟩ := k
    induction k with
    | zero => simp [s]
    | succ k ih =>
      rw [hstep j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, unit, ih (by omega)]
      change s j + k + 1 = s j + (k + 1)
      omega
  have completion (j : Fin i.1.2.1.length) : C j = s j + (i.1.2.1.get j).length := by
    let last : Fin (i.1.2.1.get j).length := ⟨(i.1.2.1.get j).length - 1, by
      have := pos j
      omega⟩
    have he : last.val + 1 = (i.1.2.1.get j).length := by
      change (i.1.2.1.get j).length - 1 + 1 = (i.1.2.1.get j).length
      exact Nat.sub_add_cancel (pos j)
    rw [hC j last he, unit, times]
    omega
  have cb (j) : C j ≤ i.1.2.2 :=
    (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
  let costs (j : ℕ) := (List.ofFn C).getD j 0
  let b (u : Fin (i.1.2.1.length + 1)) := ∑ j ∈ Finset.range u.val, costs j
  have bb (u : Fin (i.1.2.1.length + 1)) : b u ≤ i.1.2.2 := by
    apply le_trans (Finset.sum_le_sum_of_subset (f := costs)
      (Finset.range_mono (show u.val ≤ i.1.2.1.length by omega)))
    rw [← Fin.sum_univ_eq_sum_range]
    refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) hsum
    exact (ofFn_entry C 0 j j.isLt).le
  let w : Cert := (List.range (x.length + 1), List.ofFn s,
    List.ofFn (fun j : Fin i.1.2.1.length => (i.1.2.1.get j).length), List.ofFn b)
  have starts (j : Fin i.1.2.1.length) : w.2.1.getD j 0 = s j := ofFn_entry s 0 j j.isLt
  have counts (j : Fin i.1.2.1.length) : count w j = (i.1.2.1.get j).length :=
    ofFn_entry _ 0 j j.isLt
  have sums (u : Fin (i.1.2.1.length + 1)) : total w u = b u :=
    ofFn_entry _ 0 u u.isLt
  refine ⟨w, ?_, hm, hK, ⟨0, by simp [w], rfl⟩, ?_, ?_, ?_⟩
  · let d := (x.length + 1) * (2 * (x.length + 1) + 1)
    have bound {n : ℕ} (f : Fin n → ℕ) (hn' : n ≤ x.length + 1)
        (hf' : ∀ j, (f j).size ≤ x.length + 1) : (bitEncode (List.ofFn f)).length ≤ d := by
      apply (list_nat_encode_length_le _ (x.length + 1) ?_).trans
        (Nat.mul_le_mul_right _ (by simpa using hn'))
      intro a ha'
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha'
      exact hf' j
    have hI := bounded_nat_list_encode_length_le (List.range (x.length + 1))
      (x.length + 1) (by simp) (fun _ h => List.mem_range.mp h)
    have hS := bound s (by omega) (fun j => (Nat.size_le_size
      (show s j ≤ i.1.2.2 by have := completion j; have := cb j; omega)).trans hbits)
    have hN := bounded_nat_list_encode_length_le
      (List.ofFn (fun j : Fin i.1.2.1.length => (i.1.2.1.get j).length))
      (x.length + 1) (by simp; omega) (by
        intro a ha'
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha'
        have := hlen j
        omega)
    have hB := bound b (by omega) (fun j => (Nat.size_le_size (bb j)).trans hbits)
    change (delimit (bitEncode w.1) ++ (delimit (bitEncode w.2.1) ++
      (delimit (bitEncode w.2.2.1) ++ bitEncode w.2.2.2))).length ≤ _
    simp only [List.length_append, length_delimit]
    change _ ≤ d at hI hN
    have hbound : (bitEncode w.1).length * 2 + 1 +
        ((bitEncode w.2.1).length * 2 + 1 +
          ((bitEncode w.2.2.1).length * 2 + 1 + (bitEncode w.2.2.2).length)) ≤ 7 * d + 3 := by
      change _ ≤ d at hS hB
      dsimp only [w]
      omega
    calc
      _ ≤ 7 * d + 3 := by omega
      _ ≤ 40 * (x.length + 1) ^ 2 := by dsimp [d]; ring_nf; omega
  · intro j hj hjn
    let J : Fin i.1.2.1.length := ⟨j, hjn⟩
    change 0 < count w J ∧ _
    refine ⟨by rw [counts]; exact pos J, by rw [jobAt_fin i J, counts J],
      ⟨j + 1, ?_, rfl, ?_, ?_⟩, ?_⟩
    · simp only [w, List.mem_range]
      omega
    · rw [show total w j = b ⟨j, by omega⟩ from sums ⟨j, by omega⟩,
        show total w (j + 1) = b ⟨j + 1, by omega⟩ from sums ⟨j + 1, by omega⟩,
        starts J, counts J]
      simp only [b, Finset.sum_range_succ, costs, ofFn_entry C 0 j hjn, completion]
      rfl
    · exact (sums ⟨j + 1, by omega⟩).le.trans (bb _)
    intro k hk hkn
    rw [counts J] at hkn
    let t : Task i.1 := ⟨J, ⟨k, hkn⟩⟩
    have hproc := hp _ (List.get_mem _ J) _ (List.get_mem _ t.2)
    refine ⟨⟨k + 1, ?_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [w, List.mem_range]
      have := hlen J
      omega
    · change (opAt i t.1 t.2).1 = 1
      rw [opAt_fin]
      exact unit t
    · rw [opAt_fin i t]
      exact hproc.1
    · rw [opAt_fin i t, ← hm]
      exact hproc.2
    · intro v hv hvn he
      rw [counts J] at hvn
      have hc := (List.isChain_iff_getElem.mp (hchain _ (List.get_mem _ J))) k (by omega)
      subst v
      rw [opAt_fin i ⟨J, ⟨k, hkn⟩⟩, opAt_fin i ⟨J, ⟨k + 1, hvn⟩⟩]
      exact hc
    · intro j' hj' hjn' k' hk' hkn' he ht
      let J' : Fin i.1.2.1.length := ⟨j', hjn'⟩
      rw [counts J'] at hkn'
      let t' : Task i.1 := ⟨J', ⟨k', hkn'⟩⟩
      have ep : taskProcessor i.1 t = taskProcessor i.1 t' := by
        rw [opAt_fin i t, opAt_fin i t'] at he
        exact he
      have et : σ t = σ t' := by
        rw [times, times]
        rw [starts J, starts J'] at ht
        exact ht
      have e := hinj t t' ep et
      exact ⟨congrArg (fun t : Task i.1 => t.1.val) e,
        congrArg (fun t : Task i.1 => t.2.val) e⟩
  · intro a he
    obtain ⟨ha₀, ha₁⟩ := ha a he
    let u : Fin i.1.2.1.length := ⟨a.1, ha₀⟩
    let v : Fin i.1.2.1.length := ⟨a.2, ha₁⟩
    refine ⟨ha₀, ha₁, ?_⟩
    let k : Fin (i.1.2.1.get u).length := ⟨(i.1.2.1.get u).length - 1, by
      have := pos u
      omega⟩
    have heq : k.val + 1 = (i.1.2.1.get u).length := by
      change (i.1.2.1.get u).length - 1 + 1 = (i.1.2.1.get u).length
      exact Nat.sub_add_cancel (pos u)
    have h := harc u v he k ⟨0, pos v⟩ heq rfl
    rw [unit, times, times] at h
    simp only [Nat.add_zero] at h
    change w.2.1.getD u 0 + count w u ≤ w.2.1.getD v 0
    rw [starts, counts, starts]
    omega
  · intro a ha' b hb'
    exact ⟨fun he => congrArg Prod.snd (htail a ha' b hb' he),
      fun he => congrArg Prod.fst (hhead a ha' b hb' he)⟩

private noncomputable def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    validTester.code (delimit q.1 ++ q.2)

private theorem verify_poly : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have list := polyDecodable_list nat
  have pair := polyDecodable_prod nat nat
  have input : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list (polyDecodable_list pair)) nat))
    (polyDecodable_list pair)
  have cert : PolyDecodable Cert := polyDecodable_prod list
    (polyDecodable_prod list (polyDecodable_prod list list))
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have left := polyFirstFrame.comp unframe
  have right := polyAfterFrame.comp unframe
  apply polyFromRaw (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (input _ left) (cert _ right))
      ((polyPack left right).comp validTester.poly))
  rintro ⟨x, w⟩
  simp only [verify, Function.comp_apply,
    show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode]

private theorem verify_spec {x w : Bits} {i : Input} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Valid i c := by
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  apply validTester.spec _ (i, c)
  exact decode_join hx hw

/-- **TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitNoWaitJobShopChainsCompletionTime_mem_NP :
    twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, verify_poly, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec, hx, verify]
  | some i =>
    simp only [twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hv⟩ := valid_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hc, (verify_spec hx (bitDecode_bitEncode c)).mpr hv⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c => exact valid_sound ((verify_spec hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime
