/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.FinRange
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# OPEN SHOP `O|p_ij=1;r_i|ΣU_i` belongs to NP

A certificate lists one row per job. A nonempty row gives the start times in machine order,
all between the release date (inclusive) and the due date (exclusive). An empty row defers a job;
there may be at most `K` such rows. This avoids needing a bound on the start times of late jobs.
We can put all deferred operations after the recorded ones and all releases by adding the job
and machine indices to a common offset.

The verifier compares times within each row and rows against one another by the same loop over
pairs of frames. It never enumerates the interval between two binary dates or even the machines
of an empty shop.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (Prec)

private abbrev Job := List ℕ × ℕ × ℕ
private abbrev Rows (i : UnitOpenShopReleaseLateJobsInstance) := Fin i.2.1.length → List ℕ

/-- The processing times describe one unit operation per machine. Unless deferred, the job
runs at distinct times inside its window. -/
private def Valid (m : ℕ) (p : Job) (s : List ℕ) : Prop :=
  (p.1.length = m ∧ ∀ a ∈ p.1, a = 1) ∧
    (s = [] ∨ (s.length = m ∧ s.Nodup ∧ ∀ t ∈ s, p.2.1 ≤ t ∧ t < p.2.2))

/-- Recorded jobs do not use the same machine simultaneously. -/
private def Apart (s t : List ℕ) : Prop :=
  s = [] ∨ t = [] ∨ (s.length = t.length ∧ ∀ p ∈ s.zip t, p.1 ≠ p.2)

private def Good (i : UnitOpenShopReleaseLateJobsInstance) (R : Rows i) : Prop :=
  0 < i.1 ∧ (∀ j, Valid i.1 (i.2.1.get j) (R j)) ∧
    (List.ofFn R).Pairwise Apart ∧ (List.ofFn R).countP List.isEmpty ≤ i.2.2

private theorem asFunction {α : Type} {s : List α} {m : ℕ} (h : s.length = m) :
    ∃ f : Fin m → α, s = List.ofFn f := by
  subst m
  exact ⟨s.get, (List.ofFn_get s).symm⟩

private theorem zip_functions {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun k => (f k, g k) := by
  apply List.ext_getElem <;> simp

/-- Fill empty rows starting at the common offset `B`. For the other rows, recover the
machine-indexed times, all strictly below `B`. -/
private theorem fill {i : UnitOpenShopReleaseLateJobsInstance} {R : Rows i} (h : Good i R)
    (B : ℕ) (hr : ∀ j, releaseDate i j ≤ B) (hd : ∀ j, dueDate i j ≤ B)
    (j : Fin i.2.1.length) :
    ∃ f : Fin i.1 → ℕ, Function.Injective f ∧ (∀ k, releaseDate i j ≤ f k) ∧
      (R j = [] → ∀ k, f k = B + j.val + k.val) ∧
      (R j ≠ [] → R j = List.ofFn f ∧ ∀ k, f k < dueDate i j ∧ f k < B) := by
  rcases (h.2.1 j).2 with he | ⟨hl, hn, ht⟩
  · refine ⟨fun k => B + j.val + k.val, fun a b hab => Fin.ext (Nat.add_left_cancel hab),
      fun k => (hr j).trans (by dsimp; omega), fun _ _ => rfl, fun hne => (hne he).elim⟩
  · obtain ⟨f, hf⟩ := asFunction hl
    rw [hf] at hn ht
    have hw (k) : releaseDate i j ≤ f k ∧ f k < dueDate i j :=
      ht _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
    have hne := List.length_pos_iff.mp (hl.symm ▸ h.1 : 0 < (R j).length)
    exact ⟨f, List.nodup_ofFn.mp hn, fun k => (hw k).1, fun he => (hne he).elim,
      fun _ => ⟨hf, fun k => ⟨(hw k).2, (hw k).2.trans_le (hd j)⟩⟩⟩

private theorem sound {i : UnitOpenShopReleaseLateJobsInstance} {R : Rows i} (h : Good i R) :
    WellFormed i ∧ UnitOpenShopReleaseLateJobsFeasible i := by
  classical
  refine ⟨⟨h.1, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact (h.2.1 ⟨j, hj⟩).1
  let B := Finset.univ.sup fun j => max (releaseDate i j) (dueDate i j)
  have hb (j) : max (releaseDate i j) (dueDate i j) ≤ B :=
    Finset.le_sup (f := fun l => max (releaseDate i l) (dueDate i l)) (Finset.mem_univ j)
  choose f hinj hr he ht using fill h B (fun j => (max_le_iff.mp (hb j)).1)
    (fun j => (max_le_iff.mp (hb j)).2)
  have sep {j l} (hjl : j < l) (k : Fin i.1) : f j k ≠ f l k := by
    by_cases hj : R j = []
    · rw [he j hj k]
      by_cases hl : R l = []
      · rw [he l hl k]
        omega
      · have := ((ht l hl).2 k).2
        omega
    by_cases hl : R l = []
    · rw [he l hl k]
      have := ((ht j hj).2 k).2
      omega
    have ha := List.pairwise_ofFn.mp h.2.2.1 hjl
    obtain ⟨-, hp⟩ := (ha.resolve_left hj).resolve_left hl
    rw [(ht j hj).1, (ht l hl).1, zip_functions] at hp
    exact hp _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  refine ⟨fun k j => f j k, ⟨?_, hinj, by simp [Prec]⟩, fun k j => hr j k, ?_⟩
  · intro k j l hkl
    exact le_antisymm (le_of_not_gt fun hlt => sep hlt k hkl.symm)
      (le_of_not_gt fun hlt => sep hlt k hkl)
  · have hc := h.2.2.2
    rw [List.countP_ofFn] at hc
    refine (Finset.card_le_card ?_).trans hc
    intro j hj
    obtain ⟨hu, k, hk⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hu, List.isEmpty_iff.mpr ?_⟩
    by_contra hn
    exact (Nat.not_lt_of_ge ((ht j hn).2 k).1) hk

private theorem complete {i : UnitOpenShopReleaseLateJobsInstance} (hw : WellFormed i)
    (hs : UnitOpenShopReleaseLateJobsFeasible i) : ∃ R : Rows i, Good i R := by
  classical
  obtain ⟨σ, ⟨hm, hj, -⟩, hr, hc⟩ := hs
  let late := fun j => ∃ k, dueDate i j < σ k j + 1
  let R : Rows i := fun j => if late j then [] else List.ofFn fun k => σ k j
  refine ⟨R, hw.1, fun j => ⟨hw.2 _ (List.mem_map_of_mem (List.get_mem _ j)), ?_⟩, ?_, ?_⟩
  · by_cases hl : late j
    · exact Or.inl (ite_eq_left hl)
    right
    simp only [R, ite_eq_right hl, List.length_ofFn, List.nodup_ofFn, true_and]
    refine ⟨hj j, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨hr k j, Nat.lt_of_succ_le (le_of_not_gt fun h => hl ⟨k, h⟩)⟩
  · apply List.pairwise_ofFn.mpr
    intro j l hjl
    by_cases h₁ : late j
    · exact Or.inl (ite_eq_left h₁)
    by_cases h₂ : late l
    · exact Or.inr (Or.inl (ite_eq_left h₂))
    refine Or.inr (Or.inr ?_)
    simp only [R, ite_eq_right h₁, ite_eq_right h₂, List.length_ofFn, zip_functions, true_and]
    intro p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact fun he => hjl.ne (hm k he)
  · rw [List.countP_ofFn]
    refine (Finset.card_le_card ?_).trans hc
    intro j h
    obtain ⟨hu, he⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨hu, ?_⟩
    by_contra hn
    have hl := congrArg List.length (List.isEmpty_iff.mp he)
    simp only [R, ite_eq_right (show ¬late j from hn), List.length_ofFn, List.length_nil] at hl
    exact hw.1.ne' hl

/-! ### Pairwise tests on raw lists

The state consists of a verdict bit followed by the remaining frames. Compare the first
payload with all later payloads and drop its frame. Once the list is empty the step is idle.
The verifier checks decodability separately.
-/

private abbrev Bits := List Bool

private def step (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  let rest := afterFrame s.tail
  (s.headD false && allF P (firstFrame s.tail) rest) :: rest

private def pairs (P : Bits → Bits → Bool) (x : Bits) : Bool :=
  ((step P)^[(bitEncode (true :: x)).length + 1] (true :: x)).headD false

private theorem polyPairs {P : Bits → Bits → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {X : Bits → Bits} (hx : IsPolyTime X) : IsPolyTime fun s => pairs P (X s) := by
  have hs : IsPolyTime (step P) := by
    have hr := polyTail.comp polyAfterFrame
    have htest := polyAllF hp (polyTail.comp polyFirstFrame) hr
    have hbit := isPolyTime_dup.comp (isPolyTime_heads fun b _ => b)
    exact polyAppend ((combine Bool.and hbit htest).comp isPolyTime_singleton) hr
  have hi := IsPolyTime.iterate hs 3 (fun s => by
    have := length_afterFrame_le s.tail
    rw [List.length_tail] at this
    simp only [step, length_bitEncode_bits, List.length_cons]
    omega)
  exact polyHead ((polyAppend (polyConst [true]) hx).comp hi)

private theorem pairs_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {Q : α → α → Prop}
    (hp : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → (P x y = true ↔ Q a b))
    {x : Bits} {l : List α} (hx : bitDecode x = some l) : pairs P x = true ↔ l.Pairwise Q := by
  classical
  have loop {bs : List Bits} {as : List α}
      (h : List.Forall₂ (fun b a => bitDecode b = some a) bs as) (n : ℕ) (v : Bool)
      (hn : bs.length ≤ n) :
      ((step P)^[n] (v :: (bs.map delimit).flatten)).headD false = true ↔
        v = true ∧ as.Pairwise Q := by
    induction h generalizing n v with
    | nil =>
      have hfix : step P [v] = [v] := by
        change (v && true) :: [] = [v]
        simp
      simp [Function.iterate_fixed hfix]
    | @cons b a bs as hba h ih =>
      cases n with
      | zero => simp at hn
      | succ n =>
        have hd : bitDecode (α := List α) (bs.map delimit).flatten = some as := by
          change (undelimitBlocks _).bind (List.mapM bitDecode) = _
          rw [undelimitBlocks_flatten_delimit, Option.bind_some]
          exact List.mapM_eq_some_iff_forall₂.mpr h
        have ht := allF_decode (P := P) (c := b) (Q := fun a' => decide (Q a a')) hd
          (fun c a' hc => Bool.eq_iff_iff.mpr (by simpa using hp b c a a' hba hc))
        rw [Function.iterate_succ_apply]
        simp only [List.map_cons, List.flatten_cons, step, List.tail_cons, List.headD_cons,
          firstFrame_delimit, afterFrame_delimit, ht, ih n _ (by simpa using hn),
          Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.pairwise_cons, and_assoc]
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hn := blocks_length_le hb
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  unfold pairs
  have hlen : bs.length ≤ (bitEncode (true :: x)).length + 1 := by
    rw [length_bitEncode_bits, List.length_cons]
    omega
  rw [blocks_decode_sound hb] at hlen ⊢
  simpa only [true_and] using loop hf _ true hlen

/-! ### The verifier on raw data -/

private def different (a b : Bits) : Bool := !decide (decodeNat a = decodeNat b)

private def inside (dates t : Bits) : Bool :=
  !decide (decodeNat t < decodeNat (firstFrame dates)) &&
    decide (decodeNat t < decodeNat (afterFrame dates))

private def validRow (m p s : Bits) : Bool :=
  (frameCountEq m (firstFrame p) &&
    allF (fun _ a => decide (decodeNat a = decodeNat (encodeNat 1))) [] (firstFrame p)) &&
  (s.isEmpty || (frameCountEq m s && pairs different s && allF inside (afterFrame p) s))

private def apartRows (s t : Bits) : Bool :=
  s.isEmpty || t.isEmpty || all2 (fun _ => different) [] s t

/-- Keep one empty frame per deferred job, dropping the other rows. -/
private def deferred : Bits → Bits :=
  blocks [] (fun _ => []) (fun last => if last = none then [false] else [])

private def checkRaw (x w : Bits) : Bool :=
  decide (decodeNat (encodeNat 0) < decodeNat (firstFrame x)) &&
    all2 validRow (firstFrame x) (firstFrame (afterFrame x)) w && pairs apartRows w &&
    !frameLt (afterFrame (afterFrame x)) (deferred w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := UnitOpenShopReleaseLateJobsInstance) q.1).isSome &&
    (bitDecode (α := List (List ℕ)) q.2).isSome && checkRaw q.1 q.2

private theorem different_iff (x y : Bits) (a b : ℕ) (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : different x y = true ↔ a ≠ b := by
  simp [different, (Option.some.inj hx : decodeNat x = a), (Option.some.inj hy : decodeNat y = b)]

private theorem empty_iff {x : Bits} {s : List ℕ} (h : bitDecode x = some s) :
    x.isEmpty = true ↔ s = [] := by
  rw [List.isEmpty_iff]
  constructor
  · rintro rfl
    exact (Option.some.inj h).symm
  · rintro rfl
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some ([] : List ℕ) at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
    simpa [List.eq_nil_of_length_eq_zero hl] using blocks_decode_sound hb

private theorem validRow_iff {M p s : Bits} {m : ℕ} {job : Job} {row : List ℕ}
    (hm : bitDecode M = some m) (hp : bitDecode p = some job) (hs : bitDecode s = some row) :
    validRow M p s = true ↔ Valid m job row := by
  obtain ⟨ops, r, d⟩ := job
  obtain ⟨ho, hdates⟩ := decode_pair_fields hp
  obtain ⟨hr, hd⟩ := decode_pair_fields hdates
  have hu := allF_decode (P := fun _ a => decide (decodeNat a = decodeNat (encodeNat 1)))
    (c := []) (Q := fun a => decide (a = 1)) ho (fun b a ha => by
      rw [(Option.some.inj ha : decodeNat b = a), decode_encodeNat])
  have ht := allF_decode (P := inside) (c := afterFrame p)
    (Q := fun a => decide (r ≤ a) && decide (a < d)) hs (fun b a ha => by
      simp only [inside, (Option.some.inj ha : decodeNat b = a),
        (Option.some.inj hr : decodeNat (firstFrame (afterFrame p)) = r),
        (Option.some.inj hd : decodeNat (afterFrame (afterFrame p)) = d), ← decide_not, not_lt])
  simp only [validRow, Valid, frameCountEq_decode ho, frameCountEq_decode hs,
    (Option.some.inj hm : decodeNat M = m), hu, ht, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, decide_eq_true_eq, empty_iff hs, pairs_iff different_iff hs,
    List.nodup_iff_pairwise_ne, and_assoc]

private theorem apartRows_iff (x y : Bits) (s t : List ℕ) (hx : bitDecode x = some s)
    (hy : bitDecode y = some t) : apartRows x y = true ↔ Apart s t := by
  have he := all2_decode (P := fun _ => different) (c := []) (Q := fun a b => decide (a ≠ b))
    hx hy (fun u v a b hu hv => Bool.eq_iff_iff.mpr (by simpa using different_iff u v a b hu hv))
  simp only [apartRows, Apart, he, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, empty_iff hx, empty_iff hy, or_assoc]

private theorem deferred_eq {w : Bits} {rows : List (List ℕ)} (hw : bitDecode w = some rows) :
    deferred w = ((List.replicate (rows.countP List.isEmpty) ([] : Bits)).map delimit).flatten := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rows at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hw hb hm
  induction hf with
  | nil => simp [deferred]
  | @cons b s bs rows hbs _ ih =>
    have he : b.getLast? = none ↔ s = [] := by
      rw [List.getLast?_eq_none_iff, ← List.isEmpty_iff, empty_iff hbs]
    have hn : b.flatMap (fun _ => ([] : Bits)) = [] := by simp
    unfold deferred at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, hn, ih, List.countP_cons]
    by_cases h : s = [] <;> simp [he, h, List.replicate_succ, delimit]

private theorem checkRaw_iff {x w : Bits} {i : UnitOpenShopReleaseLateJobsInstance}
    {rows : List (List ℕ)} (hx : bitDecode x = some i) (hw : bitDecode w = some rows) :
    checkRaw x w = true ↔ ∃ R : Rows i, rows = List.ofFn R ∧ Good i R := by
  classical
  obtain ⟨m, jobs, K⟩ := i
  obtain ⟨hm, hx'⟩ := decode_pair_fields hx
  obtain ⟨hj, hk⟩ := decode_pair_fields hx'
  have hv := all2_decode (P := validRow) (c := firstFrame x)
    (Q := fun p s => decide (Valid m p s)) hj hw (fun _ _ p s hp hs =>
      Bool.eq_iff_iff.mpr (by simpa using validRow_iff hm hp hs))
  simp only [checkRaw, hv, deferred_eq hw, frameLt, undelimitBlocks_flatten_delimit,
    List.length_replicate, decode_encodeNat, (Option.some.inj hm : decodeNat (firstFrame x) = m),
    (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = K), Bool.and_eq_true,
    pairs_iff apartRows_iff hw, List.all_eq_true, ← decide_not, not_lt, decide_eq_true_eq]
  have hz (R : Fin jobs.length → List ℕ) :
      jobs.zip (List.ofFn R) = List.ofFn fun j => (jobs.get j, R j) := by
    simpa only [List.ofFn_get] using zip_functions jobs.get R
  constructor
  · rintro ⟨⟨⟨hpos, hlen, hrows⟩, ha⟩, hc⟩
    obtain ⟨R, rfl⟩ := asFunction hlen.symm
    rw [hz] at hrows
    exact ⟨R, rfl, hpos, fun j => hrows _ (List.mem_ofFn.mpr ⟨j, rfl⟩), ha, hc⟩
  · rintro ⟨R, rfl, hpos, hrows, ha, hc⟩
    refine ⟨⟨⟨hpos, (List.length_ofFn).symm, ?_⟩, ha⟩, hc⟩
    rw [hz]
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact hrows j

/-! ### Polynomial running time and certificate length -/

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun z => checkRaw (X z) (W z) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hP := hA.comp hF
  have hS := hA.comp hA
  have hdiff : IsPolyTime fun z => different (firstFrame z) (afterFrame z) :=
    polyNotB (polyNatEq hF hA)
  have htime : IsPolyTime fun z => inside (firstFrame z) (afterFrame z) :=
    combine Bool.and (polyNotB (polyNatLt hA (hF.comp hF))) (polyNatLt hA (hF.comp hA))
  have hv : IsPolyTime fun z => validRow (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    combine Bool.and
      (combine Bool.and (polyFrameCountEq hF (hP.comp hF))
        (polyAllF (P := fun _ a => decide (decodeNat a = decodeNat (encodeNat 1)))
          (polyNatEq hA (polyConst (encodeNat 1))) (polyConst []) (hP.comp hF)))
      (combine Bool.or (hS.comp polyIsEmpty)
        (combine Bool.and (combine Bool.and (polyFrameCountEq hF hS) (polyPairs hdiff hS))
          (polyAllF htime (hP.comp hA) hS)))
  have ha : IsPolyTime fun z => apartRows (firstFrame z) (afterFrame z) :=
    combine Bool.or (combine Bool.or (hF.comp polyIsEmpty) (hA.comp polyIsEmpty))
      (polyAll2 (P := fun _ => different) (polyNotB (polyNatEq hP hS)) (polyConst []) hF hA)
  have hm := hx.comp hF
  have hrows := polyAll2 hv hm (hx.comp hP) hw
  have hbudget := polyNotB (polyFrameLt (hx.comp hS) (hw.comp (show IsPolyTime deferred from
    polyBlocks _ _ _)))
  exact combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatLt (polyConst (encodeNat 0)) hm) hrows) (polyPairs ha hw)) hbudget

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable UnitOpenShopReleaseLateJobsInstance :=
    polyDecodable_prod hn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hl (polyDecodable_prod hn hn))) hn)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hd := combine Bool.and (hi _ hx) (polyDecodable_list hl _ hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and hd (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hp, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- Even with noncanonical binary payloads, the number of operations and the binary size of
one job's due date together fit into its raw description. -/
private theorem job_bound (b : Bits) (p : Job) (hp : bitDecode b = some p) :
    p.1.length + p.2.2.size ≤ b.length := by
  obtain ⟨ops, r, d⟩ := p
  obtain ⟨a, u, rfl, ha, hu⟩ := decoded_pair_parts hp
  obtain ⟨c, e, rfl, -, he⟩ := decoded_pair_parts hu
  have hd : decodeNat e = d := Option.some.inj he
  have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le e
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hd,
    BinaryNatEncoding.length_encodeNat] at h
  have := decoded_list_length_le ha
  simp only [List.length_append, length_delimit]
  omega

private theorem short {i : UnitOpenShopReleaseLateJobsInstance} {R : Rows i} {x : Bits}
    (hx : bitDecode x = some i) (h : Good i R) :
    (bitEncode (List.ofFn R)).length ≤ x.length * (2 * (x.length * (2 * x.length + 1)) + 1) := by
  have hj : (i.2.1.map fun p => p.1.length + p.2.2.size).sum ≤ x.length := by
    obtain ⟨M, rest, he, -, hr⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
    obtain ⟨J, K, he', hJ, -⟩ := decoded_pair_parts (a := i.2.1) (b := i.2.2) hr
    refine (sum_le_of_decode (fun p : Job => p.1.length + p.2.2.size) job_bound hJ).trans ?_
    simp only [he, he', List.length_append, length_delimit]
    omega
  have hr (j) : (bitEncode (R j)).length ≤ x.length * (2 * x.length + 1) := by
    have hb : (i.2.1.get j).1.length + (i.2.1.get j).2.2.size ≤ x.length := by
      refine le_trans (List.le_sum_of_mem ?_) hj
      exact List.mem_map.mpr ⟨_, List.get_mem _ j, rfl⟩
    obtain ⟨⟨hl, -⟩, he | ⟨hlen, -, htime⟩⟩ := h.2.1 j
    · rw [he]
      exact Nat.zero_le _
    refine (list_nat_encode_length_le (R j) x.length ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro t ht
    exact (Nat.size_le_size (htime t ht).2.le).trans (by omega)
  have hn : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  let frames := ((List.ofFn R).map bitEncode).map delimit
  change frames.flatten.length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (2 * (x.length * (2 * x.length + 1)) + 1) ?_).trans ?_
  · intro n hn'
    simp only [frames, List.mem_map, List.mem_ofFn] at hn'
    obtain ⟨_, ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hn'
    rw [length_delimit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hr j)) 1
  · simp only [frames, List.length_map, List.length_ofFn, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hn

/-- **OPEN SHOP `O|p_ij=1;r_i|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem unitOpenShopReleaseLateJobs_mem_NP :
    unitOpenShopReleaseLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  let p : Polynomial ℕ := Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)
  refine ⟨p, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UnitOpenShopReleaseLateJobsInstance) x with
  | none => simp [unitOpenShopReleaseLateJobsDec, hx, verify]
  | some i =>
    simp only [unitOpenShopReleaseLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hs⟩
      obtain ⟨R, h⟩ := complete hw hs
      refine ⟨bitEncode (List.ofFn R), by simpa [p] using short hx h, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkRaw_iff hx (bitDecode_bitEncode _)).mpr ⟨R, rfl, h⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists] at hv
      obtain ⟨⟨-, rows, hw⟩, hc⟩ := hv
      obtain ⟨R, -, h⟩ := (checkRaw_iff hx hw).mp hc
      exact sound h

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs
