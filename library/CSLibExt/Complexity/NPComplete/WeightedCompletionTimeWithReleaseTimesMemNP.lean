/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP

The certificate gives one slot per task, in the order of the task list: the running weighted
total after the task, the weighted completion time `w(t) (σ(t) + l(t))` of the task, its start
time `σ(t)` and its finish time `σ(t) + l(t)`. The verifier checks each slot against its task,
each running total against the previous one, and every pair of slots for overlap. The pairwise
check uses the running total as the slot identifier. All numbers stay in binary, and the verifier
never iterates over time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open ResourceConstrainedScheduling (polyAddEq blocks_of_decode decodeNat_eq_of_decode)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

/-! ### Checks on decoded slots -/

private abbrev Inst := WeightedCompletionTimeWithReleaseTimesInstance

/-- Running total after the task, weighted completion time, start time and finish time. -/
private abbrev Slot := ℕ × (ℕ × ℕ × ℕ)

private def acc (x : Slot) : ℕ := x.1
private def cost (x : Slot) : ℕ := x.2.1
private def start (x : Slot) : ℕ := x.2.2.1
private def stop (x : Slot) : ℕ := x.2.2.2

-- It comes before the first slot and after the last; its finish time `0` marks it.
private def origin : Slot := ⟨0, 0, 0, 0⟩

private def fitsTask (K : ℕ) (job : ℕ × ℕ × ℕ) (x : Slot) : Bool :=
  decide (0 < job.1) && decide (0 < job.2.2) && !decide (start x < job.2.1) &&
    decide (start x + job.1 = stop x) && decide (job.2.2 * stop x = cost x) && !decide (K < acc x)

private def linked (prev x : Slot) : Bool :=
  decide (stop x = 0) || decide (acc prev + cost x = acc x)

-- Either `x` starts first, or `y` finishes by the time `x` starts.
private def before (x y : Slot) : Bool := decide (start x < start y) || !decide (start x < stop y)

private def apart (x y : Slot) : Bool :=
  (!decide (start x = start y) && before x y) || decide (acc x = acc y)

private def verdict (i : Inst) (xs : List Slot) : Bool :=
  decide (0 < i.2 ∧ xs.length = i.1.length) && (List.zipWith (fitsTask i.2) i.1 xs).and &&
    (List.zipWith linked (origin :: xs) (xs ++ [origin])).and && xs.all fun x => xs.all (apart x)

private theorem verdict_ofFn (i : Inst) (s : Task i → Slot) :
    verdict i (List.ofFn s) = true ↔
      0 < i.2 ∧ (∀ t, 0 < taskLength i t ∧ 0 < weight i t ∧ releaseTime i t ≤ start (s t) ∧
        start (s t) + taskLength i t = stop (s t) ∧ weight i t * stop (s t) = cost (s t) ∧
          acc (s t) ≤ i.2) ∧
        (∀ t, linked ((Fin.cons origin s : Fin (i.1.length + 1) → Slot) t.castSucc) (s t) = true) ∧
          ∀ t u, apart (s t) (s u) = true := by
  have hzip {α β : Type} {m : ℕ} (f : α → β → Bool) (a : Fin m → α) (b : Fin m → β) :
      (List.zipWith f (List.ofFn a) (List.ofFn b)).and = true ↔ ∀ t, f (a t) (b t) = true := by
    simp [List.and, List.all_eq_true, List.mem_iff_getElem, Fin.forall_iff]
  have hfit := hzip (fitsTask i.2) i.1.get s
  rw [List.ofFn_get] at hfit
  have hcons :
      origin :: List.ofFn s = List.ofFn (Fin.cons origin s : Fin (i.1.length + 1) → Slot) :=
    (List.ofFn_cons origin s).symm
  have hsnoc : List.ofFn s ++ [origin] =
      List.ofFn (Fin.snoc s origin : Fin (i.1.length + 1) → Slot) := by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
  have hchain := hzip linked (Fin.cons origin s) (Fin.snoc s origin)
  rw [← hcons, ← hsnoc, Fin.forall_fin_succ'] at hchain
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hchain
  have hend (x : Slot) : linked x origin = true := by simp [linked, origin, stop]
  simp only [verdict, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, hfit, hchain, hend,
    and_true, List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    fitsTask, taskLength, releaseTime, weight, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_lt, and_assoc]

private theorem verdict_sound {i : Inst} (s : Task i → Slot) (h : verdict i (List.ofFn s) = true) :
    WellFormed i ∧ WeightedCompletionTimeWithReleaseTimesFeasible i := by
  obtain ⟨hK, hfit, hlink, hpair⟩ := (verdict_ofFn i s).mp h
  set prev : Fin (i.1.length + 1) → Slot := Fin.cons origin s with hprev
  have step (t : Task i) : acc (s t) = acc (prev t.castSucc) + cost (s t) := by
    obtain ⟨hl, -, -, hst, -, -⟩ := hfit t
    have hne : stop (s t) ≠ 0 := by omega
    simpa [linked, hne, eq_comm] using hlink t
  have hcost (t : Task i) : 0 < cost (s t) := by
    obtain ⟨hl, hw, -, hst, hc, -⟩ := hfit t
    rw [← hc]
    exact Nat.mul_pos hw (by omega)
  have mono : StrictMono fun j => acc (prev j) := Fin.strictMono_iff_lt_succ.mpr fun t => by
    simp only [hprev, Fin.cons_succ]
    rw [step t]
    exact Nat.lt_add_of_pos_right (hcost t)
  have hinj (t u : Task i) (hne : t ≠ u) : acc (s t) ≠ acc (s u) := by
    have := mono.injective.ne (show t.succ ≠ u.succ from fun he => hne (Fin.succ_inj.mp he))
    simpa [hprev] using this
  have hsep (t u : Task i) (hne : t ≠ u) :
      start (s t) ≠ start (s u) ∧ (start (s t) < start (s u) ∨ stop (s u) ≤ start (s t)) := by
    simpa [apart, before, hinj t u hne] using hpair t u
  refine ⟨⟨fun x hx => ?_, hK⟩, fun t => start (s t), ⟨fun t u he => ?_, fun t u hlt => ?_⟩,
    fun t => (hfit t).2.2.1, ?_⟩
  · obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨(hfit t).1, (hfit t).2.1⟩
  · by_contra hne
    exact (hsep t u hne).1 he
  · have hne : u ≠ t := fun he => (lt_irrefl _ (he ▸ hlt))
    have := (hsep t u hne.symm).2
    have hst := (hfit u).2.2.2.1
    dsimp only at hlt ⊢
    omega
  · have running (j : Fin (i.1.length + 1)) :
        acc (prev j) = Fin.partialSum (fun t => cost (s t)) j := by
      induction j using Fin.induction with
      | zero => simp [hprev, origin, acc]
      | succ t ih => rw [hprev, Fin.cons_succ, step, ih, Fin.partialSum_succ]
    have bound (j : Fin (i.1.length + 1)) : acc (prev j) ≤ i.2 := by
      cases j using Fin.cases with
      | zero => simp [hprev, origin, acc]
      | succ t => simpa [hprev] using (hfit t).2.2.2.2.2
    have hb := bound (Fin.last _)
    rw [running, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
      List.sum_ofFn] at hb
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) hb
    obtain ⟨-, -, -, hst, hc, -⟩ := hfit t
    rw [← hc, ← hst]

private theorem verdict_complete {i : Inst} (hw : WellFormed i)
    (hf : WeightedCompletionTimeWithReleaseTimesFeasible i) :
    ∃ s : Task i → Slot, verdict i (List.ofFn s) = true := by
  obtain ⟨σ, ⟨hinj, hgap⟩, hrel, hsum⟩ := hf
  let c : Task i → ℕ := fun t => weight i t * (σ t + taskLength i t)
  let s : Task i → Slot := fun t => (Fin.partialSum c t.succ, c t, σ t, σ t + taskLength i t)
  have hprev (j : Fin (i.1.length + 1)) :
      acc ((Fin.cons origin s : Fin (i.1.length + 1) → Slot) j) = Fin.partialSum c j := by
    cases j using Fin.cases with
    | zero => simp [origin, acc]
    | succ t => simp [s, acc]
  refine ⟨s, (verdict_ofFn i s).mpr ⟨hw.2, fun t => ?_, fun t => ?_, fun t u => ?_⟩⟩
  · obtain ⟨hl, hwt⟩ := hw.1 _ (List.get_mem i.1 t)
    refine ⟨hl, hwt, hrel t, rfl, rfl, ?_⟩
    calc Fin.partialSum c t.succ ≤ (List.ofFn c).sum := by
          rw [Fin.partialSum, ← List.sum_take_add_sum_drop (List.ofFn c) t.succ]
          exact Nat.le_add_right _ _
      _ = ∑ t, c t := List.sum_ofFn
      _ ≤ i.2 := hsum
  · have he : acc (s t) = acc ((Fin.cons origin s : Fin (i.1.length + 1) → Slot) t.castSucc) +
        cost (s t) := by
      rw [hprev]
      exact Fin.partialSum_succ c t
    simp [linked, he]
  · by_cases htu : t = u
    · simp [apart, htu]
    have hne : σ t ≠ σ u := fun he => htu (hinj he)
    have hord : σ t < σ u ∨ σ u + taskLength i u ≤ σ t := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inl hlt
      · exact Or.inr (hgap t u hlt)
    simp only [apart, before, s, acc, start, stop, hne, decide_false, Bool.not_false,
      Bool.true_and]
    rcases hord with h | h
    · simp [h]
    · simp [Nat.not_lt.mpr h]

/-! ### The verifier on bit strings -/

-- Task triples `(l, r, w)` and slots, read field by field.
private def jobOf (p : List Bool) : ℕ × ℕ × ℕ :=
  let q := afterFrame p
  ⟨decodeNat (firstFrame p), decodeNat (firstFrame q), decodeNat (afterFrame q)⟩

-- After the running total, a slot frame has the shape of a task triple.
private def slotOf (p : List Bool) : Slot := ⟨decodeNat (firstFrame p), jobOf (afterFrame p)⟩

private theorem jobOf_of_decode {p : List Bool} {j : ℕ × ℕ × ℕ} (h : bitDecode p = some j) :
    jobOf p = j := by
  have h₁ := decode_pair_fields h
  have h₂ := decode_pair_fields h₁.2
  rcases j with ⟨a, b, c⟩
  simp only [jobOf, Prod.mk.injEq]
  exact ⟨decodeNat_eq_of_decode h₁.1, decodeNat_eq_of_decode h₂.1, decodeNat_eq_of_decode h₂.2⟩

private theorem slotOf_of_decode {p : List Bool} {x : Slot} (h : bitDecode p = some x) :
    slotOf p = x := by
  have h₁ := decode_pair_fields h
  rcases x with ⟨a, rest⟩
  simp only [slotOf, Prod.mk.injEq]
  exact ⟨decodeNat_eq_of_decode h₁.1, jobOf_of_decode h₁.2⟩

-- Each task frame of `x` against the slot frame of `w` at the same position, with context `K`.
private def taskLoop (x w : List Bool) : Bool :=
  all2 (fun k a b => fitsTask (decodeNat k) (jobOf a) (slotOf b)) (afterFrame x) (firstFrame x) w

-- Each slot frame against the one before it, the origin frame padding both ends.
private def chainLoop (w : List Bool) : Bool :=
  let o := delimit (bitEncode origin)
  all2 (fun _ a b => linked (slotOf a) (slotOf b)) [] (o ++ w) (w ++ o)

-- Every ordered pair of slot frames; the outer frame is the inner loop's context.
private def pairLoop (w : List Bool) : Bool :=
  allF (fun ws a => allF (fun p q => apart (slotOf p) (slotOf q)) a ws) w w

private def rawCheck (x w : List Bool) : Bool :=
  decide (0 < decodeNat (afterFrame x)) && taskLoop x w && chainLoop w && pairLoop w

private theorem rawCheck_eq {x w : List Bool} {i : Inst} {xs : List Slot}
    (hx : bitDecode x = some i) (hw : bitDecode w = some xs) : rawCheck x w = verdict i xs := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  obtain ⟨js, hjs, hjf⟩ := blocks_of_decode hj
  obtain ⟨bs, hbs, hbf⟩ := blocks_of_decode hw
  have hK : decodeNat (afterFrame x) = i.2 := decodeNat_eq_of_decode hk
  have hjm : js.map jobOf = i.1 := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    exact hjf.imp fun _ _ hb => jobOf_of_decode hb
  have hbm : bs.map slotOf = xs := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    exact hbf.imp fun _ _ hb => slotOf_of_decode hb
  have ho : slotOf (bitEncode origin) = origin := slotOf_of_decode (bitDecode_bitEncode origin)
  have hpre : delimit (bitEncode origin) ++ (bs.map delimit).flatten =
      ((bitEncode origin :: bs).map delimit).flatten := rfl
  have hpost : (bs.map delimit).flatten ++ delimit (bitEncode origin) =
      ((bs ++ [bitEncode origin]).map delimit).flatten := by simp
  unfold rawCheck taskLoop chainLoop pairLoop verdict
  dsimp only
  rw [hK, hjs, hbs, hpre, hpost, all2_frames, all2_frames]
  simp only [allF, undelimitBlocks_flatten_delimit]
  rw [← hjm, ← hbm]
  have hlen : (bitEncode origin :: bs).length = (bs ++ [bitEncode origin]).length := by simp
  have hmc : origin :: bs.map slotOf = (bitEncode origin :: bs).map slotOf := by
    rw [List.map_cons, ho]
  have hma : bs.map slotOf ++ [origin] = (bs ++ [bitEncode origin]).map slotOf := by
    rw [List.map_append, List.map_singleton, ho]
  rw [hmc, hma, List.zipWith_map, List.zipWith_map, ← List.map_uncurry_zip_eq_zipWith,
    ← List.map_uncurry_zip_eq_zipWith]
  simp only [hK, hlen, decide_true, Bool.true_and, List.length_map, List.and, List.all_map,
    Function.comp_def, Function.uncurry_def, id_eq, Bool.decide_and, Bool.and_assoc]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, h₂.symm, h₃⟩

private def accepts : List Bool × List Bool → Bool
  | (x, w) => (bitDecode (α := List Slot) w).isSome && rawCheck x w &&
    (bitDecode (α := Inst) x).isSome

open Cslib.Complexity

private theorem polyRawCheck {x w : List Bool → List Bool} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => rawCheck (x s) (w s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  -- In an `all2` step, the context is `f`, the left frame `f ∘ g` and the right frame `g ∘ g`.
  have l := g.comp f
  have r := g.comp g
  -- Fields of a task triple and of a slot, as maps on its frame.
  have j₀ := f
  have j₁ := g.comp f
  have j₂ := g.comp g
  have s₀ := f
  have s₁ := g.comp f
  have s₂ := (g.comp g).comp f
  have s₃ := (g.comp g).comp g
  have zero := polyConst []
  -- The product test reads back the encoding of the product.
  have mulTest : IsPolyTime fun s => decide (decodeNat (afterFrame (afterFrame (firstFrame
      (afterFrame s)))) * decodeNat (afterFrame (afterFrame (afterFrame (afterFrame
        (afterFrame s))))) = decodeNat (firstFrame (afterFrame (afterFrame (afterFrame s))))) := by
    simpa only [decode_encodeNat, Function.comp_apply] using
      polyNatEq (polyEncodeMul (l.comp j₂) (r.comp s₃)) (r.comp s₁)
  have fitTest : IsPolyTime fun s =>
      fitsTask (decodeNat (firstFrame s)) (jobOf (firstFrame (afterFrame s)))
        (slotOf (afterFrame (afterFrame s))) := by
    unfold fitsTask jobOf slotOf start stop cost acc
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyNatLt zero (l.comp j₀)) (polyNatLt zero (l.comp j₂)))
      (polyNotB (polyNatLt (r.comp s₂) (l.comp j₁))))
      (polyAddEq (r.comp s₂) (l.comp j₀) (r.comp s₃)))
      mulTest)
      (polyNotB (polyNatLt f (r.comp s₀)))
  have linkTest : IsPolyTime fun s =>
      linked (slotOf (firstFrame (afterFrame s))) (slotOf (afterFrame (afterFrame s))) := by
    unfold linked slotOf jobOf acc cost stop
    exact combine Bool.or (polyNatEq (r.comp s₃) zero)
      (polyAddEq (l.comp s₀) (r.comp s₁) (r.comp s₀))
  have apartTest : IsPolyTime fun s => apart (slotOf (firstFrame s)) (slotOf (afterFrame s)) := by
    unfold apart before slotOf jobOf acc start stop
    exact combine Bool.or
      (combine Bool.and (polyNotB (polyNatEq (f.comp s₂) (g.comp s₂)))
        (combine Bool.or (polyNatLt (f.comp s₂) (g.comp s₂))
          (polyNotB (polyNatLt (f.comp s₂) (g.comp s₃)))))
      (polyNatEq (f.comp s₀) (g.comp s₀))
  have origin' := polyConst (delimit (bitEncode origin))
  have inner := polyAllF (P := fun p q => apart (slotOf p) (slotOf q)) apartTest g f
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt zero (hx.comp g))
    (polyAll2 (P := fun k a b => fitsTask (decodeNat k) (jobOf a) (slotOf b)) fitTest
      (hx.comp g) (hx.comp f) hw))
    (polyAll2 (P := fun _ a b => linked (slotOf a) (slotOf b)) linkTest zero
      (StreamScan.polyAppend origin' hw) (StreamScan.polyAppend hw origin')))
    (polyAllF (P := fun ws a => allF (fun p q => apart (slotOf p) (slotOf q)) a ws) inner hw hw)

private theorem polyAccepts : IsPolyTime accepts := by
  have hn := polyDecodable_nat
  have hjob : PolyDecodable (ℕ × ℕ × ℕ) := polyDecodable_prod hn (polyDecodable_prod hn hn)
  have hslot : PolyDecodable Slot :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))
  have hinst : PolyDecodable Inst := polyDecodable_prod (polyDecodable_list hjob) hn
  have hcert : PolyDecodable (List Slot) := polyDecodable_list hslot
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have first := polyFirstFrame.comp hu
  have rest := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hcert _ rest) (polyRawCheck first rest))
    (hinst _ first)
  refine polyFromRaw h fun q => ?_
  rcases q with ⟨p, c⟩
  have he : bitEncode (p, c) = delimit (bitEncode p) ++ bitEncode c := rfl
  simp [accepts, he, StreamScan.unframeBits_encode]

/-! ### Size of the certificate -/

private theorem length_slot_le {k : ℕ} {x : Slot}
    (h : acc x ≤ k ∧ cost x ≤ k ∧ start x ≤ k ∧ stop x ≤ k) :
    (bitEncode x).length ≤ 7 * k.size + 3 := by
  obtain ⟨ha, hc, hs, hf⟩ := h
  change (delimit (bitEncode (acc x)) ++ (delimit (bitEncode (cost x)) ++
    (delimit (bitEncode (start x)) ++ bitEncode (stop x)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := Nat.size_le_size ha
  have := Nat.size_le_size hc
  have := Nat.size_le_size hs
  have := Nat.size_le_size hf
  omega

private theorem certificate_short {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (s : Task i → Slot) (h : verdict i (List.ofFn s) = true) :
    (bitEncode (List.ofFn s)).length ≤ x.length * (14 * (x.length + 1) + 7) := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hk : i.2.size ≤ x.length + 1 := by
    have he : decodeNat (afterFrame x) = i.2 := decodeNat_eq_of_decode (decode_pair_fields hx).2
    exact he ▸ (size_decodeNat_le _).trans (Nat.add_le_add_right (length_afterFrame_le x) 1)
  refine (length_encode_list_le _ (7 * i.2.size + 3) fun y hy => ?_).trans
    (Nat.mul_le_mul (by simpa using hn) (by omega))
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hy
  refine length_slot_le ?_
  obtain ⟨-, hfit, hlink, -⟩ := (verdict_ofFn i s).mp h
  obtain ⟨hl, hw, -, hst, hc, ha⟩ := hfit t
  have hne : stop (s t) ≠ 0 := by omega
  have hl' : acc ((Fin.cons origin s : Fin (i.1.length + 1) → Slot) t.castSucc) + cost (s t) =
      acc (s t) := by simpa [linked, hne] using hlink t
  have hstop : stop (s t) ≤ cost (s t) := by
    rw [← hc]
    exact Nat.le_mul_of_pos_left _ hw
  exact ⟨ha, by omega, by omega, by omega⟩

/-- **SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem weightedCompletionTimeWithReleaseTimes_mem_NP :
    weightedCompletionTimeWithReleaseTimesDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (C 14 * (X + 1) + C 7), accepts, polyAccepts, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [weightedCompletionTimeWithReleaseTimesDec, hx, accepts]
  | some i =>
    simp only [weightedCompletionTimeWithReleaseTimesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨s, hs⟩ := verdict_complete hw hf
      refine ⟨bitEncode (List.ofFn s), by simpa using certificate_short hx s hs, ?_⟩
      simp [accepts, hx, rawCheck_eq hx (bitDecode_bitEncode (List.ofFn s)), hs]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Slot) w with
      | none => simp [accepts, hw] at hv
      | some xs =>
        have hc : verdict i xs = true := by simpa [accepts, hx, hw, rawCheck_eq hx hw] using hv
        have hlen : xs.length = i.1.length := by
          simp only [verdict, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc.1.1.1.2
        obtain ⟨s, rfl⟩ : ∃ s : Task i → Slot, xs = List.ofFn s :=
          ⟨fun t => xs.get (Fin.cast hlen.symm t),
            List.ext_getElem (by simpa using hlen) fun _ _ _ => by simp⟩
        exact verdict_sound s hc

end MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes
