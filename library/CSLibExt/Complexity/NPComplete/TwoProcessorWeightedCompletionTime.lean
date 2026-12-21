/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Forall2

/-!
# Two-processor weighted completion time belongs to NP

Each task gets a time interval and a slice of the budget. The slices are in task order,
so their left endpoints double as distinct task identifiers. To test processor capacity
we check triples of rows, never iterating up to a binary time bound. A short trace of
successive halvings of the weight certifies the cost of each task using only additions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTime

open SchedulingToMinimizeWeightedCompletionTime (Task taskLength weight running
  weightedCompletionTime SchedulingToMinimizeWeightedCompletionTimeInstance
  SchedulingToMinimizeWeightedCompletionTimeFeasible)
open Computability BitstringEncoding ComplexityTheory
open IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)

private abbrev Input := SchedulingToMinimizeWeightedCompletionTimeInstance

-- The same four-place test handles a binary multiplication step and ordinary additions.
private def adds (a b c d : Bits) : Bool :=
  decide (decodeNat a + decodeNat b + decodeNat c = decodeNat d)

private theorem polyAdds {a b c d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) (hd : IsPolyTime d) : IsPolyTime fun x => adds (a x) (b x) (c x) (d x) := by
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hp := polyPack (hd.comp hn) (polyPack (ha.comp hn)
    (polyPack (hb.comp hn) ((hc.comp hn).comp polyDelimit)))
  have hv := (polyPair hp (polyConst [true, true, true])).comp isPolyTime_ssCheck
  convert hv using 2 with x
  simp only [Function.comp_apply, normalizeNat_eq_encode_decode]
  apply Bool.eq_iff_iff.mpr
  have h := SSVerify.ssCheck_encode [decodeNat (a x), decodeNat (b x), decodeNat (c x)]
    (decodeNat (d x)) [true, true, true]
  simpa [adds, encodeSS, SSVerify.pick, Nat.add_assoc] using h.symm

open EqualCardinalityPartition (frames)

-- Compare adjacent entries, including prescribed left and right endpoints, by zipping
-- two copies offset by one frame. Both the budget and the product use this check.
private def links (p : Bits → Bits → Bits → Bool) (c a xs z : Bits) : Bool :=
  (undelimitBlocks xs).isSome && all2 p c (delimit a ++ xs) (xs ++ delimit z)

private theorem polyLinks {p : Bits → Bits → Bits → Bool}
    (hp : IsPolyTime fun s => p (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) {c a xs z : Bits → Bits}
    (hc : IsPolyTime c) (ha : IsPolyTime a) (hx : IsPolyTime xs) (hz : IsPolyTime z) :
    IsPolyTime fun s => links p (c s) (a s) (xs s) (z s) :=
  combine Bool.and (hx.comp polyUndelimitBlocksIsSome)
    (polyAll2 hp hc (polyPack ha hx) (polyAppend hx (hz.comp polyDelimit)))

private theorem links_frames (p : Bits → Bits → Bits → Bool) (c a z : Bits) (xs : List Bits) :
    links p c a (frames xs) z = true ↔
      List.Forall₂ (fun b d => p c b d = true) (a :: xs) (xs ++ [z]) := by
  have he : frames xs ++ delimit z = frames (xs ++ [z]) := by simp [frames]
  unfold links
  rw [he]
  change ((undelimitBlocks (frames xs)).isSome &&
    all2 p c (frames (a :: xs)) (frames (xs ++ [z]))) = true ↔ _
  simp only [frames, undelimitBlocks_flatten_delimit, Option.isSome_some, Bool.true_and,
    all2_frames, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall₂_iff_zip]
  exact and_congr_right fun _ => ⟨fun h _ _ he => h _ he, fun h ⟨_, _⟩ he => h he⟩

@[simp] private theorem links_nil (p : Bits → Bits → Bits → Bool) (c a z : Bits) :
    links p c a (frames []) z = true ↔ p c a z = true := by
  simp [links_frames]

@[simp] private theorem links_cons (p : Bits → Bits → Bits → Bool) (c a b z : Bits)
    (xs : List Bits) : links p c a (frames (b :: xs)) z = true ↔
      p c a b = true ∧ links p c b (frames xs) z = true := by
  simp only [links_frames, List.cons_append, List.forall₂_cons]

-- A pair (w, p) claims p = c * w. The next pair is for half the weight.
private def halve (c a b : Bits) : Bool :=
  (adds (firstFrame b) (firstFrame b) [] (firstFrame a) &&
    adds (afterFrame b) (afterFrame b) [] (afterFrame a)) ||
  (adds (firstFrame b) (firstFrame b) [true] (firstFrame a) &&
    adds (afterFrame b) (afterFrame b) c (afterFrame a))

private theorem halve_iff (c a b : Bits) : halve c a b = true ↔
    (decodeNat (firstFrame b) + decodeNat (firstFrame b) = decodeNat (firstFrame a) ∧
      decodeNat (afterFrame b) + decodeNat (afterFrame b) = decodeNat (afterFrame a)) ∨
    (decodeNat (firstFrame b) + decodeNat (firstFrame b) + 1 = decodeNat (firstFrame a) ∧
      decodeNat (afterFrame b) + decodeNat (afterFrame b) + decodeNat c =
        decodeNat (afterFrame a)) := by
  simp [halve, adds, show decodeNat [] = 0 from rfl, show decodeNat [true] = 1 from rfl]

private theorem product_sound {c a xs : Bits} (h : links halve c a xs [] = true) :
    decodeNat (afterFrame a) = decodeNat c * decodeNat (firstFrame a) := by
  obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true _ _ ▸ h).1
  rw [show xs = frames bs from blocks_decode_sound hb] at h
  clear hb
  induction bs generalizing a with
  | nil =>
    rw [links_nil, halve_iff] at h
    simp only [firstFrame_nil, afterFrame_nil, show decodeNat [] = 0 from rfl] at h
    rcases h with ⟨hw, hp⟩ | ⟨hw, hp⟩ <;> rw [← hw, ← hp] <;> simp
  | cons b bs ih =>
    rw [links_cons, halve_iff] at h
    have he := ih h.2
    rcases h.1 with ⟨hw, hp⟩ | ⟨hw, hp⟩ <;> rw [← hw, ← hp, he] <;> simp [Nat.mul_add]

-- One frame per bit suffices. Every intermediate weight and product is bounded by K.
private theorem product_trace (c : Bits) (K n : ℕ) {a : Bits}
    (hw : decodeNat (firstFrame a) < 2 ^ n) (hk : decodeNat (firstFrame a) ≤ K)
    (hp : decodeNat (afterFrame a) = decodeNat c * decodeNat (firstFrame a))
    (hb : decodeNat (afterFrame a) ≤ K) :
    ∃ xs, links halve c a xs [] = true ∧ xs.length ≤ n * (6 * K.size + 3) := by
  induction n generalizing a with
  | zero =>
    have hz : decodeNat (firstFrame a) = 0 := by simpa using hw
    refine ⟨frames [], (links_nil ..).2 ((halve_iff ..).2 (.inl ?_)), by simp [frames]⟩
    simp [hp, hz, show decodeNat [] = 0 from rfl]
  | succ n ih =>
    let w := decodeNat (firstFrame a)
    let v := w / 2
    let p := decodeNat c * v
    let b := delimit (encodeNat v) ++ encodeNat p
    have hv : v ≤ w := Nat.div_le_self _ _
    have hpk : p ≤ K := (Nat.mul_le_mul_left _ hv).trans (hp ▸ hb)
    have hvn : v < 2 ^ n := by rw [Nat.pow_succ] at hw; unfold v w; omega
    have h₁ : decodeNat (firstFrame b) = v := by simp [b]
    have h₂ : decodeNat (afterFrame b) = p := by simp [b]
    obtain ⟨xs, hx, hlen⟩ := ih (a := b) (h₁ ▸ hvn) (by rw [h₁]; exact hv.trans hk)
      (by rw [h₁, h₂]) (by rw [h₂]; exact hpk)
    have hs : halve c a b = true := by
      rw [halve_iff, h₁, h₂, hp]
      change (v + v = w ∧ p + p = decodeNat c * w) ∨
        (v + v + 1 = w ∧ p + p + decodeNat c = decodeNat c * w)
      have : v + v = w ∨ v + v + 1 = w := by unfold v; omega
      rcases this with he | he
      · exact .inl ⟨he, by rw [← he, Nat.mul_add]⟩
      · exact .inr ⟨he, by rw [← he, Nat.mul_add, Nat.mul_add, Nat.mul_one]⟩
    refine ⟨delimit b ++ xs, ?_, ?_⟩
    · obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true _ _ ▸ hx).1
      rw [show xs = frames bs from blocks_decode_sound hbs] at hx ⊢
      exact (links_cons halve c a b [] bs).2 ⟨hs, hx⟩
    · have := Nat.size_le_size (hv.trans hk)
      have := Nat.size_le_size hpk
      rw [Nat.succ_mul]
      simp only [b, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
      omega

/-! ### The bit-string verifier -/

-- A row carries the budget endpoints, start, finish and cost as five frames. The
-- remaining frames are the multiplication trace. Only the input needs canonical parsing:
-- even a malformed row supplies definite numbers to each of the following projections.
private def lo (r : Bits) := firstFrame r
private def hi (r : Bits) := firstFrame (afterFrame r)
private def start (r : Bits) := firstFrame (afterFrame (afterFrame r))
private def finish (r : Bits) := firstFrame (afterFrame (afterFrame (afterFrame r)))
private def bill (r : Bits) := firstFrame (afterFrame (afterFrame (afterFrame (afterFrame r))))
private def steps (r : Bits) := afterFrame (afterFrame (afterFrame (afterFrame (afterFrame r))))

private def jobOk (_ j r : Bits) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame j)) &&
  decide (decodeNat [] < decodeNat (afterFrame j)) &&
  adds (start r) (firstFrame j) [] (finish r) &&
  adds (lo r) (bill r) [] (hi r) &&
  links halve (finish r) (delimit (afterFrame j) ++ bill r) (steps r) []

private def ordered (_ a b : Bits) : Bool := !(decide (decodeNat (lo b) < decodeNat (hi a)))

-- Equal budget starts indicate the same task. Otherwise compare half-open intervals.
private def separate (a b : Bits) : Bool :=
  decide (decodeNat (lo a) = decodeNat (lo b)) ||
  !(decide (decodeNat (start a) < decodeNat (finish b))) ||
  !(decide (decodeNat (start b) < decodeNat (finish a)))

private def capacity (w : Bits) : Bool :=
  allF (fun u a => allF (fun v b => allF (fun ab c =>
    separate (firstFrame ab) (afterFrame ab) || separate (firstFrame ab) c ||
      separate (afterFrame ab) c) (delimit (firstFrame v) ++ b) (afterFrame v))
        (delimit a ++ u) u) w w

private def check (x w : Bits) : Bool :=
  (bitDecode (α := Input) x).isSome &&
  decide (decodeNat (firstFrame x) = decodeNat (encodeNat 2)) &&
  decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
  all2 jobOk [] (firstFrame (afterFrame x)) w &&
  links ordered [] [] w (delimit (afterFrame (afterFrame x)) ++ []) && capacity w

private theorem polyHalve : IsPolyTime fun s => halve (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have a := polyAfterFrame.comp polyFirstFrame
  have b := polyAfterFrame.comp polyAfterFrame
  have w := b.comp polyFirstFrame
  have p := b.comp polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyAdds w w (polyConst []) (a.comp polyFirstFrame))
      (polyAdds p p (polyConst []) (a.comp polyAfterFrame)))
    (combine Bool.and (polyAdds w w (polyConst [true]) (a.comp polyFirstFrame))
      (polyAdds p p polyFirstFrame (a.comp polyAfterFrame)))

private theorem polyJob : IsPolyTime fun s => jobOk (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have j := polyAfterFrame.comp polyFirstFrame
  have r := polyAfterFrame.comp polyAfterFrame
  have r₁ := r.comp polyAfterFrame
  have r₂ := r₁.comp polyAfterFrame
  have r₃ := r₂.comp polyAfterFrame
  have r₄ := r₃.comp polyAfterFrame
  have h := combine Bool.and (polyNatLt (polyConst []) (j.comp polyFirstFrame))
    (polyNatLt (polyConst []) (j.comp polyAfterFrame))
  have hs := polyAdds (r₂.comp polyFirstFrame) (j.comp polyFirstFrame) (polyConst [])
    (r₃.comp polyFirstFrame)
  have hb := polyAdds (r.comp polyFirstFrame) (r₄.comp polyFirstFrame) (polyConst [])
    (r₁.comp polyFirstFrame)
  exact combine Bool.and (combine Bool.and (combine Bool.and h hs) hb)
    (polyLinks polyHalve (r₃.comp polyFirstFrame)
      (polyPack (j.comp polyAfterFrame) (r₄.comp polyFirstFrame))
      (r₄.comp polyAfterFrame) (polyConst []))

private theorem polySeparate {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => separate (a s) (b s) := by
  have t := polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)
  have e := polyAfterFrame.comp t
  exact combine Bool.or (combine Bool.or (polyNatEq (ha.comp polyFirstFrame)
    (hb.comp polyFirstFrame)) (polyNotB (polyNatLt (ha.comp t) (hb.comp e))))
    (polyNotB (polyNatLt (hb.comp t) (ha.comp e)))

private theorem polyCapacity {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun s => capacity (w s) := by
  unfold capacity
  refine polyAllF ?_ hw hw
  refine polyAllF ?_ (polyPack polyAfterFrame polyFirstFrame) polyFirstFrame
  have a := polyFirstFrame.comp polyFirstFrame
  have b := polyFirstFrame.comp polyAfterFrame
  exact polyAllF (combine Bool.or (combine Bool.or (polySeparate a b)
    (polySeparate a polyAfterFrame)) (polySeparate b polyAfterFrame))
    (polyPack a polyAfterFrame) b

private theorem polyCheck : IsPolyTime fun q : Bits × Bits => check q.1 q.2 := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  have k := x.comp (polyAfterFrame.comp polyAfterFrame)
  have hd : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat)
  have hm := combine Bool.and (hd _ x) (polyNatEq (x.comp polyFirstFrame) (polyConst (encodeNat 2)))
  have hj := polyAll2 polyJob (polyConst []) (x.comp (polyAfterFrame.comp polyFirstFrame)) w
  have ho := polyLinks (p := ordered) (polyNotB (polyNatLt
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
    ((polyAfterFrame.comp polyFirstFrame).comp (polyAfterFrame.comp polyFirstFrame))))
    (polyConst []) (polyConst []) w (polyPack k (polyConst []))
  have hv : IsPolyTime fun s => check (unframeBits (firstFrame s)) (unframeBits (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hm
      (polyNatLt (polyConst []) k)) hj) ho) (polyCapacity w)
  apply polyFromRaw hv
  rintro ⟨a, b⟩
  change check (unframeBits (firstFrame (delimit (bitEncode a) ++ bitEncode b)))
    (unframeBits (afterFrame (delimit (bitEncode a) ++ bitEncode b))) = check a b
  simp [unframeBits_encode]

/-! ### The budget and capacity invariants -/

private theorem ordered_iff (a b : Bits) : ordered [] a b = true ↔
    decodeNat (hi a) ≤ decodeNat (lo b) := by simp [ordered]

private theorem budget_sound {n : ℕ} (r : Fin n → Bits) (a z : Bits)
    (ho : links ordered [] a (frames (List.ofFn r)) z = true)
    (hr : ∀ i, decodeNat (lo (r i)) + decodeNat (bill (r i)) = decodeNat (hi (r i)) ∧
      0 < decodeNat (bill (r i))) :
    decodeNat (hi a) + (∑ i, decodeNat (bill (r i))) ≤ decodeNat (lo z) ∧
    (∀ i, decodeNat (hi a) ≤ decodeNat (lo (r i))) ∧
    Function.Injective (fun i => decodeNat (lo (r i))) := by
  induction n generalizing a with
  | zero =>
    exact ⟨by simpa [ordered_iff] using ho, fun i => i.elim0,
      Function.injective_of_subsingleton _⟩
  | succ n ih =>
    rw [List.ofFn_succ, links_cons, ordered_iff] at ho
    obtain ⟨hs, hl, hinj⟩ := ih (fun i => r i.succ) (r 0) ho.2 (fun i => hr i.succ)
    have he := hr 0
    have ha := ho.1
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]; omega
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => have := hl i; omega
    · intro i j h
      dsimp only at h
      cases i using Fin.cases <;> cases j using Fin.cases with
      | zero => first | rfl | rename_i k; have := hl k; omega
      | succ j => first | exact congrArg Fin.succ (hinj h) | have := hl j; omega

-- Fill the budget from left to right. The row constructor need only handle slices
-- that fit in the budget, even when the encoded bound is exponentially large.
private theorem fill {n B : ℕ} (cost : Fin n → ℕ) (Q : Fin n → Bits → Prop) (a z : Bits)
    (h : decodeNat (hi a) + (∑ i, cost i) ≤ decodeNat (lo z))
    (mk : ∀ i v, v + cost i ≤ decodeNat (lo z) →
      ∃ b, Q i b ∧ decodeNat (lo b) = v ∧ decodeNat (hi b) = v + cost i ∧
        (delimit b).length ≤ B) :
    ∃ r : Fin n → Bits, (∀ i, Q i (r i)) ∧
      links ordered [] a (frames (List.ofFn r)) z = true ∧
      (frames (List.ofFn r)).length ≤ n * B := by
  induction n generalizing a with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_, by simp [frames]⟩
    simpa [ordered_iff] using h
  | succ n ih =>
    rw [Fin.sum_univ_succ] at h
    obtain ⟨b, hb, hlo, hhi, hlen⟩ := mk 0 (decodeNat (hi a)) (by omega)
    obtain ⟨s, hs, ho, hsize⟩ := ih (fun i => cost i.succ) (fun i => Q i.succ) b
      (by rw [hhi]; omega) (fun i => mk i.succ)
    refine ⟨Fin.cons b s, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hb
      | succ i => simpa using hs i
    · simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, links_cons, ordered_iff,
        hlo, le_refl, true_and] using ho
    · rw [Nat.succ_mul, List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, frames, List.map_cons, List.flatten_cons,
        List.length_append] at hsize ⊢
      exact (Nat.add_le_add hlen hsize).trans_eq (Nat.add_comm ..)

private theorem capacity_iff {n : ℕ} (r : Fin n → Bits) :
    capacity (frames (List.ofFn r)) = true ↔ ∀ i j k,
      separate (r i) (r j) = true ∨ separate (r i) (r k) = true ∨
        separate (r j) (r k) = true := by
  simp only [capacity, frames, allF, undelimitBlocks_flatten_delimit, firstFrame_delimit,
    afterFrame_delimit, List.all_eq_true, List.forall_mem_ofFn_iff, Bool.or_eq_true, or_assoc]

private theorem separate_iff (a b : Bits) : separate a b = true ↔
    decodeNat (lo a) = decodeNat (lo b) ∨ decodeNat (finish b) ≤ decodeNat (start a) ∨
      decodeNat (finish a) ≤ decodeNat (start b) := by simp [separate, or_assoc]

private theorem capacity_correct {i : Input} (r : Task i → Bits) (σ : Task i → ℕ)
    (hs : ∀ t, decodeNat (start (r t)) = σ t)
    (he : ∀ t, decodeNat (finish (r t)) = σ t + taskLength i t)
    (hp : ∀ t, 0 < taskLength i t)
    (hinj : Function.Injective fun t => decodeNat (lo (r t))) :
    capacity (frames (List.ofFn r)) = true ↔ ∀ u, (running i σ u).card ≤ 2 := by
  rw [capacity_iff]
  simp only [separate_iff, hinj.eq_iff, hs, he]
  constructor
  · intro h u
    by_contra! hc
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hc
    simp only [running, Finset.mem_filter] at ha hb hc
    have hsep := h a b c
    simp only [hab, hac, hbc, false_or] at hsep
    omega
  · intro h a b c
    by_contra! hn
    let u := max (σ a) (max (σ b) (σ c))
    apply (not_lt_of_ge (h u))
    have := hp a
    have := hp b
    have := hp c
    apply Finset.two_lt_card_iff.mpr
    refine ⟨a, b, c, ?_, ?_, ?_, hn.1.1, hn.2.1.1, hn.2.2.1⟩ <;>
      simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, u] <;> omega

/-! ### Reading an instance and its rows -/

-- Keep the actual payloads, not re-encodings: the natural-number decoder also
-- accepts noncanonical inputs.
private theorem read_jobs {i : Input} {x : Bits} (hx : bitDecode x = some i) :
    decodeNat (firstFrame x) = i.1 ∧ decodeNat (afterFrame (afterFrame x)) = i.2.2 ∧
    ∃ j : Task i → Bits, undelimitBlocks (firstFrame (afterFrame x)) = some (List.ofFn j) ∧
      ∀ t, decodeNat (firstFrame (j t)) = taskLength i t ∧
        decodeNat (afterFrame (j t)) = weight i t := by
  obtain ⟨hm, hr⟩ := decode_pair_fields hx
  obtain ⟨hj, hk⟩ := decode_pair_fields hr
  refine ⟨Option.some.inj hm, Option.some.inj hk, ?_⟩
  change (undelimitBlocks (firstFrame (afterFrame x))).bind (List.mapM bitDecode) = _ at hj
  obtain ⟨bs, hb, hbs⟩ := Option.bind_eq_some_iff.mp hj
  have h := List.mapM_eq_some_iff_forall₂.mp hbs
  refine ⟨fun t => bs.get (t.cast h.length_eq.symm), ?_, ?_⟩
  · rw [← List.ofFn_congr h.length_eq bs.get, List.ofFn_get, hb]
  · intro t
    have ht := h.get (i := t.val) (by rw [h.length_eq]; exact t.isLt) t.isLt
    obtain ⟨hl, hw⟩ := decode_pair_fields ht
    exact ⟨Option.some.inj hl, Option.some.inj hw⟩

private theorem rows_iff {n : ℕ} {u w : Bits} {j : Fin n → Bits}
    (hu : undelimitBlocks u = some (List.ofFn j)) :
    all2 jobOk [] u w = true ↔
      ∃ r : Fin n → Bits, w = frames (List.ofFn r) ∧ ∀ t, jobOk [] (j t) (r t) = true := by
  constructor
  · intro h
    unfold all2 at h
    rw [hu] at h
    cases hw : undelimitBlocks w with
    | none => simp [hw] at h
    | some bs =>
      simp only [hw, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      have hl : bs.length = n := h.1.symm.trans List.length_ofFn
      have hf : List.Forall₂ (fun a b => jobOk [] a b = true) (List.ofFn j) bs :=
        List.forall₂_iff_zip.mpr ⟨h.1, fun {_ _} hab => h.2 _ hab⟩
      refine ⟨fun t => bs.get (t.cast hl.symm), ?_, ?_⟩
      · rw [← List.ofFn_congr hl bs.get, List.ofFn_get]
        exact blocks_decode_sound hw
      · intro t
        have ht := hf.get (i := t.val) (by simp) (by rw [hl]; exact t.isLt)
        rw [List.get_ofFn] at ht
        exact ht
  · rintro ⟨r, rfl, hr⟩
    have hf : List.Forall₂ (fun a b => jobOk [] a b = true) (List.ofFn j) (List.ofFn r) := by
      apply List.forall₂_of_length_eq_of_get (by simp)
      intro t ht ht'
      simp only [List.get_ofFn]
      exact hr _
    simp only [all2, hu, frames, undelimitBlocks_flatten_delimit, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true]
    exact ⟨hf.length_eq, fun ⟨_, _⟩ hab => List.forall₂_zip hf hab⟩

private theorem job_sound {j r : Bits} (h : jobOk [] j r = true) :
    0 < decodeNat (firstFrame j) ∧ 0 < decodeNat (afterFrame j) ∧
    decodeNat (finish r) = decodeNat (start r) + decodeNat (firstFrame j) ∧
    decodeNat (bill r) = decodeNat (finish r) * decodeNat (afterFrame j) ∧
    decodeNat (lo r) + decodeNat (bill r) = decodeNat (hi r) ∧ 0 < decodeNat (bill r) := by
  simp only [jobOk, adds, Bool.and_eq_true, decide_eq_true_eq, show decodeNat [] = 0 from rfl,
    Nat.add_zero] at h
  obtain ⟨⟨⟨⟨hl, hw⟩, he⟩, hb⟩, ht⟩ := h
  have hp := product_sound ht
  rw [firstFrame_delimit, afterFrame_delimit] at hp
  refine ⟨hl, hw, he.symm, hp, hb, ?_⟩
  rw [hp, ← he]
  exact Nat.mul_pos (by omega) hw

private theorem sound {i : Input} {x w : Bits} (hx : bitDecode x = some i)
    (h : check x w = true) :
    WellFormed i ∧ SchedulingToMinimizeWeightedCompletionTimeFeasible i := by
  obtain ⟨hm, hk, j, hj, hjobs⟩ := read_jobs hx
  simp only [check, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    hm, hk, decode_encodeNat, show decodeNat [] = 0 from rfl, rows_iff hj] at h
  obtain ⟨⟨⟨⟨h₂, hK⟩, r, rfl, hr⟩, ho⟩, hc⟩ := h
  let σ (t : Task i) := decodeNat (start (r t))
  have hs (t : Task i) := job_sound (hr t)
  have hl (t : Task i) : 0 < taskLength i t := (hjobs t).1 ▸ (hs t).1
  have hw (t : Task i) : 0 < weight i t := (hjobs t).2 ▸ (hs t).2.1
  have he (t : Task i) : decodeNat (finish (r t)) = σ t + taskLength i t := by
    rw [(hs t).2.2.1, (hjobs t).1]
  obtain ⟨hb, _, hinj⟩ := budget_sound r _ _ ho (fun t => (hs t).2.2.2.2)
  refine ⟨⟨⟨by omega, ?_, hK⟩, h₂⟩, σ, ?_, ?_⟩
  · intro p hp
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨hl t, hw t⟩
  · rw [h₂]
    exact (capacity_correct r σ (fun _ => rfl) he hl hinj).mp hc
  · have hcost (t : Task i) : decodeNat (bill (r t)) = (σ t + taskLength i t) * weight i t := by
      rw [(hs t).2.2.2.1, he, (hjobs t).2]
    simpa only [lo, hi, firstFrame_nil, afterFrame_nil, show decodeNat [] = 0 from rfl,
      Nat.zero_add, firstFrame_delimit, hk, hcost, weightedCompletionTime] using hb

/-! ### Constructing a polynomially bounded certificate -/

-- Five binary numbers, followed by at most n intermediate pairs, all bounded by
-- the budget. Include the delimiter around the entire row in the bound.
private def rowBound (n : ℕ) := 2 * (10 * n + 5 + n * (6 * n + 3)) + 1

private theorem make_row (j : Bits) (s v K n : ℕ) (hn : K.size ≤ n)
    (hl : 0 < decodeNat (firstFrame j)) (hw : 0 < decodeNat (afterFrame j))
    (hb : v + (s + decodeNat (firstFrame j)) * decodeNat (afterFrame j) ≤ K) :
    ∃ r, (jobOk [] j r = true ∧ decodeNat (start r) = s) ∧ decodeNat (lo r) = v ∧
      decodeNat (hi r) = v + (s + decodeNat (firstFrame j)) * decodeNat (afterFrame j) ∧
      (delimit r).length ≤ rowBound n := by
  let c := s + decodeNat (firstFrame j)
  let p := c * decodeNat (afterFrame j)
  have hc : 0 < c := by unfold c; omega
  have hpk : p ≤ K := (Nat.le_add_left _ _).trans hb
  have hck : c ≤ K := (Nat.le_mul_of_pos_right c hw).trans hpk
  have hwk : decodeNat (afterFrame j) ≤ K := (Nat.le_mul_of_pos_left _ hc).trans hpk
  have hwsize := (Nat.size_le_size hwk).trans hn
  let a := delimit (afterFrame j) ++ encodeNat p
  obtain ⟨xs, ht, hlen⟩ := product_trace (encodeNat c) K n (a := a)
    (by simpa [a] using Nat.size_le.mp hwsize) (by simpa [a] using hwk)
    (by simp [a, p]) (by simpa [a] using hpk)
  let r := delimit (encodeNat v) ++ (delimit (encodeNat (v + p)) ++
    (delimit (encodeNat s) ++ (delimit (encodeNat c) ++ (delimit (encodeNat p) ++ xs))))
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · simp only [r, jobOk, lo, hi, start, finish, bill, steps, adds, firstFrame_delimit,
      afterFrame_delimit, decode_encodeNat, show decodeNat [] = 0 from rfl,
      Nat.add_zero, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hl, hw⟩, rfl⟩, trivial⟩, ht⟩, by trivial⟩
  · simp [lo, r]
  · simp [hi, r, p, c]
  · have hv := (Nat.size_le_size ((Nat.le_add_right _ _).trans hb)).trans hn
    have hh := (Nat.size_le_size hb).trans hn
    have hs := (Nat.size_le_size ((Nat.le_add_right _ _).trans hck)).trans hn
    have he := (Nat.size_le_size hck).trans hn
    have hp := (Nat.size_le_size hpk).trans hn
    have htrace := hlen.trans (Nat.mul_le_mul_left n (show 6 * K.size + 3 ≤ 6 * n + 3 by omega))
    change (v + p).size ≤ n at hh
    simp only [r, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat, rowBound]
    omega

private theorem complete {i : Input} {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : SchedulingToMinimizeWeightedCompletionTimeFeasible i) :
    ∃ w : Bits, w.length ≤ x.length * rowBound (x.length + 1) ∧ check x w = true := by
  obtain ⟨hm, hk, j, hj, hjobs⟩ := read_jobs hx
  obtain ⟨σ, hcap, hcost⟩ := hf
  have hn : i.2.2.size ≤ x.length + 1 := by
    have h := length_normalizeNat_le (afterFrame (afterFrame x))
    rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat, hk] at h
    exact h.trans (Nat.add_le_add_right ((length_afterFrame_le _).trans (length_afterFrame_le x)) _)
  have hp (t : Task i) : 0 < taskLength i t ∧ 0 < weight i t :=
    hw.1.2.1 _ (List.get_mem _ t)
  let z := delimit (afterFrame (afterFrame x)) ++ []
  have hz : decodeNat (lo z) = i.2.2 := by simp only [lo, z, firstFrame_delimit, hk]
  let cost (t : Task i) := (σ t + taskLength i t) * weight i t
  let Q (t : Task i) (b : Bits) := jobOk [] (j t) b = true ∧ decodeNat (start b) = σ t
  have hsum : decodeNat (hi []) + (∑ t, cost t) ≤ decodeNat (lo z) := by
    rw [hz, show decodeNat (hi []) = 0 from rfl, Nat.zero_add]
    exact hcost
  obtain ⟨r, hr, ho, hlen⟩ := fill (B := rowBound (x.length + 1)) cost Q [] z hsum (by
    intro t v hv
    rw [hz] at hv
    have hl := (hjobs t).1
    have hwt := (hjobs t).2
    unfold cost at hv ⊢
    rw [← hl, ← hwt] at hv ⊢
    exact make_row (j t) (σ t) v i.2.2 _ hn (hl.symm ▸ (hp t).1) (hwt.symm ▸ (hp t).2) hv)
  have hs (t : Task i) := job_sound (hr t).1
  have he (t : Task i) : decodeNat (finish (r t)) = σ t + taskLength i t := by
    rw [(hs t).2.2.1, (hr t).2, (hjobs t).1]
  have hinj := (budget_sound r [] z ho (fun t => (hs t).2.2.2.2)).2.2
  have hc := (capacity_correct r σ (fun t => (hr t).2) he (fun t => (hp t).1) hinj).mpr
    (by rw [hw.2] at hcap; exact hcap)
  refine ⟨frames (List.ofFn r), hlen.trans (Nat.mul_le_mul_right _
    (decoded_middle_list_length_le hx)), ?_⟩
  simp only [check, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    hm, hk, decode_encodeNat, show decodeNat [] = 0 from rfl]
  exact ⟨⟨⟨⟨hw.2, hw.1.2.2⟩, (rows_iff hj).mpr ⟨r, rfl, fun t => (hr t).1⟩⟩, ho⟩, hc⟩

open Polynomial in
/-- **TWO-PROCESSOR SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorWeightedCompletionTime_mem_NP :
    twoProcessorWeightedCompletionTimeDec ∈ Cslib.Complexity.NP := by
  let n : Polynomial ℕ := X + C 1
  refine ⟨X * (C 2 * (C 10 * n + C 5 + n * (C 6 * n + C 3)) + C 1), _, polyCheck, ?_⟩
  intro x
  simp only [twoProcessorWeightedCompletionTimeDec, n, eval_mul, eval_add, eval_X, eval_C]
  cases hx : bitDecode (α := Input) x with
  | none => simp [check, hx]
  | some i =>
    simp only [decide_eq_true_eq]
    exact ⟨fun h => complete hx h.1 h.2, fun ⟨_, _, h⟩ => sound hx h⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorWeightedCompletionTime
