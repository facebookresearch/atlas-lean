/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolyTimeKit.RawFrames
public import CSLibExt.Complexity.NPComplete.IntegralFlowBundlesUnitCapacitiesDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameChains
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unit-capacity integral flow with two-arc bundles belongs to NP

`integralFlowBundlesUnitCapacities_mem_NP` uses a certificate listing the arcs carrying one unit
of flow, together with a unary count of the net inflow at the sink. The verifier checks balance
at endpoints of the listed arcs. Isolated vertices contribute zero, even when the binary vertex
count is large.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundlesUnitCapacities

open IntegralFlowBundles (IntegralFlowBundlesInstance IntegralFlowBundlesFeasible bundleFlow)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolyTimeKit (polyAnd polyOr frameCount polyFlatMapFrames flatMapFrames_eq)
open Cslib.Complexity.PolynomialEncoding.FrameChains (bitEncode_replicate_zero)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.PolyTime renaming decodeNat_of_decode → nat_decoded
open scoped BigOperators

section Helpers

abbrev Bits := List Bool
abbrev Arc := ℕ × ℕ
abbrev Certificate := List Arc × List ℕ

theorem polyFirst {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime fun s => firstFrame (f s) := h.comp polyFirstFrame

theorem polyAfter {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime fun s => afterFrame (f s) := h.comp polyAfterFrame

def countFrames (P : Bits → Bits → Bool) (c xs : Bits) : Bits :=
  (List.range (frameCount xs)).flatMap fun i =>
    if P c (frameAt (encodeNat i) xs) then [false] else []

theorem polyCountFrames {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {c xs : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime xs) :
    IsPolyTime fun s => countFrames P (c s) (xs s) :=
  polyFlatMapFrames (F := fun d p => if P d p then [false] else []) hc hx
    (polyIte hP (polyConst [false]) (polyConst []))

theorem countFrames_decode {α : Type} [BitstringEncoding α]
    {P : Bits → Bits → Bool} {c xs : Bits} {as : List α} {Q : α → Bool}
    (hx : bitDecode xs = some as) (hP : ∀ p a, bitDecode p = some a → P c p = Q a) :
    countFrames P c xs = List.replicate (as.countP Q) false := by
  unfold countFrames
  rw [flatMapFrames_eq hx (c := c) (F := fun d p => if P d p then [false] else [])
    (G := fun a => if Q a then [false] else []) (fun p a hp => by rw [hP p a hp])]
  clear hx
  induction as with
  | nil => rfl
  | cons a as ih => cases h : Q a <;> simp [h, ih, List.replicate_succ]

def lengthEq (xs ys : Bits) : Bool :=
  all2 (fun _ _ _ => true) [] xs ys

theorem polyLengthEq {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => lengthEq (f s) (g s) :=
  polyAll2 (polyHead (polyConst [true])) (polyConst []) hf hg

private theorem decode_zero_append {w : Bits} {l : List ℕ} (h : bitDecode w = some l) (k : ℕ) :
    bitDecode (List.replicate k false ++ w) = some (List.replicate k 0 ++ l) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    change bitDecode (α := List ℕ) (delimit [] ++ (List.replicate k false ++ w)) = _
    rw [decode_list_delimit, ih]
    rfl

theorem lengthEq_zero_append {w : Bits} {l : List ℕ} (h : bitDecode w = some l)
    (k j : ℕ) :
    lengthEq (List.replicate k false) (List.replicate j false ++ w) =
      decide (k = j + l.length) := by
  rw [← bitEncode_replicate_zero k]
  rw [lengthEq, all2_decode (bitDecode_bitEncode _) (decode_zero_append h j)
    (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
  simp

theorem lengthEq_zero (k j : ℕ) :
    lengthEq (List.replicate k false) (List.replicate j false) = decide (k = j) := by
  simpa using lengthEq_zero_append (w := []) (l := []) rfl k j

def arcEq (a b : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))

private theorem arcEq_decode {a b : Bits} {u v : Arc}
    (ha : bitDecode a = some u) (hb : bitDecode b = some v) :
    arcEq a b = decide (u = v) := by
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp [arcEq, nat_decoded ha₁, nat_decoded ha₂, nat_decoded hb₁, nat_decoded hb₂, Bool.decide_and]

def arcIn (A a : Bits) : Bool := anyF arcEq a A

theorem arcIn_decode {A a : Bits} {L : List Arc} {e : Arc}
    (hA : bitDecode A = some L) (ha : bitDecode a = some e) :
    arcIn A a = decide (e ∈ L) := by
  rw [arcIn, anyF_decode hA (fun _ _ hb => arcEq_decode ha hb)]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

def onceRaw (A a : Bits) : Bool := lengthEq (countFrames arcEq a A) [false]

theorem onceRaw_decode {A a : Bits} {L : List Arc} {e : Arc}
    (hA : bitDecode A = some L) (ha : bitDecode a = some e) :
    onceRaw A a = decide (L.count e = 1) := by
  rw [onceRaw, countFrames_decode hA (fun _ _ hb => arcEq_decode ha hb)]
  have hcount : L.countP (fun b => decide (e = b)) = L.count e := by
    rw [List.count_eq_countP]
    congr 1
    funext b
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    exact ⟨Eq.symm, Eq.symm⟩
  rw [hcount]
  exact lengthEq_zero (L.count e) 1

def endpointEq (incoming : Bool) (v a : Bits) : Bool :=
  decide (decodeNat v = decodeNat (if incoming then afterFrame a else firstFrame a))

def balancedRaw (c v : Bits) : Bool :=
  let F := afterFrame (afterFrame c)
  decide (decodeNat v = decodeNat (firstFrame c)) ||
    decide (decodeNat v = decodeNat (firstFrame (afterFrame c))) ||
    lengthEq (countFrames (endpointEq true) v F) (countFrames (endpointEq false) v F)

def tailFrames (k : ℕ) (x : Bits) : Bits := afterFrame^[k] x

private theorem polyArcEq : IsPolyTime fun s => arcEq (firstFrame s) (afterFrame s) :=
  polyAnd (polyNatEq (polyFirst polyFirstFrame) (polyFirst polyAfterFrame))
    (polyNatEq (polyAfter polyFirstFrame) (polyAfter polyAfterFrame))

theorem polyArcIn {A a : Bits → Bits} (hA : IsPolyTime A) (ha : IsPolyTime a) :
    IsPolyTime fun s => arcIn (A s) (a s) := polyAnyF polyArcEq ha hA

theorem polyOnce {A a : Bits → Bits} (hA : IsPolyTime A) (ha : IsPolyTime a) :
    IsPolyTime fun s => onceRaw (A s) (a s) :=
  polyLengthEq (polyCountFrames polyArcEq ha hA) (polyConst [false])

theorem polyEndpoint (incoming : Bool) :
    IsPolyTime fun s => endpointEq incoming (firstFrame s) (afterFrame s) := by
  cases incoming
  · exact polyNatEq polyFirstFrame (polyFirst polyAfterFrame)
  · exact polyNatEq polyFirstFrame (polyAfter polyAfterFrame)

theorem polyBalanced {c v : Bits → Bits} (hc : IsPolyTime c) (hv : IsPolyTime v) :
    IsPolyTime fun s => balancedRaw (c s) (v s) :=
  polyOr (polyOr (polyNatEq hv (polyFirst hc)) (polyNatEq hv (polyFirst (polyAfter hc))))
    (polyLengthEq (polyCountFrames (polyEndpoint true) hv (polyAfter (polyAfter hc)))
      (polyCountFrames (polyEndpoint false) hv (polyAfter (polyAfter hc))))

def inCount (F : List Arc) (v : ℕ) : ℕ := F.countP fun a => decide (v = a.2)

def outCount (F : List Arc) (v : ℕ) : ℕ := F.countP fun a => decide (v = a.1)

private def bundleCount (F I : List Arc) : ℕ := F.countP fun a => decide (a ∈ I)

abbrev Balanced (F : List Arc) (s t v : ℕ) : Prop :=
  v = s ∨ v = t ∨ inCount F v = outCount F v

private def SparseFlow (i : IntegralFlowBundlesInstance) (F : List Arc) (k : ℕ) : Prop :=
  F ⊆ i.2.1 ∧ F.Nodup ∧ (∀ b ∈ i.2.2.2.2.1, bundleCount F b.1 ≤ 1) ∧
    (∀ a ∈ i.2.1, Balanced F i.2.2.1 i.2.2.2.1 a.1 ∧
      Balanced F i.2.2.1 i.2.2.2.1 a.2) ∧
    inCount F i.2.2.2.1 = outCount F i.2.2.2.1 + k ∧ i.2.2.2.2.2 ≤ k

theorem inCount_decode {F v : Bits} {arcs : List Arc} {n : ℕ}
    (hF : bitDecode F = some arcs) (hv : bitDecode v = some n) :
    countFrames (endpointEq true) v F = List.replicate (inCount arcs n) false := by
  apply countFrames_decode hF
  intro p a hp
  obtain ⟨u, w⟩ := a
  simp [endpointEq, nat_decoded hv, nat_decoded (decode_pair_fields hp).2]

theorem outCount_decode {F v : Bits} {arcs : List Arc} {n : ℕ}
    (hF : bitDecode F = some arcs) (hv : bitDecode v = some n) :
    countFrames (endpointEq false) v F = List.replicate (outCount arcs n) false := by
  apply countFrames_decode hF
  intro p a hp
  obtain ⟨u, w⟩ := a
  simp [endpointEq, nat_decoded hv, nat_decoded (decode_pair_fields hp).1]

theorem balancedRaw_decode {S T F p : Bits} {s t v : ℕ} {flow : List Arc}
    (hs : bitDecode S = some s) (ht : bitDecode T = some t) (hf : bitDecode F = some flow)
    (hp : bitDecode p = some v) :
    balancedRaw (delimit S ++ (delimit T ++ F)) p = decide (Balanced flow s t v) := by
  simp only [balancedRaw, firstFrame_delimit, afterFrame_delimit, nat_decoded hp,
    nat_decoded hs, nat_decoded ht, inCount_decode hf hp, outCount_decode hf hp, lengthEq_zero]
  exact Bool.or_assoc _ _ _

theorem frameLt_net_decode {R K : Bits} {r : ℕ} {net : List ℕ}
    (hr : bitDecode R = some r) (hk : bitDecode K = some net) :
    frameLt R (false :: K) = decide (r ≤ net.length) := by
  change frameLt R (List.replicate 1 false ++ K) = _
  rw [frameLt_decode (decode_zero_append hk 1), nat_decoded hr]
  simp

def indicator {n : ℕ} (F : List Arc) (u v : Fin n) : ℕ :=
  if (u.val, v.val) ∈ F then 1 else 0

private theorem sum_eq_count {α : Type} [Fintype α] (e : α ↪ Arc)
    {F : List Arc} (hF : F.Nodup) (P : Arc → Bool)
    (hP : ∀ a ∈ F, P a = true → ∃ u, e u = a) :
    (∑ u, if e u ∈ F ∧ P (e u) = true then 1 else 0 : ℕ) = F.countP P := by
  classical
  rw [← Finset.sum_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hF.filter P)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Finset.card_bij (fun u _ => e u) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro u hu
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter]
      using hu
  · intro a ha
    have hm := List.mem_filter.mp (List.mem_toFinset.mp ha)
    obtain ⟨u, rfl⟩ := hP a hm.1 hm.2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩

theorem inCount_eq_sum {n : ℕ} {F : List Arc} (hF : F.Nodup)
    (hrange : ∀ a ∈ F, a.1 < n ∧ a.2 < n) (v : Fin n) :
    (∑ u, indicator F u v) = inCount F v.val := by
  let e : Fin n ↪ Arc := ⟨fun u => (u.val, v.val), fun _ _ h => Fin.ext (congrArg Prod.fst h)⟩
  refine Eq.trans ?_ (sum_eq_count e hF _ ?_)
  · apply Finset.sum_congr rfl
    intro u _
    change (if (u.val, v.val) ∈ F then (1 : ℕ) else 0) =
      (if (u.val, v.val) ∈ F ∧ decide (v.val = v.val) = true then 1 else 0)
    simp
  · rintro ⟨u, w⟩ ha he
    have hv : v.val = w := of_decide_eq_true he
    exact ⟨⟨u, (hrange _ ha).1⟩, Prod.ext rfl hv⟩

theorem outCount_eq_sum {n : ℕ} {F : List Arc} (hF : F.Nodup)
    (hrange : ∀ a ∈ F, a.1 < n ∧ a.2 < n) (v : Fin n) :
    (∑ u, indicator F v u) = outCount F v.val := by
  let e : Fin n ↪ Arc := ⟨fun u => (v.val, u.val), fun _ _ h => Fin.ext (congrArg Prod.snd h)⟩
  refine Eq.trans ?_ (sum_eq_count e hF _ ?_)
  · apply Finset.sum_congr rfl
    intro u _
    change (if (v.val, u.val) ∈ F then (1 : ℕ) else 0) =
      (if (v.val, u.val) ∈ F ∧ decide (v.val = v.val) = true then 1 else 0)
    simp
  · rintro ⟨u, w⟩ ha he
    have hv : v.val = u := of_decide_eq_true he
    exact ⟨⟨w, (hrange _ ha).2⟩, Prod.ext hv rfl⟩

private theorem bundleCount_eq_sum {n : ℕ} {F : List Arc} (hF : F.Nodup)
    (hrange : ∀ a ∈ F, a.1 < n ∧ a.2 < n) (I : List Arc) :
    bundleFlow I (indicator (n := n) F) = bundleCount F I := by
  let e : Fin n × Fin n ↪ Arc :=
    ⟨fun a => (a.1.val, a.2.val), fun _ _ h =>
      Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  unfold bundleFlow bundleCount
  rw [Finset.sum_filter]
  refine Eq.trans ?_ (sum_eq_count e hF (fun a => decide (a ∈ I)) ?_)
  · apply Finset.sum_congr rfl
    intro a _
    change (if e a ∈ I then (if e a ∈ F then 1 else 0) else 0) = _
    by_cases hi : e a ∈ I <;> simp [hi]
  · rintro ⟨u, v⟩ ha -
    obtain ⟨hu, hv⟩ := hrange (u, v) ha
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩

private theorem sparse_sound {i : IntegralFlowBundlesInstance} {F : List Arc} {k : ℕ}
    (hw : WellFormed i) (h : SparseFlow i F k) : IntegralFlowBundlesFeasible i := by
  obtain ⟨hsub, hnodup, hcap, hbal, hnet, hreq⟩ := h
  have hrange a (ha : a ∈ F) : a.1 < i.1 ∧ a.2 < i.1 :=
    ⟨(hw.1.1.2 a (hsub ha)).1, (hw.1.1.2 a (hsub ha)).2.1⟩
  let hs := hw.1.2.1
  let ht := hw.1.2.2.1
  refine ⟨hs, ht, indicator F, ?_, ?_, ?_, ?_⟩
  · intro u v hnot
    exact ite_eq_right (fun hmem => hnot (hsub hmem))
  · intro b hb
    rw [(hw.2 b hb).1, bundleCount_eq_sum hnodup hrange]
    exact hcap b hb
  · intro v hvs hvt
    rw [inCount_eq_sum hnodup hrange, outCount_eq_sum hnodup hrange]
    have hv₁ : v.val ≠ i.2.2.1 := fun h => hvs (Fin.ext h)
    have hv₂ : v.val ≠ i.2.2.2.1 := fun h => hvt (Fin.ext h)
    have fromBalance : Balanced F i.2.2.1 i.2.2.2.1 v.val →
        inCount F v.val = outCount F v.val := by
      rintro (he | he | he)
      · exact (hv₁ he).elim
      · exact (hv₂ he).elim
      · exact he
    by_cases hEnd : ∃ a ∈ i.2.1, v.val = a.1 ∨ v.val = a.2
    · obtain ⟨a, ha, he | he⟩ := hEnd
      · exact fromBalance (he ▸ (hbal a ha).1)
      · exact fromBalance (he ▸ (hbal a ha).2)
    · have hn₁ : inCount F v.val = 0 :=
        List.countP_eq_zero.mpr fun a ha he => hEnd ⟨a, hsub ha, Or.inr (of_decide_eq_true he)⟩
      have hn₂ : outCount F v.val = 0 :=
        List.countP_eq_zero.mpr fun a ha he => hEnd ⟨a, hsub ha, Or.inl (of_decide_eq_true he)⟩
      rw [hn₁, hn₂]
  · rw [← Nat.cast_sum, ← Nat.cast_sum, inCount_eq_sum hnodup hrange,
      outCount_eq_sum hnodup hrange]
    change (i.2.2.2.2.2 : ℤ) ≤ (inCount F i.2.2.2.1 : ℤ) - (outCount F i.2.2.2.1 : ℤ)
    omega

private theorem sparse_complete {i : IntegralFlowBundlesInstance}
    (hw : WellFormed i) (h : IntegralFlowBundlesFeasible i) :
    ∃ F k, SparseFlow i F k ∧ F.Sublist i.2.1 ∧ k ≤ F.length := by
  classical
  obtain ⟨hs, ht, f, hf, hcap, hbal, hnet⟩ := h
  have hbinary (u v : Fin i.1) : f u v ≤ 1 := by
    by_cases ha : (u.val, v.val) ∈ i.2.1
    · obtain ⟨b, hb, hab⟩ := hw.1.2.2.2.2.1 _ ha
      have he : (u, v) ∈ Finset.univ.filter
          (fun e : Fin i.1 × Fin i.1 => (e.1.val, e.2.val) ∈ b.1) := by simp [hab]
      have hl : f u v ≤ bundleFlow b.1 f :=
        Finset.single_le_sum (f := fun e : Fin i.1 × Fin i.1 => f e.1 e.2)
          (fun _ _ => Nat.zero_le _) he
      exact hl.trans ((hcap b hb).trans_eq (hw.2 b hb).1)
    · simp [hf u v ha]
  let P (a : Arc) : Bool :=
    if h : a.1 < i.1 ∧ a.2 < i.1 then
      decide (f ⟨a.1, h.1⟩ ⟨a.2, h.2⟩ = 1)
    else false
  let F := i.2.1.filter P
  have hsub : F ⊆ i.2.1 := List.filter_sublist.subset
  have hnodup : F.Nodup := hw.1.1.1.filter P
  have hrange a (ha : a ∈ F) : a.1 < i.1 ∧ a.2 < i.1 :=
    ⟨(hw.1.1.2 a (hsub ha)).1, (hw.1.1.2 a (hsub ha)).2.1⟩
  have heq : f = indicator F := by
    funext u v
    have hu : u.val < i.1 ∧ v.val < i.1 := ⟨u.isLt, v.isLt⟩
    have hb := hbinary u v
    by_cases ha : (u.val, v.val) ∈ i.2.1
    · have hmem : (u.val, v.val) ∈ F ↔ f u v = 1 := by
        simp only [F, List.mem_filter, ha, true_and, P, dite_eq_left hu, decide_eq_true_eq]
      rw [indicator]
      by_cases h₁ : f u v = 1
      · rw [ite_eq_left (hmem.mpr h₁), h₁]
      · rw [ite_eq_right (fun h => h₁ (hmem.mp h))]
        omega
    · simp [indicator, F, ha, hf u v ha]
  rw [heq] at hcap hbal hnet
  have hbal' (v : Fin i.1) : Balanced F i.2.2.1 i.2.2.2.1 v.val := by
    by_cases hv₁ : v.val = i.2.2.1
    · exact Or.inl hv₁
    by_cases hv₂ : v.val = i.2.2.2.1
    · exact Or.inr (Or.inl hv₂)
    · exact Or.inr (Or.inr (by
        rw [← inCount_eq_sum hnodup hrange v, ← outCount_eq_sum hnodup hrange v]
        exact hbal v (fun h => hv₁ (congrArg Fin.val h)) (fun h => hv₂ (congrArg Fin.val h))))
  rw [← Nat.cast_sum, ← Nat.cast_sum, inCount_eq_sum hnodup hrange,
    outCount_eq_sum hnodup hrange] at hnet
  let k := inCount F i.2.2.2.1 - outCount F i.2.2.2.1
  have hnet' : (i.2.2.2.2.2 : ℤ) ≤ (inCount F i.2.2.2.1 : ℤ) - (outCount F i.2.2.2.1 : ℤ) :=
    hnet
  have hcount : inCount F i.2.2.2.1 ≤ F.length := List.countP_le_length
  refine ⟨F, k, ⟨hsub, hnodup, ?_, ?_, ?_, ?_⟩, List.filter_sublist, ?_⟩
  · intro b hb
    rw [← bundleCount_eq_sum hnodup hrange, ← (hw.2 b hb).1]
    exact hcap b hb
  · intro a ha
    have hr := hw.1.1.2 a ha
    exact ⟨hbal' ⟨a.1, hr.1⟩, hbal' ⟨a.2, hr.2.1⟩⟩
  · dsimp [k]
    omega
  · dsimp [k]
    omega
  · dsimp [k]
    omega

theorem length_arcList (F : List Arc) (m : ℕ)
    (hm : ∀ a ∈ F, a.1.size ≤ m ∧ a.2.size ≤ m) :
    (bitEncode F).length ≤ F.length * (6 * m + 3) := by
  induction F with
  | nil =>
    change 0 ≤ 0 * (6 * m + 3)
    exact Nat.zero_le _
  | cons a F ih =>
    have ha := hm a (by simp)
    have hF := ih (fun b hb => hm b (by simp [hb]))
    change (delimit (bitEncode a) ++ bitEncode F).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private def check (z : IntegralFlowBundlesInstance × Certificate) : Bool :=
  @decide (WellFormed z.1 ∧ SparseFlow z.1 z.2.1 z.2.2.length) (by
    unfold WellFormed IntegralFlowBundles.WellFormed SparseFlow
    infer_instance)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  unfold check WellFormed IntegralFlowBundles.WellFormed SparseFlow Balanced inCount outCount
    bundleCount
  simp only [List.subset_def, ← List.dedup_eq_self, List.card_toFinset,
    List.countP_eq_length_filter, ne_eq, decide_not, Bool.decide_and, Bool.decide_or,
    List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

end Helpers

open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_sublist
  length_le_length_bitEncode)

/-- **INTEGRAL FLOW WITH BUNDLES with unit capacities and two-arc bundles belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem integralFlowBundlesUnitCapacities_mem_NP :
    integralFlowBundlesUnitCapacitiesDec ∈ Cslib.Complexity.NP
    := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hcInst : PolyCanonical IntegralFlowBundlesInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc polyCanonical_nat))
          polyCanonical_nat))))
  have hdInst : PolyDecodable IntegralFlowBundlesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd polyDecodable_nat))
          polyDecodable_nat))))
  refine mem_NP_of_polyRaw hcInst hdInst
    (polyCanonical_prod hc (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod hd (polyDecodable_list polyDecodable_nat))
    (P := fun i => WellFormed i ∧ IntegralFlowBundlesFeasible i) ?_ polyCheck ?_
    (Polynomial.C 2 * Polynomial.X) ?_
  · intro x
    cases hi : bitDecode (α := IntegralFlowBundlesInstance) x <;>
      simp [integralFlowBundlesUnitCapacitiesDec, hi]
  · intro i c h
    simp only [check, decide_eq_true_eq] at h
    exact ⟨h.1, sparse_sound h.1 h.2⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨F, k, hs, hF, hk⟩ := sparse_complete hw hf
    refine ⟨(F, List.replicate k 0), ?_, ?_⟩
    · simpa only [check, decide_eq_true_eq, List.length_replicate] using And.intro hw hs
    · have hlen := length_bitEncode_sublist hF
      have hnet := hk.trans (length_le_length_bitEncode F)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, length_bitEncode_prod,
        bitEncode_replicate_zero, List.length_replicate]
      omega

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundlesUnitCapacities
