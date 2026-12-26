/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ChainOfFn

/-!
# Membership in NP for the unit-time multiprocessor-task job shop on two processors

The certificate decorates each task of the input with its start time. Lockstep scans check
that erasing the times recovers the input jobs, including repeated jobs and repeated processors.
Within a job the times must increase strictly. Between jobs every pair of simultaneous tasks
must have disjoint processor lists. Both checks use `pairs`, which removes the first frame
only if it passes the comparison with every later frame. It never enumerates time slots.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open UnitMultiPurposeJobShopMakespan (UnitMultiPurposeJobShopInstance Operation eligible
  IsMPMInstance)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Entry := ℕ × List ℕ
private abbrev Row := List Entry
private abbrev Certificate := List Row

/-! ### Scanning ordered pairs of positions -/

private def pairStep (P : Bits → Bits → Bool) (w : Bits) : Bits :=
  if allF P (firstFrame w) (afterFrame w) then afterFrame w else w

private def pairs (P : Bits → Bits → Bool) (w : Bits) : Bool :=
  ((pairStep P)^[(bitEncode w).length + 1] w).isEmpty

private theorem polyPairs {P : Bits → Bits → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) : IsPolyTime (pairs P) := by
  have hid : IsPolyTime fun s : Bits => s := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hs : IsPolyTime (pairStep P) :=
    polyIte (polyAllF hP polyFirstFrame polyAfterFrame) polyAfterFrame hid
  refine (IsPolyTime.iterate hs 0 ?_).comp polyIsEmpty
  intro w
  rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
  apply Nat.mul_le_mul_left
  unfold pairStep
  split
  · exact length_afterFrame_le w
  · exact le_rfl

private theorem all_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c w : Bits} {l : List α} (hw : bitDecode w = some l) (Q : α → Prop)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c w = true ↔ ∀ a ∈ l, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hw (fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h b a hb])]
  simp

private theorem pairs_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {w : Bits} {l : List α} (hw : bitDecode w = some l) (R : α → α → Prop)
    (h : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → (P x y = true ↔ R a b)) :
    pairs P w = true ↔ l.Pairwise R := by
  have hn := decoded_list_length_le hw
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some l at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  rw [blocks_decode_sound hb] at hn ⊢
  unfold pairs
  generalize hk : (bitEncode (bs.map delimit).flatten).length + 1 = k
  rw [length_bitEncode_bits] at hk
  have hlen : l.length ≤ k := by omega
  clear hn hk hb hw
  rw [List.mapM_eq_some_iff_forall₂] at hm
  induction hm generalizing k with
  | nil =>
    have hf : pairStep P [] = [] := by unfold pairStep; split <;> rfl
    simp [Function.iterate_fixed hf]
  | @cons x a bs as hx has ih =>
    have ht : bitDecode (bs.map delimit).flatten = some as := by
      change (undelimitBlocks _).bind (List.mapM bitDecode) = some as
      rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂]
      exact has
    have hr := all_iff (P := P) (c := x) ht (R a) (fun y b hy => h x y a b hx hy)
    simp only [List.map_cons, List.flatten_cons, List.pairwise_cons]
    by_cases hp : allF P x (bs.map delimit).flatten = true
    · cases k with
      | zero => simp at hlen
      | succ k =>
        have hstep : pairStep P (delimit x ++ (bs.map delimit).flatten) =
            (bs.map delimit).flatten := by simp [pairStep, hp]
        rw [Function.iterate_succ_apply, hstep]
        exact (ih k (by simpa using hlen)).trans (and_iff_right (hr.mp hp)).symm
    · have hf : pairStep P (delimit x ++ (bs.map delimit).flatten) =
          delimit x ++ (bs.map delimit).flatten := by simp [pairStep, hp]
      rw [Function.iterate_fixed hf, ← hr]
      have hne : delimit x ≠ [] := by
        rw [Ne, List.eq_nil_iff_length_eq_zero, length_delimit]
        omega
      simp [hne, hp]

/-! ### Relating a decorated list of jobs to a schedule -/

private def certificate (i : UnitMultiPurposeJobShopInstance) (σ : Operation i → ℕ) : Certificate :=
  List.ofFn fun j => List.ofFn fun k => (σ ⟨j, k⟩, eligible i ⟨j, k⟩)

private theorem erase_iff (i : UnitMultiPurposeJobShopInstance) (C : Certificate) :
    C.map (List.map Prod.snd) = i.2.1 ↔ ∃ σ, C = certificate i σ := by
  constructor
  · obtain ⟨m, jobs, K⟩ := i
    change C.map (List.map Prod.snd) = jobs → _
    rintro rfl
    refine ⟨fun t => (((C.getD t.1.val []).getD t.2.val (0, [])).1), ?_⟩
    apply List.ext_getElem (by simp [certificate])
    intro j hj hj'
    simp only [certificate, List.getElem_ofFn]
    apply List.ext_getElem (by simp [List.get_eq_getElem])
    intro k hk hk'
    simp [eligible, List.get_eq_getElem, hj]
  · rintro ⟨σ, rfl⟩
    simp only [certificate, List.map_ofFn, Function.comp_def, eligible, List.ofFn_get]

private def Fits (K : ℕ) (C : Certificate) : Prop :=
  (∀ r ∈ C, (∀ e ∈ r, e.1 < K) ∧ r.Pairwise (fun a b => a.1 < b.1)) ∧
    C.Pairwise fun r s => ∀ a ∈ r, ∀ b ∈ s, ∀ M ∈ a.2, ∀ N ∈ b.2, M = N → a.1 ≠ b.1

private theorem fits_iff (i : UnitMultiPurposeJobShopInstance) (σ : Operation i → ℕ) :
    Fits i.2.2 (certificate i σ) ↔ IsUnitMPTSchedule i σ ∧
      ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
        σ ⟨j, k⟩ + 1 ≤ i.2.2 := by
  simp only [Fits, certificate, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
  constructor
  · rintro ⟨hrow, hcross⟩
    refine ⟨⟨?_, fun j k k' hk => (hrow j).2 (show k < k' by rw [Fin.lt_def, hk]; omega)⟩,
      fun j k _ => (hrow j).1 k⟩
    rintro ⟨j, k⟩ ⟨j', k'⟩ hne ⟨M, hm, hm'⟩
    rcases lt_trichotomy j j' with hj | rfl | hj
    · exact hcross hj k k' M hm M hm' rfl
    · exact fun he => hne (by rw [show k = k' from
        (show StrictMono (fun l => σ ⟨j, l⟩) from (hrow j).2).injective he])
    · exact Ne.symm (hcross hj k' k M hm' M hm rfl)
  · rintro ⟨⟨hdis, hstep⟩, hlast⟩
    constructor
    · intro j
      have hs : StrictMono (fun k => σ ⟨j, k⟩) := by
        apply List.pairwise_ofFn (R := (· < ·)) (f := fun k => σ ⟨j, k⟩) |>.mp
        rw [← List.isChain_iff_pairwise, List.isChain_ofFn]
        exact fun k hk => hstep j _ _ rfl
      refine ⟨fun k => ?_, hs⟩
      have hk := k.isLt
      let z : Fin (i.2.1.get j).length := ⟨(i.2.1.get j).length - 1, by omega⟩
      have hkz : k ≤ z := Nat.le_sub_one_of_lt hk
      exact lt_of_le_of_lt (hs.monotone hkz) (hlast j z (Nat.sub_add_cancel (by omega)))
    · intro j j' hj k k' M hm N hn he
      subst N
      exact hdis ⟨j, k⟩ ⟨j', k'⟩ (fun h => hj.ne (congrArg Sigma.fst h)) ⟨M, hm, hn⟩

/-! ### The raw verifier and its meaning on decoded data -/

private def machineOK (m p : Bits) : Bool :=
  decide (decodeNat [] < decodeNat p) && !decide (decodeNat m < decodeNat p)

private def taskOK (m t : Bits) : Bool := frameLt [] t && allF machineOK m t

private def jobOK (m j : Bits) : Bool := frameLt [] j && allF taskOK m j

private def sameMachine (_ p q : Bits) : Bool := decide (decodeNat p = decodeNat q)

private def sameTask (_ e t : Bits) : Bool := all2 sameMachine [] (afterFrame e) t

private def sameJob (_ r j : Bits) : Bool := all2 sameTask [] r j

private def earlier (a b : Bits) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat (firstFrame b))

private def beforeBound (K a : Bits) : Bool := decide (decodeNat (firstFrame a) < decodeNat K)

private def rowOK (K r : Bits) : Bool := allF beforeBound K r && pairs earlier r

private def distinct (p q : Bits) : Bool := !decide (decodeNat p = decodeNat q)

private def avoids (qs p : Bits) : Bool := allF distinct p qs

private def compatible (a b : Bits) : Bool :=
  !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
    allF avoids (afterFrame b) (afterFrame a)

private def fitsRow (s a : Bits) : Bool := allF compatible a s

private def compatibleRows (r s : Bits) : Bool := allF fitsRow s r

private def check (x w : Bits) : Bool :=
  let jobs := firstFrame (afterFrame x)
  (decide (decodeNat (firstFrame x) = decodeNat (bitEncode (2 : ℕ))) &&
    allF jobOK (firstFrame x) jobs) && all2 sameJob [] w jobs &&
    (allF rowOK (afterFrame (afterFrame x)) w && pairs compatibleRows w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := UnitMultiPurposeJobShopInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && check q.1 q.2

private theorem nonempty_iff {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) : frameLt [] x = true ↔ l ≠ [] := by
  rw [frameLt_decode h, decide_eq_true_eq]
  exact List.length_pos_iff

private theorem wellFormed_iff {m jobs : Bits} {n : ℕ} {js : List (List (List ℕ))}
    (hm : bitDecode m = some n) (hj : bitDecode jobs = some js) (K : ℕ) :
    (decide (decodeNat m = decodeNat (bitEncode (2 : ℕ))) && allF jobOK m jobs) = true ↔
      WellFormed (n, js, K) := by
  have hm' : decodeNat m = n := Option.some.inj hm
  have htwo : decodeNat (bitEncode (2 : ℕ)) = 2 := by decide
  have htask : ∀ t (μ : List ℕ), bitDecode t = some μ →
      (taskOK m t = true ↔ μ ≠ [] ∧ ∀ p ∈ μ, 1 ≤ p ∧ p ≤ n) := by
    intro t μ ht
    rw [taskOK, Bool.and_eq_true, nonempty_iff ht]
    apply and_congr_right'
    apply all_iff ht
    intro b p hb
    have hp : decodeNat b = p := Option.some.inj hb
    simp [machineOK, hm', hp, show decodeNat [] = 0 from rfl, Nat.succ_le_iff]
  have hjob : ∀ j (r : List (List ℕ)), bitDecode j = some r → (jobOK m j = true ↔
      r ≠ [] ∧ ∀ μ ∈ r, μ ≠ [] ∧ ∀ p ∈ μ, 1 ≤ p ∧ p ≤ n) := by
    intro j r hr
    rw [jobOK, Bool.and_eq_true, nonempty_iff hr, all_iff hr _ htask]
  rw [Bool.and_eq_true, decide_eq_true_eq, hm', htwo, all_iff hj _ hjob]
  simp only [WellFormed, IsMPMInstance, forall_and]

private theorem matches_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {x y : Bits} {l : List α} {r : List β}
    (hx : bitDecode x = some l) (hy : bitDecode y = some r) (f : α → β)
    (h : ∀ a b u v, bitDecode a = some u → bitDecode b = some v → (P [] a b = true ↔ f u = v)) :
    all2 P [] x y = true ↔ l.map f = r := by
  classical
  rw [all2_decode (Q := fun u v => decide (f u = v)) hx hy (fun a b u v ha hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h a b u v ha hb]), Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  simp only [Prod.forall, decide_eq_true_eq]

private theorem sameJob_iff {r j : Bits} {row : Row} {job : List (List ℕ)}
    (hr : bitDecode r = some row) (hj : bitDecode j = some job) :
    sameJob [] r j = true ↔ row.map Prod.snd = job := by
  apply matches_iff hr hj Prod.snd
  rintro e t ⟨u, μ⟩ ν he ht
  obtain ⟨-, hμ⟩ := decode_pair_fields he
  change all2 sameMachine [] (afterFrame e) t = true ↔ μ = ν
  rw [← List.map_id (l := μ)]
  apply matches_iff hμ ht id
  intro p q a b hp hq
  rw [sameMachine, decide_eq_true_eq, show decodeNat p = a from Option.some.inj hp,
    show decodeNat q = b from Option.some.inj hq]
  rfl

private theorem rowOK_iff {r d : Bits} {row : Row} {K : ℕ}
    (hr : bitDecode r = some row) (hd : bitDecode d = some K) :
    rowOK d r = true ↔ (∀ e ∈ row, e.1 < K) ∧ row.Pairwise (fun a b => a.1 < b.1) := by
  rw [rowOK, Bool.and_eq_true]
  apply and_congr
  · apply all_iff hr
    rintro e ⟨u, μ⟩ he
    rw [beforeBound, decide_eq_true_eq, show decodeNat d = K from Option.some.inj hd,
      show decodeNat (firstFrame e) = u from Option.some.inj (decode_pair_fields he).1]
  · apply pairs_iff hr
    rintro a b ⟨u, μ⟩ ⟨v, ν⟩ ha hb
    rw [earlier, decide_eq_true_eq,
      show decodeNat (firstFrame a) = u from Option.some.inj (decode_pair_fields ha).1,
      show decodeNat (firstFrame b) = v from Option.some.inj (decode_pair_fields hb).1]

private theorem compatible_iff {a b : Bits} {e f : Entry}
    (ha : bitDecode a = some e) (hb : bitDecode b = some f) :
    compatible a b = true ↔ ∀ M ∈ e.2, ∀ N ∈ f.2, M = N → e.1 ≠ f.1 := by
  obtain ⟨u, μ⟩ := e
  obtain ⟨v, ν⟩ := f
  obtain ⟨hu, hμ⟩ := decode_pair_fields ha
  obtain ⟨hv, hν⟩ := decode_pair_fields hb
  have hdis : allF avoids (afterFrame b) (afterFrame a) = true ↔
      ∀ M ∈ μ, ∀ N ∈ ν, M ≠ N := by
    apply all_iff hμ
    intro p M hp
    apply all_iff hν
    intro q N hq
    simp [distinct, show decodeNat p = M from Option.some.inj hp,
      show decodeNat q = N from Option.some.inj hq]
  rw [compatible, Bool.or_eq_true, hdis, show decodeNat (firstFrame a) = u from Option.some.inj hu,
    show decodeNat (firstFrame b) = v from Option.some.inj hv]
  have hflag : (!decide (u = v)) = true ↔ u ≠ v := by
    by_cases h : u = v <;> simp [h]
  rw [hflag]
  constructor
  · rintro (hne | hsep) M hM N hN hMN
    · exact hne
    · exact (hsep M hM N hN hMN).elim
  · intro hh
    by_cases h : u = v
    · exact Or.inr fun M hM N hN hMN => hh M hM N hN hMN h
    · exact Or.inl h

private theorem check_iff {x w : Bits} {i : UnitMultiPurposeJobShopInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : check x w = true ↔
      (WellFormed i ∧ C.map (List.map Prod.snd) = i.2.1) ∧ Fits i.2.2 C := by
  obtain ⟨m, js, K⟩ := i
  obtain ⟨hm, htail⟩ := decode_pair_fields hx
  obtain ⟨hj, hd⟩ := decode_pair_fields htail
  unfold check
  dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true, wellFormed_iff hm hj K,
    matches_iff hw hj (List.map Prod.snd) (fun _ _ _ _ hr hj' => sameJob_iff hr hj'),
    Bool.and_eq_true, Fits]
  refine and_congr_right' (and_congr (all_iff hw _ (fun _ _ hr => rowOK_iff hr hd)) ?_)
  apply pairs_iff hw
  intro r s row row' hr hs
  apply all_iff hr
  intro a e ha
  exact all_iff hs _ (fun _ _ hb => compatible_iff ha hb)

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => check (X s) (W s) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hnil := polyConst []
  have hm := hx.comp hf
  have hj := (hx.comp ha).comp hf
  have hd := (hx.comp ha).comp ha
  have hproc : IsPolyTime fun s => machineOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt hnil ha) (polyNotB (polyNatLt hf ha))
  have ht : IsPolyTime fun s => taskOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt hnil ha) (polyAllF hproc hf ha)
  have hjob : IsPolyTime fun s => jobOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt hnil ha) (polyAllF ht hf ha)
  have hwf := combine Bool.and (polyNatEq hm (polyConst (bitEncode (2 : ℕ))))
    (polyAllF hjob hm hj)
  have heq : IsPolyTime fun s => sameMachine (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatEq (ha.comp hf) (ha.comp ha)
  have htEq : IsPolyTime fun s => sameTask (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyAll2 heq hnil ((ha.comp hf).comp ha) (ha.comp ha)
  have hjEq : IsPolyTime fun s => sameJob (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyAll2 htEq hnil (ha.comp hf) (ha.comp ha)
  have hbefore : IsPolyTime fun s => beforeBound (firstFrame s) (afterFrame s) :=
    polyNatLt (ha.comp hf) hf
  have hearly : IsPolyTime fun s => earlier (firstFrame s) (afterFrame s) :=
    polyNatLt (hf.comp hf) (ha.comp hf)
  have hrow : IsPolyTime fun s => rowOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAllF hbefore hf ha) (ha.comp (polyPairs hearly))
  have hne : IsPolyTime fun s => distinct (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatEq hf ha)
  have hav : IsPolyTime fun s => avoids (firstFrame s) (afterFrame s) := polyAllF hne ha hf
  have hc : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hf.comp hf) (ha.comp hf)))
      (polyAllF hav (ha.comp ha) (hf.comp ha))
  have hfit : IsPolyTime fun s => fitsRow (firstFrame s) (afterFrame s) := polyAllF hc ha hf
  have hcr : IsPolyTime fun s => compatibleRows (firstFrame s) (afterFrame s) :=
    polyAllF hfit ha hf
  exact combine Bool.and (combine Bool.and hwf (polyAll2 hjEq hnil hw hj))
    (combine Bool.and (polyAllF hrow hd hw) (hw.comp (polyPairs hcr)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hμ := polyDecodable_list polyDecodable_nat
  have hi := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list hμ)) polyDecodable_nat)
  have hc := polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat hμ))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  have h : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Size of the certificate -/

private theorem length_ofFn_le {α : Type} [BitstringEncoding α] {n : ℕ} (f : Fin n → α)
    (N B : ℕ) (hn : n ≤ N) (hf : ∀ j, (bitEncode (f j)).length ≤ B) :
    (bitEncode (List.ofFn f)).length ≤ N * (2 * B + 1) := by
  change (((List.ofFn f).map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  apply le_trans (List.sum_le_length_nsmul _ (2 * B + 1) ?_)
  · simpa using Nat.mul_le_mul_right (2 * B + 1) hn
  · simp only [List.map_ofFn, List.forall_mem_ofFn_iff, Function.comp_apply,
      length_delimit]
    intro j
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hf j)) _

private theorem short {x : Bits} {i : UnitMultiPurposeJobShopInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {σ : Operation i → ℕ}
    (h : Fits i.2.2 (certificate i σ)) :
    (bitEncode (certificate i σ)).length ≤
      x.length * (2 * (x.length * (2 * (2 * (x.length + 1) + 1 + x.length * 5) + 1)) + 1) := by
  obtain ⟨-, htail⟩ := decode_pair_fields hx
  obtain ⟨hj, hd⟩ := decode_pair_fields htail
  have hs : i.2.2.size ≤ x.length + 1 := by
    have hK : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hd
    rw [← hK, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
      (Nat.add_le_add_right ((length_afterFrame_le _).trans (length_afterFrame_le _)) 1)
  have hjlen : (firstFrame (afterFrame x)).length ≤ x.length := by
    have := length_frames (afterFrame x)
    have := length_afterFrame_le x
    omega
  have hrows := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hj
  have hm := sum_le_of_decode (fun row : List (List ℕ) => (row.map List.length).sum)
    (fun _ _ h => sum_le_of_decode List.length (fun _ _ h' => decoded_list_length_le h') h) hj
  have hb := h.1
  simp only [certificate, List.forall_mem_ofFn_iff] at hb
  apply length_ofFn_le _ _ _ (decoded_middle_list_length_le hx)
  intro j
  have hjmem := List.get_mem i.2.1 j
  have hrow := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hjmem)
  apply length_ofFn_le _ _ _ (hrow.trans (hrows.trans hjlen))
  intro k
  let μ := eligible i ⟨j, k⟩
  have hμ : μ ∈ i.2.1.get j := List.get_mem _ k
  have hn := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun row : List (List ℕ) => (row.map List.length).sum) hjmem)
  have hμlen : μ.length ≤ x.length := (List.le_sum_of_mem
    (List.mem_map_of_mem (f := List.length) hμ)).trans (hn.trans (hm.trans hjlen))
  have hp := list_nat_encode_length_le μ 2 fun p hmem => by
    have hpm := (hw.2.2.2 _ hjmem _ hμ p hmem).2
    rw [hw.1] at hpm
    exact (Nat.size_le_size hpm).trans (by decide)
  have ht := (Nat.size_le_size ((hb j).1 k).le).trans hs
  change (delimit (bitEncode (σ ⟨j, k⟩)) ++ bitEncode μ).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

/-- **MULTIPROCESSOR-TASK JOB SHOP `JMPT2|p_ij=1|C_max` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitMultiprocessorTaskJobShopMakespan_mem_NP :
    unitMultiprocessorTaskJobShopMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (C 2 * (X * (C 2 * (C 2 * (X + 1) + 1 + X * C 5) + 1)) + 1),
      verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := UnitMultiPurposeJobShopInstance) x with
  | none => simp [unitMultiprocessorTaskJobShopMakespanDec, hx, verify]
  | some i =>
    simp only [unitMultiprocessorTaskJobShopMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs⟩
      have hf := (fits_iff i σ).mpr hs
      refine ⟨bitEncode (certificate i σ), ?_, ?_⟩
      · simpa using short hx hw hf
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (check_iff hx (bitDecode_bitEncode _)).mpr
          ⟨⟨hw, (erase_iff i _).mpr ⟨σ, rfl⟩⟩, hf⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some C =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        obtain ⟨⟨hi, he⟩, hf⟩ := (check_iff hx hw).mp hv
        obtain ⟨σ, rfl⟩ := (erase_iff i C).mp he
        exact ⟨hi, σ, (fits_iff i σ).mp hf⟩

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespan
