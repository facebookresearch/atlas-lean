/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KidneyExchangeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Dynamics.PeriodicPts.Lemmas
import MathlibExt.Computability.TuringMachine.Composition

/-!
# KIDNEY EXCHANGE belongs to NP

A certificate lists `n` selected arcs with distinct tails, and, for each tail `v`, the internal
vertices of a nonempty return walk from `v` along the selected arcs. Each walk takes at most `L`
steps. The arcs define a function on the vertices, and every vertex is periodic, so this function
is a permutation. Conversely, the first return under a feasible permutation gives each walk.

All loops range over explicit lists, not the binary numbers `n` and `L`. A yes-instance has at
least `n` arcs, so even listing a walk for every vertex costs only polynomially many bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KidneyExchange

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MinimumEquivalentDigraph (length_encode_list_le list_frames)

private abbrev Certificate := List (ℕ × ℕ) × List (List ℕ)

/-- The walk from `a` through `W` to `b` uses only arcs of `F`. -/
private def steps (F : List (ℕ × ℕ)) (a b : ℕ) (W : List ℕ) : Bool :=
  ((a :: W).zip (W ++ [b])).all F.contains

/-- The decoded certificate conditions, including well-formedness of the input. -/
private def Valid (i : KidneyExchangeInstance) (c : Certificate) : Prop :=
  WellFormed i ∧ c.1.length = i.1 ∧ (c.1.map Prod.fst).Nodup ∧ c.1 ⊆ i.2.1 ∧
    c.1.length = c.2.length ∧ ∀ p ∈ c.1.zip c.2,
      p.2.length + 1 ≤ i.2.2 ∧ steps c.1 p.1.1 p.1.1 p.2 = true

private theorem steps_cons (F : List (ℕ × ℕ)) (a b z : ℕ) (W : List ℕ) :
    steps F a b (z :: W) = true ↔ (a, z) ∈ F ∧ steps F z b W = true := by
  simp [steps]

private theorem iterate_of_steps {n : ℕ} {F : List (ℕ × ℕ)} {f : Fin n → Fin n}
    (hf : ∀ v : Fin n, ∀ y, (v.val, y) ∈ F → (f v).val = y)
    {v : Fin n} {b : ℕ} {W : List ℕ} (h : steps F v.val b W = true) :
    (f^[W.length + 1] v).val = b := by
  induction W generalizing v with
  | nil => exact hf v b (by simpa [steps] using h)
  | cons z W ih =>
    obtain ⟨hz, hw⟩ := (steps_cons ..).mp h
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih (v := f v) (by rw [hf v z hz]; exact hw)

private theorem valid_sound {i : KidneyExchangeInstance} {c : Certificate} (hc : Valid i c) :
    WellFormed i ∧ KidneyExchangeFeasible i := by
  classical
  obtain ⟨hw, hn, hd, hsub, hlen, hwalk⟩ := hc
  have hset : (c.1.map Prod.fst).toFinset = Finset.range i.1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact Finset.mem_range.mpr (hw.2.1 e (hsub he)).1
    · simp [List.toFinset_card_of_nodup hd, hn]
  have htotal (v : Fin i.1) : ∃ u : Fin i.1, (v.val, u.val) ∈ c.1 := by
    have hv : v.val ∈ (c.1.map Prod.fst).toFinset := by rw [hset]; exact Finset.mem_range.mpr v.isLt
    obtain ⟨⟨a, b⟩, he, ha⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact ⟨⟨b, (hw.2.1 _ (hsub he)).2.1⟩, by rw [← ha]; exact he⟩
  choose f hf using htotal
  have hfun (v : Fin i.1) (y : ℕ) (hy : (v.val, y) ∈ c.1) : (f v).val = y :=
    congrArg Prod.snd (List.inj_on_of_nodup_map hd (hf v) hy rfl)
  have hper (v : Fin i.1) : ∃ k > 0, k ≤ i.2.2 ∧ Function.IsPeriodicPt f k v := by
    have hm : (v.val, (f v).val) ∈ (c.1.zip c.2).map Prod.fst := by
      rw [List.map_fst_zip hlen.le]
      exact hf v
    obtain ⟨⟨e, W⟩, hp, he⟩ := List.mem_map.mp hm
    change e = _ at he
    subst e
    obtain ⟨hk, hs⟩ := hwalk _ hp
    exact ⟨W.length + 1, Nat.succ_pos _, hk, Fin.ext (iterate_of_steps hfun hs)⟩
  have hinj : Function.Injective f := by
    apply Function.injective_iff_periodicPts_eq_univ.mpr
    refine Set.eq_univ_iff_forall.mpr fun v => ?_
    obtain ⟨_, hk, _, hp⟩ := hper v
    exact Function.mk_mem_periodicPts hk hp
  have hbij : Function.Bijective f := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨hw, Equiv.ofBijective f hbij, fun v => ?_⟩
  obtain ⟨_, hk, hle, hp⟩ := hper v
  exact ⟨hsub (hf v), (hp.minimalPeriod_le hk).trans hle⟩

private theorem steps_of_iterate {n : ℕ} {F : List (ℕ × ℕ)} {f : Fin n → Fin n}
    (hf : ∀ v, (v.val, (f v).val) ∈ F) (k : ℕ) (v : Fin n) :
    ∃ W : List ℕ, W.length = k ∧ (∀ z ∈ W, z < n) ∧
      steps F v.val (f^[k + 1] v).val W = true := by
  induction k generalizing v with
  | zero => exact ⟨[], rfl, by simp, by simpa [steps] using hf v⟩
  | succ k ih =>
    obtain ⟨W, hlen, hlt, hs⟩ := ih (f v)
    refine ⟨(f v).val :: W, by simp [hlen], List.forall_mem_cons.mpr ⟨(f v).isLt, hlt⟩, ?_⟩
    rw [steps_cons, Function.iterate_succ_apply]
    exact ⟨hf v, hs⟩

private theorem valid_complete {i : KidneyExchangeInstance} (hw : WellFormed i)
    (h : KidneyExchangeFeasible i) : ∃ c, Valid i c ∧
      ∀ W ∈ c.2, W.length ≤ i.1 ∧ ∀ z ∈ W, z < i.1 := by
  obtain ⟨σ, hσ⟩ := h
  let arc (v : Fin i.1) := (v.val, (σ v).val)
  let F := (List.finRange i.1).map arc
  have hf (v : Fin i.1) : (v.val, (σ v).val) ∈ F := List.mem_map.mpr ⟨v, by simp, rfl⟩
  have hwit (v : Fin i.1) : ∃ W : List ℕ, (W.length ≤ i.1 ∧ ∀ z ∈ W, z < i.1) ∧
      W.length + 1 ≤ i.2.2 ∧ steps F v.val v.val W = true := by
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts v)
    have hle : Function.minimalPeriod σ v ≤ i.1 := by
      simpa using (Function.minimalPeriod_le_card (f := σ) (x := v))
    obtain ⟨W, hlen, hlt, hs⟩ := steps_of_iterate (f := σ) hf (Function.minimalPeriod σ v - 1) v
    rw [Nat.sub_add_cancel hpos, Function.iterate_minimalPeriod] at hs
    have := (hσ v).2
    exact ⟨W, ⟨by omega, hlt⟩, by omega, hs⟩
  choose g hg using hwit
  refine ⟨(F, (List.finRange i.1).map g), ⟨hw, by simp [F], ?_, ?_, by simp [F], ?_⟩, ?_⟩
  · change ((List.finRange i.1).map arc |>.map Prod.fst).Nodup
    rw [List.map_map]
    exact (List.nodup_finRange _).map
      (show Function.Injective (Prod.fst ∘ arc) from Fin.val_injective)
  · intro e he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
    exact (hσ v).1
  · change ∀ p ∈ ((List.finRange i.1).map arc).zip ((List.finRange i.1).map g), _
    rw [List.zip_map']
    intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    exact (hg v).2
  · intro W hW
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hW
    exact (hg v).1

/-! ### Distinctness on possibly noncanonical encodings -/

private def endpoints (p : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem endpoints_eq {p : List Bool} {e : ℕ × ℕ} (hp : bitDecode p = some e) :
    endpoints p = e := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

/-- First exclude repeated payloads, then check that equal keys come from equal payloads.
The key is the whole arc for the instance and just its tail for the certificate. -/
private def distinctRaw {α : Type} [DecidableEq α] (key : ℕ × ℕ → α) (r : List Bool) : Bool :=
  FrameCount.countCheck false r [true, true] &&
    allF (fun s p => allF (fun a b =>
      !decide (key (endpoints a) = key (endpoints b)) || decide (a = b)) p s) r r

private theorem distinctRaw_iff {α : Type} [DecidableEq α] (key : ℕ × ℕ → α)
    {r : List Bool} {E : List (ℕ × ℕ)} (hr : bitDecode r = some E) :
    distinctRaw key r = true ↔ (E.map key).Nodup := by
  obtain ⟨ps, rfl, hf⟩ := list_frames hr
  have hmap : E = ps.map endpoints := by
    clear hr
    induction hf with
    | nil => rfl
    | cons h _ ih => simp [endpoints_eq h, ih]
  have hcount : FrameCount.countCheck false (ps.map delimit).flatten [true, true] = true ↔
      ps.Nodup := by
    rw [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.nodup_iff_count_le_one]
    simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, List.length_cons,
      List.length_nil]
    constructor
    · intro h p
      by_cases hp : p ∈ ps
      · have := h p hp
        omega
      · simp [List.count_eq_zero_of_not_mem hp]
    · intro h p _
      have := h p
      omega
  rw [distinctRaw, Bool.and_eq_true, hcount, hmap, List.map_map]
  simp only [allF, undelimitBlocks_flatten_delimit, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or]
  exact ⟨fun h => h.1.map_on h.2, fun h => ⟨List.Nodup.of_map _ h,
    fun _ hp _ hq => List.inj_on_of_nodup_map h hp hq⟩⟩

/-- A final high bit makes binary comparison sensitive to every bit of the payload. -/
private theorem polyBitsEqual : IsPolyTime fun s => decide (firstFrame s = afterFrame s) := by
  have hinj : Function.Injective (fun p : List Bool => decodeNat (p ++ [true])) := by
    intro p q h
    have he := congrArg encodeNat h
    simpa [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat] using he
  have h := polyNatEq (polyAppend polyFirstFrame (polyConst [true]))
    (polyAppend polyAfterFrame (polyConst [true]))
  convert h using 2 with s
  exact decide_eq_decide.mpr hinj.eq_iff.symm

private theorem polyDistinctRaw {α : Type} [DecidableEq α] {key : ℕ × ℕ → α}
    (hk : IsPolyTime fun s => decide (key (endpoints (firstFrame s)) =
      key (endpoints (afterFrame s)))) {r : List Bool → List Bool} (hr : IsPolyTime r) :
    IsPolyTime fun s => distinctRaw key (r s) := by
  have hc := (polyPair hr (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have hp : IsPolyTime fun s =>
      !decide (key (endpoints (firstFrame s)) = key (endpoints (afterFrame s))) ||
        decide (firstFrame s = afterFrame s) := combine Bool.or (polyNotB hk) polyBitsEqual
  exact combine Bool.and hc (polyAllF (P := fun t p => allF (fun a b =>
    !decide (key (endpoints a) = key (endpoints b)) || decide (a = b)) p t)
    (polyAllF (P := fun a b => !decide (key (endpoints a) = key (endpoints b)) ||
      decide (a = b)) hp polyAfterFrame polyFirstFrame) hr hr)

/-! ### The raw verifier -/

private def arcRaw (E a b : List Bool) : Bool :=
  anyF (fun p q => decide (endpoints p = endpoints q)) (delimit a ++ b) E

private theorem arcRaw_eq {r : List Bool} {E : List (ℕ × ℕ)} (hr : bitDecode r = some E)
    (a b : List Bool) : arcRaw r a b = E.contains (decodeNat a, decodeNat b) := by
  rw [arcRaw, anyF_decode (Q := fun e => decide ((decodeNat a, decodeNat b) = e)) hr
    (fun p e hp => by rw [endpoints_eq hp]; simp [endpoints]), Bool.eq_iff_iff]
  simp

private def boundsRaw (N e : List Bool) : Bool :=
  decide ((endpoints e).1 < decodeNat N) && (decide ((endpoints e).2 < decodeNat N) &&
    !decide ((endpoints e).1 = (endpoints e).2))

/-- The context packs the length bound and the selected arcs. Pair up the vertices of
`v :: W` and `W ++ [v]` to check the successive steps, including the closing step. -/
private def returnRaw (ctx e W : List Bool) : Bool :=
  !frameLt (firstFrame ctx) (delimit (firstFrame e) ++ W) &&
    all2 arcRaw (afterFrame ctx) (delimit (firstFrame e) ++ W) (W ++ delimit (firstFrame e))

private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let L := afterFrame (afterFrame x)
  let F := firstFrame w
  distinctRaw id E && (allF boundsRaw N E && (!decide (decodeNat L < 3) &&
    (frameCountEq N F && (distinctRaw Prod.fst F &&
      (allF (fun r p => arcRaw r (firstFrame p) (afterFrame p)) E F &&
        all2 returnRaw (delimit L ++ F) F (afterFrame w))))))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := KidneyExchangeInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem returnRaw_eq {R e W : List Bool} {F : List (ℕ × ℕ)} {a : ℕ × ℕ}
    {ws : List ℕ} (L : List Bool) (hR : bitDecode R = some F) (he : bitDecode e = some a)
    (hw : bitDecode W = some ws) : returnRaw (delimit L ++ R) e W =
      (!decide (decodeNat L < ws.length + 1) && steps F a.1 a.1 ws) := by
  have ha : decodeNat (firstFrame e) = a.1 := (congrArg Prod.fst (endpoints_eq he))
  obtain ⟨ps, rfl, hf⟩ := list_frames hw
  rw [decode_list_nat, undelimitBlocks_flatten_delimit] at hw
  have hm : ps.map decodeNat = ws := Option.some.inj hw
  have hl : bitDecode (α := List ℕ) (delimit (firstFrame e) ++ (ps.map delimit).flatten) =
      some (a.1 :: ws) := by
    rw [decode_list_nat, show delimit (firstFrame e) ++ (ps.map delimit).flatten =
      ((firstFrame e :: ps).map delimit).flatten from rfl, undelimitBlocks_flatten_delimit]
    simp [ha, hm]
  have hr : bitDecode (α := List ℕ) ((ps.map delimit).flatten ++ delimit (firstFrame e)) =
      some (ws ++ [a.1]) := by
    rw [decode_list_nat, show (ps.map delimit).flatten ++ delimit (firstFrame e) =
      ((ps ++ [firstFrame e]).map delimit).flatten by simp, undelimitBlocks_flatten_delimit]
    simp [ha, hm]
  rw [returnRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hl,
    all2_decode (Q := fun u v => F.contains (u, v)) hl hr (fun p q u v hp hq => by
      rw [arcRaw_eq hR, Option.some.inj hp, Option.some.inj hq])]
  simp only [List.length_cons, List.length_append, List.length_nil, decide_true, Bool.true_and]
  rfl

private theorem checkRaw_iff {x w : List Bool} {i : KidneyExchangeInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = true ↔ Valid i c := by
  obtain ⟨hN, hx'⟩ := decode_pair_fields hx
  obtain ⟨hE, hL⟩ := decode_pair_fields hx'
  obtain ⟨hF, hW⟩ := decode_pair_fields hw
  have hb : allF boundsRaw (firstFrame x) (firstFrame (afterFrame x)) =
      i.2.1.all fun e => decide (e.1 < i.1) && (decide (e.2 < i.1) && !decide (e.1 = e.2)) := by
    apply allF_decode hE
    intro p e hp
    rw [boundsRaw, endpoints_eq hp, Option.some.inj hN]
  have hm : allF (fun r p => arcRaw r (firstFrame p) (afterFrame p))
      (firstFrame (afterFrame x)) (firstFrame w) = c.1.all i.2.1.contains := by
    apply allF_decode hF
    intro p e hp
    rw [arcRaw_eq hE]
    exact congrArg i.2.1.contains (endpoints_eq hp)
  unfold checkRaw
  dsimp only
  rw [hb, hm, frameCountEq_decode hF, all2_decode hF hW
    (fun e W a ws he hw => returnRaw_eq _ hF he hw), Option.some.inj hN, Option.some.inj hL]
  simp only [Bool.and_eq_true, distinctRaw_iff id hE, distinctRaw_iff Prod.fst hF,
    List.map_id, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, List.contains_iff_mem, Valid, WellFormed, and_assoc, List.subset_def]

/-! ### Polynomial running time and certificate size -/

private theorem polyEndpointEq : IsPolyTime fun s =>
    decide (endpoints (firstFrame s) = endpoints (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h := combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
    (polyNatEq (hF.comp hA) (hA.comp hA))
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  simp [endpoints]

private theorem polyArc {r a b : List Bool → List Bool} (hr : IsPolyTime r)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => arcRaw (r s) (a s) (b s) :=
  polyAnyF (P := fun p q => decide (endpoints p = endpoints q)) polyEndpointEq (polyPack ha hb) hr

private theorem polyReturn : IsPolyTime fun s => returnRaw (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hv := (hA.comp hF).comp hF
  have hw := hA.comp hA
  have hleft := polyPack hv hw
  exact combine Bool.and (polyNotB (polyFrameLt (hF.comp hF) hleft))
    (polyAll2 (P := arcRaw) (polyArc hF (hA.comp hF) hw) (hF.comp hA) hleft
      (polyAppend hw (hv.comp polyDelimit)))

private theorem polyCheck {x w : List Bool → List Bool} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => checkRaw (x s) (w s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn := hx.comp hF
  have he := (hx.comp hA).comp hF
  have hl := (hx.comp hA).comp hA
  have hf := hw.comp hF
  have hbounds : IsPolyTime fun s => boundsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp hF) hF) (combine Bool.and (polyNatLt (hA.comp hA) hF)
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))))
  have hmin : IsPolyTime fun s => !decide (decodeNat (afterFrame (afterFrame (x s))) < 3) :=
    polyNotB (polyNatLt hl (polyConst (encodeNat 3)))
  have hsub := polyAllF (P := fun r p => arcRaw r (firstFrame p) (afterFrame p))
    (polyArc hF (hA.comp hF) (hA.comp hA)) he hf
  have htails := polyDistinctRaw (key := Prod.fst) (polyNatEq (hF.comp hF) (hA.comp hF)) hf
  have hwalk := polyAll2 polyReturn (polyPack hl hf) hf (hw.comp hA)
  exact combine Bool.and (polyDistinctRaw (key := id) polyEndpointEq he)
    (combine Bool.and (polyAllF hbounds hn he) (combine Bool.and hmin
      (combine Bool.and (polyFrameCountEq hn hf) (combine Bool.and htails
        (combine Bool.and hsub hwalk)))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have harcs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable KidneyExchangeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod harcs polyDecodable_nat)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod harcs (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyCheck hx hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem certificate_bound {x : List Bool} {i : KidneyExchangeInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hc : Valid i c)
    (hw : ∀ W ∈ c.2, W.length ≤ i.1 ∧ ∀ z ∈ W, z < i.1) :
    (bitEncode c).length ≤ 32 * (x.length + 1) ^ 3 := by
  obtain ⟨hi, hn, hd, hsub, hlen, _⟩ := hc
  have hle : i.1 ≤ x.length := by
    rw [← hn]
    exact ((List.Nodup.of_map _ hd).subperm hsub).length_le.trans (decoded_middle_list_length_le hx)
  have hF := length_encode_list_le c.1 (3 * i.1 + 1) fun e he => by
    obtain ⟨hu, hv, _⟩ := hi.2.1 e (hsub he)
    have hu' : e.1.size ≤ i.1 := Nat.size_le.mpr (hu.trans Nat.lt_two_pow_self)
    have hv' : e.2.size ≤ i.1 := Nat.size_le.mpr (hv.trans Nat.lt_two_pow_self)
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hW := length_encode_list_le c.2 (i.1 * (2 * i.1 + 1)) fun W hm =>
    bounded_nat_list_encode_length_le W _ (hw W hm).1 (hw W hm).2
  rw [← hlen, hn] at hW
  rw [hn] at hF
  change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
  rw [List.length_append, length_delimit]
  apply le_trans _ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) 3))
  nlinarith

/-- **KIDNEY EXCHANGE (perfect cycle cover with cycles of length at most L) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem kidneyExchange_mem_NP :
    kidneyExchangeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := KidneyExchangeInstance) x with
  | none => simp [kidneyExchangeDec, verify, hx]
  | some i =>
    simp only [kidneyExchangeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hs⟩ := valid_complete hw hf
      refine ⟨bitEncode c, by simpa using certificate_bound hx hc hs, ?_⟩
      simpa [verify, hx, bitDecode_bitEncode] using (checkRaw_iff hx (bitDecode_bitEncode c)).mpr hc
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        apply valid_sound (c := c)
        exact (checkRaw_iff hx hw).mp (by simpa [verify, hx, hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.KidneyExchange
