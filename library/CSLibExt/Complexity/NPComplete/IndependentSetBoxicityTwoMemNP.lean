/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetBoxicityTwoDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.IndependentSetBZeroCPGMemNP
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# INDEPENDENT SET on boxicity-2 graphs belongs to NP

With a binary vertex count, listing every vertex can take exponential space. Use a row
`((v, slot), (lo, hi))` for each endpoint `v` of an input edge (repetitions allowed), where
`(lo, hi)` is a box with natural corners. The verifier checks that the edge list is simple, that
`0 < K ≤ n`, that every edge endpoint has a row, and that the boxes of any two rows for different
vertices meet exactly when the vertices are adjacent. Slots below `K` mark the independent set:
adjacent vertices never both have one, and different vertices with slots in `[K, n)` have
different slots, so at most `n - K` listed vertices lie outside the set. Vertices without a row
are isolated: they all join the set, with point boxes far from every listed box.

Conversely, a real rectangle model becomes a natural one by ranking the corner coordinates on
each axis separately (`IntervalGraphCompletionLineGraphs.ranks`). Ranking preserves every
comparison between coordinates of the same axis, hence which boxes meet, and keeps the
coordinates below `2 * n`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBoxicityTwo

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open IndependentSetBZeroCPG (Seg Row Bits touch joins joinsRaw row present represented simple
  Listed Small)

/-! ### Boxes with natural corners -/

-- The point of `ℝ × ℝ` with the given natural coordinates.
private def corner (p : ℕ × ℕ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

-- The corners of the box are ordered on both axes.
private def ordered (p : Seg) : Bool := !decide (p.2.1 < p.1.1) && !decide (p.2.2 < p.1.2)

private theorem ordered_iff (p : Seg) : ordered p = true ↔ p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 := by
  simp [ordered]

private theorem touch_iff_le (p q : Seg) : touch p q = true ↔
    (p.1.1 ≤ q.2.1 ∧ q.1.1 ≤ p.2.1) ∧ p.1.2 ≤ q.2.2 ∧ q.1.2 ≤ p.2.2 := by
  simp only [touch, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
  tauto

-- Two real boxes with ordered corners meet exactly when they meet on each axis.
private theorem boxes_meet {a b c d : ℝ × ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ (a.1 ≤ d.1 ∧ c.1 ≤ b.1) ∧ a.2 ≤ d.2 ∧ c.2 ≤ b.2 := by
  rw [Set.Icc_prod_eq, Set.Icc_prod_eq, Set.prod_inter_prod, Set.prod_nonempty_iff,
    IntervalGraphCompletionLineGraphs.intersects (Prod.le_def.mp hab).1 (Prod.le_def.mp hcd).1,
    IntervalGraphCompletionLineGraphs.intersects (Prod.le_def.mp hab).2 (Prod.le_def.mp hcd).2]

private theorem corner_le {p : Seg} (hp : ordered p = true) : corner p.1 ≤ corner p.2 := by
  obtain ⟨h₁, h₂⟩ := (ordered_iff p).mp hp
  exact Prod.le_def.mpr ⟨Nat.cast_le.mpr h₁, Nat.cast_le.mpr h₂⟩

private theorem touch_iff_meet {p q : Seg} (hp : ordered p = true) (hq : ordered q = true) :
    touch p q = true ↔
      (Set.Icc (corner p.1) (corner p.2) ∩ Set.Icc (corner q.1) (corner q.2)).Nonempty := by
  rw [boxes_meet (corner_le hp) (corner_le hq), touch_iff_le]
  simp only [corner, Nat.cast_le]

/-! ### The check on decoded certificates -/

-- The test on two rows, vacuous when they name the same vertex: the boxes meet exactly when the
-- vertices are linked, a slot in `[k, n)` is not shared, and linked vertices do not both have
-- slots below `k`.
private def pairOk (k : ℕ) (r s : Row) (linked : Bool) : Bool :=
  decide (r.1.1 = s.1.1) ||
    ((touch r.2 s.2 == linked) && !(!decide (r.1.2 < k) && decide (r.1.2 = s.1.2)) &&
      !(linked && decide (r.1.2 < k) && decide (s.1.2 < k)))

private theorem pairOk_iff {r s : Row} (hne : r.1.1 ≠ s.1.1) (k : ℕ) (b : Bool) :
    pairOk k r s b = true ↔ (touch r.2 s.2 = true ↔ b = true) ∧
      (k ≤ r.1.2 → r.1.2 ≠ s.1.2) ∧ (b = true → r.1.2 < k → s.1.2 < k → False) := by
  cases b <;> cases h : touch r.2 s.2 <;> simp [pairOk, hne, h] <;> omega

private def Valid (i : IndependentSetBoxicityTwoInstance) (rs : List Row) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧
    (∀ e ∈ i.2.1, Listed rs e.1 ∧ Listed rs e.2) ∧
    ∀ r ∈ rs, ordered r.2 = true ∧ r.1.2 < i.1 ∧
      ∀ s ∈ rs, pairOk i.2.2 r s (i.2.1.any (joins r.1.1 s.1.1)) = true

/-! ### The verifier on bit strings -/

-- On `delimit r ++ (delimit E ++ K)` and a row `s`.
private def pairRaw (c s : Bits) : Bool :=
  pairOk (decodeNat (afterFrame (afterFrame c))) (row (firstFrame c)) (row s)
    (anyF joinsRaw (delimit (firstFrame c) ++ s) (firstFrame (afterFrame c)))

-- On `delimit x ++ w` for the instance `x` and the rows `w`, and a row `r`.
private def rowRaw (c r : Bits) : Bool :=
  ordered (row r).2 && decide ((row r).1.2 < decodeNat (firstFrame (firstFrame c))) &&
    allF pairRaw (delimit r ++ afterFrame (firstFrame c)) (afterFrame c)

-- The checks that read only the instance.
private def instanceOk (x : Bits) : Bool :=
  (bitDecode (α := IndependentSetBoxicityTwoInstance) x).isSome &&
    simple (firstFrame x) (firstFrame (afterFrame x)) && !(afterFrame (afterFrame x)).isEmpty &&
    !decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame x)))

-- The checks on the rows `w`.
private def rowsOk (x w : Bits) : Bool :=
  (bitDecode (α := List Row) w).isSome && allF represented w (firstFrame (afterFrame x)) &&
    allF rowRaw (delimit x ++ w) w

private def verify (q : Bits × Bits) : Bool := instanceOk q.1 && rowsOk q.1 q.2

/-! ### Polynomial running time -/

-- The six fields of a row, as maps on its bits.
private theorem polyFields {R : Bits → Bits} (hR : IsPolyTime R) :
    IsPolyTime (fun b => firstFrame (firstFrame (R b))) ∧
    IsPolyTime (fun b => afterFrame (firstFrame (R b))) ∧
    IsPolyTime (fun b => firstFrame (firstFrame (afterFrame (R b)))) ∧
    IsPolyTime (fun b => afterFrame (firstFrame (afterFrame (R b)))) ∧
    IsPolyTime (fun b => firstFrame (afterFrame (afterFrame (R b)))) ∧
    IsPolyTime (fun b => afterFrame (afterFrame (afterFrame (R b)))) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact ⟨(hR.comp f).comp f, (hR.comp f).comp a, ((hR.comp a).comp f).comp f,
    ((hR.comp a).comp f).comp a, ((hR.comp a).comp a).comp f, ((hR.comp a).comp a).comp a⟩

private theorem polyTouch {R S : Bits → Bits} (hR : IsPolyTime R) (hS : IsPolyTime S) :
    IsPolyTime fun b => touch (row (R b)).2 (row (S b)).2 := by
  obtain ⟨-, -, r₁, r₂, r₃, r₄⟩ := polyFields hR
  obtain ⟨-, -, s₁, s₂, s₃, s₄⟩ := polyFields hS
  exact polyNotB (combine Bool.or (combine Bool.or (combine Bool.or
    (polyNatLt r₃ s₁) (polyNatLt s₃ r₁)) (polyNatLt r₄ s₂)) (polyNatLt s₄ r₂))

private theorem polyOrdered {R : Bits → Bits} (hR : IsPolyTime R) :
    IsPolyTime fun b => ordered (row (R b)).2 := by
  obtain ⟨-, -, r₁, r₂, r₃, r₄⟩ := polyFields hR
  exact combine Bool.and (polyNotB (polyNatLt r₃ r₁)) (polyNotB (polyNatLt r₄ r₂))

private theorem polyLink : IsPolyTime fun b => joinsRaw (firstFrame b) (afterFrame b) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  obtain ⟨u, -⟩ := polyFields (f.comp f)
  obtain ⟨v, -⟩ := polyFields (f.comp a)
  exact combine Bool.or (combine Bool.and (polyNatEq u (a.comp f)) (polyNatEq v (a.comp a)))
    (combine Bool.and (polyNatEq u (a.comp a)) (polyNatEq v (a.comp f)))

private theorem polyPair : IsPolyTime fun b => pairRaw (firstFrame b) (afterFrame b) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hr := f.comp f
  obtain ⟨rv, rs, -⟩ := polyFields hr
  obtain ⟨sv, ss, -⟩ := polyFields a
  have k := (f.comp a).comp a
  have link := polyAnyF polyLink (polyPack hr a) ((f.comp a).comp f)
  exact combine Bool.or (polyNatEq rv sv) (combine Bool.and (combine Bool.and
    (combine (· == ·) (polyTouch hr a) link)
    (polyNotB (combine Bool.and (polyNotB (polyNatLt rs k)) (polyNatEq rs ss))))
    (polyNotB (combine Bool.and (combine Bool.and link (polyNatLt rs k)) (polyNatLt ss k))))

private theorem polyRow : IsPolyTime fun b => rowRaw (firstFrame b) (afterFrame b) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  obtain ⟨-, rs, -⟩ := polyFields a
  exact combine Bool.and (combine Bool.and (polyOrdered a) (polyNatLt rs ((f.comp f).comp f)))
    (polyAllF polyPair (polyPack a ((f.comp f).comp a)) (f.comp a))

private theorem polyInstanceOk {X : Bits → Bits} (hX : IsPolyTime X) :
    IsPolyTime fun s => instanceOk (X s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hn := hX.comp f
  have he := (hX.comp a).comp f
  have hk := (hX.comp a).comp a
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  have hs := (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (hd _ hX) hs)
    (polyNotB (hk.comp polyIsEmpty))) (polyNotB (polyNatLt hn hk))

private theorem polyRowsOk {X W : Bits → Bits} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => rowsOk (X s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hd := polyDecodable_list (polyDecodable_prod hp (polyDecodable_prod hp hp))
  have hPresent : IsPolyTime fun b => present (firstFrame b) (afterFrame b) :=
    polyNatEq f ((a.comp f).comp f)
  have hRep : IsPolyTime fun b => represented (firstFrame b) (afterFrame b) :=
    combine Bool.and (polyAnyF hPresent (a.comp f) f) (polyAnyF hPresent (a.comp a) f)
  exact combine Bool.and (combine Bool.and (hd _ hW) (polyAllF hRep hW ((hX.comp a).comp f)))
    (polyAllF polyRow (polyPack hX hW) hW)

private theorem polyVerify : IsPolyTime verify := by
  have hUnframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hUnframe
  have hw := polyAfterFrame.comp hUnframe
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (polyInstanceOk hx) (polyRowsOk hx hw)) fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### What the verifier checks on decoded inputs -/

private theorem pairRaw_eq {x rb sb : Bits} {n K : ℕ} {E : List (ℕ × ℕ)} {r s : Row}
    (hx : bitDecode x = some (n, E, K)) (hr : bitDecode rb = some r)
    (hs : bitDecode sb = some s) :
    pairRaw (delimit rb ++ afterFrame x) sb = pairOk K r s (E.any (joins r.1.1 s.1.1)) := by
  obtain ⟨-, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  simp only [pairRaw, firstFrame_delimit, afterFrame_delimit, IndependentSetBZeroCPG.row_eq hr,
    IndependentSetBZeroCPG.row_eq hs,
    (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = K)]
  rw [anyF_decode he (Q := joins r.1.1 s.1.1) fun d e hd => by
    rw [joinsRaw, firstFrame_delimit, afterFrame_delimit, IndependentSetBZeroCPG.row_eq hr,
      IndependentSetBZeroCPG.row_eq hs, IndependentSetBZeroCPG.point_eq hd]]

private theorem rowRaw_iff {x w rb : Bits} {n K : ℕ} {E : List (ℕ × ℕ)} {rs : List Row} {r : Row}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some rs)
    (hr : bitDecode rb = some r) : rowRaw (delimit x ++ w) rb = true ↔ ordered r.2 = true ∧
      r.1.2 < n ∧ ∀ s ∈ rs, pairOk K r s (E.any (joins r.1.1 s.1.1)) = true := by
  obtain ⟨hn, -⟩ := decode_pair_fields hx
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, IndependentSetBZeroCPG.row_eq hr,
    (Option.some.inj hn : decodeNat (firstFrame x) = n),
    allF_decode hw fun sb s hs => pairRaw_eq hx hr hs, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, and_assoc]

private theorem verify_iff {x w : Bits} {n K : ℕ} {E : List (ℕ × ℕ)} {rs : List Row}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ Valid (n, E, K) rs := by
  classical
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  have hpos : (!(afterFrame (afterFrame x)).isEmpty) = true ↔ 0 < K := by
    rw [← (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = K),
      Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
    simp
  have hrep := allF_decode (P := represented) (c := w) he
    (Q := fun e => decide (Listed rs e.1 ∧ Listed rs e.2)) fun b e hb => by
      rw [Bool.eq_iff_iff, IndependentSetBZeroCPG.represented_iff hw hb, decide_eq_true_eq]
  have hrows := allF_decode (P := rowRaw) (c := delimit x ++ w) hw
    (Q := fun r => ordered r.2 && decide (r.1.2 < n) &&
      rs.all fun s => pairOk K r s (E.any (joins r.1.1 s.1.1))) fun b r hb => by
      rw [Bool.eq_iff_iff, rowRaw_iff hx hw hb]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  simp only [verify, instanceOk, rowsOk, hx, hw, Option.isSome_some, hrep, hrows,
    Bool.and_eq_true, true_and, hpos, IndependentSetBZeroCPG.simple_iff (k := K) hn he,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    (Option.some.inj hn : decodeNat (firstFrame x) = n),
    (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = K),
    List.all_eq_true, decide_eq_true_eq, and_assoc, Valid]

/-! ### Soundness -/

private theorem sound {n K : ℕ} {E : List (ℕ × ℕ)} {rs : List Row} (h : Valid (n, E, K) rs) :
    WellFormed (n, E, K) ∧ IndependentSetBoxicityTwoFeasible (n, E, K) := by
  classical
  obtain ⟨hw, hk, hkn, he, hr⟩ := h
  dsimp only at hk hkn he hr
  -- Every listed box lies left of `top` on the first axis.
  obtain ⟨top, left⟩ : ∃ top, ∀ r ∈ rs, r.2.2.1 < top :=
    ⟨(rs.map fun r => r.2.2.1).sum + 1, fun r h =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem h))⟩
  -- A vertex without a row gets slot `0` and a point box right of every listed box.
  let far (u : Fin n) : Row := ((u.val, 0), ((top + u.val, 0), (top + u.val, 0)))
  let R (u : Fin n) : Row := if h : Listed rs u.val then Classical.choose h else far u
  have listed (u : Fin n) (h : Listed rs u.val) : R u ∈ rs ∧ (R u).1.1 = u.val := by
    have hc := Classical.choose_spec h
    simp only [R, h, ↓reduceDIte]
    exact ⟨hc.1, hc.2.symm⟩
  have unlisted (u : Fin n) (h : ¬Listed rs u.val) : R u = far u := by simp only [R, h, ↓reduceDIte]
  have key (u : Fin n) : (R u).1.1 = u.val := by
    by_cases h : Listed rs u.val
    · exact (listed u h).2
    · rw [unlisted u h]
  have shape (u : Fin n) : ordered (R u).2 = true ∧ (R u).1.2 < n := by
    by_cases h : Listed rs u.val
    · exact ⟨(hr _ (listed u h).1).1, (hr _ (listed u h).1).2.1⟩
    · rw [unlisted u h]
      exact ⟨by simp [far, ordered], u.pos⟩
  have ends {u v : Fin n} (h : (Graph (n, E, K)).Adj u v) : Listed rs u.val ∧ Listed rs v.val := by
    rcases h.2 with h | h
    · exact he _ h
    · exact (he _ h).symm
  have both {u v : Fin n} (huv : u ≠ v) (hu : Listed rs u.val) (hv : Listed rs v.val) :
      (touch (R u).2 (R v).2 = true ↔ (Graph (n, E, K)).Adj u v) ∧
        (K ≤ (R u).1.2 → (R u).1.2 ≠ (R v).1.2) ∧
        ((Graph (n, E, K)).Adj u v → (R u).1.2 < K → (R v).1.2 < K → False) := by
    have hp := (hr _ (listed u hu).1).2.2 _ (listed v hv).1
    rw [pairOk_iff (by rw [key, key]; exact Fin.val_ne_of_ne huv), key, key,
      IndependentSetBZeroCPG.linked_iff (i := (n, E, K)) huv] at hp
    exact hp
  have apart {u v : Fin n} (huv : u ≠ v) (h : ¬(Listed rs u.val ∧ Listed rs v.val)) :
      touch (R u).2 (R v).2 = false := by
    rw [← Bool.not_eq_true, touch_iff_le]
    have hne := Fin.val_ne_of_ne huv
    by_cases hu : Listed rs u.val <;> by_cases hv : Listed rs v.val
    · exact absurd ⟨hu, hv⟩ h
    · have := left _ (listed u hu).1
      rw [unlisted v hv]
      simp only [far]
      omega
    · have := left _ (listed v hv).1
      rw [unlisted u hu]
      simp only [far]
      omega
    · rw [unlisted u hu, unlisted v hv]
      simp only [far]
      omega
  have adj (u v : Fin n) (huv : u ≠ v) :
      (Graph (n, E, K)).Adj u v ↔ touch (R u).2 (R v).2 = true := by
    by_cases h : Listed rs u.val ∧ Listed rs v.val
    · exact (both huv h.1 h.2).1.symm
    · rw [apart huv h]
      exact iff_of_false (fun ha => h (ends ha)) Bool.false_ne_true
  let S := Finset.univ.filter fun u : Fin n => (R u).1.2 < K
  have hS : (Sᶜ).card ≤ n - K := by
    have h := Finset.card_le_card_of_injOn (fun u => (R u).1.2) (t := Finset.Ico K n)
      (s := Sᶜ) (fun u hu => by
        have hu' : K ≤ (R u).1.2 := by simpa [S] using hu
        simpa using ⟨hu', (shape u).2⟩) (fun u hu v hv huv => by
        replace hu : K ≤ (R u).1.2 := by simpa [S] using hu
        replace hv : K ≤ (R v).1.2 := by simpa [S] using hv
        by_contra hne
        have hl (w : Fin n) (hw : K ≤ (R w).1.2) : Listed rs w.val := by
          by_contra hn
          rw [unlisted w hn] at hw
          simp only [far] at hw
          omega
        exact (both hne (hl u hu) (hl v hv)).2.1 hu huv)
    simpa using h
  refine ⟨⟨hw, ⟨fun u => corner (R u).2.1, fun u => corner (R u).2.2,
    fun u => corner_le (shape u).1, fun u v huv => ?_⟩, hk, hkn⟩, S, ?_, ?_⟩
  · exact (adj u v huv).trans (touch_iff_meet (shape u).1 (shape v).1)
  · have hc := Finset.card_compl S
    simp only [Fintype.card_fin] at hc
    dsimp only
    omega
  · intro u hu v hv huv ha
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    have hl := ends ha
    exact (both huv hl.1 hl.2).2.2 ha hu hv

/-! ### Completeness and the certificate size -/

private theorem complete {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K))
    (hf : IndependentSetBoxicityTwoFeasible (n, E, K)) :
    ∃ rs : List Row, Valid (n, E, K) rs ∧ rs.length = 2 * E.length ∧ ∀ r ∈ rs, Small n r := by
  obtain ⟨he, ⟨lo, hi, hlh, hadj⟩, hk, hkn⟩ := hw
  obtain ⟨s, hs, hind⟩ := hf
  obtain ⟨f, hfn, hfs, hfi⟩ := IndependentSetBZeroCPG.slots s hk hs
  obtain ⟨rx, hrx, hx⟩ :=
    IntervalGraphCompletionLineGraphs.ranks (fun v => (lo v).1) (fun v => (hi v).1)
  obtain ⟨ry, hry, hy⟩ :=
    IntervalGraphCompletionLineGraphs.ranks (fun v => (lo v).2) (fun v => (hi v).2)
  have cx (u v : Fin n) : rx (lo u).1 ≤ rx (hi v).1 ↔ (lo u).1 ≤ (hi v).1 :=
    hx u v _ (by simp) _ (by simp)
  have cy (u v : Fin n) : ry (lo u).2 ≤ ry (hi v).2 ↔ (lo u).2 ≤ (hi v).2 :=
    hy u v _ (by simp) _ (by simp)
  let box (v : Fin n) : Seg := ((rx (lo v).1, ry (lo v).2), (rx (hi v).1, ry (hi v).2))
  have hbox (v : Fin n) : ordered (box v) = true :=
    (ordered_iff _).mpr ⟨(cx v v).mpr (Prod.le_def.mp (hlh v)).1,
      (cy v v).mpr (Prod.le_def.mp (hlh v)).2⟩
  have meet (u v : Fin n) (huv : u ≠ v) :
      touch (box u) (box v) = true ↔ (Graph (n, E, K)).Adj u v := by
    rw [touch_iff_le]
    change ((rx (lo u).1 ≤ rx (hi v).1 ∧ rx (lo v).1 ≤ rx (hi u).1) ∧
      ry (lo u).2 ≤ ry (hi v).2 ∧ ry (lo v).2 ≤ ry (hi u).2) ↔ _
    rw [cx, cx, cy, cy, ← boxes_meet (hlh u) (hlh v)]
    exact (hadj u v huv).symm
  let R (v : Fin n) : Row := ((v.val, f v), box v)
  let ends : List (Fin n) := E.attach.flatMap fun e =>
    [⟨e.val.1, (he.2 _ e.property).1⟩, ⟨e.val.2, (he.2 _ e.property).2.1⟩]
  have mem₁ (e : ℕ × ℕ) (h : e ∈ E) : (⟨e.1, (he.2 _ h).1⟩ : Fin n) ∈ ends :=
    List.mem_flatMap.mpr ⟨⟨e, h⟩, List.mem_attach _ _, by simp⟩
  have mem₂ (e : ℕ × ℕ) (h : e ∈ E) : (⟨e.2, (he.2 _ h).2.1⟩ : Fin n) ∈ ends :=
    List.mem_flatMap.mpr ⟨⟨e, h⟩, List.mem_attach _ _, by simp⟩
  refine ⟨ends.map R, ⟨he, hk, hkn, fun e h => ⟨⟨_, List.mem_map_of_mem (mem₁ e h), rfl⟩,
    ⟨_, List.mem_map_of_mem (mem₂ e h), rfl⟩⟩, fun r hr => ?_⟩, ?_, fun r hr => ?_⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨hbox u, hfn u, fun t ht => ?_⟩
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
    by_cases huv : u = v
    · simp [pairOk, huv]
    rw [pairOk_iff (show (R u).1.1 ≠ (R v).1.1 from Fin.val_ne_of_ne huv),
      IndependentSetBZeroCPG.linked_iff (i := (n, E, K)) huv]
    exact ⟨meet u v huv, hfi u v huv, fun ha hu hv => hind ((hfs u).mp hu) ((hfs v).mp hv) huv ha⟩
  · simp [ends, List.length_flatMap, mul_comm]
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨u.isLt, hfn u, (hrx u).1, (hry u).1, (hrx u).2, (hry u).2⟩

/-- **INDEPENDENT SET on boxicity-2 graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem independentSetBoxicityTwo_mem_NP :
    independentSetBoxicityTwoDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := IndependentSetBoxicityTwoInstance) x with
  | none => simp [independentSetBoxicityTwoDec, hx, verify, instanceOk]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [independentSetBoxicityTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, h, hl, hb⟩ := complete hw hf
      exact ⟨bitEncode rs, IndependentSetBZeroCPG.certificate_length hx hl hb,
        (verify_iff hx (bitDecode_bitEncode rs)).mpr h⟩
    · rintro ⟨w, -, h⟩
      have hd : (bitDecode (α := List Row) w).isSome := by
        simp only [verify, rowsOk, Bool.and_eq_true] at h
        exact h.2.1.1
      obtain ⟨rs, hr⟩ := Option.isSome_iff_exists.mp hd
      exact sound ((verify_iff hx hr).mp h)

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBoxicityTwo
