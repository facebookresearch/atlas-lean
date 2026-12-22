/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.Approximation.KnapsackDensity
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ProductComparison
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuous multiple choice knapsack belongs to NP

Fix one choice from each block. Filling in density order, including items too large to fit
whole, does at least as well as any feasible fractional solution on that choice. This fill has
a common denominator `d` equal to one or to the size of the first item that does not fit.

The certificate gives `d` and one pair `(a, b)` of scaled weight and value per block. A block
must contain an item `(s, v)` with `a ≤ d * s` and `b * s ≤ a * v`. Taking the fraction
`a / (d * s)` thus realises at least the promised value. This avoids encoding rationals or
checking a sorting order. The verifier uses frame loops, binary product comparisons and the
sum field of the PARTITION reduction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Algorithms.Lean.TimeM.Knapsack
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private abbrev Pair := ℕ × ℕ
private abbrev Cert := ℕ × List Pair

private def compatible (d : ℕ) (e u : Pair) : Prop :=
  e.1 ≤ d * u.1 ∧ e.2 * u.1 ≤ e.1 * u.2

private def validBlock (d : ℕ) (e : Pair) (g : List Pair) : Prop :=
  (∀ u ∈ g, 0 < u.1 ∧ 0 < u.2) ∧ ∃ u ∈ g, compatible d e u

private def valid (i : ContinuousMultipleChoiceKnapsackInstance) (c : Cert) : Prop :=
  0 < i.2.1 ∧ 0 < i.2.2 ∧ 0 < c.1 ∧ List.Forall₂ (validBlock c.1) c.2 i.1 ∧
    (c.2.map Prod.fst).sum ≤ c.1 * i.2.1 ∧ c.1 * i.2.2 ≤ (c.2.map Prod.snd).sum

/-! ### Soundness -/

private theorem realise {d : ℕ} (hd : 0 < d) {es : List Pair} {gs : List (List Pair)}
    (h : List.Forall₂ (validBlock d) es gs) :
    (∀ g ∈ gs, g ≠ [] ∧ ∀ u ∈ g, 0 < u.1 ∧ 0 < u.2) ∧
    ∃ us : List Pair, List.Forall₂ (fun u g => u ∈ g) us gs ∧
      ∃ r : List ℚ, r.length = us.length ∧ (∀ q ∈ r, 0 ≤ q ∧ q ≤ 1) ∧
        d * (r.zipWith (fun q u => q * (u.1 : ℚ)) us).sum = ((es.map Prod.fst).sum : ℚ) ∧
        ((es.map Prod.snd).sum : ℚ) ≤ d * (r.zipWith (fun q u => q * (u.2 : ℚ)) us).sum := by
  induction h with
  | nil => exact ⟨by simp, [], .nil, [], by simp⟩
  | @cons e g es gs h _ ih =>
    obtain ⟨hp, u, hu, ha, hb⟩ := h
    obtain ⟨hw, us, hsel, r, hl, hr, hs, hv⟩ := ih
    have hs₀ := (hp u hu).1
    let q := (e.1 : ℚ) / (d * (u.1 : ℚ))
    have hq : q ≤ 1 := (div_le_one (by positivity : (0 : ℚ) < d * (u.1 : ℚ))).2
      (by exact_mod_cast ha)
    have hqs : (d : ℚ) * (q * u.1) = e.1 := by unfold q; field_simp
    have hqv : (e.2 : ℚ) ≤ d * (q * u.2) := by
      unfold q
      field_simp
      exact_mod_cast hb
    refine ⟨?_, u :: us, .cons hu hsel, q :: r, by simp [hl], ?_, ?_, ?_⟩
    · simpa only [List.forall_mem_cons] using And.intro
        (And.intro (List.ne_nil_of_mem hu) hp) hw
    · exact List.forall_mem_cons.mpr ⟨⟨by unfold q; positivity, hq⟩, hr⟩
    · simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, Nat.cast_add,
        mul_add, hqs, hs]
    · simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, Nat.cast_add, mul_add]
      exact add_le_add hqv hv

private theorem sound {i : ContinuousMultipleChoiceKnapsackInstance} {c : Cert} (h : valid i c) :
    WellFormed i ∧ ContinuousMultipleChoiceKnapsackFeasible i := by
  obtain ⟨hB, hK, hd, hblocks, hs, hv⟩ := h
  obtain ⟨hw, us, hu, r, hl, hr, hwgt, hval⟩ := realise hd hblocks
  have hd' : (0 : ℚ) < c.1 := by exact_mod_cast hd
  refine ⟨⟨hw, hB, hK⟩, us, hu, r, hl, hr, (mul_le_mul_iff_right₀ hd').mp ?_,
    (mul_le_mul_iff_right₀ hd').mp ?_⟩
  · rw [hwgt]; exact_mod_cast hs
  · exact le_trans (by exact_mod_cast hv) hval

/-! ### Small denominators -/

private theorem scaleFill (items : List Item) (ord : List (Fin items.length)) (B : ℕ) :
    ∃ d : ℕ, 0 < d ∧ (d = 1 ∨ ∃ u ∈ items, d = u.weight) ∧
      ∀ j, ∃ n ≤ d, (d : ℚ) * fracFill items ℚ ord B j = n := by
  induction ord generalizing B with
  | nil => exact ⟨1, by decide, .inl rfl, fun _ => ⟨0, by decide, by simp [fracFill]⟩⟩
  | cons i ord ih =>
    by_cases hi : (items.get i).weight ≤ B
    · obtain ⟨d, hd, hm, h⟩ := ih (B - (items.get i).weight)
      refine ⟨d, hd, hm, fun j => ?_⟩
      by_cases hj : j = i
      · exact ⟨d, le_rfl, by simp only [fracFill, hi, hj, ↓reduceIte, mul_one]⟩
      · simpa only [fracFill, hi, hj, ↓reduceIte] using h j
    · have hp : 0 < (items.get i).weight := by omega
      refine ⟨(items.get i).weight, hp, .inr ⟨_, List.get_mem items i, rfl⟩, fun j => ?_⟩
      by_cases hj : j = i
      · refine ⟨B, by omega, ?_⟩
        simp only [fracFill, hi, hj, ↓reduceIte]
        field_simp
      · exact ⟨0, Nat.zero_le _, by simp only [fracFill, hi, hj, ↓reduceIte, mul_zero,
          Nat.cast_zero]⟩

private def pairOf (u : Item) : Pair := (u.weight, u.value)

private theorem total_eq (items : List Item) (r : List ℚ) (hl : r.length = items.length)
    (f : Pair → ℕ) :
    (r.zipWith (fun q u => q * (f u : ℚ)) (items.map pairOf)).sum =
      ∑ j : Fin items.length, r.get (j.cast hl.symm) * (f (pairOf (items.get j)) : ℚ) := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hl]
  · intro j hj hj'
    simp [List.get_eq_getElem]

private theorem small (items : List Item) (gs : List (List Pair)) (B K N : ℕ)
    (hw : WellFormed (gs, B, K)) (hsel : List.Forall₂ (fun u g => u ∈ g) (items.map pairOf) gs)
    (hb : ∀ u ∈ items, u.weight < 2 ^ (N + 1) ∧ u.value < 2 ^ (N + 1))
    (r : List ℚ) (hl : r.length = items.length) (hr : ∀ q ∈ r, 0 ≤ q ∧ q ≤ 1)
    (hs : (r.zipWith (fun q u => q * (u.1 : ℚ)) (items.map pairOf)).sum ≤ (B : ℚ))
    (hv : (K : ℚ) ≤ (r.zipWith (fun q u => q * (u.2 : ℚ)) (items.map pairOf)).sum) :
    ∃ c : Cert, valid (gs, B, K) c ∧ c.1.size ≤ N + 1 ∧
      ∀ e ∈ c.2, e.1.size ≤ 2 * (N + 1) ∧ e.2.size ≤ 2 * (N + 1) := by
  have hlen : items.length = gs.length := by simpa using hsel.length_eq
  have hm (j : Fin items.length) : pairOf (items.get j) ∈ gs.get (j.cast hlen) := by
    simpa [List.get_eq_getElem] using hsel.get (i := j.val) (by simp) (by rw [← hlen]; exact j.isLt)
  have hp : ∀ u ∈ items, 0 < u.weight := by
    intro u hu
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hu
    exact ((hw.1 _ (List.get_mem gs (j.cast hlen))).2 _ (hm j)).1
  let ord := densityOrder items (2 ^ (N + 1))
  have hnd := nodup_densityOrder items (2 ^ (N + 1))
  let y := fun j : Fin items.length => r.get (j.cast hl.symm)
  have hy : FracFeasible items B y := by
    rw [total_eq items r hl Prod.fst] at hs
    exact ⟨fun j => hr _ (List.get_mem _ _), hs⟩
  have ho := fracFill_optimal items ord hnd (pairwise_densityOrder items hp _) B y hy
    (fun j hj => absurd ((mem_densityOrder items _ j).mpr (hb _ (List.get_mem items j)).1.le) hj)
  rw [total_eq items r hl Prod.snd] at hv
  have hval : (K : ℚ) ≤ fracValue items (fracFill items ℚ ord B) := le_trans hv ho
  have hwgt := fracWeight_fracFill_le (K := ℚ) items ord hnd B
  obtain ⟨d, hd, hm', hscale⟩ := scaleFill items ord B
  have hd' : d < 2 ^ (N + 1) := by
    rcases hm' with rfl | ⟨u, hu, rfl⟩
    · exact one_lt_pow₀ (by decide) (by omega)
    · exact (hb _ hu).1
  choose n hn he using hscale
  let entry := fun j : Fin items.length => (n j * (items.get j).weight, n j * (items.get j).value)
  refine ⟨(d, List.ofFn entry), ⟨hw.2.1, hw.2.2, hd, ?_, ?_, ?_⟩, Nat.size_le.mpr hd', ?_⟩
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp [hlen], fun k hk hk' => ?_⟩
    let j : Fin items.length := ⟨k, by simpa using hk⟩
    refine ⟨(hw.1 _ (List.get_mem gs ⟨k, hk'⟩)).2, _, hm j, ?_⟩
    rw [List.get_ofFn]
    change n j * (items.get j).weight ≤ d * (items.get j).weight ∧
      n j * (items.get j).value * (items.get j).weight ≤
        n j * (items.get j).weight * (items.get j).value
    exact ⟨Nat.mul_le_mul_right _ (hn j), le_of_eq (by ring)⟩
  · have h := mul_le_mul_of_nonneg_left hwgt (Nat.cast_nonneg (α := ℚ) d)
    simp only [fracWeight, Finset.mul_sum, ← mul_assoc, he] at h
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, entry]
    exact_mod_cast h
  · have h := mul_le_mul_of_nonneg_left hval (Nat.cast_nonneg (α := ℚ) d)
    simp only [fracValue, Finset.mul_sum, ← mul_assoc, he] at h
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, entry]
    exact_mod_cast h
  · intro e he'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he'
    obtain ⟨hs', hv'⟩ := hb _ (List.get_mem items j)
    simp only [entry, Nat.size_le, two_mul, pow_add]
    exact ⟨Nat.mul_lt_mul_of_lt_of_lt ((hn j).trans_lt hd') hs',
      Nat.mul_lt_mul_of_lt_of_lt ((hn j).trans_lt hd') hv'⟩

/-! ### The certificate length in terms of the raw input -/

private theorem width {x : List Bool} {gs : List (List Pair)}
    (hx : bitDecode x = some gs) {g : List Pair} (hg : g ∈ gs) {u : Pair} (hu : u ∈ g) :
    max u.1.size u.2.size ≤ x.length + 1 := by
  let f := fun v : Pair => max v.1.size v.2.size - 1
  have hf : ∀ b v, bitDecode b = some v → f v ≤ b.length := by
    rintro b ⟨a, c⟩ h
    obtain ⟨p, q, rfl, hp, hq⟩ := decoded_pair_parts h
    have h₁ := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    have h₂ := Cslib.Complexity.FramedCNF.length_normalizeNat_le q
    simp only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, Option.some.inj hp, Option.some.inj hq] at h₁ h₂
    simp only [f, List.length_append, length_delimit]
    omega
  have h := sum_le_of_decode (fun l : List Pair => (l.map f).sum)
    (fun _ _ h => sum_le_of_decode f hf h) hx
  have h₁ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun l : List Pair => (l.map f).sum) hg)
  have h₂ := List.le_sum_of_mem (List.mem_map_of_mem (f := f) hu)
  have : f u ≤ x.length := h₂.trans (h₁.trans h)
  unfold f at this
  omega

private theorem certLength (N : ℕ) (c : Cert) (hl : c.2.length ≤ N) (hd : c.1.size ≤ N + 1)
    (hb : ∀ e ∈ c.2, e.1.size ≤ 2 * (N + 1) ∧ e.2.size ≤ 2 * (N + 1)) :
    (bitEncode c).length ≤ 20 * (N + 1) ^ 2 := by
  have h : ∀ es : List Pair, (∀ e ∈ es, e.1.size ≤ 2 * (N + 1) ∧ e.2.size ≤ 2 * (N + 1)) →
      (bitEncode es).length ≤ es.length * (12 * (N + 1) + 3) := by
    intro es
    induction es with
    | nil => intro; rw [List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
    | cons e es ih =>
      intro he
      obtain ⟨h₁, h₂⟩ := he e List.mem_cons_self
      have ht := ih (fun a ha => he _ (List.mem_cons_of_mem e ha))
      change (delimit (bitEncode e) ++ bitEncode es).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
        List.length_cons, Nat.succ_mul es.length]
      omega
  have h' := (h c.2 hb).trans (Nat.mul_le_mul_right _ hl)
  change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem complete {x : List Bool} {i : ContinuousMultipleChoiceKnapsackInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : ContinuousMultipleChoiceKnapsackFeasible i) :
    ∃ c : Cert, valid i c ∧ (bitEncode c).length ≤ 20 * (x.length + 1) ^ 2 := by
  obtain ⟨gs, B, K⟩ := i
  obtain ⟨us, hsel, r, hl, hr, hs, hv⟩ := hf
  let items := us.map fun u => Item.mk u.1 u.2
  have he : items.map pairOf = us := by simp [items, pairOf, Function.comp_def]
  have hb : ∀ u ∈ items, u.weight < 2 ^ (x.length + 1) ∧ u.value < 2 ^ (x.length + 1) := by
    intro u hu
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hv'
    have h := width (decode_pair_fields hx).1 (List.get_mem gs (j.cast hsel.length_eq))
      (hsel.get j.isLt (by rw [← hsel.length_eq]; exact j.isLt))
    have := length_frames x
    simp only [List.get_eq_getElem] at h
    exact ⟨Nat.size_le.mp (by dsimp; omega), Nat.size_le.mp (by dsimp; omega)⟩
  obtain ⟨c, hc, hd, hb'⟩ := small items gs B K x.length hw (by rwa [he]) hb r
    (by simpa [items]) hr (by rwa [he]) (by rwa [he])
  exact ⟨c, hc, certLength _ c (hc.2.2.2.1.length_eq.le.trans (decoded_fst_list_length_le hx))
    hd hb'⟩

/-! ### Reading the two scaled totals -/

open Cslib.Complexity.PolynomialEncoding.FrameMap

-- A scan projecting one coordinate of a pair can run inside each certificate frame. The first
-- field of the PARTITION reduction then returns the sum of that column.
private theorem column {Q : Type} [Finite Q] (step : Q → Bool → Q × List Bool)
    (finish : Q → List Bool) (q : Q) (f : Pair → ℕ)
    (h : ∀ b e, bitDecode b = some e → decodeNat (scan step finish q b) = f e) :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ b (es : List Pair), bitDecode b = some es →
      decodeNat (F b) = (es.map f).sum := by
  refine ⟨_, ((polyFrameMap step finish q).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame, ?_⟩
  intro b es hb
  change (undelimitBlocks b).bind (List.mapM (bitDecode (α := Pair))) = some es at hb
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp hb
  have he : bs.map (fun p => decodeNat (scan step finish q p)) = es.map f := by
    clear hb hbs
    induction bs generalizing es with
    | nil => simp at hm; simp [← hm]
    | cons p ps ih =>
      rw [List.mapM_cons] at hm
      obtain ⟨e, he, hm⟩ := Option.bind_eq_some_iff.mp hm
      obtain ⟨l, hl, he'⟩ := Option.bind_eq_some_iff.mp hm
      change some (e :: l) = some es at he'
      cases Option.some.inj he'
      simp only [List.map_cons, h p e he, ih _ hl]
  have hh : bitDecode (α := List ℕ) (frameMap step finish q b) = some (es.map f) := by
    rw [blocks_decode_sound hbs, frameMap_frames, decode_list_nat, ← he,
      show (bs.map fun p => delimit (scan step finish q p)) =
        (bs.map (scan step finish q)).map delimit by simp [Function.comp_def],
      undelimitBlocks_flatten_delimit]
    simp [Function.comp_def]
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, hh, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit, decode_encodeNat]

private theorem totals (f : Pair → ℕ) (hf : f = Prod.fst ∨ f = Prod.snd) :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ b (es : List Pair), bitDecode b = some es →
      decodeNat (F b) = (es.map f).sum := by
  rcases hf with rfl | rfl
  · have h : ∀ b (e : Pair), bitDecode b = some e → decodeNat (firstFrame b) = e.1 :=
      fun _ _ h => Option.some.inj (decode_pair_fields h).1
    unfold firstFrame at h
    exact column _ _ _ _ h
  · have h : ∀ b (e : Pair), bitDecode b = some e → decodeNat (afterFrame b) = e.2 :=
      fun _ _ h => Option.some.inj (decode_pair_fields h).2
    unfold afterFrame at h
    exact column _ _ _ _ h

/-! ### The verifier on raw strings -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private def positive (s : List Bool) := decide (0 < decodeNat s)

private theorem polyPositive {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => positive (f s) := polyNatLt (polyConst []) hf

private def itemOK (_ u : List Bool) := positive (firstFrame u) && positive (afterFrame u)

-- The context holds the denominator followed by the scaled pair for the block.
private def fits (c u : List Bool) :=
  decide (decodeNat (firstFrame (afterFrame c)) * 1 ≤
    decodeNat (firstFrame c) * decodeNat (firstFrame u)) &&
  decide (decodeNat (afterFrame (afterFrame c)) * decodeNat (firstFrame u) ≤
    decodeNat (firstFrame (afterFrame c)) * decodeNat (afterFrame u))

private def blockOK (d e g : List Bool) :=
  allF itemOK [] g && anyF fits (delimit d ++ e) g

private theorem polyBlock : IsPolyTime fun s =>
    blockOK (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hitem : IsPolyTime fun s => itemOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyPositive (hA.comp hF)) (polyPositive (hA.comp hA))
  have hfits : IsPolyTime fun s => fits (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (polyNatMulLe ((hF.comp hA).comp hF) (polyConst [true]) (hF.comp hF) (hA.comp hF))
      (polyNatMulLe ((hF.comp hA).comp hA) (hA.comp hF) ((hF.comp hA).comp hF) (hA.comp hA))
  exact combine Bool.and (polyAllF hitem (polyConst []) (hA.comp hA))
    (polyAnyF hfits (polyPack hF (hA.comp hF)) (hA.comp hA))

private theorem block_iff {d e g : List Bool} {a : Pair} {us : List Pair}
    (he : bitDecode e = some a) (hg : bitDecode g = some us) :
    blockOK d e g = true ↔ validBlock (decodeNat d) a us := by
  have hi : allF itemOK [] g = us.all (fun u => decide (0 < u.1 ∧ 0 < u.2)) := by
    refine allF_decode hg fun b u h => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    simp [itemOK, positive, Option.some.inj h₁, Option.some.inj h₂]
  have hf : anyF fits (delimit d ++ e) g = us.any (fun u =>
      decide (a.1 ≤ decodeNat d * u.1 ∧ a.2 * u.1 ≤ a.1 * u.2)) := by
    refine anyF_decode hg fun b u h => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    obtain ⟨h₃, h₄⟩ := decode_pair_fields he
    simp [fits, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁, Option.some.inj h₂,
      Option.some.inj h₃, Option.some.inj h₄]
  simp [blockOK, hi, hf, validBlock, compatible]

private theorem blocks_iff {d es gs : List Bool} {as : List Pair} {ls : List (List Pair)}
    (he : bitDecode es = some as) (hg : bitDecode gs = some ls) :
    all2 blockOK d es gs = true ↔ List.Forall₂ (validBlock (decodeNat d)) as ls := by
  classical
  have h : all2 blockOK d es gs = (decide (as.length = ls.length) &&
      (as.zip ls).all fun p => decide (validBlock (decodeNat d) p.1 p.2)) := by
    refine all2_decode (Q := fun a g => decide (validBlock (decodeNat d) a g)) he hg ?_
    intro e g a us he' hg'
    rw [Bool.eq_iff_iff, decide_eq_true_eq, block_iff he' hg']
  rw [h, List.forall₂_iff_zip, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  simp only [decide_eq_true_eq, Prod.forall]

private def verify (S V : List Bool → List Bool) (p : List Bool × List Bool) : Bool :=
  let B := firstFrame (afterFrame p.1)
  let K := afterFrame (afterFrame p.1)
  let d := firstFrame p.2
  let es := afterFrame p.2
  (bitDecode (α := ContinuousMultipleChoiceKnapsackInstance) p.1).isSome &&
    (bitDecode (α := Cert) p.2).isSome && positive B && positive K && positive d &&
    all2 blockOK d es (firstFrame p.1) &&
    decide (decodeNat (S es) * 1 ≤ decodeNat d * decodeNat B) &&
    decide (decodeNat d * decodeNat K ≤ decodeNat (V es) * 1)

private theorem polyVerify {S V : List Bool → List Bool} (hs : IsPolyTime S) (hv : IsPolyTime V) :
    IsPolyTime (verify S V) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi := polyDecodable_prod (polyDecodable_list (polyDecodable_list hp)) hp
  have hc := polyDecodable_prod polyDecodable_nat (polyDecodable_list hp)
  have hB := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hK := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hd := hw.comp polyFirstFrame
  have he := hw.comp polyAfterFrame
  have h₀ := combine Bool.and (hi _ hx) (hc _ hw)
  have h₁ := combine Bool.and (combine Bool.and h₀ (polyPositive hB)) (polyPositive hK)
  have h₂ := combine Bool.and (combine Bool.and h₁ (polyPositive hd))
    (polyAll2 polyBlock hd he (hx.comp polyFirstFrame))
  have h₃ := combine Bool.and h₂ (polyNatMulLe (he.comp hs) (polyConst [true]) hd hB)
  have h := combine Bool.and h₃ (polyNatMulLe hd hK (he.comp hv) (polyConst [true]))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have hpw : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpw, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]
  rfl

private theorem verify_iff {S V : List Bool → List Bool}
    (hs : ∀ b (es : List Pair), bitDecode b = some es → decodeNat (S b) = (es.map Prod.fst).sum)
    (hv : ∀ b (es : List Pair), bitDecode b = some es → decodeNat (V b) = (es.map Prod.snd).sum)
    {x w : List Bool} {i : ContinuousMultipleChoiceKnapsackInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify S V (x, w) = true ↔ valid i c := by
  obtain ⟨hg, ht⟩ := decode_pair_fields hx
  obtain ⟨hB, hK⟩ := decode_pair_fields ht
  obtain ⟨hd, he⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and, positive,
    decide_eq_true_eq, blocks_iff he hg, hs _ _ he, hv _ _ he, mul_one, Option.some.inj hd,
    Option.some.inj hB, Option.some.inj hK, valid, and_assoc]

/-- **CONTINUOUS MULTIPLE CHOICE KNAPSACK belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem continuousMultipleChoiceKnapsack_mem_NP :
    continuousMultipleChoiceKnapsackDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨S, hs, hS⟩ := totals Prod.fst (.inl rfl)
  obtain ⟨V, hv, hV⟩ := totals Prod.snd (.inr rfl)
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify S V, polyVerify hs hv, fun x => ?_⟩
  cases hx : bitDecode (α := ContinuousMultipleChoiceKnapsackInstance) x with
  | none => simp [continuousMultipleChoiceKnapsackDec, hx, verify]
  | some i =>
    simp only [continuousMultipleChoiceKnapsackDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl, (verify_iff hS hV hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some c => exact sound ((verify_iff hS hV hx hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.ContinuousMultipleChoiceKnapsack
