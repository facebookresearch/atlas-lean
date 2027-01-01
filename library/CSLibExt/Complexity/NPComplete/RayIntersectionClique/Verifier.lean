/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.LineTests
public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.Emit
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Tactic.Linarith

/-!
# A certificate for a clique of open rays

The certificate lists exactly `K` distinct pairs `(i,0)`. Each first field is an index into
the input list. The verifier checks every input direction and compares point sets at all
distinct positions, including positions outside the proposed clique. It uses the decoded
integers, not the raw strings, for both equality and intersection.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Test

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open BanksWinner (nodupRaw nodupRaw_pair polyNodupRaw)
open Build (Bits Bin)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- A list of pairs of naturals. A valid certificate lists one pair `(i, 0)` for each selected
position. -/
abbrev Cert := List (ℕ × ℕ)

private def Legal (rs : List Ray) :=
  (∀ ρ ∈ rs, proper ρ = true) ∧ (rs.map rayPoints).Nodup

private def Valid (a : RayIntersectionCliqueInstance) (q : Cert) : Prop :=
  Legal a.1 ∧ 0 < a.2 ∧ q.Nodup ∧ q.length = a.2 ∧
  (∀ p ∈ q, p.1 < a.1.length ∧ p.2 = 0) ∧
  ∀ p ∈ q, ∀ r ∈ q, ∀ hp : p.1 < a.1.length, ∀ hr : r.1 < a.1.length,
    p.1 ≠ r.1 → (rayPoints a.1[p.1] ∩ rayPoints a.1[r.1]).Nonempty

private theorem of_clique {a : RayIntersectionCliqueInstance} (hw : WellFormed a)
    (hf : RayIntersectionCliqueFeasible a) : ∃ q, Valid a q := by
  obtain ⟨S, hs, hc⟩ := hf
  obtain ⟨T, ht, hk⟩ := Finset.exists_subset_card_eq hs
  let pair := fun i : Fin a.1.length => (i.val, (0 : ℕ))
  have hi : Function.Injective pair := fun _ _ h => Fin.ext (congrArg Prod.fst h)
  refine ⟨T.toList.map pair, ⟨fun ρ hρ => (proper_iff ρ).mpr (hw.1 ρ hρ), hw.2.1⟩,
    hw.2.2.1, T.nodup_toList.map hi, by simp [hk], ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨i.isLt, rfl⟩
  · intro p hp r hr _ _ hne
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have h := hc (ht (Finset.mem_toList.mp hi)) (ht (Finset.mem_toList.mp hj))
      (fun h => hne (congrArg Fin.val h))
    rw [Graph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact h
    · rw [Set.inter_comm]
      exact h

private theorem to_clique {a : RayIntersectionCliqueInstance} {q : Cert} (h : Valid a q) :
    WellFormed a ∧ RayIntersectionCliqueFeasible a := by
  obtain ⟨⟨hp, hn⟩, hk, hd, he, hb, hc⟩ := h
  let ix : Fin q.length → Fin a.1.length := fun i =>
    ⟨(q.get i).1, (hb _ (List.get_mem _ _)).1⟩
  have hi : Function.Injective ix := by
    intro i j hij
    apply hd.injective_get
    exact Prod.ext (congrArg Fin.val hij) ((hb _ (List.get_mem _ i)).2.trans
      (hb _ (List.get_mem _ j)).2.symm)
  let S := Finset.univ.image ix
  have hs : S.card = a.2 := by simp [S, Finset.card_image_of_injective _ hi, he]
  have hle : a.2 ≤ a.1.length := by simpa [hs] using Finset.card_le_univ S
  refine ⟨⟨fun ρ hρ => (proper_iff ρ).mp (hp _ hρ), hn, hk, hle⟩, S, hs.ge, ?_⟩
  intro i hi j hj hne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
  rw [Graph, SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl (hc _ (List.get_mem _ i) _ (List.get_mem _ j) (ix i).isLt (ix j).isLt
    (fun h => hne (Fin.ext h)))⟩

private def rawPair (x : Bits) : ℕ × ℕ := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def rawVec (x : Bits) : Vec := (rawPair (firstFrame x), rawPair (afterFrame x))

private def raw (x : Bits) : Ray := (rawVec (firstFrame x), rawVec (afterFrame x))

private theorem pair_eq {x : Bits} {p : ℕ × ℕ} (h : bitDecode x = some p) : rawPair x = p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem vec_eq {x : Bits} {v : Vec} (h : bitDecode x = some v) : rawVec x = v := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  rw [rawVec, pair_eq h₁, pair_eq h₂]

private theorem raw_eq {x : Bits} {ρ : Ray} (h : bitDecode x = some ρ) : raw x = ρ := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  rw [raw, vec_eq h₁, vec_eq h₂]

private def atIndex (xs : Bits) (i : ℕ) := frameAt (encodeNat i) xs

private def every (xs : Bits) (p : ℕ → Bits → Bool) : Bool :=
  !((List.range xs.length).any fun i => frameLt (encodeNat i) xs && !p i (atIndex xs i))

/-- `frameAt_decode` specialized to the canonical encoding of an in-range index. -/
private theorem atIndex_eq {α : Type} [BitstringEncoding α] {xs : Bits} {l : List α}
    (h : bitDecode xs = some l) (i : Fin l.length) :
    bitDecode (atIndex xs i.val) = some (l.get i) := by
  have hi : decodeNat (encodeNat i.val) < l.length := by simp
  simpa [atIndex] using frameAt_decode h hi

private theorem every_iff {α : Type} [BitstringEncoding α] {xs : Bits} {l : List α}
    (h : bitDecode xs = some l) (p : ℕ → Bits → Bool) :
    every xs p = true ↔ ∀ i : Fin l.length, p i.val (atIndex xs i.val) = true := by
  have hn := decoded_list_length_le h
  simp only [every, Bool.not_eq_true', List.any_eq_false, List.mem_range, frameLt_decode h,
    decode_encodeNat]
  constructor
  · intro hp i
    simpa [i.isLt] using hp i.val (i.isLt.trans_le hn)
  · intro hp i _
    by_cases hi : i < l.length
    · simp [hi, hp ⟨i, hi⟩]
    · simp [hi]

private def family (xs : Bits) : Bool :=
  every xs fun i s => proper (raw s) && every xs fun j t =>
    decide (i = j) || !same (raw s) (raw t)

private theorem family_iff {xs : Bits} {rs : List Ray} (h : bitDecode xs = some rs) :
    family xs = true ↔ Legal rs := by
  have hn : (rs.map rayPoints).Nodup ↔ Function.Injective (fun i => rayPoints (rs.get i)) := by
    rw [List.nodup_iff_injective_get]
    have he : (rs.map rayPoints).length = rs.length := by simp
    constructor
    · intro hi i j hij
      have he' : Fin.cast he.symm i = Fin.cast he.symm j := by
        apply hi
        simpa [List.get_eq_getElem] using hij
      have hval := congrArg Fin.val he'
      exact Fin.ext hval
    · intro hi i j hij
      have he' : Fin.cast he i = Fin.cast he j := by
        apply hi
        simpa [List.get_eq_getElem] using hij
      have hval := congrArg Fin.val he'
      exact Fin.ext hval
  rw [Legal, hn, family, every_iff h]
  simp only [Bool.and_eq_true, every_iff h, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', raw_eq (atIndex_eq h _)]
  constructor
  · intro hh
    refine ⟨?_, ?_⟩
    · intro ρ hρ
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hρ
      exact (hh i).1
    · intro i j hij
      rcases (hh i).2 j with e | e
      · exact Fin.ext e
      · exact (Bool.eq_false_iff.mp e ((same_iff (hh i).1 _).mpr hij)).elim
  · rintro ⟨hp, hi⟩ i
    have h' := hp _ (rs.get_mem i)
    refine ⟨h', fun j => ?_⟩
    by_cases he : i = j
    · exact Or.inl (congrArg Fin.val he)
    · exact Or.inr (Bool.eq_false_iff.mpr fun hs => he (hi ((same_iff h' _).mp hs)))

private def fields (xs w : Bits) : Bool := every w fun _ e =>
  frameLt (firstFrame e) xs && decide (decodeNat (afterFrame e) = 0)

private def edges (xs w : Bits) : Bool := every w fun _ e => every w fun _ d =>
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame d)) ||
    meets (raw (frameAt (firstFrame e) xs)) (raw (frameAt (firstFrame d) xs))

private def check (x w : Bits) : Bool :=
  let xs := firstFrame x
  let k := afterFrame x
  family xs && (decide (0 < decodeNat k) && (nodupRaw false w &&
    (frameCountEq k w && (fields xs w && edges xs w))))

private theorem fields_iff {xs w : Bits} {rs : List Ray} {q : Cert}
    (hx : bitDecode xs = some rs) (hw : bitDecode w = some q) :
    fields xs w = true ↔ ∀ p ∈ q, p.1 < rs.length ∧ p.2 = 0 := by
  rw [fields, every_iff hw]
  have h (i : Fin q.length) :
      (frameLt (firstFrame (atIndex w i)) xs &&
        decide (decodeNat (afterFrame (atIndex w i)) = 0)) = true ↔
        (q.get i).1 < rs.length ∧ (q.get i).2 = 0 := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (atIndex_eq hw i)
    simp [frameLt_decode hx, Option.some.inj h₁, Option.some.inj h₂]
  simp only [h]
  exact ⟨fun h p hp => by obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp; exact h i,
    fun h i => h _ (q.get_mem i)⟩

private theorem edges_iff {xs w : Bits} {rs : List Ray} {q : Cert}
    (hx : bitDecode xs = some rs) (hw : bitDecode w = some q)
    (hp : Legal rs) (hb : ∀ p ∈ q, p.1 < rs.length ∧ p.2 = 0) :
    edges xs w = true ↔ ∀ p ∈ q, ∀ r ∈ q, ∀ h : p.1 < rs.length, ∀ h' : r.1 < rs.length,
      p.1 ≠ r.1 → (rayPoints rs[p.1] ∩ rayPoints rs[r.1]).Nonempty := by
  let idx := fun i : Fin q.length => firstFrame (atIndex w i)
  have hi (i) : decodeNat (idx i) = (q.get i).1 :=
    Option.some.inj (decode_pair_fields (atIndex_eq hw i)).1
  have hl (i) := (hb _ (q.get_mem i)).1
  have he (i) : raw (frameAt (idx i) xs) = rs[(q.get i).1]'(hl i) := by
    have h := frameAt_decode hx (j := idx i) (by rw [hi]; exact hl i)
    simpa [hi] using raw_eq h
  have hf (i j) : (decide (decodeNat (idx i) = decodeNat (idx j)) ||
      meets (raw (frameAt (idx i) xs)) (raw (frameAt (idx j) xs))) = true ↔
      (q.get i).1 ≠ (q.get j).1 → (rayPoints (rs.get ⟨_, hl i⟩) ∩
        rayPoints (rs.get ⟨_, hl j⟩)).Nonempty := by
    rw [he, he, hi, hi, Bool.or_eq_true, decide_eq_true_eq, meets_iff (hp.1 _ (List.getElem_mem _))]
    tauto
  simp only [edges, every_iff hw]
  constructor
  · intro h p h₁ r h₂ _ _
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h₁
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp h₂
    exact (hf i j).mp (h i j)
  · intro h i j
    exact (hf i j).mpr (h _ (q.get_mem i) _ (q.get_mem j) (hl i) (hl j))

private theorem check_iff {x w : Bits} {a : RayIntersectionCliqueInstance} {q : Cert}
    (hx : bitDecode x = some a) (hw : bitDecode w = some q) : check x w = true ↔ Valid a q := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
  simp only [check, Bool.and_eq_true, family_iff h₁, decide_eq_true_eq, nodupRaw_pair hw,
    frameCountEq_decode hw, Option.some.inj h₂, fields_iff h₁ hw, Valid]
  exact and_congr_right fun hp => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun hb => edges_iff h₁ hw hp hb

private structure Scalar (z : Bits → Z) : Prop where
  first : Bin (fun w => (z w).1)
  second : Bin (fun w => (z w).2)

private structure Vector (v : Bits → Vec) : Prop where
  x : Scalar (fun w => (v w).1)
  y : Scalar (fun w => (v w).2)

variable {u v : Bits → Bits} {x y : Bits → Z} {s r : Bits → Vec}

/-- Normalize a decoded numeral by `polyEncodeAdd` with zero. -/
private theorem bin_raw (h : IsPolyTime u) : Bin (fun w => decodeNat (u w)) := by
  simpa only [Bin, decode_encodeNat, Nat.add_zero] using polyEncodeAdd h (polyConst (encodeNat 0))

private theorem pair_poly (h : IsPolyTime u) : Scalar (fun w => rawPair (u w)) :=
  ⟨bin_raw (h.comp polyFirstFrame), bin_raw (h.comp polyAfterFrame)⟩

private theorem vector_poly (h : IsPolyTime u) : Vector (fun w => rawVec (u w)) :=
  ⟨pair_poly (h.comp polyFirstFrame), pair_poly (h.comp polyAfterFrame)⟩

private theorem Scalar.add (hx : Scalar x) (hy : Scalar y) : Scalar (fun w => plus (x w) (y w)) :=
  ⟨hx.first.add hy.first, hx.second.add hy.second⟩

private theorem Scalar.sub (hx : Scalar x) (hy : Scalar y) : Scalar (fun w => minus (x w) (y w)) :=
  ⟨hx.first.add hy.second, hx.second.add hy.first⟩

private theorem Scalar.mul (hx : Scalar x) (hy : Scalar y) : Scalar (fun w => times (x w) (y w)) :=
  ⟨(hx.first.mul hy.first).add (hx.second.mul hy.second),
    (hx.first.mul hy.second).add (hx.second.mul hy.first)⟩

private theorem Scalar.eq (hx : Scalar x) : IsPolyTime (fun w => zero (x w)) := by
  have ⟨h₁, h₂⟩ := hx
  unfold Bin at h₁ h₂
  simpa only [zero, decode_encodeNat] using polyNatEq h₁ h₂

private theorem Scalar.gt (hx : Scalar x) : IsPolyTime (fun w => positive (x w)) := by
  have ⟨h₁, h₂⟩ := hx
  unfold Bin at h₁ h₂
  simpa only [positive, decode_encodeNat] using polyNatLt h₂ h₁

private theorem Vector.diff (hs : Vector s) (hr : Vector r) :
    Vector (fun w => Test.diff (s w) (r w)) := ⟨hr.x.sub hs.x, hr.y.sub hs.y⟩

private theorem Vector.det (hs : Vector s) (hr : Vector r) :
    Scalar (fun w => Test.det (s w) (r w)) :=
  (hs.x.mul hr.y).sub (hs.y.mul hr.x)

private theorem Vector.dot (hs : Vector s) (hr : Vector r) :
    Scalar (fun w => Test.dot (s w) (r w)) :=
  (hs.x.mul hr.x).add (hs.y.mul hr.y)

private theorem proper_poly (hu : IsPolyTime u) : IsPolyTime fun w => proper (raw (u w)) := by
  have h := vector_poly (hu.comp polyAfterFrame)
  exact polyNotB (combine Bool.and h.x.eq h.y.eq)

private theorem same_poly (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun w => same (raw (u w)) (raw (v w)) := by
  have h := (vector_poly (hu.comp polyFirstFrame)).diff (vector_poly (hv.comp polyFirstFrame))
  have ha := vector_poly (hu.comp polyAfterFrame)
  have hb := vector_poly (hv.comp polyAfterFrame)
  exact combine Bool.and (combine Bool.and h.x.eq h.y.eq)
    (combine Bool.and (ha.det hb).eq (ha.dot hb).gt)

private theorem meets_poly (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun w => meets (raw (u w)) (raw (v w)) := by
  have h := (vector_poly (hu.comp polyFirstFrame)).diff (vector_poly (hv.comp polyFirstFrame))
  have ha := vector_poly (hu.comp polyAfterFrame)
  have hb := vector_poly (hv.comp polyAfterFrame)
  have hd := ha.det hb
  have hj := h.det ha
  exact polyIteB hd.eq (combine Bool.and hj.eq (combine Bool.or (ha.dot hb).gt (h.dot ha).gt))
    (combine Bool.and ((h.det hb).mul hd).gt (hj.mul hd).gt)

private theorem every_poly {p : Bits → ℕ → Bits → Bool} (hu : IsPolyTime u)
    (hp : ∀ t : Bits → Bits, IsPolyTime t → ∀ i, PolyCount i → ∀ b, IsPolyTime b →
      IsPolyTime (fun w => p (t w) (i w) (b w))) : IsPolyTime fun w => every (u w) (p w) := by
  apply polyNotB
  apply (Build.Scan.range (PolyCount.length hu)).any (f := fun w i =>
    frameLt (encodeNat i) (u w) && !p w i (atIndex (u w) i))
  intro t ht i hi
  have h := ht.comp hu
  have ha : IsPolyTime (fun w => encodeNat (i w)) := hi.binary
  exact combine Bool.and (polyFrameLt ha h) (polyNotB (hp t ht i hi _ (polyFrameAt ha h)))

private theorem family_poly (hu : IsPolyTime u) : IsPolyTime (fun w => family (u w)) := by
  apply every_poly (p := fun w i s => proper (raw s) && every (u w) fun j t =>
    decide (i = j) || !same (raw s) (raw t)) hu
  intro a ha i hi s hs
  refine combine Bool.and (proper_poly hs) (every_poly (p := fun w j t =>
    decide (i w = j) || !same (raw (s w)) (raw t)) (ha.comp hu) ?_)
  intro b hb j hj t ht
  exact combine Bool.or ((Build.pull hi hb).eq hj) (polyNotB (same_poly (hb.comp hs) ht))

private theorem fields_poly (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun w => fields (u w) (v w) := by
  apply every_poly (p := fun w _ e => frameLt (firstFrame e) (u w) &&
    decide (decodeNat (afterFrame e) = 0)) hv
  intro t ht i hi e he
  refine combine Bool.and (polyFrameLt (he.comp polyFirstFrame) (ht.comp hu)) ?_
  simpa only [Function.comp_apply, decode_encodeNat] using
    polyNatEq (he.comp polyAfterFrame) (polyConst (encodeNat 0))

private theorem edges_poly (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun w => edges (u w) (v w) := by
  let p := fun xs e d => decide (decodeNat (firstFrame e) = decodeNat (firstFrame d)) ||
    meets (raw (frameAt (firstFrame e) xs)) (raw (frameAt (firstFrame d) xs))
  apply every_poly (p := fun w _ e => every (v w) fun _ d => p (u w) e d) hv
  intro t ht i hi e he
  apply every_poly (p := fun w _ d => p (u (t w)) (e w) d) (ht.comp hv)
  intro a ha j hj d hd
  have hx := (ha.comp ht).comp hu
  have h₁ := (ha.comp he).comp polyFirstFrame
  have h₂ := hd.comp polyFirstFrame
  exact combine Bool.or (polyNatEq h₁ h₂) (meets_poly (polyFrameAt h₁ hx) (polyFrameAt h₂ hx))

private theorem check_poly (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun w => check (u w) (v w) := by
  have hx := hu.comp polyFirstFrame
  have hk := hu.comp polyAfterFrame
  have hp : IsPolyTime (fun w => decide (0 < decodeNat (afterFrame (u w)))) := by
    simpa only [Function.comp_apply, decode_encodeNat] using polyNatLt (polyConst (encodeNat 0)) hk
  exact combine Bool.and (family_poly hx) (combine Bool.and hp
    (combine Bool.and (polyNodupRaw false hv) (combine Bool.and (polyFrameCountEq hk hv)
      (combine Bool.and (fields_poly hx hv) (edges_poly hx hv)))))

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := RayIntersectionCliqueInstance) p.1).isSome &&
    (bitDecode (α := Cert) p.2).isSome && check p.1 p.2

private theorem verify_poly : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hv := polyDecodable_prod h h
  have h₁ : PolyDecodable RayIntersectionCliqueInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hv hv)) polyDecodable_nat
  have h₂ : PolyDecodable Cert := polyDecodable_list h
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (h₁ _ hx) (h₂ _ hw)) (check_poly hx hw)) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem budget {x : Bits} {a : RayIntersectionCliqueInstance} {q : Cert}
    (hx : bitDecode x = some a) (hw : WellFormed a) (h : Valid a q) :
    (bitEncode q).length ≤ 20 * (x.length + 1) ^ 2 := by
  have hn : a.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hq : q.length ≤ x.length := h.2.2.2.1.trans_le (hw.2.2.2.trans hn)
  have hs (u : ℕ) : u.size ≤ u := Nat.size_le.mpr Nat.lt_two_pow_self
  have he (p : ℕ × ℕ) (hp : p ∈ q) : (bitEncode p).length ≤ 2 * x.length + 3 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := h.2.2.2.2.1 p hp
    have := hs p.1
    have := hs p.2
    omega
  have := MinimumEquivalentDigraph.length_encode_list_le _ _ he
  have := Nat.mul_le_mul_right (2 * (2 * x.length + 3) + 1) hq
  nlinarith

/-- The list of chosen positions gives a polynomially bounded certificate for the frozen
ray clique problem, including its input validity conditions. -/
theorem membership : rayIntersectionCliqueDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, verify_poly, fun x => ?_⟩
  cases hx : bitDecode (α := RayIntersectionCliqueInstance) x with
  | none => simp [rayIntersectionCliqueDec, verify, hx]
  | some a =>
    simp only [rayIntersectionCliqueDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨q, h⟩ := of_clique hw hf
      refine ⟨bitEncode q, by simpa using budget hx hw h, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (check_iff hx (bitDecode_bitEncode q)).mpr h
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some q =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at h
        exact to_clique ((check_iff hx hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Test
