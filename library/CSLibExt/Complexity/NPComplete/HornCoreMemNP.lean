/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HornCoreDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.OfFn

/-!
# HORN CORE belongs to NP

The certificate lists the selected rows, not a formula. A family of assignments is Horn
representable exactly when it is closed under pairwise conjunction. For each excluded assignment,
the least selected assignment above it, if one exists, supplies the head of a separating clause.
These clauses need never be written by the verifier.

The verifier checks distinctness, inclusion and closure by loops over framed rows. A certificate
in input order takes at most as many bits as the input. A passing certificate in any other order
can be put back in input order by filtering the input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HornCore

open Cslib.Logic.LegacyPL Cslib.Algorithms.SAT.Horn
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Computability (decodeNat)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyFromRaw)

/-! ### Separating an excluded assignment -/

private abbrev Rows := List (List Bool)

private theorem zip_and_ofFn {n : ℕ} (a b : Fin n → Bool) :
    List.zipWith Bool.and (List.ofFn a) (List.ofFn b) = List.ofFn (a ⊓ b) := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_zipWith, List.getElem_ofFn, Pi.inf_apply]
  exact (by decide : ∀ x y : Bool, (x && y) = x ⊓ y) _ _

-- A positive head is needed only if there is a selected extension of `a`. In that case a
-- minimal extension is least, since its meet with any other extension is still an extension.
private theorem separating_head {n : ℕ} {S : Set (Fin n → Bool)}
    (closed : ∀ b ∈ S, ∀ c ∈ S, b ⊓ c ∈ S) {a : Fin n → Bool} (ha : a ∉ S) :
    ∃ t : List (Fin n), (∀ i ∈ t, ∀ j ∈ t, i = j) ∧ (∀ i ∈ t, a i = false) ∧
      ∀ b ∈ S, a ≤ b → ∃ i ∈ t, b i = true := by
  let U := {b ∈ S | a ≤ b}
  by_cases h : U.Nonempty
  · obtain ⟨b, ⟨hb, hab⟩, hmin⟩ := U.toFinite.exists_minimal h
    have hba : ¬b ≤ a := fun h' => ha ((le_antisymm h' hab) ▸ hb)
    simp only [Pi.le_def, Bool.le_iff_imp, not_forall, exists_prop, Bool.not_eq_true] at hba
    obtain ⟨i, hbi, hai⟩ := hba
    refine ⟨[i], by simp, by simp [hai], fun c hc hac => ⟨i, by simp, ?_⟩⟩
    have hbc : b ≤ b ⊓ c := hmin ⟨closed b hb c hc, le_inf hab hac⟩ inf_le_left
    exact Bool.le_iff_imp.mp ((hbc.trans inf_le_right) i) hbi
  · exact ⟨[], by simp, by simp, fun b hb hab => (h ⟨b, hb, hab⟩).elim⟩

private theorem representable {n : ℕ} {M : Rows}
    (closed : ∀ b : Fin n → Bool, List.ofFn b ∈ M → ∀ c : Fin n → Bool, List.ofFn c ∈ M →
      List.ofFn (b ⊓ c) ∈ M) : ∃ φ, IsHornModelSet n M φ := by
  classical
  let S := {b : Fin n → Bool | List.ofFn b ∈ M}
  let Out := {a : Fin n → Bool // a ∉ S}
  choose t ht hfalse hforce using fun a : Out => separating_head (S := S) closed a.property
  let clause (a : Out) : CNFClause :=
    ((Finset.univ.filter fun i => a.val i).toList.map fun i => (i.val, false)) ++
      ((t a).map fun i => (i.val, true))
  have mem (a : Out) (l : ℕ × Bool) : l ∈ clause a ↔
      (∃ i, a.val i = true ∧ (i.val, false) = l) ∨ (∃ i ∈ t a, (i.val, true) = l) := by
    simp [clause]
  refine ⟨Finset.univ.toList.map clause, ?_, ?_, ?_⟩
  · intro C hC l hl m hm hl' hm'
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hC
    rcases (mem a l).mp hl with ⟨i, -, rfl⟩ | ⟨i, hi, rfl⟩
    · contradiction
    rcases (mem a m).mp hm with ⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩
    · contradiction
    rw [ht a i hi j hj]
  · intro C hC l hl
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hC
    rcases (mem a l).mp hl with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> exact i.isLt
  · intro b
    constructor
    · intro h
      by_contra hb
      let a : Out := ⟨b, hb⟩
      obtain ⟨l, hl, hs⟩ := h (clause a) (List.mem_map.mpr ⟨a, by simp, rfl⟩)
      rcases (mem a l).mp hl with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · change b i = true at hi
        simp [CNFLiteral.Satisfies, extend, hi] at hs
      · have hi' : b i = false := hfalse a i hi
        simp [CNFLiteral.Satisfies, extend, hi'] at hs
    · intro hb C hC
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hC
      by_cases hab : a.val ≤ b
      · obtain ⟨i, hi, hbi⟩ := hforce a b hb hab
        exact ⟨_, (mem a _).mpr (.inr ⟨i, hi, rfl⟩), by simp [CNFLiteral.Satisfies, extend, hbi]⟩
      · simp only [Pi.le_def, Bool.le_iff_imp, not_forall, exists_prop, Bool.not_eq_true] at hab
        obtain ⟨i, hi, hbi⟩ := hab
        exact ⟨_, (mem a _).mpr (.inl ⟨i, hi, rfl⟩), by simp [CNFLiteral.Satisfies, extend, hbi]⟩

/-- A list of rows of length `n` is the model set of some Horn formula on `n` variables if and
only if it contains the pointwise conjunction of every two of its rows. -/
theorem exists_isHornModelSet_iff {n : ℕ} {M : List (List Bool)}
    (hlen : ∀ x ∈ M, x.length = n) :
    (∃ φ, IsHornModelSet n M φ) ↔ ∀ x ∈ M, ∀ y ∈ M, List.zipWith Bool.and x y ∈ M := by
  constructor
  · rintro ⟨φ, horn, -, models⟩ x hx y hy
    have row (r : List Bool) (hr : r.length = n) : ∃ f : Fin n → Bool, List.ofFn f = r := by
      subst n
      exact ⟨r.get, List.ofFn_get r⟩
    obtain ⟨a, rfl⟩ := row x (hlen x hx)
    obtain ⟨b, rfl⟩ := row y (hlen y hy)
    rw [zip_and_ofFn, ← models]
    intro C hC
    obtain ⟨l, hl, ha⟩ := (models a).mpr hx C hC
    obtain ⟨m, hm, hb⟩ := (models b).mpr hy C hC
    have he (i : ℕ) : extend (a ⊓ b) i = extend a i ⊓ extend b i := by
      unfold extend
      split <;> simp
    simp only [CNFClause.Satisfies, CNFLiteral.Satisfies, he] at ha hb ⊢
    by_cases h : l.2 = false
    · exact ⟨l, hl, by rw [ha, h]; simp⟩
    by_cases k : m.2 = false
    · exact ⟨m, hm, by rw [hb, k]; simp⟩
    have := horn C hC l hl m hm (by simpa using h) (by simpa using k)
    subst m
    exact ⟨l, hl, by rw [ha, hb, inf_idem]⟩
  · intro h
    exact representable fun b hb c hc => by rw [← zip_and_ofFn]; exact h _ hb _ hc

/-! ### Reading framed rows -/

-- Unlike a binary natural, a successfully decoded row or table has only one encoding.
private theorem canonical_list {α : Type} [BitstringEncoding α]
    (he : ∀ p a, bitDecode (α := α) p = some a → p = bitEncode a)
    {r : List Bool} {xs : List α} (h : bitDecode r = some xs) : r = bitEncode xs := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  have hh : List.Forall₂ (· = ·) ps (xs.map bitEncode) :=
    List.forall₂_map_right_iff.mpr ((List.mapM_eq_some_iff_forall₂.mp hm).imp he)
  rw [List.forall₂_eq_eq_eq] at hh
  rw [blocks_decode_sound hp, hh]
  rfl

private theorem canonical_rows {r : List Bool} {M : Rows} (h : bitDecode r = some M) :
    r = bitEncode M :=
  canonical_list (fun _ _ hr => canonical_list (fun _ _ hb => bool_eq_of_decode hb) hr) h

private theorem blocks_rows (M : Rows) :
    undelimitBlocks (bitEncode M) = some (M.map bitEncode) :=
  undelimitBlocks_flatten_delimit _

private def distinctRows (r : List Bool) := FrameCount.countCheck false r [true, true]

private theorem distinctRows_iff (M : Rows) : distinctRows (bitEncode M) = true ↔ M.Nodup := by
  have hinj : Function.Injective (bitEncode (α := List Bool)) :=
    Function.LeftInverse.injective (g := unframeBits) unframeBits_encode
  rw [← List.nodup_map_iff hinj, List.nodup_iff_count_eq_one]
  simp only [distinctRows, FrameCount.countCheck, blocks_rows, List.all_eq_true, beq_iff_eq,
    decide_eq_false_iff_not, List.length_cons, List.length_nil, not_le]
  refine forall₂_congr fun r hr => ?_
  have := List.count_pos_iff.mpr hr
  omega

-- Run a Boolean relation pointwise, requiring equal lengths.
private def pairs (f : Bool → Bool → Bool) (x y : List Bool) :=
  all2 (fun _ p q => f (p.headD false) (q.headD false)) [] x y

private theorem pairs_eq (f : Bool → Bool → Bool) (x y : List Bool) :
    pairs f (bitEncode x) (bitEncode y) =
      (decide (x.length = y.length) && (x.zip y).all fun p => f p.1 p.2) := by
  refine all2_decode (Q := f) (bitDecode_bitEncode x) (bitDecode_bitEncode y) ?_
  intro p q a b hp hq
  rw [bool_eq_of_decode hp, bool_eq_of_decode hq]
  rfl

private theorem pairs_cons (f : Bool → Bool → Bool) (a b : Bool) (x y : List Bool) :
    pairs f (bitEncode (a :: x)) (bitEncode (b :: y)) =
      (f a b && pairs f (bitEncode x) (bitEncode y)) := by
  simp [pairs_eq, Bool.and_left_comm]

-- To check z = x ∧ y, check that z is zero off y and agrees with x on y. The second
-- comparison uses XOR so that only two rows at a time have to be traversed in lockstep.
private def meetTest (x y z : List Bool) : Bool :=
  pairs (fun b c => b || !c) y z &&
    pairs (fun b d => !(b && d)) y (bitEncode (List.zipWith xor (unframeBits x) (unframeBits z)))

private theorem meetTest_iff (x y z : List Bool) :
    meetTest (bitEncode x) (bitEncode y) (bitEncode z) = true ↔
      y.length ≤ x.length ∧ List.zipWith Bool.and x y = z := by
  simp only [meetTest, unframeBits_encode]
  induction y generalizing x z with
  | nil => cases z <;> simp [pairs_eq]
  | cons b y ih =>
    cases z with
    | nil => simp [pairs_eq]; cases x <;> simp
    | cons c z =>
      cases x with
      | nil => simp [pairs_eq]
      | cons a x =>
        simp only [List.zipWith_cons_cons, pairs_cons, Bool.and_eq_true, List.length_cons,
          Nat.succ_le_succ_iff, List.cons.injEq]
        specialize ih x z
        rw [Bool.and_eq_true] at ih
        have bit : (b || !c) = true ∧ (!(b && xor a c)) = true ↔ (a && b) = c := by
          cases a <;> cases b <;> cases c <;> decide
        rw [and_and_and_comm, bit, ih, and_left_comm]

private def hit (p z : List Bool) : Bool := meetTest (firstFrame p) (afterFrame p) z

private def hasMeet (M x y : List Bool) : Bool := anyF hit (delimit x ++ y) M

private theorem hasMeet_iff (M : Rows) (x y : List Bool) :
    hasMeet (bitEncode M) (bitEncode x) (bitEncode y) = true ↔
      y.length ≤ x.length ∧ List.zipWith Bool.and x y ∈ M := by
  simp [hasMeet, anyF, blocks_rows, List.any_eq_true, hit, meetTest_iff, and_left_comm]

-- A pair of identical rows can reuse the meet test as an equality test since x ∧ x = x.
private def rowIn (M x : List Bool) := hasMeet M x x

private theorem rowIn_iff (M : Rows) (x : List Bool) :
    rowIn (bitEncode M) (bitEncode x) = true ↔ x ∈ M := by
  simp [rowIn, hasMeet_iff]

private def closedRows (w : List Bool) :=
  allF (fun r x => allF (fun p y => hasMeet (firstFrame p) (afterFrame p) y)
    (delimit r ++ x) r) w w

private theorem closedRows_iff {n : ℕ} {M : Rows} (hl : ∀ x ∈ M, x.length = n) :
    closedRows (bitEncode M) = true ↔ ∃ φ, IsHornModelSet n M φ := by
  rw [exists_isHornModelSet_iff hl]
  simp only [closedRows, allF, blocks_rows, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, firstFrame_delimit, afterFrame_delimit, hasMeet_iff]
  exact forall₂_congr fun x hx => forall₂_congr fun y hy => and_iff_right (by rw [hl x hx, hl y hy])

/-! ### The certificate verifier -/

private def verify (q : List Bool × List Bool) : Bool :=
  let n := firstFrame q.1
  let r := firstFrame (afterFrame q.1)
  let k := afterFrame (afterFrame q.1)
  let w := q.2
  (bitDecode (α := HornCoreInstance) q.1).isSome && (bitDecode (α := Rows) w).isSome &&
    allF frameCountEq n r && distinctRows r && decide (decodeNat [] < decodeNat k) &&
    distinctRows w && allF rowIn r w && (frameLt k w || frameCountEq k w) && closedRows w

private theorem verify_iff {x w : List Bool} {i : HornCoreInstance} {T : Rows}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = true ↔ WellFormed i ∧ T.Nodup ∧ T ⊆ i.2.1 ∧ i.2.2 ≤ T.length ∧
      ∃ φ, IsHornModelSet i.1 T φ := by
  obtain ⟨n, M, k⟩ := i
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨hM, hk⟩ := decode_pair_fields hr
  have hn' : decodeNat (firstFrame x) = n := Option.some.inj hn
  have hk' : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hk
  have lengths : allF frameCountEq (firstFrame x) (bitEncode M) = true ↔
      ∀ a ∈ M, a.length = n := by
    simp [allF, blocks_rows, frameCountEq_decode (bitDecode_bitEncode _), hn']
  have subset : allF rowIn (bitEncode M) (bitEncode T) = true ↔ T ⊆ M := by
    simp [allF, blocks_rows, rowIn_iff, List.subset_def]
  have bound : (k < T.length ∨ T.length = k) ↔ k ≤ T.length := by omega
  obtain rfl := canonical_rows hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, canonical_rows hM,
    Bool.and_eq_true, lengths, distinctRows_iff, hk', show decodeNat [] = 0 from rfl,
    decide_eq_true_eq, subset, Bool.or_eq_true, frameLt_decode hw, frameCountEq_decode hw,
    bound, WellFormed, and_assoc]
  refine and_congr_right fun hl => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun hs => and_congr_right fun _ => ?_
  exact closedRows_iff fun a ha => hl a (hs ha)

private theorem sound {x w : List Bool} (h : verify (x, w) = true) : hornCoreDec x = true := by
  cases hx : bitDecode (α := HornCoreInstance) x with
  | none => simp [verify, hx] at h
  | some i =>
    cases hw : bitDecode (α := Rows) w with
    | none => simp [verify, hw] at h
    | some T =>
      obtain ⟨hi, hnd, hsub, hlen, φ, hhorn, hvars, hmod⟩ := (verify_iff hx hw).mp h
      let U := i.2.1.filter (fun a => decide (a ∈ T))
      have mem (a : List Bool) : a ∈ U ↔ a ∈ T := by
        simp [U, and_iff_right_of_imp (show a ∈ T → a ∈ i.2.1 from fun ha => hsub ha)]
      simp only [hornCoreDec, hx, decide_eq_true_eq]
      exact ⟨hi, U, List.filter_sublist, ⟨φ, hhorn, hvars, fun a => (hmod a).trans (mem _).symm⟩,
        hlen.trans (hnd.length_le_of_subset fun a ha => (mem a).mpr ha)⟩

private theorem complete {x : List Bool} (h : hornCoreDec x = true) :
    ∃ w : List Bool, w.length ≤ x.length ∧ verify (x, w) = true := by
  unfold hornCoreDec at h
  cases hx : bitDecode (α := HornCoreInstance) x with
  | none => simp [hx] at h
  | some i =>
    simp only [hx, decide_eq_true_eq] at h
    obtain ⟨hi, T, hs, hmodel, hk⟩ := h
    refine ⟨bitEncode T, ?_, (verify_iff hx (bitDecode_bitEncode T)).mpr
      ⟨hi, hi.2.1.sublist hs, hs.subset, hk, hmodel⟩⟩
    have hM := (decode_pair_fields (decode_pair_fields hx).2).1
    have he : (bitEncode T).Sublist (bitEncode i.2.1) := ((hs.map bitEncode).map delimit).flatten
    refine he.length_le.trans ?_
    rw [← canonical_rows hM]
    have := length_frames (afterFrame x)
    have := length_afterFrame_le x
    omega

/-! ### Polynomial running time -/

private theorem polyPairs (f : Bool → Bool → Bool) {x y : List Bool → List Bool}
    (hx : IsPolyTime x) (hy : IsPolyTime y) : IsPolyTime fun s => pairs f (x s) (y s) := by
  unfold pairs
  apply polyAll2 _ (polyConst []) hx hy
  exact combine f (polyHead (polyAfterFrame.comp polyFirstFrame))
    (polyHead (polyAfterFrame.comp polyAfterFrame))

private theorem polyHasMeet {M x y : List Bool → List Bool}
    (hM : IsPolyTime M) (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => hasMeet (M s) (x s) (y s) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have ha := polyFirstFrame.comp polyFirstFrame
  have hb := polyFirstFrame.comp polyAfterFrame
  have hc := polyAfterFrame
  have hd := ((polyPair (ha.comp hu) (hc.comp hu)).comp ZipXor.isPolyTime_zipWith_xor).comp
    polyEncode
  have hh : IsPolyTime fun s => hit (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyPairs _ hb hc) (polyPairs _ hb hd)
  exact polyAnyF hh (polyPack hx hy) hM

private theorem polyClosed {w : List Bool → List Bool} (hw : IsPolyTime w) :
    IsPolyTime fun s => closedRows (w s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hInner : IsPolyTime fun s => allF (fun p y => hasMeet (firstFrame p) (afterFrame p) y)
      (delimit (firstFrame s) ++ afterFrame s) (firstFrame s) :=
    polyAllF (P := fun p y => hasMeet (firstFrame p) (afterFrame p) y)
      (polyHasMeet (hF.comp hF) (hF.comp hA) hA) (polyPack hF hA) hF
  exact polyAllF (P := fun r x => allF (fun p y => hasMeet (firstFrame p) (afterFrame p) y)
    (delimit r ++ x) r) hInner hw hw

private theorem polyDistinct {r : List Bool → List Bool} (hr : IsPolyTime r) :
    IsPolyTime fun s => distinctRows (r s) :=
  (polyPair hr (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)

private theorem polyVerify : IsPolyTime verify := by
  have table : PolyDecodable Rows := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have inst : PolyDecodable HornCoreInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod table polyDecodable_nat)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have hr := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have lengths := polyAllF (P := frameCountEq)
    (polyFrameCountEq polyFirstFrame polyAfterFrame) hn hr
  have contained := polyAllF (P := rowIn) (polyHasMeet polyFirstFrame polyAfterFrame polyAfterFrame)
    hr hw
  have bound := combine Bool.or (polyFrameLt hk hw) (polyFrameCountEq hk hw)
  have decoded := combine Bool.and (inst _ hx) (table _ hw)
  have wf := combine Bool.and (combine Bool.and (combine Bool.and decoded lengths)
    (polyDistinct hr)) (polyNatLt (polyConst []) hk)
  have ok := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and wf
    (polyDistinct hw)) contained) bound) (polyClosed hw)
  refine polyFromRaw ok ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **HORN CORE belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem hornCore_mem_NP :
    hornCoreDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  rw [Polynomial.eval_X]
  exact ⟨complete, fun ⟨_, _, h⟩ => sound h⟩

end MetaMathlibExt.Complexity.NPComplete.HornCore
