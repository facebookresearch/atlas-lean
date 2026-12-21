/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution
public import CSLibExt.Computability.Complexity.Karp.SubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SublistSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# SUBSET SUM reduces to two-state, two-sample perfect phylogeny mixture deconvolution

We use the existing reduction to PARTITION. The construction here gives one character
frequency 1/2 in both samples. In the first sample, the other characters carry the doubled
partition entries with small, distinct tags in the low bits. In the second, their frequencies
are reciprocals of the tagged integers. This makes them pairwise incomparable and forces each
to be a child of either the root or the half-frequency character. Both groups must fit into
half the first sample, which is equivalent to an exact partition before tagging.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PerfectPhylogenyMixtureDeconvolution

open Domains.Biology.CancerGenomics.MultiStatePerfectPhylogeny
open Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution
open Finset

section Tree

variable {n : ℕ}

private def lab (n : ℕ) : Fin (n + 1) ≃ Label (Fin (n + 1)) 2 where
  toFun c := ⟨(c, 1), one_ne_zero⟩
  invFun y := y.1.1
  left_inv _ := rfl
  right_inv y := Subtype.ext (Prod.ext rfl ((show ∀ s : Fin 2, s ≠ 0 → 1 = s by decide) _ y.2))

private abbrev Tree (n : ℕ) := CompleteTree (Fin (n + 1)) 2
private abbrev V (n : ℕ) := Vertex (Fin (n + 1)) 2
private abbrev hub (n : ℕ) : V n := some (lab n 0)
private abbrev leaf (i : Fin n) := lab n i.succ

private def parent (S : Finset (Fin n)) (y : Label (Fin (n + 1)) 2) : V n :=
  Fin.cases none (fun i => if i ∈ S then hub n else none) ((lab n).symm y)

private def splitTree (S : Finset (Fin n)) : Tree n where
  parent := parent S
  reachesRoot y := by
    obtain ⟨c, rfl⟩ := (lab n).surjective y
    refine ⟨2, ?_⟩
    change (parent S (lab n c)).bind (parent S) = none
    cases c using Fin.cases with
    | zero => simp [parent]
    | succ i => by_cases h : i ∈ S <;> simp [parent, h, hub]

private theorem children_sum (T : Tree n) (v : V n) (f : Fin (n + 1) → ℝ) :
    ∑ x ∈ T.children v, f x.1.1 =
      (if T.parent (lab n 0) = v then f 0 else 0) +
        ∑ i ∈ univ.filter (fun i => T.parent (leaf i) = v), f i.succ := by
  rw [CompleteTree.children, sum_filter, ← Equiv.sum_comp (lab n), Fin.sum_univ_succ,
    sum_filter]
  rfl

private theorem tree_iff {F : Fin 2 → Fin (n + 1) → Fin 2 → ℝ}
    (hf : IsFrequencyTensor F) (hh : ∀ p, F p 0 1 = 1 / 2)
    (hs : ∀ i : Fin n, F 1 i.succ 1 < 1 / 2)
    (hanti : ∀ i j : Fin n, (∀ p, F p i.succ 1 ≤ F p j.succ 1) → i = j) :
    (∃ T : Tree n, T.Generates F) ↔
      ∃ S : Finset (Fin n), ∀ p, (∑ i ∈ S, F p i.succ 1) ≤ 1 / 2 ∧
        (∑ i ∈ Sᶜ, F p i.succ 1) ≤ 1 / 2 := by
  constructor
  · rintro ⟨T, ht⟩
    have sc := (T.mssc_iff_of_two F).mp ((T.generates_iff_mssc hf.2).mp ht)
    have edge {x y} (h : T.parent x = some y) (p : Fin 2) : F p x.1.1 1 ≤ F p y.1.1 1 :=
      (single_le_sum (f := fun z : Label (Fin (n + 1)) 2 => F p z.1.1 1)
        (fun z _ => hf.1 p z.1.1 1) (T.mem_children.mpr h)).trans ((sc p).2 y)
    have ne (x) (h : T.parent x = some x) : False :=
      T.not_anc_parent x (h.symm ▸ T.anc_refl _)
    have ph : T.parent (lab n 0) = none := by
      cases h : T.parent (lab n 0) with
      | none => rfl
      | some y =>
        obtain ⟨c, rfl⟩ := (lab n).surjective y
        cases c using Fin.cases with
        | zero => exact (ne _ h).elim
        | succ i => exact ((hs i).not_ge ((hh 1).symm.le.trans (edge h 1))).elim
    let S := univ.filter (fun i : Fin n => T.parent (leaf i) = hub n)
    have hc : univ.filter (fun i : Fin n => T.parent (leaf i) = none) = Sᶜ := by
      ext i
      simp only [S, mem_compl, mem_filter, mem_univ, true_and]
      cases h : T.parent (leaf i) with
      | none => simp [hub]
      | some y =>
        obtain ⟨c, rfl⟩ := (lab n).surjective y
        cases c using Fin.cases with
        | zero => simp [hub]
        | succ j =>
          obtain rfl := hanti i j (edge h)
          exact (ne _ h).elim
    refine ⟨S, fun p => ?_⟩
    have a := (sc p).2 (lab n 0)
    have b := (sc p).1
    rw [children_sum T _ (fun c => F p c 1), ph, ite_eq_right (by simp), zero_add] at a
    rw [children_sum T _ (fun c => F p c 1), ph, ite_eq_left rfl, hc, hh] at b
    exact ⟨a.trans_eq (hh p), by linarith⟩
  · rintro ⟨S, hS⟩
    refine ⟨splitTree S, (CompleteTree.generates_iff_mssc _ hf.2).mpr
      ((CompleteTree.mssc_iff_of_two _ _).mpr fun p => ⟨?_, ?_⟩)⟩
    · rw [children_sum _ _ (fun c => F p c 1)]
      have hc : univ.filter (fun i => (splitTree S).parent (leaf i) = none) = Sᶜ := by
        ext i; simp [splitTree, parent, leaf, hub]
      rw [hc, ite_eq_left (by simp [splitTree, parent]), hh]
      linarith [(hS p).2]
    · intro y
      obtain ⟨c, rfl⟩ := (lab n).surjective y
      rw [children_sum _ _ (fun c => F p c 1)]
      cases c using Fin.cases with
      | zero =>
        have hc : univ.filter (fun i => (splitTree S).parent (leaf i) = hub n) = S := by
          ext i; simp [splitTree, parent, leaf, hub]
        rw [hc, ite_eq_right (by simp [splitTree, parent]), zero_add]
        exact (hS p).1.trans_eq (hh p).symm
      | succ i =>
        have hc : univ.filter (fun j => (splitTree S).parent (leaf j) =
            some (lab n i.succ)) = ∅ := by
          ext j
          simp [splitTree, parent, leaf, hub, (Fin.succ_ne_zero i).symm]
        rw [hc, ite_eq_right (by simp [splitTree, parent]), sum_empty, add_zero]
        exact hf.1 _ _ _

end Tree

/-! ### The two rows -/

private def scale (n : ℕ) : ℕ := 2 ^ (2 * n + 4)
private def tag (n i : ℕ) : ℕ := 2 ^ (n + 1) + 2 ^ i
private def weight (n i a : ℕ) := scale n * a + tag n i
private def denom (n t : ℕ) := scale n * (2 * t + 1)

private def entry (second : Bool) (d w : ℕ) : ℕ × ℕ :=
  if second then (1, w) else (w, d)

private def row (second : Bool) (d n k : ℕ) (xs : List ℕ) :=
  xs.mapIdx fun i a => entry second d (weight n (k + i) a)

private def gadget (xs : List ℕ) (t : ℕ) : Instance :=
  let d := denom xs.length t
  ((1, 2) :: row false d xs.length 0 xs, (1, 2) :: row true d xs.length 0 xs)

private def wt (xs : List ℕ) (i : Fin xs.length) := weight xs.length i xs[i]

private theorem tag_bound {n : ℕ} (S : Finset (Fin n)) :
    2 * ∑ i ∈ S, tag n i < scale n := by
  have h := sum_le_card_nsmul S (fun i => tag n i) (2 ^ (n + 2)) (by
    intro i _
    have : 2 ^ i.val ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold tag
    rw [pow_succ 2 (n + 1)]
    omega)
  rw [smul_eq_mul] at h
  have hc : S.card < 2 ^ n :=
    lt_of_le_of_lt (show S.card ≤ n by simpa using card_le_univ S) Nat.lt_two_pow_self
  have h' := h.trans_lt (Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos _))
  rw [← pow_add] at h'
  unfold scale
  rw [show 2 * n + 4 = n + (n + 2) + 2 by omega, pow_add _ _ 2]
  omega

private theorem wt_lower (xs : List ℕ) (i : Fin xs.length) :
    2 * (xs.length + 1) < wt xs i := by
  have h : xs.length < 2 ^ xs.length := Nat.lt_two_pow_self
  have hp := Nat.two_pow_pos i.val
  unfold wt weight tag
  rw [pow_succ]
  omega

private theorem wt_injective (xs : List ℕ) : Function.Injective (wt xs) := by
  intro i j h
  have rem (k : Fin xs.length) : wt xs k % scale xs.length = tag xs.length k := by
    have hb := tag_bound {k}
    rw [sum_singleton] at hb
    rw [wt, weight, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have eq := (rem i).symm.trans ((congrArg (· % scale xs.length) h).trans (rem j))
  exact Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.add_left_cancel eq))

private theorem sum_wt (xs : List ℕ) (S : Finset (Fin xs.length)) :
    ∑ i ∈ S, wt xs i = scale xs.length * (∑ i ∈ S, xs[i]) + ∑ i ∈ S, tag xs.length i := by
  simp only [wt, weight, sum_add_distrib, mul_sum]

private theorem wellFormed {xs : List ℕ} {t : ℕ} (ht : xs.sum = 2 * t) :
    WellFormed (gadget xs t) := by
  have hd : 0 < denom xs.length t := by unfold denom scale; positivity
  have hw (i : Fin xs.length) : wt xs i ≤ denom xs.length t := by
    have h := xs.sum_getElem_le_sum {i}
    rw [sum_singleton, ht] at h
    have hb := tag_bound {i}
    rw [sum_singleton] at hb
    have := Nat.mul_le_mul_left (scale xs.length) h
    rw [wt, weight, denom, Nat.mul_add, Nat.mul_one]
    omega
  have ok (b : Bool) (q : ℕ × ℕ) (hq : q ∈ row b (denom xs.length t) xs.length 0 xs) :
      0 < q.2 ∧ q.1 ≤ q.2 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    have hi' : i < xs.length := by simpa [row] using hi
    have hl := wt_lower xs ⟨i, hi'⟩
    have hu := hw ⟨i, hi'⟩
    simp only [row, List.getElem_mapIdx, Nat.zero_add]
    cases b
    · exact ⟨hd, hu⟩
    · have hp : 0 < wt xs ⟨i, hi'⟩ := by omega
      exact ⟨hp, hp⟩
  refine ⟨by simp [gadget, row], fun q hq => ?_⟩
  simp only [gadget, List.mem_append, List.mem_cons] at hq
  rcases hq with (rfl | h) | (rfl | h)
  · decide
  · exact ok false q h
  · decide
  · exact ok true q h

private theorem capacity (xs : List ℕ) (t : ℕ) (S : Finset (Fin xs.length)) :
    (∑ i ∈ S, (wt xs i : ℝ) / denom xs.length t) ≤ 1 / 2 ↔ ∑ i ∈ S, xs[i] ≤ t := by
  have hd : 0 < (denom xs.length t : ℝ) := by unfold denom scale; positivity
  rw [← sum_div, div_le_div_iff₀ hd (by norm_num), one_mul, ← Nat.cast_sum]
  norm_cast
  rw [sum_wt, denom, Nat.mul_add, Nat.mul_one]
  have hb := tag_bound S
  have hp : 0 < scale xs.length := Nat.two_pow_pos _
  constructor
  · intro h
    by_contra! hn
    have hm := Nat.mul_le_mul_left (scale xs.length) (show t + 1 ≤ ∑ i ∈ S, xs[i] from hn)
    rw [Nat.mul_add, Nat.mul_one] at hm
    rw [Nat.mul_left_comm (scale _) 2 t] at h
    omega
  · intro h
    have hm := Nat.mul_le_mul_left (scale xs.length) h
    rw [← Nat.mul_assoc, Nat.mul_comm (scale _) 2, Nat.mul_assoc]
    omega

private theorem reciprocal_bound (xs : List ℕ) (S : Finset (Fin xs.length)) :
    ∑ i ∈ S, 1 / (wt xs i : ℝ) < 1 / 2 := by
  have hc : (S.card : ℝ) < xs.length + 1 := by
    exact_mod_cast Nat.lt_succ_of_le (show S.card ≤ xs.length by simpa using card_le_univ S)
  calc
    _ ≤ ∑ _i ∈ S, 1 / (2 * ((xs.length : ℝ) + 1)) := by
      apply sum_le_sum
      intro i _
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (wt_lower xs i).le)
    _ < 1 / 2 := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity)
        (by norm_num)]
      linarith

open BitstringEncoding

-- Expose the number of characters before indexing the tensor.
private noncomputable def freq (g : Instance) (m : ℕ) (p : Fin 2) (c : Fin m) (s : Fin 2) :=
  if s = 0 then 1 - stateOneFreq g p c else stateOneFreq g p c

private theorem accept_iff (g : Instance) (hg : WellFormed g) {m : ℕ} (hm : g.numChars = m) :
    IsFrequencyTensor (freq g m) ∧ (twoStateTwoSampleDec (bitEncode g) = true ↔
      ∃ T : CompleteTree (Fin m) 2, T.Generates (freq g m)) := by
  subst m
  refine ⟨isFrequencyTensor_tensor hg, ?_⟩
  simp [twoStateTwoSampleDec, hg]
  rfl

private theorem gadget_correct {xs : List ℕ} {t : ℕ} (ht : xs.sum = 2 * t) :
    twoStateTwoSampleDec (bitEncode (gadget xs t)) = true ↔
      ∃ s : List ℕ, s.Sublist xs ∧ s.sum = t := by
  obtain ⟨hf, ha⟩ := accept_iff _ (wellFormed ht) (m := xs.length + 1)
    (by simp [Instance.numChars, gadget, row])
  let F := freq (gadget xs t) (xs.length + 1)
  have hh (p : Fin 2) : F p 0 1 = 1 / 2 := by
    by_cases h : p = 0 <;> simp [F, freq, stateOneFreq, h, gadget]
  have h₀ (i : Fin xs.length) : F 0 i.succ 1 = (wt xs i : ℝ) / denom xs.length t := by
    simp [F, freq, stateOneFreq, gadget, row, i.isLt, entry, wt]
  have h₁ (i : Fin xs.length) : F 1 i.succ 1 = 1 / (wt xs i : ℝ) := by
    simp [F, freq, stateOneFreq, gadget, row, i.isLt, entry, wt]
  have hs (i : Fin xs.length) : F 1 i.succ 1 < 1 / 2 := by
    rw [h₁]; simpa using reciprocal_bound xs {i}
  have hanti (i j : Fin xs.length) (h : ∀ p, F p i.succ 1 ≤ F p j.succ 1) : i = j := by
    have hd : 0 < (denom xs.length t : ℝ) := by unfold denom scale; positivity
    have hp (k) : 0 < (wt xs k : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (wt_lower xs k)
    have a := h 0
    have b := h 1
    rw [h₀, h₀, div_le_div_iff_of_pos_right hd] at a
    rw [h₁, h₁, one_div_le_one_div (hp i) (hp j)] at b
    exact wt_injective xs (by exact_mod_cast le_antisymm a b)
  rw [ha, tree_iff hf hh hs hanti]
  have he : (List.finRange xs.length).map xs.get = xs := by rw [← List.ofFn_eq_map, List.ofFn_get]
  have sub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange xs.length) xs.get t
  rw [he] at sub
  rw [sub]
  refine exists_congr fun S => ?_
  have total : (∑ i ∈ S, xs[i]) + (∑ i ∈ Sᶜ, xs[i]) = 2 * t := by
    rw [sum_add_sum_compl]
    exact (Fin.sum_univ_getElem xs).trans ht
  change (∀ p, (∑ i ∈ S, F p i.succ 1) ≤ 1 / 2 ∧ (∑ i ∈ Sᶜ, F p i.succ 1) ≤ 1 / 2) ↔ _
  simp only [Fin.forall_fin_two, h₀, h₁, capacity, (reciprocal_bound xs _).le,
    List.mem_finRange, implies_true, true_and, and_true]
  change ((∑ i ∈ S, xs[i]) ≤ t ∧ (∑ i ∈ Sᶜ, xs[i]) ≤ t) ↔ (∑ i ∈ S, xs[i]) = t
  omega

/-! ### A polynomial-time writer for the rows -/

open ComplexityTheory Computability Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polySize polyLengthLe polyConst polyDecode polyEncode)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private abbrev Bits := List Bool

-- A shift leaves the code of zero empty. In particular zero-valued items still get their tags.
private def shift (k : ℕ) (a : Bits) : Bits :=
  if a.isEmpty then [] else List.replicate k false ++ a

private theorem shift_encode (k a : ℕ) : shift k (encodeNat a) = encodeNat (2 ^ k * a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.mul_zero]; rfl
  have hn : (encodeNat a).isEmpty = false := by
    rw [TM2Recursive.encodeNat_eq_cons ha.ne']; rfl
  simp only [shift, hn, Bool.false_eq_true, ↓reduceIte]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, Emit3.encodeNat_bit0 _ (by positivity), ← ih]; rfl

private theorem polyShift {k a : Bits → Bits} (hk : IsPolyTime k) (ha : IsPolyTime a) :
    IsPolyTime (fun x => shift (k x).length (a x)) := by
  have hz : IsPolyTime (fun x => List.replicate (k x).length false) := by
    simpa [Function.comp_def] using hk.comp (polySize Polynomial.X)
  exact polyIte (ha.comp polyIsEmpty) (polyConst []) (polyAppend hz ha)

private def count (xs : Bits) := marks [false] xs

private theorem count_encode (xs : List ℕ) :
    count (bitEncode xs) = List.replicate xs.length false := by
  unfold count
  change marks [false] (((xs.map bitEncode).map delimit).flatten) = _
  rw [marks_frames, List.flatten_replicate_singleton, List.length_map]

-- The two low set bits are in positions k and n+1; the payload starts at position 2n+4.
private def tagged (k rest a : Bits) : Bits :=
  k ++ ([true] ++ (rest ++ ([false, true] ++ shift (k ++ rest ++ [false, false, false]).length a)))

private theorem tagged_encode (k r a : ℕ) :
    tagged (List.replicate k false) (List.replicate r false) (encodeNat a) =
      encodeNat (weight (k + (r + 1)) k a) := by
  let y := 2 ^ (k + r + 3) * a
  have hw : weight (k + (r + 1)) k a = 2 ^ k * (2 * (2 ^ (r + 1) * (2 * y + 1)) + 1) := by
    unfold weight scale tag y
    rw [show 2 * (k + (r + 1)) + 4 = k + 1 + (r + 1) + 1 + (k + r + 3) by omega]
    simp only [pow_add, pow_one]
    ring
  have hs (i b : ℕ) : List.replicate i false ++ true :: encodeNat b =
      encodeNat (2 ^ i * (2 * b + 1)) := by
    rw [← shift_encode, Emit3.encodeNat_bit1]; rfl
  rw [hw, ← hs, ← hs]
  simp only [tagged, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, shift_encode, List.cons_append, List.nil_append, y]
  rw [List.replicate_succ', List.append_assoc]
  rfl

private def item (b : Bool) (d k xs : Bits) : Bits :=
  let w := tagged k (count (afterFrame xs)) (firstFrame xs)
  if b then delimit (encodeNat 1) ++ w else delimit w ++ d

private theorem polyItem (b : Bool) {d k xs : Bits → Bits} (hd : IsPolyTime d)
    (hk : IsPolyTime k) (hx : IsPolyTime xs) : IsPolyTime fun s => item b (d s) (k s) (xs s) := by
  have hr : IsPolyTime (fun s => count (afterFrame (xs s))) :=
    (hx.comp polyAfterFrame).comp (polyBlocks _ _ _)
  have hw : IsPolyTime (fun s => tagged (k s) (count (afterFrame (xs s))) (firstFrame (xs s))) :=
    polyAppend hk (polyAppend (polyConst _) (polyAppend hr (polyAppend (polyConst _)
      (polyShift (polyAppend (polyAppend hk hr) (polyConst _)) (hx.comp polyFirstFrame)))))
  cases b
  · exact polyPack hw hd
  · exact polyPack (polyConst _) hw

private theorem item_encode (b : Bool) (d k a : ℕ) (xs : List ℕ) :
    item b (encodeNat d) (List.replicate k false) (bitEncode (a :: xs)) =
      bitEncode (entry b d (weight (k + (xs.length + 1)) k a)) := by
  rw [item, bitEncode_cons, afterFrame_delimit, firstFrame_delimit, count_encode,
    BinaryNatEncoding.bitEncode_nat, tagged_encode]
  have pair (x y : ℕ) : bitEncode (x, y) = delimit (encodeNat x) ++ encodeNat y := rfl
  cases b <;> simp [entry, pair]

-- The four fields hold the denominator, the index in unary, the unread items and the
-- output so far. Padding pays for copying the denominator and the index at each step.
private def state (d k xs out : Bits) :=
  delimit d ++ (delimit k ++ (delimit xs ++ (delimit out ++
    List.replicate (32 * ((d ++ k ++ xs ++ xs).length + 1) ^ 2) false)))

private theorem polyState {d k xs out : Bits → Bits} (hd : IsPolyTime d) (hk : IsPolyTime k)
    (hx : IsPolyTime xs) (ho : IsPolyTime out) :
    IsPolyTime fun s => state (d s) (k s) (xs s) (out s) := by
  apply polyPack hd
  apply polyPack hk
  apply polyPack hx
  apply polyPack ho
  have hp := (polyAppend (polyAppend (polyAppend hd hk) hx) hx).comp
    (polySize (Polynomial.C 32 * (Polynomial.X + 1) ^ 2))
  convert hp using 2 with s
  simp only [Function.comp_apply]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]

private def pending (s : Bits) := firstFrame (afterFrame (afterFrame s))
private def output (s : Bits) := firstFrame (afterFrame (afterFrame (afterFrame s)))

private def nextState (b : Bool) (s : Bits) :=
  let d := firstFrame s
  let k := firstFrame (afterFrame s)
  let xs := pending s
  state d (false :: k) (afterFrame xs) (output s ++ delimit (item b d k xs))

-- The check makes the length bound unconditional, even on malformed loop states.
private def step (b : Bool) (s : Bits) :=
  if (pending s).isEmpty then s
  else if decide ((nextState b s).length ≤ s.length) then nextState b s else s

private theorem polyOutput : IsPolyTime output :=
  ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyStep (b : Bool) : IsPolyTime (step b) := by
  have hi : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have hk := polyAfterFrame.comp polyFirstFrame
  have hx : IsPolyTime pending := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hn : IsPolyTime (nextState b) := polyState polyFirstFrame
    (polyAppend (polyConst [false]) hk) (hx.comp polyAfterFrame)
    (polyAppend polyOutput ((polyItem b polyFirstFrame hk hx).comp polyDelimit))
  exact polyIte (hx.comp polyIsEmpty) hi (polyIte ((polyPair hi hn).comp polyLengthLe) hn hi)

private theorem step_le (b : Bool) (s : Bits) : (step b s).length ≤ s.length := by
  unfold step
  split_ifs <;> simp_all

private theorem count_le (xs : List ℕ) : xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]; omega

private theorem item_length (b : Bool) (d k : Bits) (a : ℕ) (xs : List ℕ) :
    (item b d k (bitEncode (a :: xs))).length ≤
      4 * (d.length + k.length + 2 * (bitEncode (a :: xs)).length + 1) + 16 := by
  have hc := count_le xs
  have h1 : (encodeNat 1).length = 1 := rfl
  simp only [item, bitEncode_cons, firstFrame_delimit, afterFrame_delimit, count_encode,
    tagged, shift, List.length_append, List.length_cons, List.length_nil, length_delimit]
  split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, length_delimit] <;> omega

private theorem step_cons (b : Bool) (d k out : Bits) (a : ℕ) (xs : List ℕ) :
    step b (state d k (bitEncode (a :: xs)) out) =
      state d (false :: k) (bitEncode xs) (out ++ delimit (item b d k (bitEncode (a :: xs)))) := by
  have hn : (bitEncode (a :: xs)).isEmpty = false := by
    rw [bitEncode_cons]; cases bitEncode a <;> rfl
  have he : nextState b (state d k (bitEncode (a :: xs)) out) =
      state d (false :: k) (bitEncode xs) (out ++ delimit (item b d k (bitEncode (a :: xs)))) := by
    simp only [nextState, pending, output, state, firstFrame_delimit, afterFrame_delimit,
      bitEncode_cons]
  have hl : (nextState b (state d k (bitEncode (a :: xs)) out)).length ≤
      (state d k (bitEncode (a :: xs)) out).length := by
    rw [he]
    have hit := item_length b d k a xs
    have hx : (bitEncode xs).length + 1 ≤ (bitEncode (a :: xs)).length := by
      rw [bitEncode_cons, List.length_append, length_delimit]; omega
    have hs := Nat.pow_le_pow_left (show
      d.length + (k.length + 1) + (bitEncode xs).length + (bitEncode xs).length + 1 + 1 ≤
        d.length + k.length + (bitEncode (a :: xs)).length + (bitEncode (a :: xs)).length + 1
      by omega) 2
    simp only [state, List.length_append, length_delimit, List.length_replicate, List.length_cons]
    nlinarith
  rw [step, show pending (state d k (bitEncode (a :: xs)) out) = bitEncode (a :: xs) by
    simp only [pending, state, firstFrame_delimit, afterFrame_delimit], hn,
    ite_eq_right (by decide), decide_eq_true hl, ite_eq_left rfl, he]

private theorem run_row (b : Bool) (d k : ℕ) (xs : List ℕ) (out : Bits)
    (m : ℕ) (hm : xs.length ≤ m) :
    output ((step b)^[m] (state (encodeNat d) (List.replicate k false) (bitEncode xs) out)) =
      out ++ bitEncode (row b d (k + xs.length) k xs) := by
  induction xs generalizing k out m with
  | nil =>
    have fix : step b (state (encodeNat d) (List.replicate k false) [] out) =
        state (encodeNat d) (List.replicate k false) [] out := by
      simp only [step, pending, state, firstFrame_delimit, afterFrame_delimit,
        List.isEmpty_nil, ↓reduceIte]
    rw [show bitEncode ([] : List ℕ) = [] by rfl, Function.iterate_fixed fix]
    simp only [output, state, firstFrame_delimit, afterFrame_delimit, row, List.mapIdx_nil,
      show bitEncode ([] : List (ℕ × ℕ)) = [] by rfl, List.append_nil]
  | cons a xs ih =>
    cases m with
    | zero => simp at hm
    | succ m =>
      rw [Function.iterate_succ_apply, step_cons, item_encode, ← List.replicate_succ,
        ih _ _ _ (by simpa using hm), List.append_assoc]
      have hrow : row b d (k + (a :: xs).length) k (a :: xs) =
          entry b d (weight (k + (xs.length + 1)) k a) ::
            row b d (k + 1 + xs.length) (k + 1) xs := by
        simp only [row, List.mapIdx_cons, List.length_cons, Nat.add_zero,
          show k + 1 + xs.length = k + (xs.length + 1) by omega]
        congr 2
        funext i x
        rw [show k + (i + 1) = k + 1 + i by omega]
      rw [hrow, bitEncode_cons]

private def writeRow (b : Bool) (d xs : Bits) :=
  let s := state d [] xs (delimit (bitEncode ((1, 2) : ℕ × ℕ)))
  output ((step b)^[(bitEncode s).length + 1] s)

private theorem polyWriteRow (b : Bool) {d xs : Bits → Bits} (hd : IsPolyTime d)
    (hx : IsPolyTime xs) : IsPolyTime fun s => writeRow b (d s) (xs s) := by
  have it := (polyStep b).iterate 0 (fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero]
    exact Nat.mul_le_mul_left _ (step_le b s))
  exact ((polyState hd (polyConst []) hx (polyConst _)).comp it).comp polyOutput

private theorem writeRow_encode (b : Bool) (d : ℕ) (xs : List ℕ) :
    writeRow b (encodeNat d) (bitEncode xs) =
      bitEncode ((1, 2) :: row b d xs.length 0 xs) := by
  unfold writeRow
  dsimp only
  rw [bitEncode_cons, ← Nat.zero_add xs.length]
  apply run_row b d 0 xs
  rw [length_bitEncode_bits]
  simp only [state, List.length_append, length_delimit]
  have := count_le xs
  omega

-- The membership map for PARTITION supplies the total and the doubled entries in binary.
private def convert (s : Bits) :=
  let xs := afterFrame s
  let z := count xs
  let d := shift (z ++ z ++ [false, false, false, false]).length (true :: firstFrame s)
  delimit (writeRow false d xs) ++ writeRow true d xs

private theorem polyConvert : IsPolyTime convert := by
  have hz : IsPolyTime (fun s => count (afterFrame s)) := polyAfterFrame.comp (polyBlocks _ _ _)
  have hd := polyShift (polyAppend (polyAppend hz hz) (polyConst [false, false, false, false]))
    (polyAppend (polyConst [true]) polyFirstFrame)
  exact polyPack (polyWriteRow false hd polyAfterFrame) (polyWriteRow true hd polyAfterFrame)

private theorem convert_encode (xs : List ℕ) (t : ℕ) :
    convert (encodeSS xs t) = bitEncode (gadget xs t) := by
  have he : encodeSS xs t = delimit (encodeNat t) ++ bitEncode xs := by
    simp only [encodeSS, bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]
  simp only [convert, he, afterFrame_delimit, firstFrame_delimit, count_encode,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    ← Emit3.encodeNat_bit1, shift_encode, ← two_mul, writeRow_encode]
  rfl

private theorem on_partition (as : List ℕ) :
    Partition.partitionDec (bitEncode as) =
      twoStateTwoSampleDec (convert (Partition.reduceToSubsetSum (bitEncode as))) := by
  have ht : (as.map (· * 2)).sum = 2 * as.sum := by
    simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
  rw [Bool.eq_iff_iff, Partition.partitionDec_bitEncode, Partition.reduceToSubsetSum,
    bitDecode_bitEncode]
  exact (Partition.feasible_iff_doubled_sublist as).trans (by
    rw [convert_encode]; exact (gadget_correct ht).symm)

/-- **SUBSET SUM reduces to two-state, two-sample PPMDP.** There is a polynomial-time many-one
reduction from SUBSET SUM (`Cslib.Complexity.Karp.subsetSumDec`: some sublist of the listed
natural numbers sums to the target) to `twoStateTwoSampleDec`, preserving the answer on every
bitstring, malformed encodings included.

Source: arXiv:1604.02605, Theorem 3 (hardness by reduction from SUBSET SUM: Supplementary
Section A.4). -/
public theorem subsetSumDec_polyManyOneRed_twoStateTwoSampleDec :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.Karp.subsetSumDec twoStateTwoSampleDec := by
  refine ⟨_, (Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyConvert, fun x => ?_⟩
  rw [Partition.reduceFromSubsetSum_correct]
  simp only [Function.comp_apply, Partition.reduceFromSubsetSum]
  split <;> exact on_partition _

end MetaMathlibExt.Complexity.NPComplete.PerfectPhylogenyMixtureDeconvolution
