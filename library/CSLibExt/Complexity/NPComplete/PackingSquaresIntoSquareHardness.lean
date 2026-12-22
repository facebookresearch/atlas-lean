/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PackingSquaresIntoSquareDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to packing squares into a square

Reduce binary PARTITION to square packing. For `n` weights of total `w`, put `d = 2w + 1`
and `t = nd + w`. Replace each weight `a` by a square of side `d + 2a` and add `n` squares
of side `d`. A balanced choice, padded to length `n`, forms a row of length `t`; the rest
form a column of the same length. Place a blocking square of side `t + 1` at the origin
of a container of side `t + 2d` and three squares of side `d` at the opposite corner.

Conversely, wherever the blocker lies, every other square meets a chosen vertical line
or a chosen horizontal line. Group the squares meeting the vertical line together: their
sides sum to at most `t + 2d`. The remaining squares avoid that line and meet the horizontal
one, so their sides sum to at most `t + d`. Both bounds must be tight. Reduction modulo `d`
recovers a balanced choice.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare

open Partition (PartitionFeasible)

/-! ### A list of placed squares, in input order -/

private abbrev Box := ℕ × ℕ × ℕ
private abbrev x (b : Box) := b.2.1
private abbrev y (b : Box) := b.2.2

private def Apart (f : Box → ℕ) (a b : Box) : Prop :=
  f a + a.1 ≤ f b ∨ f b + b.1 ≤ f a

private def Sep (a b : Box) : Prop := Apart x a b ∨ Apart y a b

private def Inside (s : ℕ) (a : Box) : Prop := x a + a.1 ≤ s ∧ y a + a.1 ≤ s

private theorem layout (as : List ℕ) (s : ℕ) :
    PackingSquaresIntoSquareFeasible (as, s) ↔
      ∃ l : List Box, l.map Prod.fst = as ∧ (∀ b ∈ l, Inside s b) ∧ l.Pairwise Sep := by
  simp only [PackingSquaresIntoSquareFeasible, toStripPacking, StripPacking.StripPackingFeasible,
    List.length_map]
  constructor
  · rintro ⟨ps, hp, hb, hs⟩
    refine ⟨as.zip ps, List.map_fst_zip hp.ge, ?_, List.pairwise_iff_getElem.mpr ?_⟩
    · intro b h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
      simp only [List.length_zip, hp, min_self] at hi
      simpa only [List.getElem_zip, Inside, x, y, List.getD_eq_getElem _ _ (show i < ps.length by
        omega), List.getD_eq_getElem _ _ (show i < (as.map fun n => (n, n)).length by
        simpa using hi), List.getElem_map] using hb i hi
    · intro i j hi hj hij
      simp only [List.length_zip, hp, min_self] at hi hj
      have hm : (as.map fun n => (n, n)).length = as.length := by simp
      simpa only [List.getElem_zip, Sep, Apart, x, y, or_assoc,
        List.getD_eq_getElem ps _ (show i < ps.length by omega),
        List.getD_eq_getElem ps _ (show j < ps.length by omega),
        List.getD_eq_getElem _ _ (hm.symm ▸ hi : i < (as.map fun n => (n, n)).length),
        List.getD_eq_getElem _ _ (hm.symm ▸ hj : j < (as.map fun n => (n, n)).length),
        List.getElem_map] using hs i hi j hj hij
  · rintro ⟨l, rfl, hb, hs⟩
    simp only [List.length_map]
    refine ⟨l.map Prod.snd, by simp, ?_, ?_⟩
    · intro i hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi),
        List.getD_eq_getElem _ _ (by simpa using hi)]
      simp only [List.getElem_map]
      exact hb _ (List.getElem_mem hi)
    · intro i hi j hj hij
      have hi' : ∀ (f : Box → ℕ × ℕ), i < (l.map f).length := fun _ => by simpa using hi
      have hj' : ∀ (f : Box → ℕ × ℕ), j < (l.map f).length := fun _ => by simpa using hj
      simp only [List.map_map, List.getD_eq_getElem _ _ (hi' _),
        List.getD_eq_getElem _ _ (hj' _), List.getElem_map, Function.comp_apply]
      simpa only [Sep, Apart, x, y, or_assoc] using List.pairwise_iff_getElem.mp hs i j hi hj hij

/-! ### Capacity on two cross-sections -/

private def Hit (f : Box → ℕ) (p : ℕ) (a : Box) : Prop := f a ≤ p ∧ p < f a + a.1

private theorem capacity (f : Box → ℕ) (l : List Box) (u v : ℕ)
    (hb : ∀ b ∈ l, u ≤ f b ∧ f b + b.1 ≤ v) (hs : l.Pairwise (Apart f)) :
    (l.map Prod.fst).sum ≤ v - u := by
  suffices ∀ pool : Finset ℕ, (∀ b ∈ l, Finset.Ico (f b) (f b + b.1) ⊆ pool) →
      (l.map Prod.fst).sum ≤ pool.card by
    rw [← Nat.card_Ico]
    apply this
    intro b h i hi
    obtain ⟨h₁, h₂⟩ := hb b h
    obtain ⟨h₃, h₄⟩ := Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  clear hb
  induction l with
  | nil => simp
  | cons a l ih =>
    intro pool h
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hs
    have hc := Finset.card_sdiff_add_card_eq_card (h a (by simp))
    rw [Nat.card_Ico] at hc
    have ht := ih hl (pool \ Finset.Ico (f a) (f a + a.1)) (by
      intro b hbl i hi
      refine Finset.mem_sdiff.mpr ⟨h b (by simp [hbl]) hi, ?_⟩
      have hab := ha b hbl
      unfold Apart at hab
      rw [Finset.mem_Ico] at hi ⊢
      omega)
    simp only [List.map_cons, List.sum_cons]
    omega

-- A square of side at least d separated from the blocker along one coordinate
-- must meet the probe in the wider of the two margins along that coordinate.
private def probe (t d u : ℕ) := if d ≤ u then d - 1 else t + d

private theorem crosses {t d : ℕ} {a b : Box} (hd : 0 < d) (ha : a.1 = t + 1)
    (hb : d ≤ b.1) (f : Box → ℕ) (hu : f a + a.1 ≤ t + 2 * d)
    (hv : f b + b.1 ≤ t + 2 * d) (hs : Apart f a b) : Hit f (probe t d (f a)) b := by
  unfold Apart at hs
  unfold Hit probe
  split <;> omega

private theorem slice {l : List Box} {t d : ℕ} (hd : 0 < d)
    (hb : ∀ b ∈ l, Inside (t + 2 * d) b ∧ d ≤ b.1) (hs : l.Pairwise Sep)
    {a : Box} (ha : a.1 = t + 1) (hin : Inside (t + 2 * d) a) (hsep : ∀ b ∈ l, Sep a b) :
    ∃ r : List ℕ, r.Sublist (l.map Prod.fst) ∧ r.sum ≤ t + d ∧
      (l.map Prod.fst).sum ≤ r.sum + (t + 2 * d) := by
  classical
  let p (b : Box) := decide (Hit x (probe t d (x a)) b)
  let col := l.filter p
  let row := l.filter fun b => !p b
  have hc (b) (h : b ∈ col) : Hit x (probe t d (x a)) b :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have hr (b) (h : b ∈ row) : ¬Hit x (probe t d (x a)) b := by
    simpa [p] using (List.mem_filter.mp h).2
  have hy (b) (h : b ∈ row) : Hit y (probe t d (y a)) b := by
    have h' := (List.mem_filter.mp h).1
    obtain ⟨hi, hsize⟩ := hb b h'
    rcases hsep b h' with h₁ | h₂
    · exact (hr b h (crosses hd ha hsize x hin.1 hi.1 h₁)).elim
    · exact crosses hd ha hsize y hin.2 hi.2 h₂
  have vc : (col.map Prod.fst).sum ≤ t + 2 * d := by
    refine capacity y col 0 (t + 2 * d) (fun b h =>
      ⟨Nat.zero_le _, (hb b (List.mem_filter.mp h).1).1.2⟩) ?_
    refine (hs.filter p).imp_of_mem fun {b c} h₁ h₂ h => ?_
    have h₃ := hc b h₁
    have h₄ := hc c h₂
    unfold Hit at h₃ h₄
    simp only [Sep, Apart] at h ⊢
    omega
  have vr : (row.map Prod.fst).sum ≤ t + d := by
    have hrow : row.Pairwise (Apart x) := by
      refine (hs.filter fun b => !p b).imp_of_mem fun {b c} h₁ h₂ h => ?_
      have h₃ := hy b h₁
      have h₄ := hy c h₂
      unfold Hit at h₃ h₄
      simp only [Sep, Apart] at h ⊢
      omega
    let u := if d ≤ x a then d else 0
    have bound (b) (h : b ∈ row) : u ≤ x b ∧ x b + b.1 ≤ t + d + u := by
      have hn := hr b h
      obtain ⟨⟨h₁, _⟩, h₂⟩ := hb b (List.mem_filter.mp h).1
      unfold Hit probe at hn
      unfold u
      split <;> split at hn <;> omega
    simpa using capacity x row u (t + d + u) bound hrow
  have total (bs : List Box) : (bs.map Prod.fst).sum =
      ((bs.filter fun b => !p b).map Prod.fst).sum + ((bs.filter p).map Prod.fst).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases h : p b <;> simp [h, ih, Nat.add_assoc, Nat.add_left_comm]
  refine ⟨row.map Prod.fst, List.filter_sublist.map _, vr, ?_⟩
  rw [total l]
  exact Nat.add_le_add_left vc _

/-! ### Constructing a packing from two equal sums -/

private def Arm (t d r c : ℕ) (b : Box) : Prop :=
  b.1 < 2 * d ∧ ((x b + b.1 ≤ r ∧ y b = t + 1) ∨ (y b + b.1 ≤ c ∧ x b = t + 1))

private theorem arms {as rs : List ℕ} {t d : ℕ} (h : rs.Sublist as)
    (hb : ∀ a ∈ as, a < 2 * d) (hr : rs.sum ≤ t) (c : ℕ) (hc : c ≤ t)
    (he : as.sum = rs.sum + c) :
    ∃ l : List Box, l.map Prod.fst = as ∧ (∀ b ∈ l, Arm t d rs.sum c b) ∧ l.Pairwise Sep := by
  induction h generalizing c with
  | slnil => exact ⟨[], rfl, by simp, .nil⟩
  | @cons rs as a h ih =>
    have ha := hb a (by simp)
    have hu := h.sum_le_sum fun _ _ => Nat.zero_le _
    rw [List.sum_cons] at he
    obtain ⟨l, hl, hm, hs⟩ := ih (fun b h' => hb b (by simp [h'])) hr (c - a)
      (by omega) (by omega)
    refine ⟨(a, t + 1, c - a) :: l, by simp [hl], ?_, List.pairwise_cons.mpr ⟨?_, hs⟩⟩
    · intro b h'
      rcases List.mem_cons.mp h' with rfl | h'
      · simp [Arm, x, y, ha]; omega
      · have := hm b h'
        unfold Arm at this ⊢
        omega
    · intro b h'
      have := hm b h'
      simp only [Arm, Sep, Apart, x, y] at this ⊢
      omega
  | @cons_cons rs as a h ih =>
    have ha := hb a (by simp)
    simp only [List.sum_cons] at hr he ⊢
    obtain ⟨l, hl, hm, hs⟩ := ih (fun b h' => hb b (by simp [h'])) (by omega) c hc (by omega)
    refine ⟨(a, rs.sum, t + 1) :: l, by simp [hl], ?_, List.pairwise_cons.mpr ⟨?_, hs⟩⟩
    · intro b h'
      rcases List.mem_cons.mp h' with rfl | h'
      · simp [Arm, x, y, ha]; omega
      · have := hm b h'
        unfold Arm at this ⊢
        omega
    · intro b h'
      have := hm b h'
      simp only [Arm, Sep, Apart, x, y] at this ⊢
      omega

private theorem pack {as rs : List ℕ} {t d : ℕ} (hd : 0 < d)
    (h : rs.Sublist as) (hb : ∀ a ∈ as, a < 2 * d) (hr : rs.sum = t) (he : as.sum = 2 * t) :
    PackingSquaresIntoSquareFeasible ((t + 1) :: d :: d :: d :: as, t + 2 * d) := by
  obtain ⟨l, hl, hm, hs⟩ := arms h hb hr.le t le_rfl (by omega)
  rw [hr] at hm
  apply (layout _ _).mpr
  refine ⟨(t + 1, 0, 0) :: (d, t, t + d) :: (d, t + d, t) :: (d, t + d, t + d) :: l,
    by simp [hl], ?_, ?_⟩
  · intro b h'
    simp only [List.mem_cons] at h'
    rcases h' with rfl | rfl | rfl | rfl | h' <;> simp only [Inside, x, y] <;> try omega
    have := hm b h'
    simp only [Arm, x, y] at this
    omega
  · simp only [List.pairwise_cons, List.forall_mem_cons, hs, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals try (simp only [Sep, Apart, x, y]; omega)
    all_goals
      intro b h'
      have := hm b h'
      simp only [Arm, Sep, Apart, x, y] at this ⊢
      omega

/-! ### The arithmetic of the reduction -/

private def scale (as : List ℕ) := 2 * as.sum + 1
private def spanSize (as : List ℕ) := as.length * scale as + as.sum
private def items (as : List ℕ) :=
  as.map (fun a => a * 2 + scale as) ++ List.replicate as.length (scale as)

private def instanceOf (as : List ℕ) : PackingSquaresIntoSquareInstance :=
  let d := scale as
  let t := spanSize as
  ((t + 1) :: d :: d :: d :: items as, t + 2 * d)

private theorem sum_lift (bs : List ℕ) (d : ℕ) :
    (bs.map (fun a => a * 2 + d)).sum = bs.sum * 2 + bs.length * d := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

private theorem sum_items (as : List ℕ) : (items as).sum = 2 * spanSize as := by
  simp only [items, List.sum_append, sum_lift, List.sum_replicate, smul_eq_mul, spanSize]
  omega

private theorem item_bounds (as : List ℕ) (b : ℕ) (hb : b ∈ items as) :
    scale as ≤ b ∧ b < 2 * scale as := by
  simp only [items, List.mem_append, List.mem_map, List.mem_replicate] at hb
  rcases hb with ⟨a, ha, rfl⟩ | ⟨_, rfl⟩
  · have := List.single_le_sum (fun _ _ => Nat.zero_le _) a ha
    unfold scale
    omega
  · unfold scale
    omega

private theorem extract {as rs : List ℕ}
    (hs : rs.Sublist (scale as :: scale as :: scale as :: items as))
    (he : rs.sum = spanSize as + scale as) : PartitionFeasible as := by
  let d := scale as
  change rs.Sublist (List.replicate 3 d ++ items as) at hs
  obtain ⟨u, v, rfl, hu, hv⟩ := List.sublist_append_iff.mp hs
  obtain ⟨m, _, rfl⟩ := List.sublist_replicate_iff.mp hu
  obtain ⟨p, q, rfl, hp, hq⟩ := List.sublist_append_iff.mp hv
  obtain ⟨bs, hbs, rfl⟩ := List.sublist_map_iff.mp hp
  obtain ⟨k, _, rfl⟩ := List.sublist_replicate_iff.mp hq
  refine ⟨bs, hbs, ?_⟩
  have hb := hbs.sum_le_sum fun _ _ => Nat.zero_le _
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul, sum_lift, spanSize] at he
  have hmod : bs.sum * 2 % d = as.sum % d := by
    have h' := congrArg (· % d) he
    change (m * d + (bs.sum * 2 + bs.length * d + k * d)) % d =
      (as.length * d + as.sum + d) % d at h'
    simpa only [Nat.add_mod, Nat.mul_mod_left, Nat.mod_self, Nat.zero_add, Nat.add_zero,
      Nat.mod_mod] using h'
  rw [Nat.mod_eq_of_lt (show bs.sum * 2 < d by unfold d scale; omega),
    Nat.mod_eq_of_lt (show as.sum < d by unfold d scale; omega)] at hmod
  exact hmod

private theorem instance_iff (as : List ℕ) :
    WellFormed (instanceOf as) ∧ PackingSquaresIntoSquareFeasible (instanceOf as) ↔
      PartitionFeasible as := by
  have hd : 0 < scale as := by simp [scale]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨l, hl, hi, hs⟩ := (layout _ _).mp h
    cases l with
    | nil => simp at hl
    | cons a l =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨ha, hl⟩ := hl
      obtain ⟨hsep, hs⟩ := List.pairwise_cons.mp hs
      have hb (b) (hbl : b ∈ l) : Inside (spanSize as + 2 * scale as) b ∧ scale as ≤ b.1 := by
        refine ⟨hi b (List.mem_cons_of_mem _ hbl), ?_⟩
        have hm := List.mem_map_of_mem (f := Prod.fst) hbl
        rw [hl] at hm
        simp only [List.mem_cons] at hm
        rcases hm with he | he | he | hm
        · exact he.ge
        · exact he.ge
        · exact he.ge
        · exact (item_bounds as _ hm).1
      obtain ⟨r, hr, h₁, h₂⟩ := slice hd hb hs ha (hi a (by simp)) hsep
      rw [hl] at hr h₂
      simp only [List.sum_cons, sum_items] at h₂
      exact extract hr (by omega)
  · rintro ⟨bs, hs, he⟩
    constructor
    · refine ⟨?_, by simp only [instanceOf]; omega⟩
      intro b hb
      simp only [instanceOf, List.mem_cons] at hb
      rcases hb with rfl | rfl | rfl | rfl | hb <;> try omega
      exact hd.trans_le (item_bounds as _ hb).1
    · let r := bs.map (fun a => a * 2 + scale as) ++
        List.replicate (as.length - bs.length) (scale as)
      have hr : r.Sublist (items as) := (hs.map _).append
        ((List.replicate_sublist_replicate _).mpr (Nat.sub_le _ _))
      refine pack hd hr (fun b hb => (item_bounds as b hb).2) ?_ (sum_items as)
      simp only [r, List.sum_append, sum_lift, List.sum_replicate, smul_eq_mul, spanSize, he]
      have := congrArg (· * scale as) (Nat.add_sub_of_le hs.length_le)
      rw [Nat.add_mul] at this
      omega

/-! ### Adding a common offset to a binary list

The map to SUBSET-SUM supplies both the sum and the doubled list, normalising even
noncanonical PARTITION inputs. Use it on a two-element list for binary addition.
The offset is part of the input, so copying it into every frame can require quadratic
space. Preallocate that space and truncate every step to the previous buffer size;
the space bound below shows that only unused padding is ever discarded.
-/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Partition (reduceToSubsetSum)
open Partition.MembershipMachine (isPolyTime_reduceToSubsetSum)

private abbrev Bits := List Bool

private theorem fields {s : Bits} {as : List ℕ} (h : bitDecode s = some as) :
    reduceToSubsetSum s = delimit (encodeNat as.sum) ++ bitEncode (as.map (· * 2)) := by
  rw [reduceToSubsetSum, h]
  change encodeSS _ _ = _ ++ (((as.map (· * 2)).map encodeNat).map delimit).flatten
  simp only [encodeSS, List.flatMap_def, List.map_map, Function.comp_def]

private def plus (a b : Bits) := firstFrame (reduceToSubsetSum (delimit a ++ delimit b))

private theorem plus_eq (m n : ℕ) :
    plus (encodeNat m) (encodeNat n) = encodeNat (m + n) := by
  have h : delimit (encodeNat m) ++ delimit (encodeNat n) = bitEncode [m, n] := by
    change _ = delimit (encodeNat m) ++ (delimit (encodeNat n) ++ [])
    rw [List.append_nil]
  simp [plus, h, fields (bitDecode_bitEncode [m, n])]

private theorem polyPlus {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => plus (a s) (b s)) :=
  ((polyPack ha (hb.comp polyDelimit)).comp isPolyTime_reduceToSubsetSum).comp polyFirstFrame

private def buffer (d ys acc pad : Bits) :=
  delimit d ++ (delimit ys ++ (delimit acc ++ pad))

private def output (s : Bits) := firstFrame (afterFrame (afterFrame s))

private def advance (s : Bits) :=
  let d := firstFrame s
  let ys := firstFrame (afterFrame s)
  let next := output s ++ delimit (plus (firstFrame ys) d)
  if ys.isEmpty then s else (buffer d (afterFrame ys) next s).take s.length

private theorem polyAdvance : IsPolyTime advance := by
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hy := polyAfterFrame.comp polyFirstFrame
  have ho : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hn := polyAppend ho ((polyPlus (hy.comp polyFirstFrame) polyFirstFrame).comp polyDelimit)
  have hb := polyPack polyFirstFrame (polyPack (hy.comp polyAfterFrame) (polyPack hn hi))
  have trim {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime (fun s : Bits => (f s).take s.length) := by
    have hz := (polyPair (polySize Polynomial.X) hf).comp ZipXor.isPolyTime_zipWith_xor
    have prefix_eq (l : Bits) (k : ℕ) :
        List.zipWith xor (List.replicate k false) l = l.take k := by
      induction l generalizing k with
      | nil => simp
      | cons b l ih => cases k <;> simp [List.replicate_succ, ih]
    simpa only [Function.comp_def, Polynomial.eval_X, prefix_eq] using hz
  exact polyIte (hy.comp polyIsEmpty) hi (trim hb)

private theorem loop_eq (d : ℕ) (as : List ℕ) (acc pad : Bits) (k : ℕ)
    (hk : as.length ≤ k) (hp : as.length * (4 * (encodeNat d).length + 4) ≤ pad.length) :
    output (advance^[k] (buffer (encodeNat d) (bitEncode as) acc pad)) =
      acc ++ bitEncode (as.map (· + d)) := by
  induction as generalizing k acc pad with
  | nil =>
    have hfix : advance (buffer (encodeNat d) [] acc pad) = buffer (encodeNat d) [] acc pad := by
      simp [advance, buffer]
    change output (advance^[k] (buffer (encodeNat d) [] acc pad)) = acc ++ []
    rw [Function.iterate_fixed hfix, List.append_nil]
    simp [output, buffer]
  | cons a as ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      let D := encodeNat d
      let A := encodeNat a
      let rest := bitEncode as
      let s := buffer D (delimit A ++ rest) acc pad
      let next := acc ++ delimit (encodeNat (a + d))
      let pre := buffer D rest next []
      have hlen := SSVerify.length_addB false (encodeNat a) (encodeNat d)
      rw [SSVerify.addB_encodeNat, Bool.toNat_false, Nat.add_zero] at hlen
      rw [List.length_cons, Nat.succ_mul] at hp
      have room : pre.length + as.length * (4 * D.length + 4) ≤ s.length := by
        simp only [pre, s, next, D, A, buffer, List.length_append, length_delimit, List.length_nil]
        omega
      have hstep : advance s = buffer D rest next (s.take (s.length - pre.length)) := by
        have hy : (delimit A ++ rest).isEmpty = false := by
          rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff_length_eq_zero, List.length_append,
            length_delimit]
          omega
        have he : buffer D rest next s = pre ++ s := by simp [pre, buffer]
        have ha : plus A D = encodeNat (a + d) := plus_eq _ _
        have heq : advance s = (pre ++ s).take s.length := by
          rw [← he]
          unfold advance output
          simp only [show firstFrame s = D by simp [s, buffer],
            show firstFrame (afterFrame s) = delimit A ++ rest by simp [s, buffer],
            show firstFrame (afterFrame (afterFrame s)) = acc by simp [s, buffer],
            hy, Bool.false_eq_true, ↓reduceIte, firstFrame_delimit, afterFrame_delimit, ha, next]
        rw [heq, List.take_append, List.take_of_length_le (by omega : pre.length ≤ s.length)]
        simp [pre, buffer]
      rw [Function.iterate_succ_apply]
      change output (advance^[k] (advance s)) = _
      rw [hstep, ih next _ k (by simpa using hk) (by
        rw [List.length_take]
        unfold D at room
        omega)]
      change (acc ++ delimit (encodeNat (a + d))) ++ _ =
        acc ++ (delimit (encodeNat (a + d)) ++ bitEncode (as.map (· + d)))
      rw [List.append_assoc]

private noncomputable def budget : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 4)

private noncomputable def offsetAll (d ys : Bits) :=
  let pad := List.replicate (budget.eval (delimit d ++ ys).length) false
  let s := buffer d ys [] pad
  output (advance^[(bitEncode s).length + 1] s)

private theorem polyOffsetAll {d ys : Bits → Bits} (hd : IsPolyTime d) (hy : IsPolyTime ys) :
    IsPolyTime (fun s => offsetAll (d s) (ys s)) := by
  have hi := polyPack hd (polyPack hy (polyPack (polyConst []) ((polyPack hd hy).comp
    (polySize budget))))
  have hloop := IsPolyTime.iterate polyAdvance 0 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    dsimp only [advance]
    split
    · omega
    · rw [List.length_take]; omega
  exact (hi.comp hloop).comp ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)

private theorem offsetAll_eq (d : ℕ) (as : List ℕ) :
    offsetAll (encodeNat d) (bitEncode as) = bitEncode (as.map (· + d)) := by
  have h : as.length ≤ (bitEncode as).length := by
    change as.length ≤ ((as.map encodeNat).map delimit).flatten.length
    simpa only [List.length_map] using length_le_length_flatten_delimit (as.map encodeNat)
  unfold offsetAll
  dsimp only
  rw [loop_eq, List.nil_append]
  · rw [length_bitEncode_bits]
    simp only [buffer, List.length_append, length_delimit]
    omega
  · simp only [List.length_replicate, budget, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, List.length_append, length_delimit]
    exact Nat.mul_le_mul (by omega) (by omega)

/-! ### The bit-string reduction -/

private noncomputable def encodePacking (s : Bits) : Bits :=
  let w := firstFrame (reduceToSubsetSum s)
  let ys := afterFrame (reduceToSubsetSum s)
  let d := plus (plus w w) (encodeNat 1)
  let ds := offsetAll d (marks (delimit (encodeNat 0)) ys)
  let t := plus (firstFrame (reduceToSubsetSum ds)) w
  let bs := offsetAll d ys ++ ds
  delimit (delimit (plus t (encodeNat 1)) ++ (delimit d ++ (delimit d ++ (delimit d ++ bs)))) ++
    plus t (plus d d)

private theorem polyEncodePacking : IsPolyTime encodePacking := by
  have hw := isPolyTime_reduceToSubsetSum.comp polyFirstFrame
  have hy := isPolyTime_reduceToSubsetSum.comp polyAfterFrame
  have hd := polyPlus (polyPlus hw hw) (polyConst (encodeNat 1))
  have hm : IsPolyTime (marks (delimit (encodeNat 0))) := polyBlocks _ _ _
  have hds := polyOffsetAll hd (hy.comp hm)
  have ht := polyPlus ((hds.comp isPolyTime_reduceToSubsetSum).comp polyFirstFrame) hw
  have hbs := polyAppend (polyOffsetAll hd hy) hds
  have h := polyPack (polyPack (polyPlus ht (polyConst (encodeNat 1)))
    (polyPack hd (polyPack hd (polyPack hd hbs)))) (polyPlus ht (polyPlus hd hd))
  unfold encodePacking
  simpa only [Function.comp_def] using h

private theorem encodePacking_eq {s : Bits} {as : List ℕ} (h : bitDecode s = some as) :
    encodePacking s = bitEncode (instanceOf as) := by
  have hzero (bs : List ℕ) : marks (delimit (encodeNat 0)) (bitEncode bs) =
      bitEncode (List.replicate bs.length (0 : ℕ)) := by
    change marks _ ((bs.map encodeNat).map delimit).flatten =
      (((List.replicate bs.length (0 : ℕ)).map encodeNat).map delimit).flatten
    rw [marks_frames, List.length_map, List.map_replicate, List.map_replicate]
  have hd : as.sum + as.sum + 1 = scale as := by simp [scale, two_mul]
  have hds : (List.replicate as.length (0 : ℕ)).map (· + scale as) =
      List.replicate as.length (scale as) := by simp
  have ht : (List.replicate as.length (scale as)).sum + as.sum = spanSize as := by
    simp [spanSize]
  have hbs : bitEncode ((as.map (· * 2)).map (· + scale as)) ++
      bitEncode (List.replicate as.length (scale as)) = bitEncode (items as) := by
    have enc (bs : List ℕ) : bitEncode bs = ((bs.map encodeNat).map delimit).flatten := rfl
    simp only [enc, items, List.map_append, List.flatten_append, List.map_map, Function.comp_def]
  simp only [encodePacking, fields h, firstFrame_delimit, afterFrame_delimit, plus_eq, hd,
    hzero, List.length_map, offsetAll_eq, hds, fields (bitDecode_bitEncode _), ht, hbs]
  rw [← two_mul (scale as)]
  rfl

private noncomputable def reduce (s : Bits) : Bits :=
  if (undelimitBlocks s).isSome then encodePacking s else []

private theorem reduce_correct (s : Bits) :
    Partition.partitionDec s = packingSquaresIntoSquareDec (reduce s) := by
  have valid : (undelimitBlocks s).isSome = (bitDecode (α := List ℕ) s).isSome := by
    rw [decode_list_nat, Option.isSome_map]
  unfold reduce Partition.partitionDec
  rw [valid]
  cases h : bitDecode (α := List ℕ) s with
  | none => rfl
  | some as =>
    rw [Bool.eq_iff_iff]
    simp only [Option.isSome_some, ↓reduceIte, encodePacking_eq h, packingSquaresIntoSquareDec,
      bitDecode_bitEncode, decide_eq_true_eq, instance_iff]

/-- **SAT reduces to PACKING SQUARES INTO A SQUARE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Leung, Tam, Wong, Young and Chin (1990). -/
public theorem satDec_polyManyOneRed_packingSquaresIntoSquare :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec packingSquaresIntoSquareDec := by
  have h := Partition.partition_npComplete.2 _ SatVerifier.Machine.satDec_mem_NP
  exact h.trans ⟨reduce, polyIte polyUndelimitBlocksIsSome polyEncodePacking (polyConst []),
    reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare
