/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.BigOperators

/-!
# Colored partitions and Euler-type identities

Bijective proofs of the constant-block partition / double composition identity, the generalized
Euler partition theorem for colored partitions, and its corollaries for restricted compositions
and colored partitions with different parts, from Beimar J. Naranjo and José L. Ramírez,
*On Colored Partitions and Euler-Type Identities*, INTEGERS 26 (2026), Article A20.
-/

namespace MetaMathlibExt

open Multiset

/-! ### Part 1: Constant-block partitions and double compositions -/

namespace ncard_constantBlockPartitions_eq_doubleCompositions

private def IsConstant (b : Multiset ℕ) : Prop :=
  ∃ x c : ℕ, 0 < c ∧ b = replicate c x

private def blockPartitions (n : ℕ) : Set (Multiset (Multiset ℕ)) :=
  {P | (∀ b ∈ P, IsConstant b) ∧ P.join.card = n ∧
    ∃ k : ℕ, P.join.toFinset = Finset.Icc 1 k}

private abbrev DoubleComposition (n : ℕ) :=
  Σ c : Composition n, (i : Fin c.length) → Nat.Partition (c.blocksFun i)

private lemma replicate_eq_iff {m l x y : ℕ} (hm : 0 < m) :
    replicate m x = replicate l y ↔ m = l ∧ x = y := by
  constructor
  · intro h
    have hx : x ∈ replicate l y := h ▸ mem_replicate.mpr ⟨hm.ne', rfl⟩
    exact ⟨by simpa only [card_replicate] using congrArg Multiset.card h, eq_of_mem_replicate hx⟩
  · rintro ⟨rfl, rfl⟩
    rfl

-- Read the sizes of the blocks whose common value is `x`.
private def group (P : Multiset (Multiset ℕ)) (x : ℕ) : Multiset ℕ :=
  (P.filter (x ∈ ·)).map card

private lemma mem_group {P : Multiset (Multiset ℕ)} {x m : ℕ}
    (hP : ∀ b ∈ P, IsConstant b) : m ∈ group P x ↔ 0 < m ∧ replicate m x ∈ P := by
  constructor
  · intro hm
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hm
    obtain ⟨hb, hx⟩ := mem_filter.mp hb
    obtain ⟨y, l, hl, rfl⟩ := hP b hb
    obtain rfl := eq_of_mem_replicate hx
    simpa only [card_replicate] using And.intro hl hb
  · rintro ⟨hm, hb⟩
    exact mem_map.mpr ⟨_, mem_filter.mpr ⟨hb, mem_replicate.mpr ⟨hm.ne', rfl⟩⟩,
      card_replicate _ _⟩

private lemma count_group {P : Multiset (Multiset ℕ)} {x m : ℕ}
    (hP : ∀ b ∈ P, IsConstant b) (hm : 0 < m) :
    (group P x).count m = P.count (replicate m x) := by
  unfold group
  rw [count_map, filter_filter]
  have hfilter : P.filter (fun b => m = b.card ∧ x ∈ b) = P.filter (replicate m x = ·) := by
    refine filter_congr fun b hb => ?_
    constructor
    · rintro ⟨hcard, hx⟩
      obtain ⟨y, l, _, rfl⟩ := hP b hb
      obtain rfl := eq_of_mem_replicate hx
      simp only [card_replicate] at hcard
      rw [hcard]
    · rintro rfl
      exact ⟨(card_replicate m x).symm, mem_replicate.mpr ⟨hm.ne', rfl⟩⟩
  rw [hfilter, ← count_eq_card_filter_eq]

-- At position `i`, rebuild each block using the common value `i + 1`.
private def gather {k : ℕ} (sizes : Fin k → Multiset ℕ) : Multiset (Multiset ℕ) :=
  (↑(List.finRange k) : Multiset (Fin k)).bind fun i =>
    (sizes i).map fun m => replicate m (i.val + 1)

private lemma mem_gather {k : ℕ} {sizes : Fin k → Multiset ℕ} {b : Multiset ℕ} :
    b ∈ gather sizes ↔ ∃ i, ∃ m ∈ sizes i, replicate m (i.val + 1) = b := by
  simp [gather]

private lemma gather_constant {k : ℕ} {sizes : Fin k → Multiset ℕ}
    (hpos : ∀ i m, m ∈ sizes i → 0 < m) : ∀ b ∈ gather sizes, IsConstant b := by
  intro b hb
  obtain ⟨i, m, hm, rfl⟩ := mem_gather.mp hb
  exact ⟨_, _, hpos i m hm, rfl⟩

private lemma card_join_gather {k : ℕ} (sizes : Fin k → Multiset ℕ) :
    (gather sizes).join.card = (List.ofFn fun i => (sizes i).sum).sum := by
  simp only [gather, card_join, map_bind, sum_bind, map_map, Function.comp_apply,
    card_replicate, map_id', map_coe, sum_coe, List.ofFn_eq_map]

private lemma support_gather {k : ℕ} {sizes : Fin k → Multiset ℕ}
    (hpos : ∀ i m, m ∈ sizes i → 0 < m) (hne : ∀ i, sizes i ≠ 0) :
    (gather sizes).join.toFinset = Finset.Icc 1 k := by
  ext x
  rw [mem_toFinset, mem_join, Finset.mem_Icc]
  constructor
  · rintro ⟨b, hb, hx⟩
    obtain ⟨i, m, _, rfl⟩ := mem_gather.mp hb
    obtain rfl := eq_of_mem_replicate hx
    have := i.isLt
    omega
  · intro hx
    let i : Fin k := ⟨x - 1, by omega⟩
    have hi : i.val + 1 = x := by dsimp [i]; omega
    obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero (hne i)
    exact ⟨_, mem_gather.mpr ⟨i, m, hm, rfl⟩, mem_replicate.mpr ⟨(hpos i m hm).ne', hi.symm⟩⟩

private lemma count_gather {k : ℕ} {sizes : Fin k → Multiset ℕ}
    (hpos : ∀ i m, m ∈ sizes i → 0 < m) (i : Fin k) (m : ℕ) :
    (gather sizes).count (replicate m (i.val + 1)) = (sizes i).count m := by
  unfold gather
  rw [count_bind]
  have hterm : ∀ j : Fin k,
      ((sizes j).map fun l => replicate l (j.val + 1)).count (replicate m (i.val + 1)) =
        if j = i then (sizes i).count m else 0 := by
    intro j
    split_ifs with hj
    · subst hj
      exact count_map_eq_count' (fun l => replicate l (j.val + 1)) (sizes j)
        (fun a b h => by simpa only [card_replicate] using congrArg card h) m
    · rw [count_eq_zero]
      intro hmem
      obtain ⟨l, hl, heq⟩ := mem_map.mp hmem
      have hval := ((replicate_eq_iff (hpos j l hl)).mp heq).2
      exact hj (Fin.ext (Nat.add_right_cancel hval))
  have hfinRange : (↑(List.finRange k) : Multiset (Fin k)) = (Finset.univ : Finset (Fin k)).val :=
    rfl
  rw [hfinRange]
  change ∑ j : Fin k,
      ((sizes j).map fun l => replicate l (j.val + 1)).count (replicate m (i.val + 1)) = _
  simp [hterm]

private lemma group_gather {k : ℕ} {sizes : Fin k → Multiset ℕ}
    (hpos : ∀ i m, m ∈ sizes i → 0 < m) (i : Fin k) :
    group (gather sizes) (i.val + 1) = sizes i := by
  have hconst := gather_constant hpos
  ext m
  by_cases hm : 0 < m
  · rw [count_group hconst hm, count_gather hpos i m]
  · have hm0 : m = 0 := by omega
    subst hm0
    have h1 : (group (gather sizes) (i.val + 1)).count 0 = 0 :=
      count_eq_zero.mpr fun h => by have := ((mem_group hconst).mp h).1; omega
    have h2 : (sizes i).count 0 = 0 :=
      count_eq_zero.mpr fun h => by have := hpos i 0 h; omega
    rw [h1, h2]

private lemma gather_group {P : Multiset (Multiset ℕ)} {k : ℕ}
    (hconst : ∀ b ∈ P, IsConstant b) (hsupp : P.join.toFinset = Finset.Icc 1 k) :
    gather (fun i : Fin k => group P (i.val + 1)) = P := by
  have hpos : ∀ (i : Fin k) m, m ∈ group P (i.val + 1) → 0 < m :=
    fun _ _ hm => ((mem_group hconst).mp hm).1
  ext b
  by_cases hb : ∃ (i : Fin k) (m : ℕ), 0 < m ∧ b = replicate m (i.val + 1)
  · obtain ⟨i, m, hm, rfl⟩ := hb
    rw [count_gather hpos i m, count_group hconst hm]
  · have h1 : (gather (fun i : Fin k => group P (i.val + 1))).count b = 0 := by
      rw [count_eq_zero]
      intro hmem
      obtain ⟨i, m, hm, rfl⟩ := mem_gather.mp hmem
      exact hb ⟨i, m, hpos i m hm, rfl⟩
    have h2 : P.count b = 0 := by
      rw [count_eq_zero]
      intro hmem
      obtain ⟨x, m, hm, rfl⟩ := hconst b hmem
      have hx : x ∈ P.join.toFinset :=
        mem_toFinset.mpr (mem_join.mpr ⟨_, hmem, mem_replicate.mpr ⟨hm.ne', rfl⟩⟩)
      rw [hsupp, Finset.mem_Icc] at hx
      let i : Fin k := ⟨x - 1, by omega⟩
      have hi : i.val + 1 = x := by dsimp [i]; omega
      exact hb ⟨i, m, hm, by rw [hi]⟩
    rw [h1, h2]

private def parts {n : ℕ} (c : DoubleComposition n) (i : Fin c.1.length) : Multiset ℕ :=
  (c.2 i).parts

private lemma parts_pos {n : ℕ} (c : DoubleComposition n) (i : Fin c.1.length)
    (m : ℕ) (hm : m ∈ parts c i) : 0 < m :=
  (c.2 i).parts_pos hm

private lemma parts_sum {n : ℕ} (c : DoubleComposition n) (i : Fin c.1.length) :
    (parts c i).sum = c.1.blocksFun i :=
  (c.2 i).parts_sum

private lemma parts_ne_zero {n : ℕ} (c : DoubleComposition n) (i : Fin c.1.length) :
    parts c i ≠ 0 := by
  intro hi
  have h := parts_sum c i
  rw [hi, sum_zero] at h
  exact (c.1.blocks_pos (c.1.blocksFun_mem_blocks i)).ne' h.symm

private def assemble {n : ℕ} (c : DoubleComposition n) : blockPartitions n :=
  ⟨gather (parts c), by
    refine ⟨gather_constant (parts_pos c), ?_,
      c.1.length, support_gather (parts_pos c) (parts_ne_zero c)⟩
    rw [card_join_gather]
    simp only [parts_sum, Composition.ofFn_blocksFun, Composition.blocks_sum]⟩

private lemma assemble_injective {n : ℕ} : Function.Injective (@assemble n) := by
  rintro ⟨c, f⟩ ⟨d, g⟩ h
  have hP : gather (parts ⟨c, f⟩) = gather (parts ⟨d, g⟩) := congrArg Subtype.val h
  have hsupp : Finset.Icc 1 c.length = Finset.Icc 1 d.length := by
    rw [← support_gather (parts_pos ⟨c, f⟩) (parts_ne_zero ⟨c, f⟩),
      hP, support_gather (parts_pos ⟨d, g⟩) (parts_ne_zero ⟨d, g⟩)]
  have hlen : c.length = d.length := by
    simpa using congrArg Finset.card hsupp
  have hparts (i : Fin c.length) (j : Fin d.length) (hij : i.val = j.val) :
      parts ⟨c, f⟩ i = parts ⟨d, g⟩ j := by
    rw [← group_gather (parts_pos ⟨c, f⟩) i,
      ← group_gather (parts_pos ⟨d, g⟩) j, hP, hij]
  have hcd : c = d := by
    apply Composition.ext
    refine List.ext_getElem hlen fun i hi hj => ?_
    exact ((parts_sum ⟨c, f⟩ ⟨i, hi⟩).symm.trans
      (congrArg Multiset.sum (hparts ⟨i, hi⟩ ⟨i, hj⟩ rfl))).trans (parts_sum ⟨d, g⟩ ⟨i, hj⟩)
  subst d
  have hfg : f = g := funext fun i => Nat.Partition.ext (hparts i i rfl)
  cases hfg
  rfl

private lemma assemble_surjective {n : ℕ} : Function.Surjective (@assemble n) := by
  rintro ⟨P, hconst, hcard, k, hsupp⟩
  let sizes (x : ℕ) := group P (x + 1)
  have hsum (i : Fin k) : 0 < (sizes i.val).sum := by
    have hx : i.val + 1 ∈ P.join := by
      rw [← mem_toFinset, hsupp, Finset.mem_Icc]
      have := i.isLt
      omega
    obtain ⟨b, hb, hx⟩ := mem_join.mp hx
    obtain ⟨x, m, hm, rfl⟩ := hconst b hb
    have heq := eq_of_mem_replicate hx
    have hmem : m ∈ sizes i.val :=
      (mem_group hconst).mpr ⟨hm, by simpa only [heq] using hb⟩
    exact hm.trans_le (le_sum_of_mem hmem)
  let c : Composition n :=
    ⟨List.ofFn fun i : Fin k => (sizes i.val).sum,
      fun hm => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
        exact hsum i,
      by rw [← card_join_gather, gather_group hconst hsupp, hcard]⟩
  have hlen : c.length = k := List.length_ofFn
  have hsize (i : Fin c.length) : (sizes i.val).sum = c.blocksFun i := by
    change (sizes i.val).sum = (List.ofFn fun j : Fin k => (sizes j.val).sum)[i.val]'i.isLt
    rw [List.getElem_ofFn]
  let f (i : Fin c.length) : Nat.Partition (c.blocksFun i) :=
    ⟨sizes i.val, fun hm => ((mem_group hconst).mp hm).1, hsize i⟩
  refine ⟨⟨c, f⟩, Subtype.ext ?_⟩
  change gather (fun i : Fin c.length => sizes i.val) = P
  exact gather_group hconst (by rw [hlen]; exact hsupp)

end ncard_constantBlockPartitions_eq_doubleCompositions

open ncard_constantBlockPartitions_eq_doubleCompositions in
/-- **Constant-block partitions and double compositions.** For $n \ge 0$, count the pairs
$(A, P)$ where $A$ is a multiset of $n$ positive integers whose distinct elements are exactly
$1, \dots, k$ for some $k \ge 0$, and $P$ is a partition of $A$ into constant blocks, that is,
a multiset of nonempty multisets, each with all its elements equal, whose sum is $A$. The number
of such pairs equals the number $d_c(n)$ of double compositions of $n$, that is, compositions of
$n$ in which each summand $m$ is colored by a partition of $m$:
$$d_c(n) = \sum_{(c_1, \dots, c_r)} p(c_1) \cdots p(c_r),$$
where the sum runs over all compositions $(c_1, \dots, c_r)$ of $n$ and $p(m)$ is the number of
partitions of $m$.

Source: Beimar J. Naranjo and José L. Ramírez, *On Colored Partitions and Euler-Type
Identities*, INTEGERS 26 (2026), Article A20, Theorem 4 (`integers-2026-A20-thm-4`). -/
public theorem ncard_constantBlockPartitions_eq_doubleCompositions (n : ℕ) :
    {P : Multiset (Multiset ℕ) |
        (∀ b ∈ P, ∃ x c : ℕ, 0 < c ∧ b = Multiset.replicate c x) ∧ P.join.card = n ∧
          ∃ k : ℕ, P.join.toFinset = Finset.Icc 1 k}.ncard =
      ∑ c : Composition n, (c.blocks.map fun m => Fintype.card (Nat.Partition m)).prod := by
  change (blockPartitions n).ncard = _
  let e := Equiv.ofBijective (assemble (n := n)) ⟨assemble_injective, assemble_surjective⟩
  change Nat.card (blockPartitions n) = _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.card_pi, ← List.prod_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map c.blocks fun m => Fintype.card (Nat.Partition m)

/-! ### Part 2: Abstract Glaisher bijection and generalized Euler partition theorems -/

namespace GeneralizedEulerBijection

/-- Binary support of a natural number: the finite set of bit positions `r` where `2^r` appears
in the binary expansion of `m`. -/
private def binSupp : ℕ → Finset ℕ
  | 0 => ∅
  | m + 1 =>
    let rest := (binSupp ((m + 1) / 2)).image (· + 1)
    if (m + 1) % 2 = 1 then insert 0 rest else rest

private lemma sum_two_pow_binSupp (m : ℕ) : ∑ r ∈ binSupp m, 2 ^ r = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [binSupp]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hzero : 0 ∉ (binSupp ((m + 1) / 2)).image (· + 1) := by
        simp
      have hsum_img :
          ∑ r ∈ (binSupp ((m + 1) / 2)).image (· + 1), 2 ^ r = 2 * ((m + 1) / 2) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
        have : ∑ r ∈ binSupp ((m + 1) / 2), 2 ^ (r + 1) =
            2 * ∑ r ∈ binSupp ((m + 1) / 2), 2 ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [pow_succ, mul_comm]
        rw [this, ih _ hlt]
      simp only [binSupp]
      split_ifs with hodd
      · rw [Finset.sum_insert hzero, hsum_img]
        omega
      · rw [hsum_img]
        omega

private lemma binSupp_sum_two_pow (s : Finset ℕ) : binSupp (∑ r ∈ s, 2 ^ r) = s := by
  suffices ∀ m (s : Finset ℕ), ∑ r ∈ s, 2 ^ r = m → binSupp m = s from this _ s rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hs
    cases m with
    | zero =>
      simp only [binSupp]
      ext r
      simp only [Finset.notMem_empty, false_iff]
      intro hr
      have hle : 2 ^ r ≤ ∑ k ∈ s, 2 ^ k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
      have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
      omega
    | succ m =>
      let s' : Finset ℕ := (s.erase 0).image (· - 1)
      have hsum_erase : ∑ r ∈ s.erase 0, 2 ^ r = 2 * ∑ r ∈ s', 2 ^ r := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
          cases r with
          | zero => contradiction
          | succ r => simp [pow_succ, mul_comm]
        · intro a ha b hb hab
          dsimp only at hab
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
          omega
      have hs_split : m + 1 = (if 0 ∈ s then 1 else 0) + 2 * ∑ r ∈ s', 2 ^ r := by
        rw [← hs, ← hsum_erase]
        split_ifs with h0
        · rw [← Finset.add_sum_erase s (fun r => 2 ^ r) h0]; simp
        · rw [Finset.erase_eq_of_notMem h0]; simp
      have hdiv : ∑ r ∈ s', 2 ^ r = (m + 1) / 2 := by
        by_cases h0 : 0 ∈ s <;> simp only [h0, ↓reduceIte] at hs_split <;> omega
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hih : binSupp ((m + 1) / 2) = s' := ih _ hlt s' hdiv
      have himg : s'.image (· + 1) = s.erase 0 := by
        ext r
        simp only [s', Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨a, ⟨b, ⟨hb0, hbs⟩, rfl⟩, rfl⟩
          exact ⟨by omega, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)]⟩
        · rintro ⟨hr0, hrs⟩
          exact ⟨r - 1, ⟨r, ⟨hr0, hrs⟩, rfl⟩, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)⟩
      simp only [binSupp, hih, himg]
      by_cases h0 : 0 ∈ s
      · simp only [h0, ↓reduceIte] at hs_split
        have hmod : (m + 1) % 2 = 1 := by omega
        simp [hmod, Finset.insert_erase h0]
      · simp only [h0, ↓reduceIte] at hs_split
        have hmod : ¬ (m + 1) % 2 = 1 := by omega
        simp [hmod, Finset.erase_eq_of_notMem h0]

section Abstract

variable {α : Type*} (w : α → ℕ) (dbl hlf : α → α) (P Red : α → Prop)

open Classical in
/-- Repeatedly halve `x` while it is reducible and its weight strictly decreases. -/
private noncomputable def decomp (x : α) : ℕ × α :=
  if h : Red x ∧ 0 < w x ∧ w (hlf x) < w x then
    let p := decomp (hlf x)
    (p.1 + 1, p.2)
  else (0, x)
termination_by w x
decreasing_by exact h.2.2

private lemma w_iter_dbl (hw_dbl : ∀ x, w (dbl x) = 2 * w x) (r : ℕ) (x : α) :
    w (dbl^[r] x) = 2 ^ r * w x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', hw_dbl, ih, pow_succ]
    ac_rfl

private lemma P_iter_dbl (hP_dbl : ∀ x, P x → P (dbl x)) (r : ℕ) {x : α} (hx : P x) :
    P (dbl^[r] x) := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact hP_dbl _ ih

private lemma decomp_spec
    (hw_pos : ∀ x, P x → 0 < w x) (hw_dbl : ∀ x, w (dbl x) = 2 * w x)
    (hP_hlf : ∀ x, P x → Red x → P (hlf x)) (hdbl_hlf : ∀ x, P x → Red x → dbl (hlf x) = x)
    (x : α) (hx : P x) :
    P (decomp w hlf Red x).2 ∧ ¬ Red (decomp w hlf Red x).2 ∧
      dbl^[(decomp w hlf Red x).1] (decomp w hlf Red x).2 = x := by
  induction hwx : w x using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rw [decomp]
    by_cases hred : Red x
    · have hpos : 0 < w x := hw_pos x hx
      have hwh : w x = 2 * w (hlf x) := by
        rw [← hw_dbl (hlf x), hdbl_hlf x hx hred]
      have hlt : w (hlf x) < w x := by omega
      rw [dite_eq_left_of_eq_true (eq_true ⟨hred, hpos, hlt⟩)]
      have hih := ih (w (hlf x)) (hwx ▸ hlt) (hlf x) (hP_hlf x hx hred) rfl
      refine ⟨hih.1, hih.2.1, ?_⟩
      rw [Function.iterate_succ_apply', hih.2.2, hdbl_hlf x hx hred]
    · rw [dite_eq_right_of_eq_false (eq_false (fun h => hred h.1))]
      exact ⟨hx, hred, rfl⟩

private lemma iter_dbl_unique
    (hdbl_inj : Function.Injective dbl) (hdbl_red : ∀ x, Red (dbl x))
    {r₁ r₂ : ℕ} {y₁ y₂ : α} (hy₁ : ¬ Red y₁) (hy₂ : ¬ Red y₂)
    (heq : dbl^[r₁] y₁ = dbl^[r₂] y₂) : r₁ = r₂ ∧ y₁ = y₂ := by
  induction r₁ generalizing r₂ with
  | zero =>
    cases r₂ with
    | zero => exact ⟨rfl, heq⟩
    | succ r₂ =>
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply'] at heq
      exact False.elim (hy₁ (heq ▸ hdbl_red _))
  | succ r₁ ih =>
    cases r₂ with
    | zero =>
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply'] at heq
      exact False.elim (hy₂ (heq ▸ hdbl_red _))
    | succ r₂ =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
      obtain ⟨hr, hy⟩ := ih (hdbl_inj heq)
      exact ⟨congrArg Nat.succ hr, hy⟩

private lemma decomp_iter_dbl
    (hw_pos : ∀ x, P x → 0 < w x) (hw_dbl : ∀ x, w (dbl x) = 2 * w x)
    (hdbl_inj : Function.Injective dbl) (hdbl_red : ∀ x, Red (dbl x))
    (hP_dbl : ∀ x, P x → P (dbl x))
    (hP_hlf : ∀ x, P x → Red x → P (hlf x)) (hdbl_hlf : ∀ x, P x → Red x → dbl (hlf x) = x)
    (r : ℕ) {y : α} (hy : P y) (hny : ¬ Red y) :
    decomp w hlf Red (dbl^[r] y) = (r, y) := by
  have hspec := decomp_spec w dbl hlf P Red hw_pos hw_dbl hP_hlf hdbl_hlf (dbl^[r] y)
    (P_iter_dbl dbl P hP_dbl r hy)
  obtain ⟨hr, hby⟩ := iter_dbl_unique dbl Red hdbl_inj hdbl_red hspec.2.1 hny hspec.2.2
  exact Prod.ext hr hby

private lemma bind_replicate_count [DecidableEq α] (N : Multiset α) :
    (N.toFinset.val.bind fun y => replicate (N.count y) y) = N := by
  ext z
  rw [count_bind]
  have hmap : (N.toFinset.val.map fun y => (replicate (N.count y) y).count z) =
      N.toFinset.val.map fun y => if y = z then N.count y else 0 :=
    map_congr rfl fun y _ => count_replicate ..
  rw [hmap]
  change ∑ y ∈ N.toFinset, (if y = z then N.count y else 0) = N.count z
  by_cases hz : z ∈ N.toFinset
  · simp [Finset.sum_ite_eq', hz]
  · simp only [Finset.sum_ite_eq', hz, ↓reduceIte]
    symm
    exact count_eq_zero.mpr (by simpa [mem_toFinset] using hz)

/-- Abstract Glaisher bijection: for any doubling/halving system on `α`, distinct `P`-parts
summing to `n` are equinumerous with arbitrary multisets of irreducible `P`-parts summing to `n`.
-/
private theorem ncard_distinct_eq_irreducible
    (hw_pos : ∀ x, P x → 0 < w x) (hw_dbl : ∀ x, w (dbl x) = 2 * w x)
    (hdbl_inj : Function.Injective dbl) (hdbl_red : ∀ x, Red (dbl x))
    (hP_dbl : ∀ x, P x → P (dbl x))
    (hP_hlf : ∀ x, P x → Red x → P (hlf x)) (hdbl_hlf : ∀ x, P x → Red x → dbl (hlf x) = x)
    (n : ℕ) :
    {M : Multiset α | M.Nodup ∧ (∀ x ∈ M, P x) ∧ (M.map w).sum = n}.ncard =
      {M : Multiset α | (∀ x ∈ M, P x ∧ ¬ Red x) ∧ (M.map w).sum = n}.ncard := by
  classical
  let A : Set (Multiset α) := {M | M.Nodup ∧ (∀ x ∈ M, P x) ∧ (M.map w).sum = n}
  let B : Set (Multiset α) := {M | (∀ x ∈ M, P x ∧ ¬ Red x) ∧ (M.map w).sum = n}
  let toPrim (M : Multiset α) : Multiset α :=
    M.bind fun x => replicate (2 ^ (decomp w hlf Red x).1) (decomp w hlf Red x).2
  let fromPrim (N : Multiset α) : Multiset α :=
    N.toFinset.val.bind fun y => (binSupp (N.count y)).val.map fun r => dbl^[r] y
  have htoPrim : ∀ M ∈ A, toPrim M ∈ B := by
    rintro M ⟨_, hPM, hsum⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨x, hxM, hzx⟩ := mem_bind.mp hz
      obtain rfl := eq_of_mem_replicate hzx
      have hspec := decomp_spec w dbl hlf P Red hw_pos hw_dbl hP_hlf hdbl_hlf x (hPM x hxM)
      exact ⟨hspec.1, hspec.2.1⟩
    · rw [← hsum]
      simp only [toPrim, Multiset.map_bind, sum_bind, map_replicate, sum_replicate, smul_eq_mul]
      congr 1
      refine map_congr rfl fun x hxM => ?_
      have hspec := decomp_spec w dbl hlf P Red hw_pos hw_dbl hP_hlf hdbl_hlf x (hPM x hxM)
      rw [← w_iter_dbl w dbl hw_dbl, hspec.2.2]
  have hfromPrim : ∀ N ∈ B, fromPrim N ∈ A := by
    rintro N ⟨hPN, hsum⟩
    refine ⟨?_, ?_, ?_⟩
    · refine nodup_bind.mpr ⟨?_, ?_⟩
      · intro y hy
        have hny : ¬ Red y := (hPN y (mem_toFinset.mp hy)).2
        refine (binSupp (N.count y)).nodup.map_on fun r₁ _ r₂ _ heq => ?_
        exact (iter_dbl_unique dbl Red hdbl_inj hdbl_red hny hny heq).1
      · obtain ⟨l, hl⟩ := Quotient.exists_rep N.toFinset.val
        have hnd_l : l.Nodup := by
          have := N.toFinset.nodup
          rwa [← hl] at this
        refine ⟨l, hl.symm, hnd_l.imp_of_mem fun {y₁ y₂} hy₁ hy₂ hne => ?_⟩
        have hy₁' : y₁ ∈ N := mem_toFinset.mp (show y₁ ∈ N.toFinset.val by rw [← hl]; exact hy₁)
        have hy₂' : y₂ ∈ N := mem_toFinset.mp (show y₂ ∈ N.toFinset.val by rw [← hl]; exact hy₂)
        have hny₁ : ¬ Red y₁ := (hPN y₁ hy₁').2
        have hny₂ : ¬ Red y₂ := (hPN y₂ hy₂').2
        refine disjoint_left.mpr fun {z} hz₁ hz₂ => ?_
        obtain ⟨r₁, _, rfl⟩ := mem_map.mp hz₁
        obtain ⟨r₂, _, heq⟩ := mem_map.mp hz₂
        exact hne (iter_dbl_unique dbl Red hdbl_inj hdbl_red hny₁ hny₂ heq.symm).2
    · intro x hx
      obtain ⟨y, hy, hx'⟩ := mem_bind.mp hx
      obtain ⟨r, _, rfl⟩ := mem_map.mp hx'
      exact P_iter_dbl dbl P hP_dbl r (hPN y (mem_toFinset.mp hy)).1
    · rw [← hsum]
      simp only [fromPrim, Multiset.map_bind, sum_bind, map_map, Function.comp_apply]
      have hinner :
          (N.toFinset.val.map fun y =>
            ((binSupp (N.count y)).val.map fun r => w (dbl^[r] y)).sum) =
          N.toFinset.val.map fun y => N.count y * w y := by
        refine map_congr rfl fun y _ => ?_
        change ∑ r ∈ binSupp (N.count y), w (dbl^[r] y) = N.count y * w y
        calc ∑ r ∈ binSupp (N.count y), w (dbl^[r] y)
            = ∑ r ∈ binSupp (N.count y), 2 ^ r * w y :=
              Finset.sum_congr rfl fun r _ => w_iter_dbl w dbl hw_dbl r y
          _ = (∑ r ∈ binSupp (N.count y), 2 ^ r) * w y := (Finset.sum_mul ..).symm
          _ = N.count y * w y := by rw [sum_two_pow_binSupp]
      rw [hinner]
      have hN : N = N.toFinset.val.bind fun y => replicate (N.count y) y :=
        (bind_replicate_count N).symm
      conv_rhs => rw [hN]
      simp [Multiset.map_bind, sum_bind, map_replicate, sum_replicate, smul_eq_mul]
  have hright : ∀ N ∈ B, toPrim (fromPrim N) = N := by
    rintro N ⟨hPN, _⟩
    dsimp only [toPrim, fromPrim]
    rw [Multiset.bind_assoc]
    have hinner :
        (N.toFinset.val.bind fun y =>
          ((binSupp (N.count y)).val.map fun r => dbl^[r] y).bind fun x =>
            replicate (2 ^ (decomp w hlf Red x).1) (decomp w hlf Red x).2) =
        N.toFinset.val.bind fun y => replicate (N.count y) y := by
      refine bind_congr fun y hy => ?_
      have hPy := hPN y (mem_toFinset.mp hy)
      rw [Multiset.bind_map]
      have hrepl :
          ((binSupp (N.count y)).val.bind fun r =>
            replicate (2 ^ (decomp w hlf Red (dbl^[r] y)).1)
              (decomp w hlf Red (dbl^[r] y)).2) =
          (binSupp (N.count y)).val.bind fun r => replicate (2 ^ r) y := by
        refine bind_congr fun r _ => ?_
        rw [decomp_iter_dbl w dbl hlf P Red hw_pos hw_dbl hdbl_inj hdbl_red hP_dbl hP_hlf
          hdbl_hlf r hPy.1 hPy.2]
      rw [hrepl]
      ext z
      rw [count_bind, count_replicate]
      by_cases hzy : z = y
      · subst hzy
        simp only [↓reduceIte, count_replicate_self]
        exact sum_two_pow_binSupp (N.count z)
      · simp only [Ne.symm hzy, ↓reduceIte]
        have hzero : ((binSupp (N.count y)).val.map fun r => (replicate (2 ^ r) y).count z) =
            (binSupp (N.count y)).val.map fun _ => 0 :=
          map_congr rfl fun r _ => by simp [count_replicate, Ne.symm hzy]
        rw [hzero, map_const', sum_replicate, smul_eq_mul, mul_zero]
    rw [hinner, bind_replicate_count]
  have hleft : ∀ M ∈ A, fromPrim (toPrim M) = M := by
    rintro M ⟨hnd, hPM, hsum⟩
    have hnd' : (fromPrim (toPrim M)).Nodup :=
      (hfromPrim (toPrim M) (htoPrim M ⟨hnd, hPM, hsum⟩)).1
    refine (Nodup.ext hnd' hnd).mpr fun x => ?_
    have hcount : ∀ y, ¬ Red y →
        (toPrim M).count y =
          ∑ r ∈ (M.toFinset.filter fun z => (decomp w hlf Red z).2 = y).image
            (fun z => (decomp w hlf Red z).1), 2 ^ r := by
      intro y _
      dsimp only [toPrim]
      rw [count_bind]
      have hMval : M = M.toFinset.val := by rw [toFinset_val, hnd.dedup]
      conv_lhs => rw [hMval]
      change ∑ z ∈ M.toFinset,
          (replicate (2 ^ (decomp w hlf Red z).1) (decomp w hlf Red z).2).count y = _
      have hterm :
          ∑ z ∈ M.toFinset,
            (replicate (2 ^ (decomp w hlf Red z).1) (decomp w hlf Red z).2).count y =
          ∑ z ∈ M.toFinset.filter (fun z => (decomp w hlf Red z).2 = y),
            2 ^ (decomp w hlf Red z).1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => count_replicate ..
      rw [hterm, Finset.sum_image]
      intro z₁ hz₁ z₂ hz₂ heq
      dsimp only at heq
      have hz₁' := Finset.mem_filter.mp hz₁
      have hz₂' := Finset.mem_filter.mp hz₂
      have hs₁ := decomp_spec w dbl hlf P Red hw_pos hw_dbl hP_hlf hdbl_hlf z₁
        (hPM z₁ (mem_toFinset.mp hz₁'.1))
      have hs₂ := decomp_spec w dbl hlf P Red hw_pos hw_dbl hP_hlf hdbl_hlf z₂
        (hPM z₂ (mem_toFinset.mp hz₂'.1))
      rw [← hs₁.2.2, ← hs₂.2.2, heq, hz₁'.2, hz₂'.2]
    constructor
    · intro hx
      obtain ⟨y, hy, hx'⟩ := mem_bind.mp hx
      obtain ⟨r, hr, rfl⟩ := mem_map.mp hx'
      have hny : ¬ Red y :=
        ((htoPrim M ⟨hnd, hPM, hsum⟩).1 y (mem_toFinset.mp hy)).2
      rw [hcount y hny, binSupp_sum_two_pow] at hr
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hzM, hzy⟩ := Finset.mem_filter.mp hz
      have hspec := decomp_spec w dbl hlf P Red hw_pos hw_dbl hP_hlf hdbl_hlf z
        (hPM z (mem_toFinset.mp hzM))
      rw [← hzy, hspec.2.2]
      exact mem_toFinset.mp hzM
    · intro hxM
      let r := (decomp w hlf Red x).1
      let y := (decomp w hlf Red x).2
      have hspec := decomp_spec w dbl hlf P Red hw_pos hw_dbl hP_hlf hdbl_hlf x (hPM x hxM)
      have hy : y ∈ (toPrim M).toFinset := by
        rw [mem_toFinset]
        exact mem_bind.mpr ⟨x, hxM, mem_replicate.mpr ⟨(Nat.two_pow_pos r).ne', rfl⟩⟩
      have hr : r ∈ binSupp ((toPrim M).count y) := by
        rw [hcount y hspec.2.1, binSupp_sum_two_pow]
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨mem_toFinset.mpr hxM, rfl⟩, rfl⟩
      exact mem_bind.mpr ⟨y, hy, mem_map.mpr ⟨r, hr, hspec.2.2⟩⟩
  let e : A ≃ B :=
    { toFun := fun M => ⟨toPrim M.1, htoPrim M.1 M.2⟩
      invFun := fun N => ⟨fromPrim N.1, hfromPrim N.1 N.2⟩
      left_inv := fun M => Subtype.ext (hleft M.1 M.2)
      right_inv := fun N => Subtype.ext (hright N.1 N.2) }
  exact Nat.card_congr e

end Abstract

private lemma list_sum_map_two_mul (c : List ℕ) : (c.map (2 * ·)).sum = 2 * c.sum := by
  induction c with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

private lemma list_sum_even (c : List ℕ) (he : ∀ y ∈ c, Even y) : Even c.sum := by
  induction c with
  | nil => exact ⟨0, rfl⟩
  | cons a t ih =>
    exact (he a (List.mem_cons_self ..)).add
      (ih fun y hy => he y (List.mem_cons_of_mem a hy))

private lemma list_sum_map_div_two (c : List ℕ) (he : ∀ y ∈ c, Even y) :
    (c.map (· / 2)).sum = c.sum / 2 := by
  induction c with
  | nil => simp
  | cons a t ih =>
    have ha : Even a := he a (List.mem_cons_self ..)
    have ht : ∀ y ∈ t, Even y := fun y hy => he y (List.mem_cons_of_mem a hy)
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨m, hm⟩ := list_sum_even t ht
    simp only [List.map_cons, List.sum_cons, ih ht, hm]
    omega

private lemma list_map_two_mul_div_two (c : List ℕ) (he : ∀ y ∈ c, Even y) :
    (c.map (· / 2)).map (2 * ·) = c := by
  induction c with
  | nil => rfl
  | cons a t ih =>
    have ha : Even a := he a (List.mem_cons_self ..)
    obtain ⟨k, rfl⟩ := ha
    simp only [List.map_cons, ih (fun y hy => he y (List.mem_cons_of_mem _ hy))]
    congr 1
    omega

private lemma list_map_two_mul_injective : Function.Injective (List.map (2 * ·) : List ℕ → _) :=
  List.map_injective_iff.mpr fun _ _ h => by omega

end GeneralizedEulerBijection

open GeneralizedEulerBijection in
/-- **Generalized Euler partition theorem.** Let $S$ be a set of compositions (finite sequences
of positive integers) such that doubling every summand of a member of $S$ gives a member of $S$,
and halving every summand of a member of $S$ whose summands are all even gives a member of $S$.
Let $n \ge 0$. The number of partitions of $n$ into colored parts in which each part $k$ is
colored by a composition in $S$ with sum $k$, and no colored part (a pair of part and color)
appears twice, equals the number of such partitions of $n$, with repetition allowed, in which no
even part is colored by a composition whose summands are all even. The same holds when each part
$k$ is colored by a composition in $S$ with sum at most $k$.

Naranjo and Ramírez assume every entry of every list in $S$ is positive; the broader statement
for an arbitrary set $S$ of `List ℕ` closed under entrywise doubling and halving of all-even lists
is derived here.

Source: Beimar J. Naranjo and José L. Ramírez, *On Colored Partitions and Euler-Type
Identities*, INTEGERS 26 (2026), Article A20, Theorem 5 (`integers-2026-A20-thm-5`). -/
public theorem generalized_euler_partition_theorem (S : Set (List ℕ))
    (hdouble : ∀ c ∈ S, c.map (2 * ·) ∈ S)
    (hhalf : ∀ c ∈ S, (∀ x ∈ c, Even x) → c.map (· / 2) ∈ S) (n : ℕ) :
    {M : Multiset (ℕ × List ℕ) | M.Nodup ∧ (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1) ∧
        (M.map Prod.fst).sum = n}.ncard =
      {M : Multiset (ℕ × List ℕ) | (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1 ∧
        (Even x.1 → ¬ ∀ y ∈ x.2, Even y)) ∧ (M.map Prod.fst).sum = n}.ncard ∧
    {M : Multiset (ℕ × List ℕ) | M.Nodup ∧ (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum ≤ x.1) ∧
        (M.map Prod.fst).sum = n}.ncard =
      {M : Multiset (ℕ × List ℕ) | (∀ x ∈ M, 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum ≤ x.1 ∧
        (Even x.1 → ¬ ∀ y ∈ x.2, Even y)) ∧ (M.map Prod.fst).sum = n}.ncard := by
  let dbl : ℕ × List ℕ → ℕ × List ℕ := fun x => (2 * x.1, x.2.map (2 * ·))
  let hlf : ℕ × List ℕ → ℕ × List ℕ := fun x => (x.1 / 2, x.2.map (· / 2))
  let Red : ℕ × List ℕ → Prop := fun x => Even x.1 ∧ ∀ y ∈ x.2, Even y
  have hdbl_inj : Function.Injective dbl := by
    rintro ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ h
    simp only [dbl, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (list_map_two_mul_injective h.2)
  have hdbl_red : ∀ x, Red (dbl x) := by
    rintro ⟨k, c⟩
    refine ⟨⟨k, by dsimp [dbl]; omega⟩, fun y hy => ?_⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨z, by omega⟩
  have hdbl_hlf : ∀ x, Red x → dbl (hlf x) = x := by
    rintro ⟨k, c⟩ ⟨⟨m, rfl⟩, hc⟩
    exact Prod.ext (by dsimp [dbl, hlf]; omega) (list_map_two_mul_div_two c hc)
  have hnotRed : ∀ x : ℕ × List ℕ, ¬ Red x ↔ (Even x.1 → ¬ ∀ y ∈ x.2, Even y) := by
    intro x; simp [Red]
  constructor
  · let P₁ : ℕ × List ℕ → Prop := fun x => 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum = x.1
    have h := ncard_distinct_eq_irreducible Prod.fst dbl hlf P₁ Red
      (fun _ hx => hx.1) (fun _ => rfl) hdbl_inj hdbl_red
      (fun ⟨k, c⟩ ⟨hk, hc, hsum⟩ =>
        ⟨by dsimp [dbl]; omega, hdouble c hc, by dsimp [dbl]; rw [list_sum_map_two_mul, hsum]⟩)
      (fun ⟨k, c⟩ ⟨hk, hc, hsum⟩ ⟨⟨m, hm⟩, hec⟩ =>
        ⟨by dsimp [hlf]; omega, hhalf c hc hec,
          by dsimp [hlf]; rw [list_sum_map_div_two c hec, hsum]⟩)
      (fun x _ hred => hdbl_hlf x hred) n
    simpa only [P₁, hnotRed, and_assoc] using h
  · let P₂ : ℕ × List ℕ → Prop := fun x => 0 < x.1 ∧ x.2 ∈ S ∧ x.2.sum ≤ x.1
    have h := ncard_distinct_eq_irreducible Prod.fst dbl hlf P₂ Red
      (fun _ hx => hx.1) (fun _ => rfl) hdbl_inj hdbl_red
      (fun ⟨k, c⟩ ⟨hk, hc, hsum⟩ =>
        ⟨by dsimp [dbl]; omega, hdouble c hc,
          by dsimp [dbl] at hsum ⊢; rw [list_sum_map_two_mul]; omega⟩)
      (fun ⟨k, c⟩ ⟨hk, hc, hsum⟩ ⟨⟨m, hm⟩, hec⟩ =>
        ⟨by dsimp [hlf]; omega, hhalf c hc hec,
          by dsimp [hlf] at hsum ⊢; rw [list_sum_map_div_two c hec]; omega⟩)
      (fun x _ hred => hdbl_hlf x hred) n
    simpa only [P₂, hnotRed, and_assoc] using h

/-- **Euler partition theorem for restricted compositions.** A composition (a finite sequence of
positive integers) is $\ell$-restricted if it has at most $\ell$ summands. Let $\ell \ge 0$ and
$n \ge 0$. The number of partitions of $n$ into colored parts in which each part $k$ is colored
by an $\ell$-restricted composition of $k$, and no colored part (a pair of part and color)
appears twice, equals the number of such partitions of $n$, with repetition allowed, in which no
even part is colored by a composition whose summands are all even.

Source: Beimar J. Naranjo and José L. Ramírez, *On Colored Partitions and Euler-Type
Identities*, INTEGERS 26 (2026), Article A20, Corollary 3 (`integers-2026-A20-cor-3`). -/
public theorem euler_partition_theorem_restrictedCompositions (ℓ n : ℕ) :
    {M : Multiset (ℕ × List ℕ) | M.Nodup ∧ (∀ x ∈ M, 0 < x.1 ∧ (∀ y ∈ x.2, 0 < y) ∧
        x.2.length ≤ ℓ ∧ x.2.sum = x.1) ∧ (M.map Prod.fst).sum = n}.ncard =
      {M : Multiset (ℕ × List ℕ) | (∀ x ∈ M, 0 < x.1 ∧ (∀ y ∈ x.2, 0 < y) ∧
        x.2.length ≤ ℓ ∧ x.2.sum = x.1 ∧ (Even x.1 → ¬ ∀ y ∈ x.2, Even y)) ∧
        (M.map Prod.fst).sum = n}.ncard := by
  let S : Set (List ℕ) := {c | (∀ y ∈ c, 0 < y) ∧ c.length ≤ ℓ}
  have hS : ∀ c ∈ S, ∀ y ∈ c, 0 < y := fun _ hc => hc.1
  have hdouble : ∀ c ∈ S, c.map (2 * ·) ∈ S := by
    rintro c ⟨hpos, hlen⟩
    refine ⟨fun y hy => ?_, by simpa using hlen⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have := hpos z hz
    omega
  have hhalf : ∀ c ∈ S, (∀ y ∈ c, Even y) → c.map (· / 2) ∈ S := by
    rintro c ⟨hpos, hlen⟩ hev
    refine ⟨fun y hy => ?_, by simpa using hlen⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hzpos := hpos z hz
    obtain ⟨k, rfl⟩ := hev z hz
    omega
  simpa only [S, Set.mem_ofPred_eq, and_assoc] using
    (generalized_euler_partition_theorem S hdouble hhalf n).1

open GeneralizedEulerBijection in
/-- **Colored partitions with different parts.** A colored part is a pair $(m, j)$ of integers
with $1 \le j \le m$, read as the part $m$ in color $j$, and a colored partition of $n$ is a
finite multiset of colored parts whose sizes $m$ sum to $n$. For every $n \ge 0$, the number of
colored partitions of $n$ in which no colored part is repeated equals the number of colored
partitions of $n$ in which no even part has an even color, and it also equals the number of
colored partitions of $n$ in which no even part has an odd color.

Source: Beimar J. Naranjo and José L. Ramírez, *On Colored Partitions and Euler-Type
Identities*, INTEGERS 26 (2026), Article A20, Corollary 4 (`integers-2026-A20-cor-4`). -/
public theorem coloredPartitions_differentParts_eq_restrictedColors (n : ℕ) :
    {M : Multiset (ℕ × ℕ) | M.Nodup ∧ (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1) ∧
        (M.map Prod.fst).sum = n}.ncard =
      {M : Multiset (ℕ × ℕ) | (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ (Even x.1 → ¬ Even x.2)) ∧
        (M.map Prod.fst).sum = n}.ncard ∧
    {M : Multiset (ℕ × ℕ) | M.Nodup ∧ (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1) ∧
        (M.map Prod.fst).sum = n}.ncard =
      {M : Multiset (ℕ × ℕ) | (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ (Even x.1 → Even x.2)) ∧
        (M.map Prod.fst).sum = n}.ncard := by
  have h1 :
      {M : Multiset (ℕ × ℕ) | M.Nodup ∧ (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1) ∧
          (M.map Prod.fst).sum = n}.ncard =
        {M : Multiset (ℕ × ℕ) | (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ (Even x.1 → ¬ Even x.2)) ∧
          (M.map Prod.fst).sum = n}.ncard := by
    let dbl : ℕ × ℕ → ℕ × ℕ := fun x => (2 * x.1, 2 * x.2)
    let hlf : ℕ × ℕ → ℕ × ℕ := fun x => (x.1 / 2, x.2 / 2)
    let P : ℕ × ℕ → Prop := fun x => 1 ≤ x.2 ∧ x.2 ≤ x.1
    let Red : ℕ × ℕ → Prop := fun x => Even x.1 ∧ Even x.2
    have hnotRed : ∀ x : ℕ × ℕ, ¬ Red x ↔ (Even x.1 → ¬ Even x.2) := by
      intro x; simp [Red]
    have h := ncard_distinct_eq_irreducible Prod.fst dbl hlf P Red
      (fun _ hx => by omega) (fun _ => rfl)
      (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq => by
        simp only [dbl, Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega))
      (fun ⟨a, b⟩ => ⟨⟨a, by dsimp [dbl]; omega⟩, ⟨b, by dsimp [dbl]; omega⟩⟩)
      (fun ⟨a, b⟩ ⟨h1, h2⟩ => ⟨by dsimp [dbl]; omega, by dsimp [dbl]; omega⟩)
      (fun ⟨a, b⟩ ⟨h1, h2⟩ ⟨⟨k, hk⟩, ⟨j, hj⟩⟩ => ⟨by dsimp [hlf]; omega, by dsimp [hlf]; omega⟩)
      (fun ⟨a, b⟩ _ ⟨⟨k, hk⟩, ⟨j, hj⟩⟩ =>
        Prod.ext (by dsimp [dbl, hlf]; omega) (by dsimp [dbl, hlf]; omega)) n
    simpa only [P, hnotRed, and_assoc] using h
  refine ⟨h1, h1.trans ?_⟩
  let A : Set (Multiset (ℕ × ℕ)) :=
    {M | (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ (Even x.1 → ¬ Even x.2)) ∧ (M.map Prod.fst).sum = n}
  let B : Set (Multiset (ℕ × ℕ)) :=
    {M | (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ (Even x.1 → Even x.2)) ∧ (M.map Prod.fst).sum = n}
  let flip : ℕ × ℕ → ℕ × ℕ := fun x => (x.1, x.1 + 1 - x.2)
  have hflip_inv : ∀ x : ℕ × ℕ, 1 ≤ x.2 → x.2 ≤ x.1 → flip (flip x) = x := by
    rintro ⟨a, b⟩ h1 h2
    exact Prod.ext rfl (by dsimp [flip]; omega)
  have hflip_map : ∀ M : Multiset (ℕ × ℕ), (∀ x ∈ M, 1 ≤ x.2 ∧ x.2 ≤ x.1) →
      (M.map flip).map flip = M := by
    intro M hM
    rw [map_map]
    conv_rhs => rw [← map_id' M]
    refine map_congr rfl fun x hx => hflip_inv x (hM x hx).1 (hM x hx).2
  have hflip_sum : ∀ M : Multiset (ℕ × ℕ), ((M.map flip).map Prod.fst).sum = (M.map Prod.fst).sum :=
    fun M => by simp [map_map, flip]
  have hAB : ∀ M ∈ A, M.map flip ∈ B := by
    rintro M ⟨hM, hsum⟩
    refine ⟨fun y hy => ?_, by rw [hflip_sum, hsum]⟩
    obtain ⟨⟨a, b⟩, hxM, rfl⟩ := mem_map.mp hy
    obtain ⟨hb1, hba, hev⟩ := hM (a, b) hxM
    refine ⟨by dsimp [flip]; omega, by dsimp [flip]; omega, fun ha => ?_⟩
    have hnb : ¬ Even b := hev ha
    obtain ⟨k, rfl⟩ := ha
    rw [Nat.not_even_iff_odd] at hnb
    obtain ⟨j, rfl⟩ := hnb
    exact ⟨k - j, by dsimp [flip]; omega⟩
  have hBA : ∀ M ∈ B, M.map flip ∈ A := by
    rintro M ⟨hM, hsum⟩
    refine ⟨fun y hy => ?_, by rw [hflip_sum, hsum]⟩
    obtain ⟨⟨a, b⟩, hxM, rfl⟩ := mem_map.mp hy
    obtain ⟨hb1, hba, hev⟩ := hM (a, b) hxM
    refine ⟨by dsimp [flip]; omega, by dsimp [flip]; omega, fun ha => ?_⟩
    have hb : Even b := hev ha
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    rw [Nat.not_even_iff_odd]
    exact ⟨k - j, by dsimp [flip]; omega⟩
  let e : A ≃ B :=
    { toFun := fun M => ⟨M.1.map flip, hAB M.1 M.2⟩
      invFun := fun N => ⟨N.1.map flip, hBA N.1 N.2⟩
      left_inv := fun M =>
        Subtype.ext (hflip_map M.1 fun x hx => ⟨(M.2.1 x hx).1, (M.2.1 x hx).2.1⟩)
      right_inv := fun N =>
        Subtype.ext (hflip_map N.1 fun x hx => ⟨(N.2.1 x hx).1, (N.2.1 x hx).2.1⟩) }
  exact Nat.card_congr e

end MetaMathlibExt
