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
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.BigOperators
import MathlibExt.Combinatorics.Enumerative.Partition.ConstantBlockGather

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

open ConstantBlockGather

private def blockPartitions (n : ℕ) : Set (Multiset (Multiset ℕ)) :=
  {P | (∀ b ∈ P, IsConstant b) ∧ P.join.card = n ∧
    ∃ k : ℕ, P.join.toFinset = Finset.Icc 1 k}

private abbrev DoubleComposition (n : ℕ) :=
  Σ c : Composition n, (i : Fin c.length) → Nat.Partition (c.blocksFun i)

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
  let c : Composition n :=
    ⟨List.ofFn fun i : Fin k => (sizes i.val).sum,
      fun hm => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
        exact sum_group_pos hsupp i,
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
    N.toFinset.val.bind fun y => (N.count y).bitIndices.toFinset.val.map fun r => dbl^[r] y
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
    · refine nodup_bind.mpr ⟨fun y hy => ?_, N.toFinset.nodup.pairwise fun y₁ hy₁ y₂ hy₂ hne => ?_⟩
      · have hny : ¬ Red y := (hPN y (mem_toFinset.mp hy)).2
        refine (N.count y).bitIndices.toFinset.nodup.map_on fun r₁ _ r₂ _ heq => ?_
        exact (iter_dbl_unique dbl Red hdbl_inj hdbl_red hny hny heq).1
      · have hny₁ : ¬ Red y₁ := (hPN y₁ (mem_toFinset.mp hy₁)).2
        have hny₂ : ¬ Red y₂ := (hPN y₂ (mem_toFinset.mp hy₂)).2
        refine disjoint_left.mpr fun {z} hz₁ hz₂ => ?_
        obtain ⟨r₁, _, rfl⟩ := mem_map.mp hz₁
        obtain ⟨r₂, _, heq⟩ := mem_map.mp hz₂
        exact hne (iter_dbl_unique dbl Red hdbl_inj hdbl_red hny₁ hny₂ heq.symm).2
    · intro x hx
      obtain ⟨y, hy, hx'⟩ := mem_bind.mp hx
      obtain ⟨r, _, rfl⟩ := mem_map.mp hx'
      exact P_iter_dbl dbl P hP_dbl r (hPN y (mem_toFinset.mp hy)).1
    · rw [← hsum, Finset.sum_multiset_map_count N w]
      simp only [fromPrim, Multiset.map_bind, sum_bind, map_map, Function.comp_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      change ∑ r ∈ (N.count y).bitIndices.toFinset, w (dbl^[r] y) = N.count y • w y
      simp only [w_iter_dbl w dbl hw_dbl, ← Finset.sum_mul,
        Finset.sum_toFinset_bitIndices_two_pow, smul_eq_mul]
  have hright : ∀ N ∈ B, toPrim (fromPrim N) = N := by
    rintro N ⟨hPN, _⟩
    dsimp only [toPrim, fromPrim]
    rw [Multiset.bind_assoc]
    conv_rhs => rw [← toFinset_sum_count_nsmul_eq N]
    refine bind_congr fun y hy => ?_
    have hPy := hPN y (mem_toFinset.mp hy)
    rw [Multiset.bind_map]
    calc
      _ = ∑ r ∈ (N.count y).bitIndices.toFinset, 2 ^ r • {y} :=
        bind_congr fun r _ => by
          rw [decomp_iter_dbl w dbl hlf P Red hw_pos hw_dbl hdbl_inj hdbl_red hP_dbl hP_hlf
            hdbl_hlf r hPy.1 hPy.2, nsmul_singleton]
      _ = N.count y • {y} := by
        rw [Finset.sum_nsmul_assoc, Finset.sum_toFinset_bitIndices_two_pow]
  have hleft : ∀ M ∈ A, fromPrim (toPrim M) = M := by
    rintro M ⟨hnd, hPM, hsum⟩
    have hnd' : (fromPrim (toPrim M)).Nodup :=
      (hfromPrim (toPrim M) (htoPrim M ⟨hnd, hPM, hsum⟩)).1
    refine (Nodup.ext hnd' hnd).mpr fun x => ?_
    have hcount : ∀ y, (toPrim M).count y =
        ∑ r ∈ (M.toFinset.filter fun z => (decomp w hlf Red z).2 = y).image
          (fun z => (decomp w hlf Red z).1), 2 ^ r := by
      intro y
      rw [count_bind, Finset.sum_image, Finset.sum_filter]
      · change _ = (M.toFinset.val.map _).sum
        simp only [toFinset_val, hnd.dedup, count_replicate]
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
      rw [hcount y, Finset.toFinset_bitIndices_sum_two_pow] at hr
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
      have hr : r ∈ ((toPrim M).count y).bitIndices.toFinset := by
        rw [hcount y, Finset.toFinset_bitIndices_sum_two_pow]
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨mem_toFinset.mpr hxM, rfl⟩, rfl⟩
      exact mem_bind.mpr ⟨y, hy, mem_map.mpr ⟨r, hr, hspec.2.2⟩⟩
  exact (Set.InvOn.bijOn ⟨hleft, hright⟩ htoPrim hfromPrim).ncard_eq

end Abstract

private lemma list_sum_map_two_mul (c : List ℕ) : (c.map (2 * ·)).sum = 2 * c.sum := by
  rw [List.sum_map_mul_left, List.map_id']

private lemma list_map_two_mul_div_two (c : List ℕ) (he : ∀ y ∈ c, Even y) :
    (c.map (· / 2)).map (2 * ·) = c := by
  rw [List.map_map]
  exact (List.map_congr_left fun y hy => Nat.two_mul_div_two_of_even (he y hy)).trans c.map_id

private lemma list_sum_map_div_two (c : List ℕ) (he : ∀ y ∈ c, Even y) :
    (c.map (· / 2)).sum = c.sum / 2 := by
  have h := list_sum_map_two_mul (c.map (· / 2))
  rw [list_map_two_mul_div_two c he] at h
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
  have hflip_even : ∀ x : ℕ × ℕ, x.2 ≤ x.1 → Even x.1 → (Even (flip x).2 ↔ ¬ Even x.2) := by
    rintro ⟨a, b⟩ hba ha
    simp [flip, Nat.even_sub (Nat.le_succ_of_le hba), Nat.even_add_one, ha]
  have hAB : ∀ M ∈ A, M.map flip ∈ B := by
    rintro M ⟨hM, hsum⟩
    refine ⟨forall_mem_map_iff.mpr fun x hx => ?_, by rw [hflip_sum, hsum]⟩
    obtain ⟨hb1, hba, hev⟩ := hM x hx
    exact ⟨by dsimp [flip]; omega, by dsimp [flip]; omega,
      fun ha => (hflip_even x hba ha).mpr (hev ha)⟩
  have hBA : ∀ M ∈ B, M.map flip ∈ A := by
    rintro M ⟨hM, hsum⟩
    refine ⟨forall_mem_map_iff.mpr fun x hx => ?_, by rw [hflip_sum, hsum]⟩
    obtain ⟨hb1, hba, hev⟩ := hM x hx
    exact ⟨by dsimp [flip]; omega, by dsimp [flip]; omega,
      fun ha h => (hflip_even x hba ha).mp h (hev ha)⟩
  exact (Set.InvOn.bijOn (f' := Multiset.map flip)
    ⟨fun M hM => hflip_map M fun x hx => ⟨(hM.1 x hx).1, (hM.1 x hx).2.1⟩,
      fun N hN => hflip_map N fun x hx => ⟨(hN.1 x hx).1, (hN.1 x hx).2.1⟩⟩ hAB hBA).ncard_eq

end MetaMathlibExt
