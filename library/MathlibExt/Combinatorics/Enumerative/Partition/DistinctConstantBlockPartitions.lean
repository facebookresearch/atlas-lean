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
import MathlibExt.Combinatorics.Enumerative.Partition.ConstantBlockGather

/-!
# Distinct constant-block partitions

The number of partitions into distinct constant blocks with support an initial interval
equals the number of compositions whose summands are colored by distinct-part partitions.
-/

namespace MetaMathlibExt

open Multiset

namespace ncard_distinctConstantBlockPartitions_eq_coloredCompositions

open ConstantBlockGather

private def blockPartitions (n : ℕ) : Set (Multiset (Multiset ℕ)) :=
  {P | P.Nodup ∧ (∀ b ∈ P, IsConstant b) ∧ P.join.card = n ∧
    ∃ k : ℕ, P.join.toFinset = Finset.Icc 1 k}

private abbrev ColoredComposition (n : ℕ) :=
  Σ c : Composition n, (i : Fin c.length) → ↥(Nat.Partition.distincts (c.blocksFun i))

private lemma group_nodup {P : Multiset (Multiset ℕ)} (hP : P.Nodup)
    (hconst : ∀ b ∈ P, IsConstant b) (x : ℕ) : (group P x).Nodup := by
  refine nodup_iff_count_le_one.mpr fun m => ?_
  rw [count_group hconst]
  exact nodup_iff_count_le_one.mp hP _

private lemma gather_nodup {k : ℕ} {sizes : Fin k → Multiset ℕ}
    (hpos : ∀ i m, m ∈ sizes i → 0 < m) (hnd : ∀ i, (sizes i).Nodup) :
    (gather sizes).Nodup := by
  refine nodup_iff_count_eq_one.mpr fun b hb => ?_
  obtain ⟨i, m, hm, rfl⟩ := mem_gather.mp hb
  rw [count_gather hpos, count_eq_one_of_mem (hnd i) hm]

private def parts {n : ℕ} (c : ColoredComposition n) (i : Fin c.1.length) : Multiset ℕ :=
  (c.2 i).1.parts

private lemma parts_pos {n : ℕ} (c : ColoredComposition n) (i : Fin c.1.length)
    (m : ℕ) (hm : m ∈ parts c i) : 0 < m :=
  (c.2 i).1.parts_pos hm

private lemma parts_nodup {n : ℕ} (c : ColoredComposition n) (i : Fin c.1.length) :
    (parts c i).Nodup :=
  (Finset.mem_filter.mp (c.2 i).2).2

private lemma parts_sum {n : ℕ} (c : ColoredComposition n) (i : Fin c.1.length) :
    (parts c i).sum = c.1.blocksFun i :=
  (c.2 i).1.parts_sum

private lemma parts_ne_zero {n : ℕ} (c : ColoredComposition n) (i : Fin c.1.length) :
    parts c i ≠ 0 := by
  intro hi
  have h := parts_sum c i
  rw [hi, sum_zero] at h
  exact (c.1.blocks_pos (c.1.blocksFun_mem_blocks i)).ne' h.symm

private def assemble {n : ℕ} (c : ColoredComposition n) : blockPartitions n :=
  ⟨gather (parts c), by
    refine ⟨gather_nodup (parts_pos c) (parts_nodup c), gather_constant (parts_pos c), ?_,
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
  have hfg : f = g := funext fun i => Subtype.ext (Nat.Partition.ext (hparts i i rfl))
  cases hfg
  rfl

private lemma assemble_surjective {n : ℕ} : Function.Surjective (@assemble n) := by
  rintro ⟨P, hnd, hconst, hcard, k, hsupp⟩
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
  let f (i : Fin c.length) : ↥(Nat.Partition.distincts (c.blocksFun i)) :=
    ⟨⟨sizes i.val, fun hm => ((mem_group hconst).mp hm).1, hsize i⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, group_nodup hnd hconst _⟩⟩
  refine ⟨⟨c, f⟩, Subtype.ext ?_⟩
  change gather (fun i : Fin c.length => sizes i.val) = P
  exact gather_group hconst (by rw [hlen]; exact hsupp)

end ncard_distinctConstantBlockPartitions_eq_coloredCompositions

open ncard_distinctConstantBlockPartitions_eq_coloredCompositions

/-- **Distinct constant-block partitions and colored compositions.** For $n \ge 0$, count the
pairs $(A, P)$ where $A$ is a multiset of $n$ positive integers whose distinct elements are
exactly $1, \dots, k$ for some $k \ge 0$, and $P$ is a partition of $A$ into pairwise distinct
constant blocks, that is, a multiset of pairwise distinct nonempty multisets, each with all its
elements equal, whose sum is $A$. The number of such pairs equals the number of compositions of
$n$ in which each summand $m$ is colored by a partition of $m$ into distinct parts:
$$\sum_{(c_1, \dots, c_r)} q(c_1) \cdots q(c_r),$$
where the sum runs over all compositions $(c_1, \dots, c_r)$ of $n$ and $q(m)$ is the number of
partitions of $m$ into distinct parts.

Source: Beimar J. Naranjo and José L. Ramírez, *On Colored Partitions and Euler-Type
Identities*, INTEGERS 26 (2026), Article A20, Corollary 1 (`integers-2026-A20-cor-1`). -/
public theorem ncard_distinctConstantBlockPartitions_eq_coloredCompositions (n : ℕ) :
    {P : Multiset (Multiset ℕ) |
        P.Nodup ∧ (∀ b ∈ P, ∃ x c : ℕ, 0 < c ∧ b = Multiset.replicate c x) ∧
          P.join.card = n ∧ ∃ k : ℕ, P.join.toFinset = Finset.Icc 1 k}.ncard =
      ∑ c : Composition n, (c.blocks.map fun m => (Nat.Partition.distincts m).card).prod := by
  change (blockPartitions n).ncard = _
  let e := Equiv.ofBijective (assemble (n := n)) ⟨assemble_injective, assemble_surjective⟩
  change Nat.card (blockPartitions n) = _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.card_pi]
  calc
    _ = ∏ i : Fin c.length, (Nat.Partition.distincts (c.blocksFun i)).card :=
      Finset.prod_congr rfl fun i _ => Fintype.card_coe _
    _ = _ := by
      rw [← List.prod_ofFn]
      congr 1
      exact List.ofFn_getElem_eq_map c.blocks fun m => (Nat.Partition.distincts m).card

end MetaMathlibExt
