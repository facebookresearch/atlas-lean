/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ThinSupportSelection
public import MathlibExt.Combinatorics.UniversalCycles.LinkTerminal
import MathlibExt.Combinatorics.UniversalCycles.CommonNeighbors
import MathlibExt.Combinatorics.UniversalCycles.Vortex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Planting simultaneous menus at the actual assigned leaves
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem menu_room (n a h r : ℕ) (ha : 0 < a) (U F : Finset (Fin n))
    (big : 4 * a * (h + (r - 1) * h + 1) ≤ n) (size : n ≤ a * U.card)
    (small : 2 * a * F.card ≤ n) :
    h + (r - 1 + n / (4 * a * (h + 1))) * h ≤ (U \ F).card := by
  have pay : 4 * a * h * (n / (4 * a * (h+1))) ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ h))).trans (Nat.mul_div_le ..)
  have cut := Finset.card_sdiff_add_card_inter U F
  have overlap := Finset.card_le_card (Finset.inter_subset_right (s₁ := U) (s₂ := F))
  have cheap := Nat.mul_le_mul_left (2*a) (show U.card ≤ (U \ F).card + F.card by omega)
  have double : 2*n ≤ 2*a*U.card := (Nat.mul_le_mul_left 2 size).trans_eq (Nat.mul_assoc ..).symm
  have half : n ≤ 2*a*(U \ F).card := by rw [Nat.mul_add] at cheap; omega
  apply Nat.le_of_mul_le_mul_left (c := 4*a) _ (by omega)
  calc
    _ = 4*a*(h+(r-1)*h) + 4*a*h*(n/(4*a*(h+1))) := by ring
    _ ≤ 2*n := by
      have fixed := (Nat.mul_le_mul_left (4*a) (Nat.le_succ (h+(r-1)*h))).trans big
      omega
    _ ≤ _ := (Nat.mul_le_mul_left 2 half).trans_eq (by ring)

/-- **Thin terminal menus on prescribed leaves with chosen auxiliary pools.** Fix
$1\le r\le q$, maximum leaf size $M$, and positive population and pool factors $b,a$.
For sufficiently large $n$ and sufficiently sparse missing edges, at most $bn$ links
with prescribed terminal roots $D_i$ of size at most $M$ may each choose a disjoint
auxiliary pool $Y_i$ of size at least $n/a$. Missing degrees are required only inside
$D_i\cup Y_i$. There are simultaneously planted universal path absorbers in the true
links for all $q$-divisible leftovers on the prescribed roots. Every absorber uses only
its roots and a bounded subset of its own pool, and every letter belongs to at most a
constant number of those auxiliary subsets. No disjointness between different root sets,
or between different pools, is needed. All constants precede the host.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted absorbers; simultaneous thin placement at prescribed leaves)][glockKuhnLoOsthus2023].
-/
public theorem plant_assigned_leaf_menus (r q M b a : ℕ) (hr : 0 < r) (rq : r ≤ q)
    (hb : 0 < b) (ha : 0 < a) : ∃ d N h c : ℕ, 0 < d ∧ 0 < N ∧ ∀ n ≥ N,
    ∀ (I : Type) [Fintype I] (D Y : I → Finset (Fin n)) (H : I → Finset (Finset (Fin n))),
      Fintype.card I ≤ b * n → (∀ i, (D i).card ≤ M ∧ Disjoint (Y i) (D i) ∧ n ≤ a * (Y i).card) →
      (∀ i (s : Finset (Fin n)), s.card = r - 1 →
        ((((D i ∪ Y i).powersetCard r \ H i).filter (s ⊆ ·)).card ≤ n / d)) →
      ∃ (T : I → Finset (Fin n)) (A : I → Finset (Finset (Fin n))),
        (∀ i, T i ⊆ Y i ∧ (T i).card ≤ r*h ∧ A i ⊆ H i ∧ (A i).card ≤ h ∧
          (∀ e ∈ A i, e ⊆ D i ∪ T i ∧ ¬e ⊆ D i) ∧ HasPathPartition r q (A i) ∧
          ∀ L ⊆ (D i).powersetCard r, q ∣ L.card → HasPathPartition r q (A i ∪ L)) ∧
        ∀ v, (Finset.univ.filter fun i ↦ v ∈ T i).card ≤ c := by
  classical
  choose limit menu using fun m ↦ plant_terminal_path_absorber_on_support r q m hr rq
  let h := ∑ m ∈ Finset.range (M+1), limit m
  have lim {m : ℕ} (le : m ≤ M) : limit m ≤ h := Finset.single_le_sum
    (fun j _ ↦ Nat.zero_le (limit j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  let d := 4*a*(h+1)
  let N := 4*a*(h+(r-1)*h+1)
  have np : 0 < N := Nat.mul_pos (Nat.mul_pos (by decide) ha) (Nat.succ_pos _)
  refine ⟨d,N,h,2*a*b*(r*h+1),Nat.mul_pos (Nat.mul_pos (by decide) ha) (Nat.succ_pos _),np,?_⟩
  intro n large I fi D Y H pop base density
  let Good (i : I) (T : Finset (Fin n)) := T ⊆ Y i ∧ ∃ A ⊆ H i, A.card ≤ h ∧
    (∀ e ∈ A, e ⊆ D i ∪ T ∧ ¬e ⊆ D i) ∧ HasPathPartition r q A ∧
      ∀ L ⊆ (D i).powersetCard r, q ∣ L.card → HasPathPartition r q (A ∪ L)
  have one (i : I) (F : Finset (Fin n)) (cheap : 2*a*F.card ≤ n) :
      ∃ T : Finset (Fin n), T.card ≤ r*h ∧ Disjoint T F ∧ Good i T := by
    let U := Y i \ F
    let bad := (D i ∪ Y i).powersetCard r \ H i
    let G := Finset.univ.powersetCard r \ bad
    let m := (D i).card
    let maxLoss := r-1+n/d
    have hl : limit m ≤ h := lim (base i).1
    have space : limit m + maxLoss * limit m ≤ U.card :=
      (Nat.add_le_add hl (Nat.mul_le_mul_left _ hl)).trans
        (menu_room n a h r ha (Y i) F large (base i).2.2 cheap)
    have supply (T : Finset (Finset (Fin n))) (sh : ∀ s ∈ T, s.card = r-1) :
        U.card - maxLoss * T.card ≤ (U.filter fun y ↦ ∀ s ∈ T, y ∉ s ∧ insert y s ∈ G).card := by
      apply common_neighbors_in_subset
      rw [Nat.mul_comm maxLoss]
      apply (common_neighbors_after_deletion bad T sh (fun s hs ↦ density i s (sh s hs))).trans
      apply Finset.card_le_card; intro y hy; obtain ⟨_,all⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun s hs ↦ ⟨(all s hs).1,?_⟩⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
        rw [Finset.card_insert_of_notMem (all s hs).1,sh s hs]; omega⟩,(all s hs).2⟩
    obtain ⟨A,inG,card,support,part,absorb⟩ := menu m n maxLoss (np.trans_le large) (D i) U rfl
      ((base i).2.1.mono_left Finset.sdiff_subset) G space (fun T _ ↦ supply T)
    let T := A.biUnion id \ D i
    have aux : T ⊆ U := by
      intro y hy; obtain ⟨used,no⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨e,he,ey⟩ := Finset.mem_biUnion.mp used
      exact (Finset.mem_union.mp ((support e he).1 ey)).resolve_left no
    have rank (e) (he : e ∈ A) := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (inG he)).1).2
    have sz : T.card ≤ r*h := (Finset.card_le_card Finset.sdiff_subset).trans
      (Finset.card_biUnion_le.trans (by
        have le := Finset.sum_le_sum (s := A) (fun e he ↦ (rank e he).le)
        exact le.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right r (card.trans hl))))
    refine ⟨T,sz,Finset.disjoint_left.mpr (fun y hy ↦ (Finset.mem_sdiff.mp (aux hy)).2),
      aux.trans Finset.sdiff_subset,A,?_,card.trans hl,fun e he ↦ ⟨?_,(support e he).2⟩,part,absorb⟩
    · intro e he; by_contra no
      exact (Finset.mem_sdiff.mp (inG he)).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨(support e he).1.trans (Finset.union_subset_union_right Finset.sdiff_subset),
          rank e he⟩,no⟩)
    · intro y hy; by_cases old : y ∈ D i
      · exact Finset.mem_union_left _ old
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e,he,hy⟩,old⟩)
  obtain ⟨T,facts,reuse⟩ := select_thin_supports n (2*a) b (r*h) hb pop Good one
  choose A inside card support part absorb using fun i ↦ (facts i).2.2
  exact ⟨T,A,fun i ↦ ⟨(facts i).2.1,(facts i).1,inside i,card i,support i,part i,absorb i⟩,reuse⟩

end MathlibExt.Combinatorics.UniversalCycles
