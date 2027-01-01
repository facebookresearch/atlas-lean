/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.InducedMenu
import Mathlib.Tactic.Ring

/-!
# Actual reserve geometry on the first halves and terminal leaves of a chosen tree
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem ceil_le (p q : ℕ) (qp : 0 < q) : (p+q-1)/q ≤ p/q+1 :=
  (Nat.div_le_div_right (Nat.sub_le ..)).trans_eq (Nat.add_div_right _ qp)

/-- **Room and multiplicities for terminal menus.** Suppose an equitable tree of
owner and vertex sets has $|Y|<8M2^L$, $|Y|\ge8M$, $M>0$, and at most $b|Y|$ owners.
Every assigned leaf has at most $8M+1$ letters and lies in its owner's first half.
That half's complement in $Y$ has size at least $|Y|/4$. At most $8bM+1$ owners
receive any one leaf, including an invalid leaf index.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: terminal-set accounting; bounds for the dyadic assignment)][glockKuhnLoOsthus2023]. -/
public theorem menu_tree_bounds {I W : Type*} [Fintype I] [DecidableEq W] (Y : Finset W)
    (num : W → ℕ) (key : I → ℕ) {M L b : ℕ} (mp : 0 < M) (big : 8 * M ≤ Y.card)
    (upper : Y.card < 2 ^ (L + 3) * M) (population : Fintype.card I ≤ b * Y.card)
    (sizes : ∀ l ≤ L + 2, ∀ j < 2 ^ l,
      (dyadicBlock Y num l j).card ≤ (Y.card + 2 ^ l - 1) / 2 ^ l ∧
      (dyadicBlock Finset.univ key l j).card ≤ (Fintype.card I + 2 ^ l - 1) / 2 ^ l) :
    let leaf := fun i ↦ key i % 2^L
    let first := fun i ↦ dyadicBlock Y num 1 (key i % 2)
    let D := fun i ↦ dyadicBlock Y num L (leaf i)
    (∀ i, (D i).card ≤ 8*M+1 ∧ D i ⊆ first i ∧ Y.card ≤ 4*(Y \ first i).card) ∧
      ∀ j, (Finset.univ.filter (leaf · = j)).card ≤ 8*b*M+1 := by
  classical
  intro leaf first D
  have pos : 0 < 2^L := Nat.pow_pos (by decide)
  have enough : 1 ≤ L := by
    by_contra no
    have eq : L = 0 := by omega
    rw [eq] at upper; omega
  have top : Y.card ≤ 2^L*(8*M) := upper.le.trans_eq (by rw [pow_add]; ring)
  have ys := Nat.div_le_of_le_mul top
  refine ⟨fun i ↦ ?_,fun j ↦ ?_⟩
  · have node := sizes L (by omega) (leaf i) (Nat.mod_lt _ pos)
    have side := (sizes 1 (by omega) (key i % 2) (Nat.mod_lt _ (by decide))).1
    have nested := dyadic_ancestor Y num enough (leaf i)
    dsimp only [leaf] at nested; rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 enough)] at nested
    refine ⟨(node.1.trans (ceil_le _ _ pos)).trans (Nat.add_le_add_right ys 1),nested,?_⟩
    rw [Finset.card_sdiff_of_subset (show first i ⊆ Y from Finset.filter_subset ..)]
    change (first i).card ≤ (Y.card+2-1)/2 at side; omega
  · by_cases ok : j < 2^L
    · have own := (sizes L (by omega) j ok).2.trans (ceil_le _ _ pos)
      have target : Fintype.card I ≤ 2^L*(8*b*M) := population.trans
        ((Nat.mul_le_mul_left b top).trans_eq (by ring))
      exact own.trans (Nat.add_le_add_right (Nat.div_le_of_le_mul target) 1)
    · have empty : (Finset.univ.filter (leaf · = j)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _ eq
        exact ok (eq ▸ (show leaf i < 2^L from Nat.mod_lt _ pos))
      rw [empty,Finset.card_empty]; exact Nat.zero_le _

/-- **Withheld menu cones miss every later cohort.** If each reserved face at owner
$i$ uses a letter outside that owner's first half and is supported in $Y$, then its
physical cone cannot occur in any assigned region at depth $0<j<L$. Other owners may
have different first halves; their distinct exterior tags prevent collisions.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: reserved absorber edges; cohort exclusion)][glockKuhnLoOsthus2023]. -/
public theorem menu_misses_later_cuts {I W : Type*} [Fintype I] [DecidableEq W] (r L : ℕ)
    (Y : Finset W) (num : W → ℕ) (key : I → ℕ) (x : I ↪ W) (A : I → Finset (Finset W))
    (out : ∀ i, x i ∉ Y) (supp : ∀ i, ∀ e ∈ A i, e ⊆ Y ∧ ¬e ⊆ dyadicBlock Y num 1 (key i % 2)) :
    ∀ j > 0, ∀ k ∈ cutStage L j, Disjoint
      (cohortCones r x (cutCohort Finset.univ key k) (cutBlock Y num k 0))
      (ownedCones x Finset.univ A) := by
  classical
  intro j jp k hk; apply Finset.disjoint_left.mpr; intro e h reserved
  obtain ⟨i,hi,hit⟩ := Finset.mem_biUnion.mp h; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hit
  have block := (Finset.mem_powersetCard.mp hf).1
  have sy : f ⊆ Y := block.trans (Finset.filter_subset ..)
  have af := ((mem_owned_link (P := Finset.univ) (K := A) (out i)
    (fun z _ g hg ↦ (supp z g hg).1)).mp (mem_vertexLink.mpr ⟨fun h ↦ out i (sy h),reserved⟩)).2
  have jl : j < L := by by_contra no; simp [cutStage,no] at hk
  obtain ⟨_,_,unique,blocks⟩ := owner_batch_facts Finset.univ Y num key jl (Finset.mem_univ i)
  rw [unique k hk hi,blocks 0 (by decide),Nat.add_zero] at block
  have sub := dyadic_ancestor Y num (show 1 ≤ j by omega) (key i % 2^j)
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show 1 ≤ j by omega))] at sub
  exact (supp i f af).2 (block.trans sub)

end MathlibExt.Combinatorics.UniversalCycles
