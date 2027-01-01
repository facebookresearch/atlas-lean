/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.TerminalizedRun
public import MathlibExt.Combinatorics.UniversalCycles.ReassembleSheet
public import MathlibExt.Combinatorics.UniversalCycles.LedgerLoads
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Exact simultaneous mixed link decompositions with arbitrary opposite-face precision
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Exact mixed partitions at an output-independent input density.** For $r\ge2$,
$a>0$ and owner factor $b$, fix the input missing-degree denominator before any desired
output denominator $t>0$. For sufficiently large $n$, take divisible sheets on a block
of size at least $n/a$, with at most $b$ times its size in exterior tags and at most
$n/d$ missing cones through each $r$-face. They have exact mixed partitions. They consist of a
paired bulk and disjoint ordinary paths in each sheet. Across all the ordinary words
of all owners, at most $n/t$ actual half-swapped paths use any one $r$-face. Nothing
is left over, even when the sheets have different holes or the owner set is empty.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; completed
mixed decomposition)][glockJoosKuhnOsthus2020]. -/
public theorem fixed_density_mixed_links (r a b : ℕ) (hr : 2 ≤ r) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (I : Type) [Fintype I] [DecidableEq I]
      (Y : Finset (Fin n)) (x : I ↪ Fin n) (K : I → Finset (Finset (Fin n))), n ≤ a * Y.card →
      Fintype.card I ≤ b * Y.card → (∀ i, x i ∉ Y) → (∀ i, K i ⊆ Y.powersetCard r ∧
        r + 1 ∣ (K i).card) → (∀ s : Finset (Fin n), s.card = r → ((ownedCones x Finset.univ
          (fun i ↦ Y.powersetCard r \ K i)).filter (s ⊆ ·)).card ≤ n/d) →
      ∃ (B : I → Finset (Finset (Fin n))) (R : I → Finset (Fin (r + (r + 1) - 1) ↪ Fin n)),
        (∀ i, MixedSheet r (K i) (B i) (R i)) ∧ ∀ s : Finset (Fin n), s.card = r →
          (markedWords r R s).card ≤ n/t := by
  classical
  obtain ⟨d,dp,prepare⟩ := terminalized_cut_run r a b hr ha
  refine ⟨d,dp,fun t ht ↦ ?_⟩
  let p := 16*t
  have pp : 0 < p := Nat.mul_pos (by decide) ht
  obtain ⟨u,C,N,pu,run⟩ := prepare (2*p) (by omega)
  refine ⟨max N (2*t*C),?_⟩
  intro n big I fi di Y x K room pop out host holes
  obtain ⟨L,num,key,A,c,T,depth,sizes,sub,legal,terminal,thin⟩ := run n ((le_max_left ..).trans big)
    I Y x K room pop out host holes
  let R (i : I) := ((Finset.range L).biUnion fun j ↦ stageWords c j i) ∪ T i
  refine ⟨_,R,fun i ↦ reassemble_link_sheet (by omega) Y num key x K A out sub
    (fun j ↦ (host j).1) c legal T terminal i,fun s hs ↦ ?_⟩
  let reg (j : ℕ) := markedWords r (stageWords c j) s
  let endRows := markedWords r T s
  have cover : markedWords r R s ⊆ endRows ∪ (Finset.range L).biUnion reg := by
    rintro ⟨i,w⟩ hw; obtain ⟨member,hit⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hw).2
    rcases Finset.mem_union.mp member with before | last
    · obtain ⟨j,ij,h⟩ := Finset.mem_biUnion.mp before
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,ij,Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨h,hit⟩⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨last,hit⟩⟩)
  let price (j : ℕ) := ((Y.card+2^j-1)/2^j)/(2*p)
  have per (j : ℕ) (hj : j ∈ Finset.range L) : (reg j).card ≤ 4*price j :=
    (ledger_stage_load (by omega) Y num key x c legal (Finset.mem_range.mp hj)
      (sizes j (Finset.mem_range.mp hj)) s hs).trans
      (Nat.mul_le_mul_left _ (Nat.div_le_div_left pu (by omega)))
  have total : ((Finset.range L).biUnion reg).card ≤ 8*(n/p) := calc
    _ ≤ ∑ j ∈ Finset.range L, (reg j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range L, 4*price j := Finset.sum_le_sum per
    _ = 4*(∑ j ∈ Finset.range L, price j) := (Finset.mul_sum ..).symm
    _ ≤ 4*(2*(Y.card/p)) := Nat.mul_le_mul_left _ (sum_block_ceilings pp depth)
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_le_div_right
      (show Y.card ≤ n by simpa using Finset.card_le_univ Y))
  have ec : endRows.card ≤ C := (marked_words_card r T s).le.trans (thin s hs)
  apply ((Finset.card_le_card cover).trans (Finset.card_union_le ..)).trans
  apply (Nat.add_le_add ec total).trans ((Nat.le_div_iff_mul_le ht).mpr ?_)
  have fixed := (le_max_right N (2*t*C)).trans big
  have linear : 2*((8*(n/p))*t) ≤ n := (show 2*((8*(n/p))*t) = p*(n/p) by dsimp only [p]; ring) ▸
    Nat.mul_div_le n p
  rw [Nat.add_mul]; rw [show 2*t*C = 2*(C*t) by ring] at fixed; omega

end MathlibExt.Combinatorics.UniversalCycles
