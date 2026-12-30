/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.FractionalSlice
public import MathlibExt.Combinatorics.UniversalCycles.SpreadRounding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity

/-!
# Fixed-density packing by physical double cycles within a single cut profile
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/- **Double cycles on an embedded transversal grid.** For $k>0$, the complete
transversal family of $k$ injected classes each of size $2k$ has a partition into
simple tight cycles of length $2k$. Both the edges and the cycles are in the original
alphabet; no exterior apex is adjoined to a link path.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs* (tight
cycles; embedded physical grid decomposition derived here)][glockJoosKuhnOsthus2020]. -/
private theorem cycles_on_embedded_grid {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (g : Fin k × Fin (2 * k) ↪ V) : HasCyclePartition k (Finset.univ.image (gridPoint g)) := by
  let inst : NeZero k := ⟨hk.ne'⟩
  exact embedded_grid_image g ▸ cycle_partition_image
    (coordinate_grid_rule k (2 * k) _ (double_cycle_grid_rule (Fin k) k)) g

/-- **Packing a cut slice by genuine double cycles at fixed input density.** Fix rank
$k>0$ and side factor $c>0$. There is a missing-degree denominator $d>0$ chosen before
every output denominator $u>0$. For sufficiently large $n$ both sides must have size
at least $n/c$. In any one profile $j\le k$, suppose the live edges miss at most
$\lfloor n/d\rfloor$ eligible extensions per $(k-1)$-set. They contain disjoint tight
double cycles with actual uncovered maximum $(k-1)$-degree at most $\lfloor n/u\rfloor$.
No other profile is touched and there is no divisibility condition on the slice.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: double cycles;
fixed-density physical slice packing)][glockJoosKuhnOsthus2020]. -/
public theorem fixed_density_cycle_slice (k c : ℕ) (hk : 0 < k) (hc : 0 < c) :
    ∃ d : ℕ, 0 < d ∧ ∀ u > 0, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ (A : Finset (Fin n)) (j : ℕ), j ≤ k →
      n ≤ c*A.card → n ≤ c*(Finset.univ \ A).card → ∀ H ⊆ sliceEdges A k j,
      (∀ s : Finset (Fin n), s.card = k-1 → ((sliceEdges A k j \ H).filter (s ⊆ ·)).card ≤ n/d) →
        ∃ B ⊆ H, HasCyclePartition k B ∧ ∀ s : Finset (Fin n), s.card = k-1 →
          ((H \ B).filter (s ⊆ ·)).card ≤ n/u := by
  classical
  obtain ⟨d,M,C,dp,mp,cp,frac⟩ := fractional_grid_slice k (2 * k) c hk (by omega) hc
  refine ⟨d,dp,fun u up ↦ ?_⟩
  have ur : (0:ℝ) < u := by exact_mod_cast up
  have size : 2 ≤ (2 * k)^k := (show 2 ≤ 2*k by omega).trans (Nat.le_self_pow hk.ne' _)
  obtain ⟨N,np,round⟩ := round_spread_fractional ((2 * k)^k) k size C (1/u) (by exact_mod_cast cp)
    (by positivity)
  refine ⟨max M N,mp.trans_le (le_max_left ..),?_⟩
  intro n big A j le aa ac H legal miss
  obtain ⟨I,fi,P,w,tiles,full,pair⟩ := frac n ((le_max_left ..).trans big) A j le aa ac H legal miss
  have inside := legal.trans (Finset.filter_subset _ _)
  let S := (Finset.univ : Finset (Fin n)).powersetCard (k-1)
  let T (s : ↥S) := H.filter (s.val ⊆ ·)
  have short (s : ↥S) : (T s).card ≤ n := by
    have sz := (Finset.mem_powersetCard.mp s.property).2
    have inj := Finset.card_le_card (Finset.filter_subset_filter (s.val ⊆ ·) inside)
    have ct := Finset.card_filter_powersetCard_subset s.val Finset.univ k (Finset.subset_univ _)
      (show s.val.card ≤ k by omega)
    rw [ct,show k - s.val.card = 1 by omega,Nat.choose_one_right] at inj
    simpa using inj.trans (Nat.sub_le ..)
  have hcount := (Finset.card_le_card inside).trans ((Finset.card_powersetCard ..).le.trans
    (Nat.choose_le_pow ..))
  have scount : Fintype.card ↥S ≤ n^k := by
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_right
      (mp.trans_le ((le_max_left ..).trans big)) (Nat.sub_le ..))
  obtain ⟨L,sep,bound⟩ := round n ((le_max_right ..).trans big) H P w T
    (fun i ↦ ⟨(tiles i).1,(tiles i).2.1.le,(tiles i).2.2.1⟩) full (fun e he f hf ne ↦ by
      have b := (Rat.cast_le (K := ℝ)).mpr (pair e he f hf ne)
      simpa only [Rat.cast_div,Rat.cast_natCast] using b)
    (fun _ ↦ Finset.filter_subset ..) short (by
      simp only [Finset.card_univ,Fintype.card_fin] at hcount; omega)
  let inst : NeZero k := ⟨hk.ne'⟩
  refine ⟨L.biUnion P,fun e he ↦ ?_,grid_rule_union (double_cycle_grid_rule Unit k) L P sep
    (fun i _ ↦ ?_),fun s hs ↦ ?_⟩
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he; exact (tiles i).2.2.1 hi
  · obtain ⟨g,eq⟩ := (tiles i).2.2.2; exact eq.symm ▸ cycles_on_embedded_grid hk g
  · let idx : ↥S := ⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩⟩
    have eq : (H \ L.biUnion P).filter (s ⊆ ·) = T idx \ L.biUnion P := by
      ext e; simp only [T,idx,Finset.mem_filter,Finset.mem_sdiff]; tauto
    rw [eq]; apply (Nat.le_div_iff_mul_le up).mpr
    have h := bound idx; rw [one_div_mul_eq_div] at h
    exact_mod_cast (le_div_iff₀ ur).mp h

end MathlibExt.Combinatorics.UniversalCycles
