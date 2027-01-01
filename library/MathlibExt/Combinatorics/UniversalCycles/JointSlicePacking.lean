/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.FractionalSlice
public import MathlibExt.Combinatorics.UniversalCycles.TaggedStarRounding
import MathlibExt.Combinatorics.UniversalCycles.GridRule
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixed-density paired packing in many individual slices
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem star_size {n r : ℕ} (hr : 0 < r) (H : Finset (Finset (Fin n)))
    (sub : H ⊆ Finset.univ.powersetCard r) (s : Finset (Fin n)) (hs : s.card = r - 1) :
    (H.filter (s ⊆ ·)).card ≤ n := by
  have le := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) sub)
  have count := Finset.card_filter_powersetCard_subset s Finset.univ r (Finset.subset_univ _)
    (show s.card ≤ r by omega)
  rw [count,show r - s.card = 1 by omega,Nat.choose_one_right] at le
  simpa using le.trans (Nat.sub_le ..)

/-- **Integral paired bulk within every designated slice.** Fix $r,c>0$ and an upper
sheet-to-vertex ratio $b$. Choose the deletion denominator $d>0$ before the requested
output denominator $t>0$. On a sufficiently large $n$-letter block, each of at most $bn$
sheets may choose its own cut and its own slice. Both sides must have size at least $n/c$.
Delete at most $\lfloor n/d\rfloor$ eligible extensions of each root on each sheet. One
joint decision gives paired subfamilies wholly within their designated slices. At most
$\lfloor n/t\rfloor$ local residual edges contain each $(r-1)$-set on each sheet, and
at most $\lfloor n/t\rfloor$ sheets leave any fixed face as an actual residual edge.
There is no lower bound on the sheet population, which may even be zero.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: paired link grids;
simultaneous slice nibble)][glockJoosKuhnOsthus2020]. -/
public theorem fixed_density_joint_slices (r c b : ℕ) (hr : 0 < r) (hc : 0 < c) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (A : I → Finset (Fin n)) (j : I → ℕ)
      (H : I → Finset (Finset (Fin n))), Fintype.card I ≤ b * n →
      (∀ i, j i ≤ r ∧ n ≤ c * (A i).card ∧ n ≤ c * (Finset.univ \ A i).card) →
      (∀ i, H i ⊆ sliceEdges (A i) r (j i)) → (∀ i (s : Finset (Fin n)), s.card = r - 1 →
        ((sliceEdges (A i) r (j i) \ H i).filter (s ⊆ ·)).card ≤ n / d) →
      ∃ B : I → Finset (Finset (Fin n)), (∀ i, B i ⊆ H i ∧ HasPairedPathPartition r (B i)) ∧
        (∀ i (s : Finset (Fin n)), s.card = r - 1 → ((H i \ B i).filter (s ⊆ ·)).card ≤ n / t) ∧
        ∀ f : Finset (Fin n), (Finset.univ.filter (fun i ↦ f ∈ H i \ B i)).card ≤ n / t := by
  classical
  obtain ⟨d,M,C,dp,mp,cp,frac⟩ := fractional_paired_slice r c hr hc
  refine ⟨d,dp,fun t ht ↦ ?_⟩
  let a := b + 1
  have ap : 0 < a := Nat.succ_pos _
  have aq : 0 < (a : ℚ) := by exact_mod_cast ap
  have tq : 0 < (t : ℚ) := by exact_mod_cast ht
  have cq : 0 < (C : ℚ) := by exact_mod_cast cp
  let k := (r+1)^r
  have kp : 2 ≤ k := (show 2 ≤ r+1 by omega).trans (Nat.le_self_pow hr.ne' _)
  obtain ⟨N,np,round⟩ := tagged_star_rounding k r kp (a*C) (1 / ((a : ℚ)*t))
    (mul_pos aq cq) (by positivity)
  refine ⟨max M N,mp.trans_le (le_max_left ..),?_⟩
  intro n big I fi di A j H labels sides sub miss
  let m := a*n
  have nm : n ≤ m := Nat.le_mul_of_pos_left _ ap
  have hn := mp.trans_le ((le_max_left ..).trans big)
  have nq : 0 < (n : ℚ) := by exact_mod_cast hn
  let U := (Finset.univ : Finset (Fin n)).powersetCard r
  let S := (Finset.univ : Finset (Fin n)).powersetCard (r-1)
  have base (i) : H i ⊆ U := (sub i).trans (Finset.filter_subset ..)
  choose K fk P w tiles loads pairs using fun i ↦ frac n ((le_max_left ..).trans big) (A i) (j i)
    (sides i).1 (sides i).2.1 (sides i).2.2 (H i) (sub i) (miss i)
  let T (i : I) (s : ↥S) := (H i).filter (s.val ⊆ ·)
  have us : U.card ≤ m^r := by
    dsimp only [U]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left nm _)
  have ss : Fintype.card ↥S ≤ m^r := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_right hn (Nat.sub_le ..)).trans
      (Nat.pow_le_pow_left nm _))
  have factor : (a : ℚ)*C / m = (C : ℚ)/n := by dsimp only [m]; push_cast; field_simp
  obtain ⟨K',sep,localCap,across⟩ := round m (((le_max_right ..).trans big).trans nm) K H U P w T
    (labels.trans (Nat.mul_le_mul_right _ (Nat.le_succ b))) us ss base
    (fun _ _ ↦ Finset.filter_subset ..)
    (fun i s ↦ (star_size hr _ (base i) _ (Finset.mem_powersetCard.mp s.property).2).trans nm)
    (fun i z ↦ ⟨(tiles i z).1,(tiles i z).2.1.le,(tiles i z).2.2.1⟩) loads
    (fun i e he f hf ne ↦ factor.symm ▸ pairs i e he f hf ne)
  let B (i) := (K' i).biUnion (P i)
  have cap {x : ℕ} (le : (x : ℚ) ≤ 1 / ((a : ℚ)*t) * m) : x ≤ n / t := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    have eq : 1 / ((a : ℚ)*t) * m * t = n := by dsimp only [m]; push_cast; field_simp
    exact_mod_cast (mul_le_mul_of_nonneg_right le tq.le).trans_eq eq
  refine ⟨B,fun i ↦ ⟨?_,?_⟩,fun i s hs ↦ ?_,fun f ↦ ?_⟩
  · intro e he; obtain ⟨z,_,hit⟩ := Finset.mem_biUnion.mp he; exact (tiles i z).2.2.1 hit
  · let nz : NeZero r := ⟨hr.ne'⟩
    exact grid_rule_union (paired_path_grid_rule Unit r) (K' i) (P i) (sep i)
      (fun z _ ↦ (tiles i z).2.2.2)
  · let root : ↥S := ⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩⟩
    have eq : (H i \ B i).filter (s ⊆ ·) = T i root \ B i := by
      ext e; simp only [T,root,Finset.mem_filter,Finset.mem_sdiff]; tauto
    rw [eq]; exact cap (localCap i root)
  · by_cases hf : f ∈ U
    · exact cap (across f hf)
    · rw [Finset.filter_eq_empty_iff.mpr (fun i _ h ↦ hf (base i (Finset.mem_sdiff.mp h).1)),
        Finset.card_empty]; exact Nat.zero_le _

end MathlibExt.Combinatorics.UniversalCycles
