/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Finset.Max

/-!
# Independence of Jordan chains

In a linear relation among chain vectors, apply the operator as many times as the greatest
height with a nonzero coefficient. Only vectors at that height survive, one per chain, and they
land on their independent initial vectors.

## Main results

- `LinearMap.linearIndependent_of_jordanChains`: independence of the initial vectors implies
  independence of all the vectors, retaining both the chain label and the position in the chain.
-/

public section

namespace LinearMap

variable {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **Independence of Jordan chains.** Let $T$ act linearly on a vector space over a division
ring. For each label $i$ let $v_{i,0},\ldots,v_{i,d_i}$ satisfy $Tv_{i,0}=0$ and
$Tv_{i,j+1}=v_{i,j}$. If the initial vectors $v_{i,0}$ are linearly independent, the vectors
$v_{i,j}$ are linearly independent as a family indexed by all pairs $(i,j)$.

Source: The single-chain case on a nonzero finite-dimensional real or complex space is posed as
an exercise in S. Axler, [*Linear Algebra Done Right*, 4th ed.](https://linear.axler.net/LADR4e.pdf)
(§8A, Exercise 2, p. 306). The result for arbitrary families of finite chains over a division ring,
without a dimension bound, is proved here.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 9, §4.
-/
theorem linearIndependent_of_jordanChains (T : Module.End K V) {d : ι → ℕ}
    (v : (Σ i, Fin (d i + 1)) → V) (hzero : ∀ i, T (v ⟨i, 0⟩) = 0)
    (hstep : ∀ i (j : Fin (d i)), T (v ⟨i, j.succ⟩) = v ⟨i, j.castSucc⟩)
    (hbase : LinearIndependent K (fun i ↦ v ⟨i, 0⟩)) : LinearIndependent K v := by
  classical
  have lower (i : ι) (j : Fin (d i + 1)) : (T ^ j.val) (v ⟨i, j⟩) = v ⟨i, 0⟩ := by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      simpa only [Fin.val_succ, Fin.val_castSucc, pow_succ, mul_apply_eq_comp, hstep] using ih
  have vanish (q : Σ i, Fin (d i + 1)) {k : ℕ} (hk : q.2.val < k) : (T ^ k) (v q) = 0 := by
    obtain ⟨i, j⟩ := q
    change j.val < k at hk
    rw [show k = (k - j.val - 1) + 1 + j.val by omega, pow_add, mul_apply_eq_comp, lower,
      pow_succ, mul_apply_eq_comp, hzero, map_zero]
  by_contra hdep
  obtain ⟨c, hc, hc₀⟩ := not_linearIndependent_iff_finsupp.mp hdep
  obtain ⟨p, hp, hmax⟩ := c.support.exists_max_image (fun q ↦ q.2.val)
    (Finsupp.support_nonempty_iff.mpr hc₀)
  let S := c.support.filter (fun q ↦ q.2.val = p.2.val)
  have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, rfl⟩
  -- At one fixed height the chain label alone identifies the position.
  have hinj : Function.Injective (fun q : S ↦ q.val.1) := by
    rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ he
    change i = i' at he
    subst i'
    apply Subtype.ext
    exact congrArg (Sigma.mk i) (Fin.ext ((Finset.mem_filter.mp hj).2.trans
      (Finset.mem_filter.mp hj').2.symm))
  have hli : LinearIndepOn K (fun q : Σ i, Fin (d i + 1) ↦ v ⟨q.1, 0⟩) (S : Set _) :=
    hbase.comp _ hinj
  have hrel : ∑ q ∈ c.support, c q • (T ^ p.2.val) (v q) = 0 := by
    simpa only [Finsupp.sum, map_sum, map_smul, map_zero] using congrArg (T ^ p.2.val) hc
  have htop : ∑ q ∈ S, c q • v ⟨q.1, 0⟩ = 0 := by
    calc
      _ = ∑ q ∈ S, c q • (T ^ p.2.val) (v q) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [← (Finset.mem_filter.mp hq).2, lower]
      _ = ∑ q ∈ c.support, c q • (T ^ p.2.val) (v q) := by
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro q hq hqS
        have hlt : q.2.val < p.2.val := lt_of_le_of_ne (hmax q hq) fun he ↦
          hqS (Finset.mem_filter.mpr ⟨hq, he⟩)
        rw [vanish q hlt, smul_zero]
      _ = 0 := hrel
  exact (Finsupp.mem_support_iff.mp hp) (linearIndepOn_finset_iff.mp hli c htop p hpS)

end LinearMap
