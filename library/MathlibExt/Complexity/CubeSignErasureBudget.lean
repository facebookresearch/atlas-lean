/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The cheapest way to lose $k$ strict sign margins is to zero $k$ scores of least
absolute value.**
Compare a nonzero-at-every-site score $f$ to a real score $h$, counting $f(x)h(x)\le0$ as
loss of a strict margin. The minimum squared perturbation to lose at least $k$ margins is
the least sum of $k$ squared original values. All optimizers vanish on one such minimizing
set and agree with $f$ everywhere else, including ties in the choice of sites.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 3.31 and its proof, p. 80, gives the lower bound for
$f$ with values in $\{-1,1\}$ and its pointwise argument. The lower bound for an arbitrary
nonvanishing real $f$, its attainment and the classification of minimizing perturbations are
proved here; reaching zero counts as losing a strict margin. See also Exercise 3.34, p. 89, on
disagreement after threshold rounding of an approximate score. -/
theorem cube_sign_erasure_budget {n : ℕ} (f : BoolCube n → ℝ) (nz : ∀ x, f x ≠ 0)
    (k : ℕ) (hk : k ≤ 2 ^ n) :
    let sites := (univ : Finset (BoolCube n)).powersetCard k
    let cost := fun B : Finset (BoolCube n) => ∑ x∈B,f x^2
    let bad := fun (h : BoolCube n → ℝ) => univ.filter (fun x => f x*h x≤0)
    let E := fun h : BoolCube n → ℝ => ∑ x,(h x-f x)^2
    ∃ A∈sites,(∀ B∈sites,cost A≤cost B) ∧
      IsLeast {s : ℝ | ∃ h,k≤(bad h).card ∧ E h=s} (cost A) ∧
      ∀ h,k≤(bad h).card → (E h=cost A ↔ ∃ B∈sites,cost B=cost A ∧
        h=(fun x => if x∈B then 0 else f x)) := by
  classical
  intro sites cost bad E
  obtain ⟨A,mem,small⟩ := exists_min_image sites cost
    (powersetCard_nonempty.mpr (by simpa using hk))
  let zeroed := fun (B : Finset (BoolCube n)) x => if x∈B then 0 else f x
  have bz B : bad (zeroed B)=B := by
    ext x; by_cases e : x∈B <;> simp [bad,zeroed,e,mul_self_pos.mpr (nz x)]
  have ez B : E (zeroed B)=cost B := by dsimp only [E,zeroed,cost]; simp [ite_sub,ite_pow]
  have compare h (fit : k≤(bad h).card) : ∃ B∈sites,cost B≤E h ∧ (E h=cost B → h=zeroed B) := by
    obtain ⟨B,sub,sz⟩ := exists_subset_card_eq fit
    have delta x : 0≤(h x-f x)^2-(if x∈B then f x^2 else 0) := by
      by_cases hb : x∈B
      · have v := (mem_filter.mp (sub hb)).2; rw [ite_eq_left hb]
        nlinarith only [v,sq_nonneg (h x)]
      · simp [hb,sq_nonneg]
    have id : E h-cost B=∑ x,((h x-f x)^2-(if x∈B then f x^2 else 0)) := by
      simp [E,cost,sum_sub_distrib]
    refine ⟨B,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,
      sub_nonneg.mp (id ▸ sum_nonneg (fun x _ => delta x)),?_⟩
    intro eq
    have sum0 : (∑ x,((h x-f x)^2-(if x∈B then f x^2 else 0)))=0 := by rw [←id,eq,sub_self]
    funext x; have v := (sum_eq_zero_iff_of_nonneg (fun x _ => delta x)).mp sum0 x (mem_univ _)
    dsimp only [zeroed]; by_cases hb : x∈B
    · simp only [ite_eq_left hb] at v ⊢
      nlinarith only [v,(mem_filter.mp (sub hb)).2,sq_nonneg (h x)]
    · simp only [ite_eq_right hb,sub_zero] at v ⊢; exact sub_eq_zero.mp (sq_eq_zero_iff.mp v)
  refine ⟨A,mem,small,⟨⟨zeroed A,?_,ez A⟩,?_⟩,?_⟩
  · rw [bz,(mem_powersetCard.mp mem).2]
  · rintro s ⟨h,hc,rfl⟩; obtain ⟨B,hB,le,_⟩ := compare h hc; exact (small B hB).trans le
  · intro h hc; constructor
    · intro eq; obtain ⟨B,hB,le,imp⟩ := compare h hc
      have c : cost B=cost A := le_antisymm (le.trans_eq eq) (small B hB)
      exact ⟨B,hB,c,imp (eq.trans c.symm)⟩
    · rintro ⟨B,_,c,rfl⟩; exact (ez B).trans c

end BooleanCube
