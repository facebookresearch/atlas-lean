/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

/-- **KL covers determine the information radius.** Consider an indexed family of probability
laws on a finite output alphabet. Its information radius in nats is the infimum of the budgets
$B$ for which a single law $q$ satisfies $D(p\Vert q)\le B$ for every family member $p$.
The same budgets are obtained by allowing $k\ge1$ centers at cost $\log k$: every member must
lie within KL divergence $B-\log k$ of some center. A center used for a law must dominate its
support. Consequently the two infima agree, including for families with zero atom masses.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.1.2, Theorem 32.4, (32.16), p. 608, using the KL-radius representation
of channel capacity. The source states the infimum formula for capacity; equality of the two
sets of attainable budgets is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem kl_covering_radius {A Y : Type*} [Fintype Y] (P : A → Y → ℝ)
    (hp : ∀ a y, 0 ≤ P a y) (pn : ∀ a, ∑ y, P a y = 1) :
    let law := fun q : Y → ℝ => (∀ y, 0 ≤ q y) ∧ ∑ y, q y = 1
    let ball := fun a (q : Y → ℝ) (R : ℝ) => (∀ y, q y = 0 → P a y = 0) ∧
      (∑ y, P a y * log (P a y / q y)) ≤ R
    let single := {B : ℝ | ∃ q, law q ∧ ∀ a, ball a q B}
    let cover := {B : ℝ | ∃ (k : ℕ) (_ : 0 < k) (q : Fin k → Y → ℝ),
      (∀ i, law (q i)) ∧ ∀ a, ∃ i, ball a (q i) (B - log k)}
    single = cover ∧ sInf single = sInf cover := by
  classical
  intro law ball single cover
  suffices h : single = cover from ⟨h,congrArg sInf h⟩
  ext B; constructor
  · rintro ⟨q,hq,h⟩; refine ⟨1,by decide,fun _ => q,fun _ => hq,fun a => ⟨0,?_⟩⟩
    simpa using h a
  · rintro ⟨k,hk,q,hq,h⟩
    have pos : 0 < (k:ℝ) := by exact_mod_cast hk
    let m := fun y => (∑ j, q j y)/(k:ℝ)
    have dom (i : Fin k) (y) : q i y ≤ (k:ℝ)*m y := by
      dsimp [m]; rw [mul_div_cancel₀ _ pos.ne']
      exact single_le_sum (fun j (_ : j ∈ univ) => (hq j).1 y) (mem_univ i)
    have m0 y : 0 ≤ m y := div_nonneg (sum_nonneg fun j _ => (hq j).1 y) pos.le
    refine ⟨m,⟨m0,?_⟩,?_⟩
    · dsimp only [m]; rw [← sum_div,sum_comm]; simp only [(hq _).2,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one,div_self pos.ne']
    · intro a; obtain ⟨i,hi⟩ := h a
      have support y (hz : m y = 0) : P a y = 0 := hi.1 y (by
        have := dom i y; rw [hz,mul_zero] at this; exact this.antisymm ((hq i).1 y))
      refine ⟨support,?_⟩
      have term (y) : P a y*log (P a y/m y) ≤ P a y*log (P a y/q i y)+P a y*log k := by
        rcases (hp a y).eq_or_lt with z | pp
        · simp [← z]
        have qq := lt_of_le_of_ne ((hq i).1 y) (fun z => pp.ne' (hi.1 y z.symm))
        have mm := lt_of_le_of_ne (m0 y) (fun z => pp.ne' (support y z.symm))
        have mono := log_le_log qq (dom i y); rw [log_mul pos.ne' mm.ne'] at mono
        rw [log_div pp.ne' mm.ne',log_div pp.ne' qq.ne']
        nlinarith [mul_le_mul_of_nonneg_left mono pp.le]
      have t := sum_le_sum (s := univ) fun y _ => term y
      rw [sum_add_distrib,← sum_mul,pn,one_mul] at t; linarith [hi.2]

end InformationTheory
