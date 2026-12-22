/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

namespace InformationTheory

open Finset
open scoped ENNReal

/-- **Shtarkov's normalized likelihood code.** Let $(P_\theta)_{\theta\in\Theta}$ be a nonempty,
possibly infinite family of probability laws on a finite outcome space $A$. For $x\in A$ put
$m(x)=\sup_{\theta\in\Theta}P_\theta(x)$, and let $Z=\sum_{x\in A}m(x)$. For a law $q$ on $A$,
write $R(q)=\max_{x\in A}m(x)/q(x)$, with $0/0=0$ and $a/0=+\infty$ for $a>0$.
The law $Q(x)=m(x)/Z$ attains both minima: $R(Q)=\min_q R(q)=Z$ and
$\ln R(Q)=\min_q \ln R(q)=\ln Z$. Regret is in nats, with $\ln(+\infty)=+\infty$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §13.3, Remark 13.1, (13.11)–(13.13) and (13.15), p. 249, for the
individual log-regret criterion and its normalized maximum-likelihood minimizer. Here the
finite-outcome proof also gives the unlogged ratio minimum and treats zero masses by extended
nonnegative division; logarithmic regret is expressed in nats.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shtarkov_individual_regret {Θ A : Type*} [Nonempty Θ] [Fintype A] (P : Θ → PMF A) :
    let m := fun x => ⨆ θ, P θ x
    let Z := ∑ x, m x
    let R := fun Q : PMF A => ⨆ x, m x / Q x
    ∃ Q : PMF A, (∀ x, Q x = m x / Z) ∧ R Q = Z ∧ IsLeast (Set.range R) Z ∧
      IsLeast (Set.range fun q => ENNReal.log (R q)) (ENNReal.log Z) := by
  classical
  let m := fun x => ⨆ θ, P θ x
  let Z := ∑ x, m x
  let R := fun Q : PMF A => ⨆ x, m x / Q x
  have hmass (Q : PMF A) : ∑ x, Q x = 1 := by simpa only [tsum_fintype] using Q.tsum_coe
  have lb : 1 ≤ Z := by
    let θ : Θ := Classical.arbitrary Θ
    rw [← hmass (P θ)]; exact sum_le_sum fun x _ => le_iSup (fun t => P t x) θ
  have h0 : Z ≠ 0 := ne_of_gt (zero_lt_one.trans_le lb)
  have htop : Z ≠ ⊤ := ENNReal.sum_ne_top.mpr fun x _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun θ => (P θ).coe_le_one x)
  let Q := PMF.normalize m (by simpa only [tsum_fintype] using h0)
    (by simpa only [tsum_fintype] using htop)
  have hQ (x) : Q x = m x / Z := by simp [Q, PMF.normalize_apply, Z, div_eq_mul_inv, tsum_fintype]
  have lower (q : PMF A) : Z ≤ R q := by
    by_cases hR : R q = ⊤
    · simp [hR]
    calc Z ≤ ∑ x, R q * q x := by
           apply sum_le_sum; intro x _
           exact (ENNReal.div_le_iff_le_mul (Or.inr hR) (Or.inl (q.apply_ne_top x))).mp
             (le_iSup (fun x => m x / q x) x)
         _ = R q := by rw [← mul_sum,hmass,mul_one]
  have upper : R Q ≤ Z := by
    refine iSup_le fun x => ENNReal.div_le_of_le_mul ?_
    rw [hQ,mul_comm,ENNReal.div_mul_cancel h0 htop]
  have eq := le_antisymm upper (lower Q)
  exact ⟨Q,hQ,eq,⟨⟨Q,eq⟩,fun _ ⟨q,h⟩ => h ▸ lower q⟩,
    ⟨⟨Q,congrArg ENNReal.log eq⟩,fun _ ⟨q,h⟩ => h ▸ ENNReal.log_monotone (lower q)⟩⟩

end InformationTheory
