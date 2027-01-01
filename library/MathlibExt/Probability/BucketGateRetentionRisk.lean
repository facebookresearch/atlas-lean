/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Variance of bucket-gated key retention

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3–3.5.4, hash tables and variance of sampled scores, pp. 66–69. Vadhan describes hash tables
and expands sampled-score variances. The two-level retention design and its fixed-marginal optimum
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BucketGateRetentionRisk
open Finset
variable {I B U V : Type*} [Fintype I] [DecidableEq I] [DecidableEq B] [Fintype U] [Fintype V]

/-- **Pair premium over all buckets.** Sum the ordered off-diagonal score
products within each bucket. With signed scores this can be positive, negative or zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3–3.5.4, hash tables and variance of sampled scores, pp. 66–69. Vadhan treats hash bucket
addresses and the cross terms in sampling variance. This premium pertains to jointly retaining
keys sharing a bucket. -/
noncomputable def premium (h : I → B) (x : I → ℝ) :=
  ∑ i,∑ j,if i≠j ∧ h i=h j then x i*x j else 0

/-- **Exact price of a shared gate at fixed key inclusion.** Let $0<s\le q\le1$. Draw
independently a bucket-gate tape and a key-flag tape, two probability tapes with Bernoulli flags.
Within each tape assume the first and pair moments specified below; the identities use only these
moments. A key is kept exactly when both its flags are on. Its
marginal probability $s$ is fixed while the gate probability $q$ ranges from $s$ to one.
The inverse-probability weighted total is unbiased. Its variance is the independent-key
variance plus $(1/q-1)$ times the within-bucket premium. Thus pure bucket sampling is
best for a negative premium, independent keys are best for a positive premium, and every
split ties for a zero premium. The displayed comparison is also valid at both endpoints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3–3.5.4, hash tables and variance of sampled scores, pp. 66–69. Vadhan treats static hash
addresses and variance with limited independence. The signed-weight two-tape design and risk
comparison are proved here. -/
theorem risk (h : I → B) (x : I → ℝ) (p : U → ℝ) (w : V → ℝ) (G : U → B → ℝ) (K : V → I → ℝ)
    (s q : ℝ) (hs : 0 < s) (hq : s ≤ q) (hu : q ≤ 1)
    (gm : ∀ b, (∑ u, p u * G u b) = q) (km : ∀ i, (∑ v, w v * K v i) = s / q)
    (gg : ∀ a b, (∑ u, p u * (G u a * G u b)) = if a = b then q else q ^ 2)
    (kk : ∀ i j, (∑ v, w v * (K v i * K v j)) = if i = j then s / q else (s / q) ^ 2) :
    let Y := fun u v ↦ ∑ i,x i*G u (h i)*K v i/s
    let E := fun (f : U → V → ℝ) ↦ ∑ u,p u*(∑ v,w v*f u v)
    let D := ∑ i,(x i)^2; let T := ∑ i,x i; let C := premium h x
    let noise := fun t : ℝ ↦ (1/s-1)*D+(1/t-1)*C
    E Y=T ∧ E (fun u v ↦ (Y u v)^2)-T^2=noise q ∧
      (0≤C → noise 1≤noise q) ∧ (C≤0 → noise s≤noise q) := by
  classical
  intro Y E D T C noise
  let y := fun i u v ↦ x i*G u (h i)*K v i/s
  have qp := hs.trans_le hq
  have factor (A : U → ℝ) (B : V → ℝ) (c : ℝ) :
      E (fun u v ↦ c*A u*B v)=c*(∑ u,p u*A u)*(∑ v,w v*B v) := by
    dsimp [E]; have inner u : (∑ v,w v*(c*A u*B v))=(c*A u)*(∑ v,w v*B v) := by
      rw [mul_sum]; apply sum_congr rfl; intro v _; ring
    let b := ∑ v,w v*B v
    have each u : p u*(c*A u*b)=c*(p u*A u)*b := by ring
    simp_rw [inner]; change (∑ u,p u*(c*A u*b))=_
    simp_rw [each,← sum_mul,← mul_sum]; rfl
  have linear (f : I → U → V → ℝ) : E (fun u v ↦ ∑ j,f j u v)=∑ j,E (f j) := by
    have inner u : (∑ v,w v*(∑ j,f j u v))=∑ j,∑ v,w v*f j u v := by
      simp_rw [mul_sum]; rw [sum_comm]
    dsimp only [E]; simp_rw [inner,mul_sum]; rw [sum_comm]
  have mean i : E (y i)=x i := by
    have eq : y i=(fun u v ↦ (x i/s)*G u (h i)*K v i) := by funext u v; dsimp [y]; ring
    rw [eq,factor,gm,km]; field_simp
  let charge := fun i j ↦ (1/s-1)*(if i=j then (x i)^2 else 0)+
    (1/q-1)*(if i≠j ∧ h i=h j then x i*x j else 0)
  have cells i j : E (fun u v ↦ y i u v*y j u v)=x i*x j+charge i j := by
    have eq u v : y i u v*y j u v=(x i*x j/s^2)*(G u (h i)*G u (h j))*(K v i*K v j) := by
      dsimp [y]; ring
    simp_rw [eq]; rw [factor,gg,kk]; by_cases a : i=j
    · subst j; simp [charge]; field_simp; ring
    · by_cases b : h i=h j <;> simp [charge,a,b] <;> field_simp; ring
  have first : E Y=T := by
    dsimp only [Y]; change E (fun u v ↦ ∑ i,y i u v)=_; rw [linear]; simp_rw [mean]; rfl
  have sqr u v : (Y u v)^2=∑ i,∑ j,y i u v*y j u v := by
    change (∑ i,y i u v)^2=_; rw [sq,sum_mul]; simp_rw [mul_sum]
  have second : E (fun u v ↦ (Y u v)^2)-T^2=noise q := by
    simp_rw [sqr,linear,cells,sum_add_distrib]
    have base : (∑ i,∑ j,x i*x j)=T^2 := by
      dsimp [T]; simp_rw [← mul_sum,← sum_mul,sq]
    rw [base]; dsimp only [charge,noise,C,D,premium]
    simp_rw [sum_add_distrib,← mul_sum,sum_ite_eq,ite_eq_left (mem_univ _)]
    ring
  refine ⟨first,second,?_,?_⟩
  · intro pos; dsimp only [noise]; have le := (one_le_div qp).mpr hu
    nlinarith [mul_nonneg (sub_nonneg.mpr le) pos]
  · intro neg; dsimp only [noise]; have le := one_div_le_one_div_of_le hs hq
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le) neg]

end MathlibExt.Probability.BucketGateRetentionRisk
