/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MutualInformation

/-!
# Diminishing information increments for conditionally i.i.d. observations

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.1, Lemma 32.3, (32.13), p. 606.
-/

@[expose] public section

namespace InformationTheory.BayesianSampling

open PMF Real
open scoped ENNReal

universe u

/-- **Observation history.** A history of length $n+1$ consists of a new symbol and a history
of length $n$; the history of length zero has one possible value.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.1.1, Lemma 32.3, p. 606, uses finite observation histories of
conditionally iid samples. The recursive representation by a new observation and an earlier
history is defined here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
@[reducible] def History (X : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => X × History X n

instance {X : Type*} [Fintype X] (n : ℕ) : Fintype (History X n) :=
  match n with
  | 0 => inferInstanceAs (Fintype PUnit)
  | k + 1 =>
    letI : Fintype (History X k) := instFintypeHistory (X := X) k
    inferInstanceAs (Fintype (X × History X k))

variable {Θ X Y Z : Type*}

/-- **Repeated row sampling.** At a fixed parameter, a history has the product law obtained
by drawing every observation independently from the same row $r$.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.1, Lemma 32.3, p. 606 (conditional i.i.d.
model). -/
noncomputable def repeats (r : PMF X) : (n : ℕ) → PMF (History X n)
  | 0 => PMF.pure PUnit.unit
  | n + 1 => prodJoint r (repeats r n)

/-- **Bayesian joint law.** Draw the parameter once from $\pi$, then take $n$ independent draws
from its row $W(\theta)$, retaining both the parameter and the history.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.1, Lemma 32.3, p. 606 (finite
specialization). -/
noncomputable def joint (prior : PMF Θ) (W : Θ → PMF X) (n : ℕ) : PMF (Θ × History X n) :=
  prior.bind fun k ↦ (repeats (W k) n).map (Prod.mk k)

/-- **Information in one more sample.** The finite conditional mutual information
$I(\theta;X_{n+1}\mid X^n)$ is evaluated under the joint Bayesian sampling law.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.1, Lemma 32.3, eq. (32.13), p. 606 (finite
alphabets). -/
noncomputable def increment [Fintype Θ] [Fintype X] (prior : PMF Θ) (W : Θ → PMF X) (n : ℕ) : ℝ :=
  finiteConditionalMutualInformation (γ := History X n) (joint prior W (n + 1))

private noncomputable def paired (p : PMF Θ) (K : Θ → PMF Y) : PMF (Θ × Y) :=
  p.bind fun k ↦ (K k).map (Prod.mk k)

private theorem paired_mass (p : PMF Θ) (K : Θ → PMF Y) (k : Θ) (y : Y) :
    paired p K (k, y) = p k * K k y := by
  classical
  rw [paired, PMF.bind_apply, tsum_eq_single k]
  · rw [PMF.map_apply, tsum_eq_single y] <;> simp +contextual [eq_comm]
  · intro a ha
    simp [PMF.map_apply, Ne.symm ha]

private theorem prob_sum [Fintype Y] (p : PMF Y) : ∑ y, (p y).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun y _ ↦ p.apply_ne_top y), h, ENNReal.toReal_one]

private theorem entropy_paired [Fintype Θ] [Fintype Y] (p : PMF Θ) (K : Θ → PMF Y) :
    shannonEntropy (paired p K) = shannonEntropy p + ∑ k, (p k).toReal * shannonEntropy (K k) := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  simp_rw [paired_mass, ENNReal.toReal_mul, Real.negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, prob_sum, one_mul]
  simp only [add_div, Finset.sum_div, mul_div_assoc]

private theorem entropy_repeats [Fintype X] (p : PMF X) (n : ℕ) :
    shannonEntropy (repeats p n) = n * shannonEntropy p := by
  induction n with
  | zero =>
    change shannonEntropy (PMF.pure (PUnit.unit : History X 0)) = _
    rw [shannonEntropy_pure]; simp
  | succ n ih =>
    change shannonEntropy (paired p (fun _ ↦ repeats p n)) = _
    rw [entropy_paired, ← Finset.sum_mul, prob_sum, one_mul, ih, Nat.cast_succ]; ring

variable (prior : PMF Θ) (W : Θ → PMF X)

private noncomputable def marginal (n : ℕ) : PMF (History X n) := prior.bind fun k ↦ repeats (W k) n

private theorem joint_snd (n : ℕ) : (joint prior W n).map Prod.snd = marginal prior W n := by
  simp only [joint, marginal, PMF.map_bind, PMF.map_comp]
  congr 1
  funext k
  exact PMF.map_id _

private theorem joint_fst (n : ℕ) : (joint prior W n).map Prod.fst = prior := by
  simp only [joint, PMF.map_bind, PMF.map_comp]
  change (prior.bind fun k ↦ (repeats (W k) n).map (Function.const _ k)) = prior
  simp only [PMF.map_const, PMF.bind_pure]

private theorem row_drop (r : PMF X) (n : ℕ) :
    ((repeats r (n + 1) : PMF (X × History X n)).map Prod.snd) = repeats r n := by
  simp only [repeats, prodJoint, PMF.map_bind, PMF.map_comp]
  change (r.bind fun _ ↦ (repeats r n).map id) = _
  simp [PMF.map_id]

private theorem joint_drop (n : ℕ) :
    (joint prior W (n + 1)).map (fun t : Θ × X × History X n ↦ (t.1, t.2.2)) = joint prior W n := by
  simp only [joint, PMF.map_bind, PMF.map_comp]
  congr 1
  funext k
  change (repeats (W k) (n + 1)).map (Prod.mk k ∘ Prod.snd) = _
  rw [← PMF.map_comp, row_drop]

private theorem marginal_drop (n : ℕ) :
    (marginal prior W (n + 1) : PMF (X × History X n)).map Prod.snd = marginal prior W n := by
  simp only [marginal, PMF.map_bind, row_drop]

private theorem marginal_skip (n : ℕ) :
    (marginal prior W (n + 2)).map (fun t : X × X × History X n ↦ (t.1, t.2.2)) =
      marginal prior W (n + 1) := by
  simp only [marginal, PMF.map_bind]
  congr 1
  funext k
  change (prodJoint (W k) (repeats (W k) (n + 1))).map _ = prodJoint (W k) (repeats (W k) n)
  simp only [prodJoint, PMF.map_bind, PMF.map_comp]
  congr 1
  funext x
  change (repeats (W k) (n + 1)).map (Prod.mk x ∘ Prod.snd) = _
  rw [← PMF.map_comp, row_drop]

variable [Fintype Θ] [Fintype X]

private theorem info_eq (n : ℕ) : finiteMutualInformation (joint prior W n) =
    shannonEntropy (marginal prior W n) - n * ∑ k, (prior k).toReal * shannonEntropy (W k) := by
  rw [finiteMutualInformation_eq, joint_fst, joint_snd]
  change _ - shannonEntropy (paired prior _) = _
  rw [entropy_paired]
  simp_rw [entropy_repeats, mul_left_comm (b := (n : ℝ)), ← Finset.mul_sum]
  ring

private theorem info_succ (n : ℕ) : finiteMutualInformation (joint prior W (n+1)) =
    finiteMutualInformation (joint prior W n) + increment prior W n := by
  have h := finiteMutualInformation_chain_rule (α := Θ) (β := X) (γ := History X n)
    (joint prior W (n + 1))
  rwa [joint_drop] at h

omit [Fintype Θ] in
private theorem entropy_second_diff (n : ℕ) : shannonEntropy (marginal prior W (n+2)) +
    shannonEntropy (marginal prior W n) ≤ 2 * shannonEntropy (marginal prior W (n+1)) := by
  let p : PMF (X × X × History X n) := marginal prior W (n+2)
  have h := finiteConditionalMutualInformation_nonneg p
  rw [finiteConditionalMutualInformation_eq] at h
  have hdrop : p.map Prod.snd = marginal prior W (n + 1) := marginal_drop prior W (n + 1)
  have hskip : p.map (fun t ↦ (t.1, t.2.2)) = marginal prior W (n + 1) := marginal_skip prior W n
  have htail : p.map (fun t ↦ t.2.2) = marginal prior W n := by
    change p.map (Prod.snd ∘ Prod.snd) = _
    rw [← PMF.map_comp, hdrop]
    exact marginal_drop prior W n
  rw [htail, hskip, hdrop] at h
  change 0 ≤ shannonEntropy (marginal prior W (n+1)) + shannonEntropy (marginal prior W (n+1)) -
    shannonEntropy (marginal prior W (n+2)) - shannonEntropy (marginal prior W n) at h
  linarith

/-- **Diminishing Bayesian information increments.** Let the parameter take values in a finite set.
Given the parameter, let the observations be independent draws from one distribution on a finite
alphabet. Each new observation contributes at most as much information about the parameter as the
previous one. Moreover, $(n+1)I(\theta;X_{n+1}\mid X^n)\le I(\theta;X^{n+1})$. The inequalities
concern actual conditional and ordinary mutual information of the same sampling model.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §32.1.1, Lemma 32.3, eq. (32.13), p. 606 (finite
specialization). -/
theorem diminishing_increments : Antitone (increment prior W) ∧ ∀ n : ℕ,
    (n + 1 : ℕ) * increment prior W n ≤ finiteMutualInformation (joint prior W (n + 1)) := by
  have step (n : ℕ) : increment prior W (n+1) ≤ increment prior W n := by
    have h₁ := info_succ prior W n
    have h₂ := info_succ prior W (n+1)
    have e₀ := info_eq prior W n
    have e₁ := info_eq prior W (n+1)
    have e₂ := info_eq prior W (n+2)
    push_cast at e₁ e₂
    linarith [entropy_second_diff prior W n]
  refine ⟨antitone_nat_of_succ_le step, ?_⟩
  intro n
  induction n with
  | zero =>
    rw [info_succ, info_eq]
    simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.zero_add, Nat.cast_one, one_mul]
    linarith [shannonEntropy_nonneg (marginal prior W 0)]
  | succ n ih =>
    rw [info_succ prior W (n+1)]
    have h := mul_le_mul_of_nonneg_left (step n) (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ (n + 1 : ℕ))
    push_cast at h ih ⊢
    linarith

end InformationTheory.BayesianSampling
