/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GoodTuring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Dependence of two unseen-label probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, p. 24; §3.5.4, second moments, pp. 68–69. Vadhan considers
independent samples and variance. The shared training table and its sharp dependence exceptions
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedTrainingNoveltyDependence
open Finset
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Probability that a fresh label is absent from a training word.** Sum the
source masses outside the labels appearing anywhere in that word. The two validation labels
below are drawn independently from this same source, not removed from it. This is the
zero-count case `massSeen p w 0` of `WantedExt.Biology.StatisticalGenetics.GoodTuringWanted`
in `Domains.Biology.StatisticalGenetics.GoodTuring`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, p. 24; §3.5.4, second moments, pp. 68–69. Vadhan studies independent
observations. We use the zero-count case of `massSeen`. -/
noncomputable abbrev miss (p : A → ℝ) {n : ℕ} (w : Fin n → A) : ℝ :=
  WantedExt.Biology.StatisticalGenetics.GoodTuringWanted.massSeen p w 0

/-- The mass at count zero sums exactly the labels absent from the training word. -/
theorem miss_eq_sum (p : A → ℝ) {n : ℕ} (w : Fin n → A) :
    miss p w = ∑ a, if ∃ i, w i = a then 0 else p a := by
  rw [miss, WantedExt.Biology.StatisticalGenetics.GoodTuringWanted.massSeen, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz : WantedExt.Biology.StatisticalGenetics.GoodTuringWanted.count w a = 0 ↔
      ¬ ∃ i, w i = a := by
    simp [WantedExt.Biology.StatisticalGenetics.GoodTuringWanted.count, Finset.filter_eq_empty_iff]
  by_cases h : ∃ i, w i = a <;> simp [hz, h]

/-- **Dependence of novelty flags under a shared training word.** Assume a positive
mass for every label and every length-$n$ training word, with both distributions normalized.
For every training word the conditional joint law of the two validation labels is $p \times p$,
with the same $p$ for every word. Their excess joint
novelty probability over the product of the marginal probabilities equals missing-mass
variance. It vanishes for empty training; at length one it vanishes exactly for uniform
validation masses; at larger lengths it vanishes exactly for an alphabet of at most one
label. The training distribution itself need not be independent across positions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, p. 24; §3.5.4, second moments, pp. 68–69. Vadhan uses independent
samples and second moments. The shared-word novelty covariance and its precise zero cases are
proved here. -/
theorem classify (p : A → ℝ) (hp : ∀ a, 0 < p a) (unit : (∑ a, p a) = 1) (n : ℕ)
    (t : (Fin n → A) → ℝ) (pos : ∀ w, 0 < t w) (mass : (∑ w, t w) = 1) :
    let m := ∑ w,t w*miss p w
    let excess := (∑ w,t w*(miss p w)^2)-m^2
    excess=(∑ w,t w*(miss p w-m)^2) ∧ 0 ≤ excess ∧
      (excess=0 ↔ n=0 ∨ (n=1 ∧ ∀ a b,p a=p b) ∨ Subsingleton A) := by
  classical
  intro m ex
  have alg (z : ℝ) : (∑ w,t w*(miss p w-z)^2)=
      (∑ w,t w*(miss p w)^2)-2*z*m+z^2 := by
    have cell w : t w*(miss p w-z)^2=t w*(miss p w)^2-2*z*(t w*miss p w)+z^2*t w := by ring
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,← mul_sum,mass,mul_one]; rfl
  have var : ex=∑ w,t w*(miss p w-m)^2 := by rw [alg]; dsimp [ex]; ring
  have const (h : ∀ w v : Fin n → A,miss p w=miss p v) : ex=0 := by
    have equal (w : Fin n → A) : m=miss p w := by
      dsimp [m]; simp_rw [h _ w]; rw [← sum_mul,mass,one_mul]
    rw [var]; apply sum_eq_zero; intro w _; simp [equal w]
  have fixed (a : A) (hn : 0 < n) : miss p (fun _ : Fin n ↦ a)=1-p a := by
    have ne : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have spl := sum_congr (s₁ := (univ : Finset A)) rfl (fun j _ ↦
      show (if a=j then (0:ℝ) else p j)+(if a=j then p a else 0)=p j by
        by_cases eq : a=j <;> simp [eq])
    rw [sum_add_distrib] at spl; simp only [sum_ite_eq,mem_univ,ite_true,unit] at spl
    simp only [miss_eq_sum,exists_const]; linarith only [spl]
  refine ⟨var,var ▸ sum_nonneg (fun w _ ↦ mul_nonneg (pos w).le (sq_nonneg _)),⟨?_,?_⟩⟩
  · intro z; rw [var] at z
    have each w := (sum_eq_zero_iff_of_nonneg (fun w _ ↦ mul_nonneg (pos w).le (sq_nonneg _))).mp
      z w (mem_univ w)
    have flat w : miss p w=m := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp
      ((mul_eq_zero.mp (each w)).resolve_left (pos w).ne'))
    by_cases empty : n=0; · exact Or.inl empty
    have hn : 0 < n := Nat.pos_of_ne_zero empty
    by_cases one : n=1
    · right; left; refine ⟨one,?_⟩; intro a b
      have ea := flat (fun _ ↦ a); have eb := flat (fun _ ↦ b)
      rw [fixed a hn] at ea; rw [fixed b hn] at eb; linarith only [ea,eb]
    · right; right; constructor; intro a b; by_contra ne
      let i : Fin n := ⟨0,hn⟩; let j : Fin n := ⟨1,by omega⟩
      let W := fun k : Fin n ↦ if k=i then a else b
      have ai : W i=a := by simp [W]
      have ji : j≠i := by intro e; have := congrArg Fin.val e; simp [i,j] at this
      have bj : W j=b := by simp [W,ji]
      let gap := fun z ↦ (if a=z then (0:ℝ) else p z)-(if ∃ k,W k=z then 0 else p z)
      have nn z : 0 ≤ gap z := by
        dsimp [gap]; by_cases az : a=z
        · subst z; simp [show ∃ k,W k=a from ⟨i,ai⟩]
        · split_ifs <;> linarith only [hp z]
      have strict : 0 < gap b := by simp [gap,ne,show ∃ k,W k=b from ⟨j,bj⟩,hp b]
      have plus := sum_pos' (fun z _ ↦ nn z) ⟨b,mem_univ b,strict⟩
      have ee := flat (fun _ ↦ a); have ew := flat W
      dsimp only [gap] at plus; rw [sum_sub_distrib] at plus
      have inst : Nonempty (Fin n) := ⟨i⟩
      simp only [miss_eq_sum,exists_const] at ee ew; linarith only [ee,ew,plus]
  · rintro (z|⟨one,uniform⟩|single)
    · apply const; intro w v; subst n; simp [miss_eq_sum]
    · apply const; intro w v; subst n
      have ew : w=fun _ ↦ w 0 := funext (fun i ↦ congrArg w (Subsingleton.elim i 0))
      have ev : v=fun _ ↦ v 0 := funext (fun i ↦ congrArg v (Subsingleton.elim i 0))
      have W := congrArg (miss p) ew; have V := congrArg (miss p) ev
      rw [fixed (w 0) (by decide)] at W; rw [fixed (v 0) (by decide)] at V
      rw [W,V,uniform (w 0) (v 0)]
    · apply const; intro w v; exact congrArg (miss p) (Subsingleton.elim w v)

end MathlibExt.Probability.SharedTrainingNoveltyDependence
