/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real MeasureTheory ProbabilityTheory WithLp
private abbrev PairSpace (n : ℕ) := EuclideanSpace ℝ (Bool × Fin n)
private noncomputable def turn {n} (t : ℝ) (x : PairSpace n) : PairSpace n := toLp 2 fun j =>
  if j.1 then -sin t*x (false,j.2)+cos t*x (true,j.2)
  else cos t*x (false,j.2)+sin t*x (true,j.2)
private lemma turns {n} (s t : ℝ) (x : PairSpace n) : turn t (turn s x)=turn (s+t) x := by
  ext ⟨b,i⟩; cases b <;> simp [turn,cos_add,sin_add] <;> ring
private noncomputable def spin {n} (t : ℝ) : PairSpace n ≃ₗᵢ[ℝ] PairSpace n where
  toFun := turn t
  invFun := turn (-t)
  left_inv x := by rw [turns,add_neg_cancel]; ext ⟨b,i⟩; cases b <;> simp [turn]
  right_inv x := by rw [turns,neg_add_cancel]; ext ⟨b,i⟩; cases b <;> simp [turn]
  map_add' x y := by ext ⟨b,i⟩; cases b <;> simp [turn] <;> ring
  map_smul' c x := by ext ⟨b,i⟩; cases b <;> simp [turn] <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; simp [turn]
    linear_combination ((x (false,i))^2+(x (true,i))^2)*(sin_sq_add_cos_sq t)

/-- **Subadditivity of rejection in a Gaussian rotation test.**
In dimension $n$, take independent standard Gaussian vectors $g,h$. For any measurable
set $A$ of real vectors let $R(t)$ be the probability that exactly one of $g$ and
$g\cos t+h\sin t$ belongs to $A$. Then $R$ at the sum of any finite list of real angles
is at most the sum of $R$ at the individual angles. In particular dividing an angle into
$m>0$ equal parts gives $R(t)\le mR(t/m)$. No boundary regularity or balance is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 11.43 and equation (11.12), p. 342. -/
theorem gaussian_rotation_test (n : ℕ) (A : Set (Fin n → ℝ)) (hm : MeasurableSet A) :
    let z := fun (t : ℝ) (x : EuclideanSpace ℝ (Bool × Fin n)) i =>
      cos t*x (false,i)+sin t*x (true,i)
    let R := fun t => (stdGaussian (EuclideanSpace ℝ (Bool × Fin n))).real
      {x | ¬(z 0 x ∈ A ↔ z t x ∈ A)}
    (∀ angles : List ℝ, R angles.sum ≤ (angles.map R).sum) ∧
      ∀ (t : ℝ) (m : ℕ), 0 < m → R t ≤ m*R (t/m) := by
  classical
  intro z R; let μ := stdGaussian (PairSpace n)
  let E := fun s t => {x : PairSpace n | ¬(z s x∈A ↔ z t x∈A)}
  have eq s t (x : PairSpace n) : z t (spin s x)=z (s+t) x := by
    funext i; change cos t*(turn s x (false,i))+sin t*(turn s x (true,i))=_
    simp [turn,z,cos_add,sin_add]; ring
  have meas s t : MeasurableSet (E s t) := by
    have M a : MeasurableSet {x : PairSpace n | z a x∈A} := hm.preimage (by dsimp [z]; fun_prop)
    have form : E s t = ({x | z s x∈A} \ {x | z t x∈A}) ∪ ({x | z t x∈A} \ {x | z s x∈A}) := by
      ext; simp [E]; tauto
    rw [form]; exact ((M s).diff (M t)).union ((M t).diff (M s))
  have shift s t : μ.real (E s (s+t))=R t := by
    have H : E s (s+t) = (spin s) ⁻¹' E 0 t := by ext; simp [E,eq]
    rw [H,measureReal_def, ← Measure.map_apply (spin s).continuous.measurable (meas 0 t),
      stdGaussian_map]; rfl
  have add s t : R (s+t) ≤ R s+R t := by
    have sub : E 0 (s+t) ⊆ E 0 s ∪ E s (s+t) := by intro x; simp [E]; tauto
    change μ.real (E 0 (s+t)) ≤ _
    exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans_eq (by rw [shift]))
  have all (l : List ℝ) : R l.sum ≤ (l.map R).sum := by
    induction l with
    | nil => simp [R]
    | cons a l ih => simpa only [List.sum_cons,List.map_cons] using
        (add a l.sum).trans (add_le_add_right ih _)
  refine ⟨all,?_⟩; intro t m hp; have H := all (List.replicate m (t/m))
  have mp : (m:ℝ)≠0 := by exact_mod_cast hp.ne'
  simpa [nsmul_eq_mul,show (m:ℝ)*(t/m)=t by field_simp] using H

end MathlibExt.Complexity
