/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Identifying cut weights using paired error sharing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines a graph cut objective. The shared-error replica
comparisons and their inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PairedShareCutNoiseCalibration
open Finset

/-- **Squared cut-coefficient contrast when two vertex errors are shared.**
Let $A$ be the attenuated symmetric edge coefficients on a finite vertex set in the mean signed
cut interaction, with zero diagonal. Write $t_i=1/r_i^2-1$ for the excess inverse squared
fidelity. Use the same independent fair intended signs in both replicas. Error signs have
positive means $r_i$ and are independent of the intended signs and of one another across
sites and replicas, except that the two selected errors at distinct sites are copied to the
second replica. Averaging products over the intended signs kills terms from distinct edges.
Sharing a vertex error changes its incident squared coefficients from $z$ to $z(1+t_i)$.
The common edge receives both factors, hence the last term in the contrast relative to two fresh
error patterns. Overall fixed cut units are absorbed in the coefficients.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan counts edges crossing a vertex cut. The two-shared-error
second-moment contrast for noisy cut interactions is defined here. -/
noncomputable def paired {I : Type*} [Fintype I] (A : I → I → ℝ) (t : I → ℝ) (i j : I) :=
  (∑ k,(A i k)^2)*t i+(∑ k,(A j k)^2)*t j+(A i j)^2*t i*t j

private theorem strict (a b c x y X Y : ℝ) (pa : 0 < a) (pb : 0 < b) (cc : 0 ≤ c)
    (lx : 0 ≤ x) (ly : 0 ≤ Y) (up : x < X) (other : y ≤ Y) :
    a*x+b*y+c*x*y<a*X+b*Y+c*X*Y := by
  have m := mul_nonneg cc (mul_nonneg lx (sub_nonneg.mpr other))
  have n := mul_nonneg cc (mul_nonneg ly (sub_nonneg.mpr up.le))
  nlinarith only [m,n,mul_pos pa (sub_pos.mpr up),mul_nonneg pb.le (sub_nonneg.mpr other)]

/-- **All two-vertex sharing experiments determine individual fidelities.**
Finitely many sites, at least three, are present, and each reference row has positive squared
signal. The mean table consists of edge weights attenuated by the two endpoint fidelities.
Positive fidelities are at most one. Equality of the mean tables and of every pair-sharing
contrast forces both the weights and the entire fidelity vector to agree. With two sites
distinct fidelity profiles having the same product can give the same contrasts even on a live
edge.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan's cut test uses the chosen signs of vertices. The inverse
separates individual error fidelities from unknown weights without any one-vertex sharing
measurement. -/
theorem identify {I : Type*} [Fintype I] (w W : I → I → ℝ) (r R : I → ℝ)
    (pos : ∀ i, r i ∈ Set.Ioc (0 : ℝ) 1 ∧ R i ∈ Set.Ioc (0 : ℝ) 1)
    (three : ∀ i : I, ∃ j k : I, i≠j ∧ i≠k ∧ j≠k) :
    let atten := fun (f : I → I → ℝ) (s : I → ℝ) i j ↦ f i j*s i*s j
    let excess := fun (s : I → ℝ) i ↦ 1/(s i)^2-1
    let A := atten w r; let B := atten W R
    ((∀ i,0<∑ j,(A i j)^2) → ((A=B ∧ ∀ i j,i≠j → paired A (excess r) i j=paired B (excess R) i j) ↔
      r=R ∧ w=W)) ∧
      (let M := fun i j : Bool ↦ if i=j then (0:ℝ) else 1
       let t := fun i : Bool ↦ if i then (3:ℝ) else 0
       ∀ i j : Bool,i≠j → paired M t i j=paired M (fun v ↦ t (!v)) i j) := by
  intro atten excess A B; constructor
  · intro live; constructor
    · rintro ⟨tab,obs⟩; rw [←tab] at obs
      have positive (x : ℝ) (hx : x∈Set.Ioc (0:ℝ) 1) : 0≤1/x^2-1 := by
        apply sub_nonneg.mpr; apply (le_div_iff₀ (sq_pos_of_pos hx.1)).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤1+x by linarith [hx.1])]
      have force (t T : I → ℝ) (nt : ∀ i,0≤t i) (nT : ∀ i,0≤T i)
          (same : ∀ i j,i≠j → paired A t i j=paired A T i j) i : ¬ t i < T i := by
        intro hi; obtain ⟨j,k,ij,ik,jk⟩ := three i
        have reverse u (ne : i≠u) : T u < t u := by
          by_contra! le
          exact (strict _ _ _ _ _ _ _ (live i) (live u) (sq_nonneg _) (nt i) (nT u) hi le).ne
            (same i u ne)
        exact (strict _ _ _ _ _ _ _ (live j) (live k) (sq_nonneg _) (nT j) (nt k)
          (reverse j ij) (reverse k ik).le).ne (same j k jk).symm
      have t i := positive _ (pos i).1; have T i := positive _ (pos i).2
      have eq i : excess r i=excess R i := le_antisymm (le_of_not_gt
        (force _ _ T t (fun j k ne ↦ (obs j k ne).symm) i)) (le_of_not_gt (force _ _ t T obs i))
      have er : r=R := by
        funext i; have h := eq i; dsimp only [excess] at h
        have sq : (r i)^2=(R i)^2 := by
          have z := (pos i).1.1.ne'; have Z := (pos i).2.1.ne'; field_simp [z,Z] at h; linarith
        exact (pow_left_inj₀ (pos i).1.1.le (pos i).2.1.le (by decide : 2≠0)).mp sq
      refine ⟨er,?_⟩; funext i j; have h := congrFun (congrFun tab i) j
      change w i j*r i*r j=W i j*R i*R j at h; rw [←er] at h
      exact mul_right_cancel₀ (pos i).1.1.ne' (mul_right_cancel₀ (pos j).1.1.ne' h)
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,fun _ _ _ ↦ rfl⟩
  · intro M t i j ne; cases i <;> cases j <;> norm_num [M,t,paired,Fintype.sum_bool] at *

end MathlibExt.Combinatorics.PairedShareCutNoiseCalibration
