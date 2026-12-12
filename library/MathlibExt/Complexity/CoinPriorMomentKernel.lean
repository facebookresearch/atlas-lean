/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial
open scoped BigOperators

/-- **The kernel of its unanimous-success moments locates the support of a finite coin prior.**
The moments through twice the support size identify the prior among finite positive ones. Let a
latent success probability have finite nonempty support $S$ with strictly positive weights. Given
the bias, tosses are independent. Thus its $j$-th moment is the chance of $j$ consecutive
successes. From moments through $2|S|$ one can evaluate the mean square of any polynomial of
degree at most $|S|$. A nonzero polynomial with zero mean square must have degree at least $|S|$;
at that degree the unique monic one is the product of the linear factors rooted at $S$. Any other
finite prior with strictly positive weights and the same moments through $2|S|$ agrees atom by
atom, regardless of its support size.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about several sampling schemes, one with
a uniform latent bias. The finite-prior support certificate and identification by
unanimous-success probabilities are proved here. -/
theorem coin_prior_moment_kernel (S : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x ∈ S, 0 < w x) (unit : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1) (law : (∑ x ∈ S, w x) = 1) :
    let moment := fun (T : Finset ℝ) (v : ℝ → ℝ) (j : ℕ) => ∑ x∈T,v x*x^j
    let norm := fun P : ℝ[X] => ∑ x∈S,w x*(P.eval x)^2
    let H := ∏ x∈S,(X-C x : ℝ[X])
    (∀ P : ℝ[X],norm P=0 ↔ ∀ x∈S,P.eval x=0) ∧
      (∀ P : ℝ[X],norm P=0 → P≠0 → S.card≤P.natDegree) ∧
      (H.Monic ∧ H.natDegree=S.card ∧ norm H=0 ∧
        ∀ P : ℝ[X],P.Monic → P.natDegree=S.card → norm P=0 → P=H) ∧
      (moment S w 0=1 ∧ ∀ j,moment S w (j+1)≤moment S w j) ∧
      ∀ (T : Finset ℝ) (v : ℝ → ℝ), (∀ x∈T,0<v x) →
        (∀ j≤2*S.card,moment T v j=moment S w j) →
          ∀ x,(if x∈T then v x else 0)=(if x∈S then w x else 0) := by
  classical
  intro moment norm H
  have van (P : ℝ[X]) : norm P=0 ↔ ∀ x∈S,P.eval x=0 := by
    rw [show norm P=∑ x∈S,w x*(P.eval x)^2 from rfl,sum_eq_zero_iff_of_nonneg (fun x hx =>
      mul_nonneg (hw x hx).le (sq_nonneg _))]; constructor
    · intro h x hx
      exact (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp (h x hx)).resolve_left (hw x hx).ne')
    · intro h x hx; rw [h x hx]; ring
  have mh : H.Monic := monic_prod_X_sub_C ..
  have deg : H.natDegree=S.card := by
    dsimp only [H]; rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)]; simp
  have roots x : H.eval x=0 ↔ x∈S := by
    dsimp only [H]; simp [eval_prod,prod_eq_zero_iff,sub_eq_zero]
  have z := (van H).mpr (fun x hx => (roots x).mpr hx)
  refine ⟨van,?_,⟨mh,deg,z,?_⟩,⟨by simpa [moment] using law,?_⟩,?_⟩
  · intro P n nz; by_contra! h
    exact nz (Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero S
      (degree_le_natDegree.trans_lt (by exact_mod_cast h)) ((van P).mp n))
  · intro P mp dp np; apply Polynomial.eq_of_degree_le_of_eval_finset_eq S
    · rw [degree_eq_natDegree mp.ne_zero,dp]
    · rw [degree_eq_natDegree mp.ne_zero,degree_eq_natDegree mh.ne_zero,dp,deg]
    · rw [mp.leadingCoeff,mh.leadingCoeff]
    · intro x hx; rw [(van P).mp np x hx,(roots x).mpr hx]
  · intro j; apply sum_le_sum; intro x hx; rw [pow_succ]
    apply mul_le_mul_of_nonneg_left _ (hw x hx).le
    exact mul_le_of_le_one_right (pow_nonneg (unit _ hx).1 _) (unit _ hx).2
  · intro T v pv eq
    have trans (P : ℝ[X]) (hP : P.natDegree≤2*S.card) :
        (∑ x∈T,v x*P.eval x)=∑ x∈S,w x*P.eval x := by
      simp_rw [Polynomial.eval_eq_sum_range (p := P),mul_sum]; rw [sum_comm,sum_comm (s := S)]
      apply sum_congr rfl; intro j hj
      have h := eq j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hP)
      have factor (U : Finset ℝ) (a : ℝ → ℝ) :
          (∑ x∈U,a x*(P.coeff j*x^j))=P.coeff j*moment U a j := by
        dsimp only [moment]; rw [mul_sum]; apply sum_congr rfl; intro x _; ring
      rw [factor,factor,h]
    have sq := trans (H^2) (by rw [natDegree_pow,deg])
    simp only [eval_pow] at sq; change _=norm H at sq; rw [z] at sq
    have sub : T⊆S := by
      intro x hx; apply (roots x).mp; apply (pow_eq_zero_iff (by decide : 2≠0)).mp
      exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun x hx => mul_nonneg (pv x hx).le
        (sq_nonneg _))).mp sq x hx)).resolve_left (pv x hx).ne'
    intro x; by_cases sx : x∈S
    · let P := ∏ y∈S.erase x,(X-C y : ℝ[X]); have dp : P.natDegree=(S.erase x).card := by
        dsimp only [P]; rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]; simp
      have px : P.eval x≠0 := by dsimp only [P]; simp [eval_prod,prod_eq_zero_iff,sub_eq_zero]
      have zero y (hy : y∈S) (ne : y≠x) : P.eval y=0 := by
        dsimp only [P]; simp [eval_prod,prod_eq_zero_iff,sub_eq_zero,ne,hy]
      have e := trans P (by rw [dp]; have := (card_erase_le (a := x) (s := S)); omega)
      have restrict (U : Finset ℝ) (a : ℝ → ℝ) (us : U⊆S) : (∑ y∈U,
        a y*P.eval y)=(if x∈U then a x else 0)*P.eval x := by
        by_cases h : x∈U
        · rw [ite_eq_left h,sum_eq_single x]; · intro y hy ne; rw [zero _ (us hy) ne,mul_zero]
          · exact fun no => (no h).elim
        · rw [ite_eq_right h,zero_mul]; apply sum_eq_zero; intro y hy
          rw [zero _ (us hy) (fun e => h (e ▸ hy)),mul_zero]
      rw [restrict _ _ sub,restrict _ _ Subset.rfl] at e; exact mul_right_cancel₀ px e
    · simp [sx,show x∉T from fun h => sx (sub h)]

end MathlibExt.Probability
