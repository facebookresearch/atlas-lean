/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# Independent local baselines on disjoint evaluation windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan constructs polynomial evaluation codes over finite fields.
The real disjoint-window channel with arbitrary per-bank additive errors is studied here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DisjointSecantOffsetErasureCode
open Polynomial Finset

/-- **Endpoint change of a real polynomial symbol with no constant term.**
The $d$ real coefficients multiply the powers from one through $d$. Two
readings in a bank share a private additive offset; subtracting the left
reading from the right removes it. No comparison to a different bank's
absolute level is available.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan constructs polynomial evaluation codes. These real
two-site banks with independent unknown additive offsets are defined here. -/
noncomputable def change {d : ℕ} (c : Fin d → ℝ) (l r : ℝ) :=
  ∑ j,c j*(r^(j.val+1)-l^(j.val+1))

/-- **Every set of disjoint real windows interpolates arbitrary bank changes.**
For $d$ named windows the left endpoints lie strictly before the corresponding
right endpoints; each earlier right endpoint is at or before each later left
endpoint. Every real bank-change vector has exactly one coefficient vector for
powers one through $d$, even when consecutive windows touch. If any named bank
is unobserved, every set of retained data instead has two distinct completions.
No positive lower bound on window widths or gaps is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan evaluates messages at distinct field sites. The
disjoint-window interpolation and the erasure ambiguity over the reals are proved here. -/
theorem interpolation {d : ℕ} (l r : Fin d → ℝ) (wide : ∀ i, l i < r i)
    (sep : ∀ i j, i < j → r i ≤ l j) :
    let enc := fun c i ↦ change c (l i) (r i)
    (∀ t : Fin d → ℝ,∃! c : Fin d → ℝ,enc c=t) ∧
      ∀ (keep : Finset (Fin d)) (miss : Fin d),miss∉keep → ∀ t : Fin d → ℝ,
        ∃ c C : Fin d → ℝ,c≠C ∧ (∀ j∈keep,enc c j=t j ∧ enc C j=t j) := by
  classical
  intro enc
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := {
    toFun := enc
    map_add' := fun x y ↦ by ext j; simp [enc,change,add_mul,sum_add_distrib]
    map_smul' := fun a x ↦ by ext j; simp [enc,change,Finset.mul_sum,mul_assoc] }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro c zero
    let p : ℝ[X] := ∑ j,C (c j)*X^(j.val+1)
    have symbol x : p.eval x=∑ j,c j*x^(j.val+1) := by simp [p,eval_finsetSum]
    have flat i : p.eval (l i)=p.eval (r i) := by
      have h := congrFun zero i; change change c (l i) (r i)=0 at h
      simp only [change,mul_sub,sum_sub_distrib] at h; rw [symbol,symbol]; linarith only [h]
    have deg : p.natDegree≤d := by
      apply natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
      simp only [p,finsetSum_coeff,coeff_C_mul_X_pow]; apply sum_eq_zero; intro i _
      rw [ite_eq_right (by omega : k≠i.val+1)]
    have der : p.derivative=0 := by
      by_contra nz
      have chooseRoot i : ∃ z∈Set.Ioo (l i) (r i),p.derivative.eval z=0 := by
        obtain ⟨z,h,e⟩ := exists_deriv_eq_zero (wide i) p.continuousOn (flat i)
        exact ⟨z,h,p.deriv ▸ e⟩
      choose z whereZ isRoot using chooseRoot
      have inc : StrictMono z := fun i j h ↦
        lt_trans (whereZ i).2 ((sep i j h).trans_lt (whereZ j).1)
      have count := card_le_card_of_injOn (s:=univ) (t:=p.derivative.roots.toFinset) z
        (fun i _ ↦ Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (isRoot i))) inc.injective.injOn
      rw [card_univ,Fintype.card_fin] at count
      have small := count.trans (p.derivative.roots.toFinset_card_le.trans p.derivative.card_roots')
      have pd : p.natDegree≠0 := by
        intro h; exact nz (by rw [eq_C_of_natDegree_eq_zero h,derivative_C])
      exact (Nat.not_lt_of_ge small) ((natDegree_derivative_lt pd).trans_le deg)
    have cc := eq_C_of_derivative_eq_zero der
    funext i; have h := congrArg (fun q : ℝ[X] ↦ q.coeff (i.val+1)) cc
    simp only [p,finsetSum_coeff,coeff_C_mul_X_pow,coeff_C_succ,add_left_inj,Fin.val_inj] at h
    simpa using h
  have onto := LinearMap.surjective_of_injective inj
  refine ⟨fun t ↦ ?_,?_⟩
  · obtain ⟨c,h⟩ := onto t; exact ⟨c,h,fun y hy ↦ inj (hy.trans h.symm)⟩
  · intro keep miss absent t; let T := Function.update t miss (t miss+1)
    obtain ⟨c,h⟩ := onto t; obtain ⟨C,H⟩ := onto T
    refine ⟨c,C,?_,?_⟩
    · rintro rfl; have z := congrFun (h.symm.trans H) miss; simp [T] at z
    · intro j hj; have diff : j≠miss := by grind
      exact ⟨congrFun h j,by
        change L C j=t j
        simpa only [T,Function.update_of_ne diff] using congrFun H j⟩

end MathlibExt.InformationTheory.DisjointSecantOffsetErasureCode
