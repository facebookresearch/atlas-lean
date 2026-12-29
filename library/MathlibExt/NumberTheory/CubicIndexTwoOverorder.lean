/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An index-two cubic overorder

A repeated factor in the reduction modulo two signals a defect in the power order. Here
one can see the defect directly by adjoining half the square of the defining root, an
algebraic integer outside the power order. Conrad gives this element in Section 4, table after
Theorem 4.1, p. 7, and Remark 4.2, p. 8 (not read; unverified). Its coset is nontrivial and
accounts for the entire overorder quotient.

## References

* K. Conrad, *Dedekind's index theorem*, Example 2.6, p. 3,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf>.
* K. Conrad, *Dedekind's index theorem*, Section 4, table after Theorem 4.1, p. 7, and
  Remark 4.2, p. 8 (not read; unverified).
-/

namespace MathlibExt.NumberTheory

open Polynomial Algebra
open scoped Polynomial

private noncomputable def f (R : Type*) [CommRing R] : R[X] := X^3 + 2*X + 4
private noncomputable def g : ℤ[X] := X^3 + 2*X^2 + X - 2
private lemma monic_f : (f ℤ).Monic := by unfold f; monicity!
private lemma irred_f : Irreducible (f ℚ) := by
  have h₃ : Irreducible (f (ZMod 3)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (f (ZMod 3)).natDegree = 3 := by unfold f; compute_degree!
      simp [hd]
    · intro z; simp only [IsRoot,f,eval_add,eval_pow,eval_X,eval_mul,eval_ofNat]
      exact (by decide +kernel : ∀ z : ZMod 3, z^3+2*z+4 ≠ 0) z
  have hZ := Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) (f ℤ) monic_f
    (by simpa [f] using h₃)
  simpa [f] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_f.isPrimitive).mp hZ

private lemma repr3 {K : Type*} [Field K] (θ : K) (F : ℤ[X]) (hm : F.Monic)
    (hd : F.degree = 3) (hr : aeval θ F = 0) {z} (hz : z ∈ ℤ[θ]) :
    ∃ a b c : ℤ, z = a+b*θ+c*θ^2 := by
  rw [adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨P,rfl⟩ := hz
  let Q := P %ₘ F
  have he : aeval θ Q = aeval θ P := aeval_modByMonic_eq_self_of_root hr
  have hlt : Q.degree < 3 := hd ▸ degree_modByMonic_lt P hm
  have hn : Q.natDegree < 3 := by
    by_cases h : Q = 0
    · simp [h]
    · exact (natDegree_lt_iff_degree_lt h).mpr hlt
  refine ⟨Q.coeff 0,Q.coeff 1,Q.coeff 2,?_⟩
  change aeval θ P = _
  rw [← he,aeval_eq_sum_range' hn]; simp [Finset.sum_range_succ,zsmul_eq_mul]

/-- **An explicit cubic overorder of index two.**
Let $\alpha$ be a root of $X^3+2X+4$ in a field of characteristic zero, and put
$\beta=\alpha^2/2$. Then $\beta^3+2\beta^2+\beta-2=0$ and $\alpha=-\beta^2-\beta$.
Thus $\beta$ is integral, $\mathbb Z[\alpha]\subseteq\mathbb Z[\beta]$, and the
additive index of $\mathbb Z[\alpha]$ in $\mathbb Z[\beta]$ is exactly two.

Source: K. Conrad, *Dedekind's index theorem*, Example 2.6, p. 3 (two divides the index),
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf>, and Section 4,
table after Theorem 4.1, p. 7, and Remark 4.2, p. 8, for $\alpha^2/2$ as an algebraic integer
not in $\mathbb Z[\alpha]$ (not read; unverified). The relation
$\beta^3+2\beta^2+\beta-2=0$, the identity $\alpha=-\beta^2-\beta$, the inclusion
$\mathbb Z[\alpha]\subseteq\mathbb Z[\beta]$ and the index two are derived here. -/
public theorem cubic_index_two_overorder {K : Type*} [Field K] [CharZero K] (α : K)
    (hα : α ^ 3 + 2 * α + 4 = 0) :
    let β := α^2/2
    β^3+2*β^2+β-2 = 0 ∧ α = -β^2-β ∧ IsIntegral ℤ β ∧
      ℤ[α] ≤ ℤ[β] ∧ ℤ[α].toSubring.toAddSubgroup.relIndex ℤ[β].toSubring.toAddSubgroup = 2 := by
  intro β
  have hβ : β^3+2*β^2+β-2 = 0 := by
    dsimp [β]; linear_combination (α^3+2*α-4)*hα/8
  have hab : α = -β^2-β := by dsimp [β]; linear_combination α*hα/4
  have haF : aeval α (f ℚ) = 0 := by simpa [f,map_ofNat] using hα
  have haZ : aeval α (f ℤ) = 0 := by simpa [f,map_ofNat] using hα
  have hbZ : aeval β g = 0 := by simpa [g,map_ofNat] using hβ
  have mg : g.Monic := by unfold g; monicity!
  have db : g.degree = 3 := by unfold g; compute_degree!
  have da : (f ℤ).degree = 3 := by unfold f; compute_degree!
  let A := ℤ[α]; let B := ℤ[β]
  have hA : α ∈ A := self_mem_adjoin_singleton ℤ α
  have hB : β ∈ B := self_mem_adjoin_singleton ℤ β
  have small : A ≤ B := by
    apply adjoin_singleton_le; exact hab ▸ B.sub_mem (B.neg_mem (B.pow_mem hB _)) hB
  have missing : β ∉ A := by
    intro h; obtain ⟨a,b,c,hc⟩ := repr3 α _ monic_f da haZ h
    let T : ℚ[X] := C (2*a:ℚ) + C (2*b:ℚ)*X + C (2*c-1:ℚ)*X^2
    have hz : aeval α T = 0 := by simp [T]; dsimp [β] at hc; linear_combination -2*hc
    have hn : T ≠ 0 := by
      intro hzero; have H := congrArg (fun p : ℚ[X] ↦ p.coeff 2) hzero
      simp only [T,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C] at H
      norm_num at H; have h' : 2*c-1 = (0:ℤ) := by exact_mod_cast H
      omega
    have hdiv := (irred_f.dvd_iff_aeval_eq_zero haF).mp hz
    have hle := natDegree_le_of_dvd hdiv hn
    have H : T.natDegree ≤ 2 := by dsimp [T]; compute_degree
    have H' : (f ℚ).natDegree = 3 := by dsimp [f]; compute_degree!
    omega
  refine ⟨hβ,hab,⟨g,mg,hbZ⟩,small,?_⟩
  apply AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
  refine ⟨β,hB,missing,?_⟩
  intro z hz; obtain ⟨a,b,c,rfl⟩ := repr3 β g mg db hbZ hz
  have base : (a:K)-(c:K)*α ∈ A := A.sub_mem (A.intCast_mem _) (A.mul_mem (A.intCast_mem _) hA)
  have multiple (j : ℤ) : (j:K)*α^2 ∈ A := A.mul_mem (A.intCast_mem _) (A.pow_mem hA _)
  have htwo : 2*β=α^2 := by dsimp [β]; ring
  rcases Int.even_or_odd (b-c) with ⟨j,hj⟩ | ⟨j,hj⟩
  · right; change _ ∈ A
    convert A.add_mem base (multiple j) using 1
    have h : (b:K)-c = j+j := by exact_mod_cast hj
    linear_combination (c:K)*hab + β*h + (j:K)*htwo
  · left; change _ ∈ A
    convert A.add_mem base (multiple (j+1)) using 1
    push_cast; have h : (b:K)-c = 2*j+1 := by exact_mod_cast hj
    linear_combination (c:K)*hab + β*h + ((j:K)+1)*htwo

end MathlibExt.NumberTheory
