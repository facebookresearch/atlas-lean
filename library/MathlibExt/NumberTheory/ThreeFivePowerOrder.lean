/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic

namespace MetaMathlibExt
open NumberField Module Polynomial IntermediateField
open scoped IntermediateField Matrix
noncomputable section

private lemma quad_data {K : Type*} [Field K] [NumberField K] (x : K) (m : ℕ) (hm : m.Prime)
    (hx : x ^ 2 = m) : finrank ℚ ℚ⟮x⟯ = 2 ∧ NumberField.discr ℚ⟮x⟯ =
      (if (m:ℤ)%4=1 then (m:ℤ) else 4*m) := by
  let A := ℚ⟮x⟯
  have irr : Irreducible (X^2-C (m:ℚ)) := irreducible_X_pow_sub_C_of_prime Nat.prime_two (by
    intro r hr
    exact hm.not_isSquare (Rat.isSquare_natCast_iff.mp ⟨r, by simpa [sq] using hr.symm⟩))
  have mp := minpoly.eq_of_irreducible_of_monic irr (show aeval x (X^2-C (m:ℚ))=0 by simp [hx])
    (monic_X_pow_sub_C _ (by decide : 2≠0))
  have deg : finrank ℚ A = 2 := by
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x), ←mp]; compute_degree!
  refine ⟨deg, NumberField.discr_eq_of_sq_eq deg (θ:=IntermediateField.AdjoinSimple.gen ℚ x) ?_
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hm)).squarefree ?_⟩
  · apply Subtype.ext; simpa using hx
  · exact_mod_cast hm.ne_one

private def quartic (R : Type*) [CommRing R] : R[X] := X^4-16*X^2+4

private lemma quartic_data {K : Type*} [Field K] [NumberField K] (x y : K)
    (hx : x ^ 2 = 3) (hy : y ^ 2 = 5) (gen : ℚ⟮x⟯ ⊔ ℚ⟮y⟯ = ⊤) :
    finrank ℚ K = 4 ∧ (NumberField.discr K).natAbs = 3600 ∧ Algebra.adjoin ℚ {x+y} = ⊤ ∧
    minpoly ℚ (x+y) = quartic ℚ := by
  obtain ⟨dx,discX⟩ := quad_data x 3 (by decide) hx
  obtain ⟨dy,discY⟩ := quad_data y 5 (by decide) hy
  have quadX : Algebra.IsQuadraticExtension ℚ ℚ⟮x⟯ := ⟨dx⟩
  have c : IsCoprime (NumberField.discr ℚ⟮x⟯) (NumberField.discr ℚ⟮y⟯) := by
    rw [discX,discY]; norm_num
  have disj := NumberField.linearDisjoint_of_isGalois_isCoprime_discr (L:=K) ℚ⟮x⟯ ℚ⟮y⟯ c
  have fd : finrank ℚ K = 4 := by
    have h := disj.finrank_sup; rw [gen,dx,dy] at h
    exact (IntermediateField.topEquiv.toLinearEquiv.finrank_eq).symm.trans h
  have dd := NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow (L:=K)
    ℚ⟮x⟯ ℚ⟮y⟯ disj gen
    (NumberField.isCoprime_differentIdeal_of_isCoprime_discr K c)
  rw [dx,dy,discX,discY] at dd; norm_num at dd
  let A := Algebra.adjoin ℚ {x+y}
  have a : x+y ∈ A := Algebra.subset_adjoin (Set.mem_singleton _)
  have xi : x = (1/4:ℚ) • ((x+y)^3-14*(x+y)) := by
    rw [Rat.smul_def]; push_cast; linear_combination (-1/4*x-3/4*y)*hx + (-3/4*x-1/4*y)*hy
  -- The sign in the displayed polynomial expression is fixed by (y−x)(x+y)=2.
  have xm : x ∈ A := by
    rw [xi]; exact A.smul_mem (A.sub_mem (A.pow_mem a _) (A.mul_mem (A.natCast_mem _) a)) _
  have ym : y ∈ A := by convert A.sub_mem a xm using 1; ring
  have ad : A=⊤ := by
    have G : (ℚ⟮x⟯ ⊔ ℚ⟮y⟯).toSubalgebra=⊤ := by rw [gen]; rfl
    rw [IntermediateField.sup_toSubalgebra_of_left, IntermediateField.adjoin_toSubalgebra,
      IntermediateField.adjoin_toSubalgebra] at G
    apply top_unique; rw [←G]; exact sup_le (Algebra.adjoin_le (Set.singleton_subset_iff.mpr xm))
      (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ym))
  let pb := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ (x+y)) ad
  have dm : (minpoly ℚ (x+y)).natDegree=4 := by
    change (minpoly ℚ pb.gen).natDegree=_
    rw [pb.natDegree_minpoly, ←Fintype.card_fin pb.dim, ←finrank_eq_card_basis pb.basis,fd]
  have zero : aeval (x+y) (quartic ℚ)=0 := by
    simp only [quartic,map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat]
    linear_combination (x^2+4*x*y+6*y^2-13)*hx+(y^2+4*x*y+7)*hy
  refine ⟨fd,dd,ad,(eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite ..))
    (show (quartic ℚ).Monic by unfold quartic; monicity!) (minpoly.dvd _ _ zero) ?_).symm⟩
  rw [dm]; unfold quartic; compute_degree!

private def gram3280 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4,0,32,0; 0,32,0,496; 32,0,496,0; 0,496,0,7808]

private lemma power_traces {K : Type*} [Field K] [NumberField K] (a : 𝓞 K)
    (ad : Algebra.adjoin ℚ {(a : K)} = ⊤) (min : minpoly ℚ (a : K) = quartic ℚ) :
    Algebra.traceMatrix ℤ (fun i : Fin 4 ↦ a^i.val) = gram3280 := by
  let pb := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ (a : K)) ad
  have d : pb.dim=4 := by
    change (minpoly ℚ (a : K)).natDegree=_; rw [min]; unfold quartic; compute_degree!
  let B := pb.basis.reindex (finCongr d)
  have Bval (i : Fin 4) : B i=(a : K)^i.val := by
    unfold B; rw [Basis.reindex_apply,pb.basis_eq_pow]; rfl
  let M : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,0,-4; 1,0,0,0; 0,1,0,16; 0,0,1,0]
  have zero := minpoly.aeval ℚ (a : K); rw [min] at zero
  simp only [quartic,map_pow,map_mul,map_sub,map_add,map_ofNat,aeval_X] at zero
  have act (j : Fin 4) : (a : K)*B j = ∑ i, M i j • B i := by
    rw [Fin.sum_univ_four]; simp only [Bval]; fin_cases j <;>
      norm_num [M,Rat.smul_def] <;> first | (solve | ring) | linear_combination zero
  have mat : Algebra.leftMulMatrix B (a : K)=M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,act,map_sum,Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have traces (n : ℕ) : (Algebra.trace ℤ (𝓞 K) (a^n) : ℚ) = (M^n).trace := by
    rw [Algebra.coe_trace_int]; change Algebra.trace ℚ K ((algebraMap (𝓞 K) K) (a^n))=_
    rw [map_pow,Algebra.trace_eq_matrix_trace B, map_pow,mat]
  ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,←pow_add]
  apply Int.cast_injective (α:=ℚ); rw [traces]
  fin_cases i <;> fin_cases j <;> decide +kernel

private lemma power_index {K : Type*} [Field K] [NumberField K] (a : 𝓞 K)
    (min : minpoly ℚ (a : K) = quartic ℚ) (fd : finrank ℚ K = 4)
    (dis : Algebra.discr ℤ (fun i : Fin 4 ↦ a^i.val) = 3686400)
    (dk : (NumberField.discr K).natAbs = 3600) :
    NumberField.discr K=3600 ∧ (Algebra.adjoin ℤ {a}).toSubmodule.toAddSubgroup.index=32 := by
  let A := Algebra.adjoin ℤ {a}
  let pb := Algebra.adjoin.powerBasis' (a.isIntegral)
  have dim : pb.dim=4 := by
    have eq := min
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ a.isIntegral_coe] at eq
    have dg := congrArg natDegree eq
    rw [(minpoly.monic a.isIntegral_coe).natDegree_map, RingOfIntegers.minpoly_coe] at dg
    change (minpoly ℤ a).natDegree = 4; rw [dg]; unfold quartic; compute_degree!
  let b := pb.basis.reindex (finCongr dim)
  let N := A.toSubmodule.toAddSubgroup
  let bZ := RingOfIntegers.basis K
  let B := bZ.reindex (Fintype.equivFinOfCardEq ((finrank_eq_card_basis bZ).symm.trans
    ((RingOfIntegers.rank K).trans fd)))
  have bv (i : Fin 4) : (b i : 𝓞 K)=a^i.val := by
    unfold b; rw [Basis.reindex_apply,pb.basis_eq_pow]
    simp [pb,Algebra.adjoin.powerBasis'_gen]; rfl
  let M := B.toMatrix (fun i : Fin 4 ↦ a^i.val)
  have h := Algebra.discr_of_matrix_vecMul (B : Fin 4 → 𝓞 K) M
  rw [show (B : Fin 4 → 𝓞 K) ᵥ* M.map (algebraMap ℤ (𝓞 K)) = _ from
    B.toMatrix_map_vecMul (fun i : Fin 4 ↦ a^i.val), dis, NumberField.discr_eq_discr K B] at h
  have pos : 0 < NumberField.discr K := by
    by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M.det) hn]
  have D : NumberField.discr K=3600 := by omega
  have idx := AddSubgroup.index_eq_natAbs_det B N (show Basis (Fin 4) ℤ N from b)
  rw [Basis.det_apply] at idx
  have bm : B.toMatrix (fun i ↦ ((b i):𝓞 K))=M := by simp_rw [bv]; rfl
  change N.index = (B.toMatrix (fun i ↦ ((b i):𝓞 K))).det.natAbs at idx
  rw [bm] at idx; rw [D] at h
  have roots : M.det=32 ∨ M.det= -32 := by
    have h0 : (M.det-32)*(M.det+32)=0 := by nlinarith [h]
    rcases mul_eq_zero.mp h0 with e|e <;> omega
  exact ⟨D, by rcases roots with e|e <;> simpa [e] using idx⟩

/-- **The sum of square roots of three and five generates a power order of index 32.**
The trace Gram determinant gives 3686400, and the square of the product of the pairwise
differences of $u+v$, $u-v$, $-u+v$, $-u-v$ is also 3686400.
The field discriminant is 3600, not the discriminant of this power basis.

Source: posed as an exercise in Brian Conrad, Stanford Math 248A, Homework 2, Exercise 4, p. 2,
<https://math.stanford.edu/~conrad/248APage/homework/hmwk2.pdf#page=2>. The index comparison
is derived using the coprime-discriminant compositum formula. -/
public theorem three_five_power_order_index {K : Type*} [Field K] [NumberField K] (u v : 𝓞 K)
    (hu : u ^ 2 = 3) (hv : v ^ 2 = 5) (gen : ℚ⟮(u : K)⟯ ⊔ ℚ⟮(v : K)⟯ = ⊤) :
    let a := u+v
    let r : Fin 4 → 𝓞 K := ![u+v,u-v,-u+v,-u-v]
    Algebra.adjoin ℚ {(a : K)} = ⊤ ∧ minpoly ℚ (a : K)=X^4-16*X^2+4 ∧
    Algebra.traceMatrix ℤ (fun i : Fin 4 ↦ a^i.val)=
      !![4,0,32,0; 0,32,0,496; 32,0,496,0; 0,496,0,7808] ∧
    Algebra.discr ℤ (fun i : Fin 4 ↦ a^i.val) = 3686400 ∧
    ((r 0-r 1)*(r 0-r 2)*(r 0-r 3)*(r 1-r 2)*(r 1-r 3)*(r 2-r 3))^2=3686400 ∧
    NumberField.discr K=3600 ∧ (Algebra.adjoin ℤ {a}).toSubmodule.toAddSubgroup.index=32 := by
  intro a r
  obtain ⟨fd,dk,ad,min⟩ := quartic_data (u : K) (v : K)
    (by simpa only [map_pow,map_ofNat] using congrArg (algebraMap (𝓞 K) K) hu)
    (by simpa only [map_pow,map_ofNat] using congrArg (algebraMap (𝓞 K) K) hv) gen
  have gr := power_traces a ad min
  have dis : Algebra.discr ℤ (fun i : Fin 4 ↦ a^i.val) = 3686400 := by
    rw [Algebra.discr_def,gr]; decide +kernel
  refine ⟨ad,min,gr,dis,?_,power_index a min fd dis dk⟩
  have delta : (r 0-r 1)*(r 0-r 2)*(r 0-r 3)*(r 1-r 2)*(r 1-r 3)*(r 2-r 3) =
      64*u^2*v^2*(u^2-v^2) := by dsimp [r]; ring
  rw [delta,hu,hv]; norm_num

end
end MetaMathlibExt
