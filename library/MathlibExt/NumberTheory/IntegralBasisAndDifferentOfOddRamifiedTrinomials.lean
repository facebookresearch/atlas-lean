/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Tactic

/-! # The integral basis and different of an odd-degree ternary family -/

namespace MetaMathlibExt
open Polynomial PadicInt Module Finset
open scoped Pointwise
private abbrev Z := ℤ_[3]
private abbrev K := ℚ_[3]
private abbrev N (h : ℕ) := 2 * h + 1
private noncomputable abbrev F (R : Type) [CommRing R] (h : ℕ) : R[X] :=
  X^N h-C 3*(1-X^2)^h
private lemma mon (R : Type) [CommRing R] [IsDomain R] (h : ℕ) :
    (F R h).Monic ∧ (F R h).natDegree = N h := by
  have U := natDegree_C_mul_le (3:R) ((1-X^2 : R[X])^h)
  have V : (1-X^2 : R[X]).natDegree≤2 := (natDegree_sub_le ..).trans (by simp)
  have W : (C (3:R)*(1-X^2)^h).natDegree<N h := by
    rw [natDegree_pow] at U
    dsimp only [N]
    nlinarith
  have H : (C (3:R)*(1-X^2)^h).degree<(N h:WithBot ℕ) :=
  (degree_le_natDegree.trans_lt (by exact_mod_cast W))
  refine ⟨monic_X_pow_sub H,?_⟩
  rw [F,natDegree_sub_eq_left_of_natDegree_lt
        (show (C (3:R)*(1-X^2)^h).natDegree<(X^(N h):R[X]).natDegree from by
          simpa only [natDegree_X_pow] using W),natDegree_X_pow]
private lemma zeroC (R : Type) [CommRing R] (h : ℕ) : (F R h).coeff 0 = -3 := by
  rw [coeff_zero_eq_eval_zero]; simp [F,N]
private lemma irr (h : ℕ) : Irreducible (F K h) := by
  let m := IsLocalRing.maximalIdeal Z
  have E : (F Z h).IsEisensteinAt m := by
    constructor
    · rw [(mon Z h).1.leadingCoeff]; exact Ideal.one_notMem m
    · intro i I
      rw [(mon Z h).2] at I
      rw [F,coeff_sub,coeff_X_pow,ite_eq_right (by omega),zero_sub,coeff_C_mul]
      apply m.neg_mem
      apply m.mul_mem_right
      dsimp only [m]
      rw [maximalIdeal_eq_span_p]
      exact Ideal.subset_span (by simp)
    · rw [zeroC,show m=Ideal.span {(3:Z)} from maximalIdeal_eq_span_p,Ideal.span_singleton_pow,
        ← (show RingHom.ker (toZModPow (p := 3) 2)=Ideal.span {(3:Z)^2} from ker_toZModPow 2),
            RingHom.mem_ker,map_neg,map_ofNat]
      decide
  have H := (mon Z h).1.irreducible_iff_irreducible_map_fraction_map (K:=K) |>.mp
    (E.irreducible inferInstance (mon Z h).1.isPrimitive
      (by rw [(mon Z h).2]; exact Nat.succ_pos _))
  simpa [F,map_ofNat] using H
private noncomputable abbrev E (h : ℕ) := AdjoinRoot (F K h)
private local instance oddTrinomialIrreducible (h : ℕ) : Fact (Irreducible (F K h)) := ⟨irr h⟩
private noncomputable abbrev b (h : ℕ) : E h := AdjoinRoot.root (F K h)
private lemma bp (h : ℕ) : b h ^ N h = 3 * (1-b h ^ 2) ^ h := by
  have H := AdjoinRoot.mk_self (f:=F K h); simpa [F,AdjoinRoot.mk_X,map_ofNat,sub_eq_zero] using H
private lemma minp (h : ℕ) : minpoly K (b h) = F K h := by
  rw [b,AdjoinRoot.minpoly_root (irr h).ne_zero,(mon K h).1.leadingCoeff,inv_one,C_1,mul_one]
private local instance trinomialFinite (h : ℕ) : FiniteDimensional K (E h) :=
  (AdjoinRoot.powerBasis (irr h).ne_zero).finite
private noncomputable local instance trinomialNorm (h : ℕ) : NormedField (E h) :=
  spectralNorm.normedField K (E h)
private noncomputable local instance trinomialNormAlg (h : ℕ) : NormedAlgebra K (E h) :=
  spectralNorm.normedAlgebra K (E h)
private local instance trinomialUltra (h : ℕ) : IsUltrametricDist (E h) where
  dist_triangle_max x y z := by
    change spectralNorm K _ (x-z)≤max (spectralNorm K _ (x-y)) (spectralNorm K _ (y-z))
    rw [show x-z=(x-y)+(y-z) by ring]; exact isNonarchimedean_spectralNorm _ _
private noncomputable abbrev q (h : ℕ) := ‖b h‖
private lemma norm3K : ‖(3:K)‖ = (3:ℝ)⁻¹ := Padic.norm_p
private lemma norm3E (h : ℕ) : ‖(3:E h)‖ = (3:ℝ)⁻¹ := by
  rw [← map_ofNat (algebraMap K (E h)) 3,norm_algebraMap',norm3K]
private lemma qPow (h : ℕ) : q h ^ N h = (3:ℝ)⁻¹ := by
  rw [q,NormedAlgebra.norm_eq_spectralNorm K,spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    minp,(mon K h).2,zeroC,norm_neg,norm3K]
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [one_div,inv_mul_cancel₀ (by positivity : ((N h:ℕ):ℝ)≠0),Real.rpow_one]
private lemma qPos (h : ℕ) : 0 < q h := lt_of_le_of_ne (norm_nonneg _) (by
  intro H; have T := qPow h; rw [← H,zero_pow (Nat.succ_ne_zero _ : N h ≠ 0)] at T; norm_num at T)
private lemma qLt (h : ℕ) : q h < 1 := by
  by_contra! H; have W := one_le_pow₀ H (n:=N h); rw [qPow] at W; norm_num at W
private lemma unitNorm (h : ℕ) : ‖1-b h ^ 2‖ = 1 := by
  rw [sub_eq_add_neg,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm,norm_neg,norm_pow,norm_one,
    max_eq_left (pow_le_one₀ (qPos h).le (qLt h).le)]
  rw [norm_one,norm_neg,norm_pow]; exact (pow_lt_one₀ (qPos h).le (qLt h) (by decide : 2≠0)).ne'
private noncomputable abbrev a (h : ℕ) := b h ^ 2/(1-b h ^ 2)
private lemma ap (h : ℕ) : a h ^ N h = 9 * a h + 9 := by
  have U : 1-b h^2≠0 := fun e ↦ by have H := unitNorm h; rw [e,norm_zero] at H; exact zero_ne_one H
  have V : b h^(2*N h)=(3*(1-b h^2)^h)^2 := by rw [mul_comm 2,pow_mul,bp]
  dsimp only [a]; rw [div_pow,← pow_mul]; apply (div_eq_iff (pow_ne_zero _ U)).mpr
  rw [V]
  change _=(_+9)*(1-b h^2)^(2*h+1)
  rw [pow_succ (1-b h^2) (2*h),mul_comm 2 h,pow_mul]
  field_simp
  ring
private lemma normA (h : ℕ) : ‖a h‖ = q h ^ 2 := by rw [a,norm_div,norm_pow,unitNorm,div_one]
private lemma int_iff {L : Type} [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]
    [Algebra Z L] [IsScalarTower Z K L] (x : L) : IsIntegral Z x ↔ ‖x‖≤1 := by
  have m := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (R:=K) x).isIntegral
  rw [NormedAlgebra.norm_eq_spectralNorm K]; change _ ↔ spectralValue (minpoly K x)≤1
  rw [spectralValue_le_one_iff m]; constructor
  · intro H n
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K H,coeff_map]
    exact (minpoly Z x |>.coeff n).property
  · intro H
    have incl : minpoly K x∈lifts (algebraMap Z K) :=
        (lifts_iff_coeff_lifts _).mpr fun n ↦ ⟨⟨_,H n⟩,rfl⟩
    obtain ⟨p,P⟩ := mem_lifts .. |>.mp incl
    refine ⟨p,?_,?_⟩
    · apply (FaithfulSMul.algebraMap_injective Z K)
      rw [map_one,← leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective Z K) p,P,
          m.leadingCoeff]
    · change aeval x p=0; rw [← aeval_map_algebraMap K,P,minpoly.aeval]

private lemma coeffNorm (h : ℕ) (x : K) (X : x ≠ 0) : ‖x‖ = q h ^ ((N h:ℤ) * x.valuation) := by
  rw [Padic.norm_eq_zpow_neg_valuation X,zpow_mul,zpow_natCast,qPow,inv_zpow,← zpow_neg]; norm_num
private lemma orth (h : ℕ) (v : Fin (N h) → E h) (w : Fin (N h) → ℕ)
    (V : ∀ i, ‖v i‖ = q h ^ (w i)) (W : ∀ i, w i < N h) (J : Function.Injective w)
    (c : Fin (N h) → K) (i : Fin (N h)) : ‖c i • v i‖ ≤ ‖∑ j, c j • v j‖ := by
  classical
  let f (i : Fin (N h)) := c i • v i; let s := univ.filter (fun j ↦ f j ≠ 0)
  have T : ∑ j∈s,f j=∑ j,f j := sum_filter_ne_zero ..
  by_cases I : f i=0
  · change ‖f i‖≤_; rw [I,norm_zero]; exact norm_nonneg _
  have I' : i∈s := mem_filter.mpr ⟨mem_univ _,I⟩; have P : s.Nonempty := ⟨_,I'⟩
  have U (j : Fin (N h)) (j' : j∈s) : ‖f j‖=q h^((N h:ℤ)*(c j).valuation+w j) := by
    have C : c j≠0 := fun e ↦ (mem_filter.mp j').2 (by dsimp [f]; rw [e,zero_smul])
    dsimp only [f]; rw [norm_smul,V,coeffNorm _ _ C,zpow_add₀ (qPos h).ne',zpow_natCast]
  change ‖f i‖≤‖∑ j,f j‖; rw [← T,IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne P]
  · exact le_sup' (fun j ↦ ‖f j‖) I'
  intro j j' k k' neq eq; rw [U j j',U k k'] at eq
  have E := zpow_right_injective₀ (qPos h) (qLt h).ne eq
  apply neq; apply J; have L := congrArg (· % (N h:ℤ)) E
  have nJ : (w j:ℤ)<N h := by exact_mod_cast W j
  have nK : (w k:ℤ)<N h := by exact_mod_cast W k
  simp only [Int.mul_add_emod_self_left,Int.emod_eq_of_lt (by positivity) nJ,Int.emod_eq_of_lt
      (by positivity) nK] at L
  exact_mod_cast L
private lemma basisInt (h : ℕ) (v : Fin (N h) → E h) (w : Fin (N h) → ℕ)
    (V : ∀ i, ‖v i‖ = q h ^ (w i)) (W : ∀ i, w i < N h) (J : Function.Injective w) :
    ∃ B : Basis (Fin (N h)) K (E h), (∀ i, B i = v i) ∧
      ∀ x, IsIntegral Z x ↔ ∀ i, ‖B.repr x i‖ ≤ 1 := by
  have ne (i) : v i≠0 := by
    intro e
    have t := V i
    rw [e,norm_zero] at t
    exact (pow_pos (qPos h) _).ne' t.symm
  have L : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun c C i ↦ by
    have M := orth h v w V W J c i
    rw [C,norm_zero,norm_le_zero_iff,smul_eq_zero] at M
    exact M.resolve_right (ne i)
  have dim : Module.finrank K (E h)=N h :=
    (AdjoinRoot.powerBasis (irr h).ne_zero).finrank.trans (mon K h).2
  let B := Basis.mk L (L.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,dim])).ge
  have BV : ∀ i, B i=v i := Basis.mk_apply _ _
  refine ⟨B,BV,?_⟩; intro x; rw [int_iff]; constructor
  · intro H i; by_contra! contra
    have nz : B.repr x i≠0 := fun e ↦ by rw [e,norm_zero] at contra; linarith
    have A := coeffNorm h _ nz; have val : (B.repr x i).valuation<0 := by
      rw [Padic.norm_eq_zpow_neg_valuation nz] at contra; by_contra! U
      exact contra.not_ge (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
    have T := orth h v w V W J (B.repr x) i; simp_rw [← BV] at T; rw [B.sum_repr] at T
    have M := T.trans H
    rw [norm_smul,BV,V,A,← zpow_natCast (q h) (w i),← zpow_add₀ (qPos h).ne'] at M
    have e : (N h:ℤ)*(B.repr x i).valuation + w i<0 := by
      have N0 : (0:ℤ)<N h := by exact_mod_cast Nat.succ_pos (2*h)
      have t : (w i:ℤ)<N h := by exact_mod_cast W i
      nlinarith [mul_nonneg (le_of_lt N0) (show 0≤ -(B.repr x i).valuation-1 by omega)]
    exact (one_lt_zpow_of_neg₀ (qPos h) (qLt h) e).not_ge M
  · intro H
    rw [← B.sum_repr x]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j _
    rw [norm_smul,BV,V]
    exact (mul_le_of_le_one_left (pow_nonneg (qPos h).le _) (H j)).trans
        (pow_le_one₀ (qPos h).le (qLt h).le)
private noncomputable abbrev off (h : ℕ) (i : Fin (N h)) := 2 * i.val/N h
private noncomputable abbrev vA (h : ℕ) (i : Fin (N h)) := a h ^ i.val/(3:E h) ^ off h i
private lemma aBasis (h : ℕ) : ∃ B : Basis (Fin (N h)) K (E h), (∀ i, B i = vA h i) ∧
    ∀ x, IsIntegral Z x ↔ ∀ i, ‖B.repr x i‖ ≤ 1 := by
  apply basisInt h (vA h) (fun i ↦ 2*i.val%N h)
  · intro i; rw [vA,norm_div,norm_pow,norm_pow,normA,norm3E,← qPow h,← pow_mul,← pow_mul]
    apply (div_eq_iff (pow_ne_zero _ (qPos h).ne')).mpr; rw [← pow_add]; congr 1
    exact (Nat.mod_add_div ..).symm
  · intro i; exact Nat.mod_lt _ (Nat.succ_pos _)
  · intro i j eq; apply Fin.ext; have eq' : 2*i.val%N h=2*j.val%N h := eq
    have H : Nat.Coprime 2 (N h) := by rw [Nat.coprime_two_left]; exact ⟨h,rfl⟩
    exact (Nat.ModEq.cancel_left_of_coprime H.symm eq').eq_of_lt_of_lt i.isLt j.isLt
private lemma bOrder (h : ℕ) : ∀ x : E h, x ∈ Algebra.adjoin Z {b h} ↔ IsIntegral Z x := by
  obtain ⟨B,V,I⟩ := basisInt h (fun i ↦ b h^i.val) Fin.val (by intro i; rw [norm_pow])
      (fun i ↦ i.isLt) Fin.val_injective
  have bi : IsIntegral Z (b h) := (int_iff _).mpr (qLt h).le
  intro x; constructor
  · exact fun X ↦ (Algebra.adjoin_le (S:=integralClosure Z (E h))
      (Set.singleton_subset_iff.mpr bi)) X
  · intro X; rw [← B.sum_repr x]; apply Subalgebra.sum_mem; intro i _
    obtain ⟨z,Z'⟩ : ∃ z : Z, (z:K)=B.repr x i := ⟨⟨_,(I x).mp X i⟩,rfl⟩
    rw [V,← Z',Algebra.smul_def]; apply Subalgebra.mul_mem
    · exact (Algebra.adjoin Z {b h}).algebraMap_mem z
    · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _

private noncomputable abbrev diffGen (h : ℕ) := aeval (b h) (F K h).derivative
private lemma differentNorm (h : ℕ) (H : 0 < h) :
    ‖diffGen h‖=q h^(if 3∣N h then N h+1 else N h-1) := by
  let L := (N h:E h)*b h^(N h-1); let R := (3:E h)*(2*h)*b h*(1-b h^2)^(h-1)
  have formula : diffGen h=L+R := by
    simp only [diffGen,F,derivative_C_mul,derivative_pow,
      derivative_one,zero_sub,map_sub,map_mul,map_pow,map_neg,aeval_C,aeval_X,map_one]
    dsimp only [L,R]
    simp only [map_ofNat,map_natCast,show ((2:ℕ):E h)=2 by norm_num]
    norm_num [map_ofNat]
    ring
  have natural (k : ℕ) : ‖(k:E h)‖=‖(k:K)‖ := by
    rw [← map_natCast (algebraMap K (E h)) k,norm_algebraMap']
  have small (k : ℕ) : ‖(k:E h)‖≤1 := by rw [natural]; exact_mod_cast (norm_le_one (k:Z))
  have eL : ‖L‖=‖(N h:E h)‖*q h^(N h-1) := by rw [show L=_ from rfl,norm_mul,norm_pow]
  have eR : ‖R‖=q h^(N h+1)*‖((2*h:ℕ):E h)‖ := by
    dsimp only [R]
    simp only [norm_mul,norm_pow,unitNorm,one_pow,mul_one,Nat.cast_mul,Nat.cast_ofNat,norm3E]
    rw [pow_succ, qPow]
    ring
  rw [formula]; by_cases D : 3∣N h
  · have V : ‖(N h:E h)‖≤q h^N h := by
      rw [qPow]
      obtain ⟨v,V⟩ := D
      rw [V,Nat.cast_mul,Nat.cast_ofNat,norm_mul,norm3E]
      exact mul_le_of_le_one_right (by positivity) (small _)
    have C : Nat.Coprime 3 (2*h) :=
      (Nat.prime_three.coprime_iff_not_dvd).mpr (by dsimp only [N] at D; omega)
    rw [natural,Padic.norm_natCast_eq_one_iff.mpr C,mul_one] at eR
    have lt : ‖L‖<‖R‖ := by
      rw [eL,eR]
      apply (mul_le_mul_of_nonneg_right V (by positivity)).trans_lt
      rw [← pow_add]
      apply pow_lt_pow_right_of_lt_one₀ (qPos _) (qLt _)
      dsimp [N]
      omega
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne,max_eq_right lt.le,eR,ite_eq_left D]
  · have C := (Nat.prime_three.coprime_iff_not_dvd).mpr D
    rw [natural,Padic.norm_natCast_eq_one_iff.mpr C,one_mul] at eL
    have lt : ‖R‖<‖L‖ := by
      rw [eR,eL]
      apply (mul_le_of_le_one_right (by positivity) (small _)).trans_lt
      apply pow_lt_pow_right_of_lt_one₀ (qPos _) (qLt _)
      omega
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne',max_eq_left lt.le,eL,
        ite_eq_right D]
private lemma different (h : ℕ) (H : 0 < h) (x : E h) :
    (∀ y : E h, IsIntegral Z y → Algebra.trace K (E h) (x * y) ∈ Set.range (algebraMap Z K)) ↔
      ‖x‖*q h^(if 3∣N h then N h+1 else N h-1)≤1 := by
  have bi : IsIntegral Z (b h) := (int_iff _).mpr (qLt h).le
  have T := traceForm_dualSubmodule_adjoin Z K (x := b h) AdjoinRoot.adjoinRoot_eq_top bi
  rw [minp] at T
  have D : diffGen h≠0 := fun e ↦ by
    have t := differentNorm h H
    rw [e,norm_zero] at t
    exact (pow_pos (qPos h) _).ne' t.symm
  change _ ↔ ‖x‖*_≤1
  have W : (∀ y : E h, IsIntegral Z y → Algebra.trace K (E h) (x*y)∈Set.range (algebraMap Z K)) ↔
      x∈(Algebra.traceForm K (E h)).dualSubmodule (Algebra.adjoin Z {b h}).toSubmodule := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    simp only [Subalgebra.mem_toSubmodule,bOrder,Algebra.traceForm_apply,Submodule.mem_one,
        Set.mem_range]
  rw [W,T,Submodule.mem_smul_iff_inv_mul_mem (inv_ne_zero D),inv_inv,Subalgebra.mem_toSubmodule,
      bOrder,int_iff,norm_mul,← differentNorm h H,mul_comm]
private noncomputable abbrev O (h : ℕ) := integralClosure Z (E h)
private abbrev hi (h : ℕ) (j : Fin h) : Fin (N h) :=
  ⟨h + 1 + j.val, by have := j.isLt; dsimp [N]; omega⟩
private lemma offset (h : ℕ) (i : Fin (N h)) : off h i = if i.val ≤ h then 0 else 1 := by
  have := i.isLt; dsimp only [off,N] at *; split_ifs with t
  · apply Nat.div_eq_of_lt; omega
  · apply Nat.div_eq_of_lt_le <;> omega
private lemma sums (h : ℕ) (H : 0 < h) (x : E h) : x ∈ Algebra.adjoin Z {a h} ↔
    ∃ c : Fin (N h) → Z, x = ∑ i, c i • a h ^ i.val := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]; constructor
  · rintro ⟨p,rfl⟩; let f : Z[X] := X^N h-(C 9*X+C 9)
    have m : (C (9:Z)*X+C 9).natDegree≤1 :=
      (natDegree_add_le ..).trans (by simp [natDegree_C_mul_X _ (by norm_num : (9:Z)≠0)])
    have N1 : 1<N h := by dsimp only [N]; omega
    have low : (C (9:Z)*X+C 9).degree<(N h:WithBot ℕ) :=
      degree_le_natDegree.trans_lt (by exact_mod_cast m.trans_lt N1)
    have M : f.Monic := monic_X_pow_sub low
    have d : f.natDegree=N h := by
      dsimp only [f]
      rw [natDegree_sub_eq_left_of_natDegree_lt
        (show (C (9:Z)*X+C 9).natDegree<(X^N h:Z[X]).natDegree from by
          simpa only [natDegree_X_pow] using m.trans_lt N1),natDegree_X_pow]
    have ev : aeval (a h) f=0 := by
      simp only [f,map_sub,map_add,map_pow,map_mul,aeval_X,map_ofNat]
      rw [ap,sub_self]
    have rd := natDegree_modByMonic_lt p M (fun e ↦ by rw [e,natDegree_one] at d; omega)
    refine ⟨fun i ↦ (p%ₘf).coeff i.val,?_⟩
    have eq : aeval (a h) p=aeval (a h) (p%ₘf) := by
      conv_lhs => rw [← modByMonic_add_div p f]; rw [map_add,map_mul,ev,zero_mul,add_zero]
    change aeval (a h) p=_
    rw [eq,Fin.sum_univ_eq_sum_range (fun i ↦ (p%ₘf).coeff i • a h^i) (N h),aeval_eq_sum_range]
    apply sum_subset_zero_on_sdiff (range_mono (by rw [← d]; omega)) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    rw [mem_sdiff,mem_range,mem_range,not_lt] at hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_smul]
  · rintro ⟨c,rfl⟩; rw [← Algebra.adjoin_singleton_eq_range_aeval]; apply Subalgebra.sum_mem
    intro i _
    exact Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _) _

private lemma index (h : ℕ) (H : 0 < h) (B : Basis (Fin (N h)) K (E h))
    (BV : ∀ i, B i = vA h i) (I : ∀ x, IsIntegral Z x ↔ ∀ i, ‖B.repr x i‖ ≤ 1) :
    ∃ p : O h →+ (Fin h → ZMod 3), Function.Surjective p ∧
      ∀ x : O h, p x = 0 ↔ x.val ∈ Algebra.adjoin Z {a h} := by
  classical
  let u (x : O h) (i : Fin (N h)) : Z := ⟨_,(I _).mp x.prop i⟩
  let p : O h →+ (Fin h → ZMod 3) := AddMonoidHom.mk' (fun x j ↦ toZMod (u x (hi h j))) (by
    intro x y; ext j; change toZMod (u (x+y) (hi h j))=toZMod (u x _)+toZMod (u y _)
    rw [← map_add]; congr 1; apply Subtype.ext; exact congrFun (B.equivFun.map_add x.val y.val) _)
  have repr (c : Fin (N h) → Z) (i : Fin (N h)) :
      B.repr (∑ j, c j • a h^j.val) i=(c i:K)*(3:K)^off h i := by
    have pow (j : Fin (N h)) : c j • a h^j.val=((c j:K)*3^off h j) • B j := by
      rw [BV,vA,Algebra.smul_def,Algebra.smul_def,map_mul,map_pow,map_ofNat]
      change (algebraMap K (E h)) (c j:K)*a h^j.val=(_*(3:E h)^off h j)*(a h^j.val/3^off h j)
      have nz : (3:E h)≠0 := fun e ↦ by have H := norm3E h; rw [e,norm_zero] at H; norm_num at H
      field_simp [nz]
    simp_rw [pow]; exact congrFun (B.repr_sum_self _) i
  refine ⟨p,?_,?_⟩
  · intro y
    let c (i : Fin (N h)) : Z := if h < i.val then
       ((y ⟨i.val-(h+1),by have := i.isLt; dsimp [N] at this; omega⟩).val:Z) else 0
    let x := ∑ i,(c i:K) • B i
    have T (i) : B.repr x i=(c i:K) := congrFun (B.repr_sum_self _) i
    have M : x∈O h := (I _).mpr fun i ↦ (T i) ▸ norm_le_one _
    refine ⟨⟨x,M⟩,?_⟩; ext j; change toZMod (u ⟨x,M⟩ (hi h j))=y j
    rw [show u ⟨x,M⟩ (hi h j)=c (hi h j) from Subtype.ext (T _)]
    dsimp only [c,hi]; rw [ite_eq_left (by omega),map_natCast,ZMod.natCast_zmod_val]; congr 2; omega
  · intro x; rw [sums h H]; constructor
    · intro P
      have div (i : Fin (N h)) : (3:Z)^off h i∣u x i := by
        rw [offset]; split_ifs with L
        · simp
        · rw [pow_one]; let j : Fin h := ⟨i.val-(h+1),by have := i.isLt; dsimp [N] at this; omega⟩
          have ij : hi h j=i := Fin.ext (by dsimp [hi,j]; omega)
          have T := congrFun P j; change toZMod (u x (hi h j))=0 at T; rw [ij] at T
          rw [← Ideal.mem_span_singleton,←
              (show IsLocalRing.maximalIdeal Z=Ideal.span {(3:Z)} from maximalIdeal_eq_span_p),
              ← ker_toZMod,RingHom.mem_ker]
          exact T
      choose c C using div; refine ⟨c,B.repr.injective ?_⟩; ext i; rw [repr]
      have T := congrArg PadicInt.Coe.ringHom (C i); change (u x i:K)=_ at T
      rw [map_mul,map_pow,map_ofNat] at T; exact T.trans (mul_comm ..)
    · rintro ⟨c,C⟩; ext j; change toZMod (u x (hi h j))=0
      have e : off h (hi h j)=1 := by rw [offset,ite_eq_right]; dsimp [hi]; omega
      have T : u x (hi h j)=c (hi h j)*3 := by
        apply Subtype.ext
        change B.repr x.val _=_
        rw [C,repr,e,pow_one,PadicInt.coe_mul]
        rfl
      rw [T,map_mul,map_ofNat,show (3:ZMod 3)=0 by decide,mul_zero]
private lemma discrete (h : ℕ) (x : E h) (X : x ≠ 0) : ∃ k : ℤ, ‖x‖ = q h ^ k := by
  classical
  obtain ⟨B,V,_⟩ := basisInt h (fun i ↦ b h^i.val) Fin.val (by intro i; rw [norm_pow])
      (fun i ↦ i.isLt) Fin.val_injective
  let f (i : Fin (N h)) := B.repr x i • B i
  obtain ⟨j,_,J⟩ := exists_max_image univ (fun i ↦ ‖f i‖) (by exact ⟨0,mem_univ _⟩)
  have eq : ‖x‖=‖f j‖ := by
    apply le_antisymm
    · conv_lhs => rw [← B.sum_repr x]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) J
    · have T := orth h (fun i ↦ b h^i.val) Fin.val (by intro i; rw [norm_pow])
        (fun i ↦ i.isLt) Fin.val_injective (B.repr x) j
      simp_rw [← V] at T; rwa [B.sum_repr] at T
  have nz : B.repr x j≠0 := by
    intro e
    dsimp only [f] at eq
    rw [e,zero_smul,norm_zero,norm_eq_zero] at eq
    exact X eq
  refine ⟨(N h:ℤ)*(B.repr x j).valuation+j.val,?_⟩
  rw [eq]
  dsimp only [f]
  rw [norm_smul,V,norm_pow,coeffNorm _ _ nz,zpow_add₀ (qPos h).ne',zpow_natCast]

/-- **Irreducibility of $X^{2h+1}-3(1-X^2)^h$ over $\mathbb Q_3$.**
For every natural number $h$, the polynomial $X^{2h+1}-3(1-X^2)^h$ is irreducible in
$\mathbb Q_3[X]$. This is an application of Eisenstein's criterion at the prime $3$. -/
public theorem irreducible_X_pow_sub_three_mul_one_sub_X_sq_pow
    (h : ℕ) : Irreducible (X ^ (2 * h + 1)-C 3 * (1-X ^ 2) ^ h : ℚ_[3][X]) := irr h

/-- **Integral basis, index and different for $X^n-9X-9$ over $\mathbb Q_3$, $n$ odd.**
Let $n=2h+1\ge3$ and let $E=\mathbb Q_3[X]/(X^n-3(1-X^2)^h)$. Then $[E:\mathbb Q_3]=n$, and there
are $\alpha\in E$ with $\alpha^n=9\alpha+9$ and a real $0<t<1$ such that the spectral norm of $E$
is $t^n$ at $3$, $t^2$ at $\alpha$ and $t$ at $\alpha^{h+1}/3$, and each of its nonzero values is
an integer power of $t$. The elements $\alpha^i/3^{\lfloor 2i/n\rfloor}$ for $0\le i<n$ form a
$\mathbb Q_3$-basis of $E$ whose $\mathbb Z_3$-span is the integral closure $O$ of $\mathbb Z_3$
in $E$. $\mathbb Z_3[\alpha]$ is the kernel of a surjective additive map $O\to(\mathbb Z/3)^h$,
so it has index $3^h$ in $O$. Writing $\|x\|=t^{v(x)}$, an element $x$ satisfies
$\operatorname{Tr}_{E/\mathbb Q_3}(xy)\in\mathbb Z_3$ for every $y\in O$ exactly when
$v(x)\ge-d$, where $d=n+1$ if $3\mid n$ and $d=n-1$ if $3\nmid n$.

Source: K. Conrad, [*Totally ramified primes and Eisenstein polynomials*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/totram.pdf),
Theorem 5.1 and Example 5.2, p. 10, for total ramification. The basis, index, uniformizer
and different exponents are derived here. The inverse different is also described by the trace
pairing. -/
public theorem the_integral_basis_and_different_of_the_odd_degree_three_adic_nine_x_plus_nine_family
    (h : ℕ) (H : 0 < h) :
    letI : Fact (Irreducible (X^(2*h+1)-C 3*(1-X^2)^h : ℚ_[3][X])) :=
      ⟨irreducible_X_pow_sub_three_mul_one_sub_X_sq_pow h⟩
    let E := AdjoinRoot (X^(2*h+1)-C 3*(1-X^2)^h : ℚ_[3][X])
      ∃ (α : E) (t : ℝ) (B : Basis (Fin (2 * h + 1)) ℚ_[3] E), 0 < t ∧ t < 1 ∧
        Module.finrank ℚ_[3] E = (2 * h + 1) ∧
        α^(2*h+1)=9*α+9 ∧ spectralNorm ℚ_[3] E (3:E)=t^(2*h+1) ∧ spectralNorm ℚ_[3] E α=t^2 ∧
        spectralNorm ℚ_[3] E (α^(h+1)/(3:E))=t ∧ (∀ x : E, x≠0 → ∃ k : ℤ,
            spectralNorm ℚ_[3] E x=t^k) ∧
        (∀ i : Fin (2 * h + 1), B i = α ^ i.val/(3:E) ^ (2 * i.val/(2 * h + 1))) ∧
        (∀ x : E, IsIntegral ℤ_[3] x ↔ ∀ i, ‖B.repr x i‖ ≤ 1) ∧
        (∃ p : integralClosure ℤ_[3] E →+ (Fin h → ZMod 3), Function.Surjective p ∧
          (∀ x : integralClosure ℤ_[3] E, p x = 0 ↔ x.val ∈ Algebra.adjoin ℤ_[3] {α}) ∧
          Nat.card ((integralClosure ℤ_[3] E) ⧸ p.ker)=3^h) ∧
        ∀ x : E,
          (∀ y : E, IsIntegral ℤ_[3] y →
              Algebra.trace ℚ_[3] E (x*y)∈Set.range (algebraMap ℤ_[3] ℚ_[3])) ↔
          spectralNorm ℚ_[3] E x*t^(if 3∣(2*h+1) then (2*h+1)+1 else (2*h+1)-1)≤1 := by
  obtain ⟨B,BV,I⟩ := aBasis h; obtain ⟨p,P,U⟩ := index h H B BV I
  refine ⟨a h,q h,B,qPos h,qLt h,(AdjoinRoot.powerBasis (irr h).ne_zero).finrank.trans (mon K h).2,
    ap h,(norm3E h).trans (qPow h).symm,normA h,?_,discrete h,BV,I,⟨p,P,U,?_⟩,different h H⟩
  · change ‖a h^(h+1)/3‖=q h
    rw [norm_div,norm_pow,normA,← pow_mul,norm3E,← qPow]
    apply (div_eq_iff (pow_ne_zero _ (qPos h).ne')).mpr
    rw [← pow_succ']; congr 1
  · rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective p P).toEquiv,Nat.card_fun]
    simp

end MetaMathlibExt
