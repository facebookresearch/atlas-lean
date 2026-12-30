/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeOperator
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries Matrix
open scoped MatrixGroups ArithmeticFunction

namespace MetaMathlibExt
namespace ThirtySixHecke

private abbrev S := CuspForm 𝒮ℒ 36
private abbrev V := Fin 10 → ℤ
private noncomputable abbrev D := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
private noncomputable def g₁ : S :=
  CuspForm.ofMulDiscriminant (ModularForm.mcast (by decide) (E₄.pow 6))
private noncomputable def g₂ : S :=
  CuspForm.ofMulDiscriminant (ModularForm.mcast (by decide) (D.mul (E₄.pow 3)))
private noncomputable def g₃ : S :=
  CuspForm.ofMulDiscriminant (ModularForm.mcast (by decide) (D.pow 2))

/-- Weight-thirty-six Miller forms in increasing order at the cusp. -/
public noncomputable def forms : Fin 3 → CuspForm 𝒮ℒ 36 :=
  let f := g₂ - (672:ℂ) • g₃
  ![g₁-(1416:ℂ) • f-(842652:ℂ) • g₃,f,g₃]

private def fits (s : PowerSeries ℂ) (v : V) : Prop := ∀ i : Fin 10, s.coeff i = v i
private def cv (v w : V) (i : Fin 10) : ℤ :=
  ∑ j ∈ Finset.range (i.val+1), v ⟨j%10,Nat.mod_lt _ (by decide)⟩ * w ⟨i.val-j,by omega⟩
private lemma fits_mul {f g : PowerSeries ℂ} {v w : V} (h : fits f v) (l : fits g w) :
    fits (f*g) (cv v w) := by
  intro i; rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [cv,Int.cast_sum,Int.cast_mul]
  apply Finset.sum_congr rfl; intro j hj
  have hl := Finset.mem_range.mp hj
  have hs : j%10=j := Nat.mod_eq_of_lt (by omega)
  rw [←h,←l]; simp [hs]
private lemma fits_sub {f g : PowerSeries ℂ} {v w : V} (h : fits f v) (l : fits g w) :
    fits (f-g) (v-w) := by intro i; simp [h i, l i]
private lemma fits_smul {f : PowerSeries ℂ} {v : V} (a : ℤ) (h : fits f v) :
    fits ((a:ℂ) • f) (a • v) := by intro i; simp [h i]

private noncomputable abbrev A := qExpansion 1 E₄
private noncomputable abbrev B := qExpansion 1 E₆
private noncomputable abbrev Q := qExpansion 1 CuspForm.discriminant
private def va : V := ![1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400, 181680]
private def vb : V :=
  ![1, -504, -16632, -122976, -532728, -1575504, -4058208, -8471232, -17047800, -29883672]
private def vd : V := ![0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643]
private lemma coeff_4 : fits A va := by
  intro i
  have h := EisensteinSeries.E_qExpansion_coeff (k:=4) (by decide) (by decide) i.val
  have eq := (by decide +kernel : ∀ n : Fin 10,
    va n=(if n=0 then 1 else 240*(ArithmeticFunction.sigma 3 n.val:ℤ))) i
  rw [eq]; change (qExpansion 1 (E (k:=4) _)).coeff i.val=_
  rw [h,show _root_.bernoulli 4= -1/30 by decide +kernel]; push_cast
  by_cases hi : i=0 <;> simp [hi,Fin.val_eq_zero_iff]; norm_num
private lemma coeff_6 : fits B vb := by
  intro i
  have h := EisensteinSeries.E_qExpansion_coeff (k:=6) (by decide) (by decide) i.val
  have eq := (by decide +kernel : ∀ n : Fin 10,
    vb n=(if n=0 then 1 else -504*(ArithmeticFunction.sigma 5 n.val:ℤ))) i
  rw [eq]; change (qExpansion 1 (E (k:=6) _)).coeff i.val=_
  rw [h,show _root_.bernoulli 6=1/42 by decide +kernel]; push_cast
  by_cases hi : i=0 <;> simp [hi,Fin.val_eq_zero_iff]; norm_num
private lemma delta_series : (1728:ℂ) • Q = A^3 - B^2 := by
  let m := ModularForm.mcast (by decide : (3:ℕ)* (4:ℤ)=12) (E₄.pow 3) -
    ModularForm.mcast (by decide : (2:ℕ)*(6:ℤ)=12) (E₆.pow 2)
  have hm : (1728:ℂ) • D=m := by
    ext τ; change 1728*ModularForm.discriminant τ=E₄ τ^3-E₆ τ^2
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]; ring
  have h := congrArg (fun g : ModularForm 𝒮ℒ 12 => qExpansion 1 g) hm
  change (1728:ℂ) • qExpansion 1 D = (qExpansion 1 E₄)^3-(qExpansion 1 E₆)^2
  simpa only [m,FunLike.coe_smul,FunLike.coe_sub,ModularForm.coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] using h

private lemma coeff_D : fits Q vd := by
  have f := fits_sub (fits_mul (fits_mul coeff_4 coeff_4) coeff_4) (fits_mul coeff_6 coeff_6)
  have c : cv (cv va va) va-cv vb vb=(1728:ℤ) • vd := by decide +kernel
  rw [c] at f
  intro i; have h := f i
  rw [←sq,←pow_succ A 2,←sq,←delta_series,PowerSeries.coeff_smul] at h
  change (1728:ℂ)*Q.coeff i=((1728*vd i:ℤ):ℂ) at h
  push_cast at h; linear_combination h/1728

private def vals : Fin 3 → V :=
  ![![0, 1, 0, 0, 57093088, 37927345230, 5681332472832, 288978305864000, 6274142061408000,
    63888372401914197], ![0, 0, 1, 0, 194184, 7442432, -197264484, 722386944, 17607823424,
    -228302364672], ![0, 0, 0, 1, -72, 2484, -54528, 852426, -10055232, 92389176]]
set_option maxHeartbeats 1800000 in
-- The three truncated convolution identities involve nine coefficients of several graded products.
private lemma coeffs (j : Fin 3) : fits (qExpansion 1 (forms j)) (vals j) := by
  let vA := cv (cv va va) va
  let v1 := cv vd (cv vA vA); let v2 := cv vd (cv vd vA); let v3 := cv vd (cv vd vd)
  have a := fits_mul (fits_mul coeff_4 coeff_4) coeff_4
  have raw1 : fits (qExpansion 1 g₁) v1 := by
    change fits (qExpansion 1 (⇑CuspForm.discriminant * ⇑(E₄.pow 6))) _
    rw [ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    convert fits_mul coeff_D (fits_mul a a) using 1; ring
  have raw2 : fits (qExpansion 1 g₂) v2 := by
    change fits (qExpansion 1 (⇑CuspForm.discriminant * ⇑(D.mul (E₄.pow 3)))) _
    rw [ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    change fits (Q*(Q*A^3)) _
    convert fits_mul coeff_D (fits_mul coeff_D a) using 1; ring
  have raw3 : fits (qExpansion 1 g₃) v3 := by
    change fits (qExpansion 1 (⇑CuspForm.discriminant * ⇑(D.pow 2))) _
    rw [ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,sq]
    exact fits_mul coeff_D (fits_mul coeff_D coeff_D)
  let v := v2-(672:ℤ) • v3
  have eq : ![v1-(1416:ℤ) • v-(842652:ℤ) • v3,v,v3]=vals := by decide +kernel
  have subF {f g : S} {r s : V} (a : ℤ) (hf : fits (qExpansion 1 f) r)
      (hg : fits (qExpansion 1 g) s) :
      fits (qExpansion 1 (f-(a:ℂ) • g)) (r-a • s) := by
    change fits (qExpansion 1 (⇑f-⇑((a:ℂ) • g) : ℍ → ℂ)) _
    rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f ((a:ℂ) • g),
      FunLike.coe_smul,ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (a:ℂ) g]
    exact fits_sub hf (fits_smul a hg)
  rw [←eq]; fin_cases j
  · change fits (qExpansion 1 (g₁-(1416:ℂ) • (g₂-(672:ℂ) • g₃)-(842652:ℂ) • g₃))
      (v1-(1416:ℤ) • v-(842652:ℤ) • v3)
    have f2 := subF (f:=g₂) (g:=g₃) (r:=v2) (s:=v3) 672 raw2 raw3
    simp only [Int.cast_ofNat] at f2
    have f1 := subF (f:=g₁) (g:=g₂-(672:ℂ) • g₃) (r:=v1) (s:=v) 1416 raw1 f2
    simp only [Int.cast_ofNat] at f1
    simpa only [Int.cast_ofNat,FunLike.coe_sub,FunLike.coe_smul] using
      subF (f:=g₁-(1416:ℂ) • (g₂-(672:ℂ) • g₃)) (g:=g₃)
      (r:=v1-(1416:ℤ) • v) (s:=v3) 842652 f1 raw3
  · change fits (qExpansion 1 (g₂-(672:ℂ) • g₃)) v
    simpa only [Int.cast_ofNat] using subF (f:=g₂) (g:=g₃) (r:=v2) (s:=v3) 672 raw2 raw3
  · exact raw3

private noncomputable def extract : S →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun f i := (qExpansion 1 f).coeff (i.val+1)
  map_add' f g := by
    funext i; change (qExpansion 1 (⇑f+⇑g)).coeff _ = _
    rw [ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL f g, map_add]; rfl
  map_smul' c f := by
    funext i; change (qExpansion 1 (c • ⇑f)).coeff _ = _
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c f,
      PowerSeries.coeff_smul]; rfl
private lemma extract_inj : Function.Injective extract := by
  apply (LinearMap.ker_eq_bot).mp; apply eq_bot_iff.mpr
  intro f hf; change f=0
  have h : extract f=0 := hf
  have h₀ := CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL
  have h4 : (4:ℕ∞) ≤ (qExpansion 1 f).order := by
    apply (PowerSeries.nat_le_order_iff (n:=4)).mpr
    intro i hi; rcases i with _|i
    · exact h₀
    · exact congrFun h ⟨i,by omega⟩
  have hz : (f:ModularForm 𝒮ℒ 36)=0 := ModularForm.sturm_bound_levelOne
    (lt_of_lt_of_le (by decide : (3:ℕ∞)<4) h4)
  exact DFunLike.coe_injective (congrArg (fun q : ModularForm 𝒮ℒ 36 => (q:ℍ → ℂ)) hz)
private noncomputable def combine (v : Fin 3 → ℂ) : S := ∑ i, v i • forms i
private lemma extract_forms (i : Fin 3) : extract (forms i)=Pi.single i 1 := by
  funext j; change (qExpansion 1 (forms i)).coeff (j.val+1)=_
  rw [show (qExpansion 1 (forms i)).coeff (j.val+1)=(vals i ⟨j.val+1,by omega⟩:ℂ) from
    coeffs i ⟨j.val+1,by omega⟩]
  fin_cases i <;> fin_cases j <;> norm_num [vals,Pi.single_apply]
private lemma extract_combine (v : Fin 3 → ℂ) : extract (combine v)=v := by
  rw [combine,map_sum]; simp_rw [map_smul,extract_forms]
  funext j; simp [Finset.sum_apply,Pi.single_apply]
private noncomputable def E : S ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearEquiv.ofBijective extract ⟨extract_inj, fun v => ⟨_,extract_combine v⟩⟩

/-- Matrices acting on columns of Miller coefficients, in the order two and three. -/
@[expose] public def matrices : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![0,1,0;34416831456,194184,-72;5681332472832,-197264484,-54528],
    !![0,0,1;5681332472832,-197264484,-54528;113919917500913904,-228302364672,92389176]]

private lemma sameLevel :
    ((CongruenceSubgroup.Gamma0 1 : Subgroup SL(2,ℤ)) : Subgroup (GL (Fin 2) ℝ))=𝒮ℒ := by
  rw [show (CongruenceSubgroup.Gamma0 1 : Subgroup SL(2,ℤ))=⊤ by
    ext; simp [CongruenceSubgroup.Gamma0_mem,eq_iff_true_of_subsingleton]]
  ext x; simp [Subgroup.mem_map,MonoidHom.mem_range]
private lemma exists_hecke (p : ℕ) (hp : p.Prime) (f : S) :
    ∃ g : S, ⇑g=ModularForm.heckeT 36 p ⇑f := by
  let eq := sameLevel
  let F := fun H : Subgroup (GL (Fin 2) ℝ) => CuspForm H 36
  let g : F (CongruenceSubgroup.Gamma0 1) := eq.symm ▸ f
  let t := CuspForm.heckeTLin 36 hp hp.not_dvd_one g
  refine ⟨(eq ▸ t : CuspForm 𝒮ℒ 36),?_⟩
  have transport {H J : Subgroup (GL (Fin 2) ℝ)} (h : H=J) (g : F H) :
      ⇑(h ▸ g : F J)=⇑g := by subst h; rfl
  rw [transport]; change ModularForm.heckeT 36 p ⇑g=_; rw [show ⇑g=⇑f from transport eq.symm f]

private lemma entry (k : Fin 2) (j i : Fin 3) :
    ModularFormClass.qCoeff (ModularForm.heckeT 36 (![2,3] k) (forms j)) (i.val+1) =
      (matrices k i j:ℂ) := by
  let p : ℕ := ![2,3] k
  have hp : p≠0 := (by decide : ∀ k : Fin 2, (![2,3] k:ℕ)≠0) k
  rw [ModularFormClass.qCoeff_heckeT (forms j) one_mem_strictPeriods_SL hp]
  let a := i.val+1
  have l₁ : a*p<10 := (by decide : ∀ i : Fin 3, ∀ k : Fin 2, (i.val+1)*(![2,3] k)<10) i k
  have l₂ : a/p<10 := (Nat.div_le_self ..).trans_lt (by dsimp [a]; omega)
  change (qExpansion 1 (forms j)).coeff (a*p) +
    (if p∣a then (p:ℂ)^(36-1:ℤ)*(qExpansion 1 (forms j)).coeff (a/p) else 0)=_
  rw [show (qExpansion 1 (forms j)).coeff (a*p) = (vals j ⟨_,l₁⟩:ℂ) from coeffs j ⟨_,l₁⟩,
    show (qExpansion 1 (forms j)).coeff (a/p) = (vals j ⟨_,l₂⟩:ℂ) from coeffs j ⟨_,l₂⟩]
  norm_num only [Int.reduceSub,zpow_ofNat]
  have cert (k : Fin 2) (i j : Fin 3) :
      let p : ℕ := ![2,3] k; let n := i.val+1
      vals j ⟨(n*p)%10,Nat.mod_lt _ (by decide)⟩ +
        (if p∣n then (p:ℤ)^35*vals j ⟨(n/p)%10,Nat.mod_lt _ (by decide)⟩ else 0)=
        matrices k i j := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel
  simpa only [p,a,Nat.mod_eq_of_lt l₁,Nat.mod_eq_of_lt l₂,
    Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,apply_ite,Int.cast_zero] using
    congrArg (fun n : ℤ => (n:ℂ)) (cert k i j)

private lemma basis_action (k : Fin 2) (j : Fin 3) :
    ModularForm.heckeT 36 (![2,3] k) (forms j) = ⇑(combine (fun i => (matrices k i j:ℂ))) := by
  have hp := (by decide : ∀ k : Fin 2, Nat.Prime (![2,3] k)) k
  obtain ⟨g,hg⟩ := exists_hecke _ hp (forms j)
  rw [←hg]; apply congrArg DFunLike.coe; apply extract_inj; rw [extract_combine]; funext i
  change ModularFormClass.qCoeff ⇑g (i.val+1)=_; rw [hg]; exact entry k j i

open Polynomial

private noncomputable def f₂ : ℤ[X] := X^3-139656*X^2-59208339456*X-1467625047588864
private noncomputable def f₃ : ℤ[X] :=
  X^3+104875308*X^2-144593891972573904*X-21175292105104984004394432
private lemma charpolys : (matrices 0).charpoly=f₂ ∧ (matrices 1).charpoly=f₃ := by
  constructor <;> simp [matrices,Matrix.charpoly,Matrix.det_fin_three,Matrix.charmatrix,f₂,f₃] <;>
    ring

local instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev Z := ℤ_[11]
private abbrev F := ZMod 11
private noncomputable abbrev red : Z →+* F := PadicInt.toZMod
private def starts : Fin 3 → ℤ := ![1,3,7]
private def reds : Fin 3 → F := ![1,3,7]
private lemma mod_eq (x : Z) : red x=0 ↔ ‖x‖<1 := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
  exact (PadicInt.norm_lt_one_iff_dvd x).symm
private lemma good_unit (x : Z) (h : red x ≠ 0) : IsUnit x := by
  by_contra hn
  exact h ((mod_eq x).mpr (lt_of_le_of_ne (PadicInt.norm_le_one x) (mt PadicInt.isUnit_iff.mpr hn)))
private def cubic {R : Type*} [CommRing R] (x : R) := x^3-139656*x^2-59208339456*x-1467625047588864
private def deriv {R : Type*} [CommRing R] (x : R) := 3*x^2-279312*x-59208339456
private lemma evals (a : Z) : f₂.aeval a=cubic a ∧ f₂.derivative.aeval a=deriv a := by
  constructor <;> simp [f₂,cubic,deriv,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_pow,map_ofNat]; ring
private lemma lifted (i : Fin 3) : ∃! a : Z, cubic a=0 ∧ red a=reds i := by
  let b := starts i
  have redb : red (b:Z)=reds i := by rw [map_intCast]; fin_cases i <;> decide
  have h : ‖f₂.aeval (b:Z)‖<1 := by
    rw [(evals _).1,←mod_eq]; simp only [cubic,map_mul,map_sub,map_pow,map_ofNat,redb]
    exact (by decide +kernel : ∀ i, cubic (reds i)=0) i
  have h' : ‖f₂.derivative.aeval (b:Z)‖=1 := by
    apply PadicInt.isUnit_iff.mp; apply good_unit
    rw [(evals _).2]; simp only [deriv,map_sub,map_pow,map_mul,map_ofNat,redb]
    exact (by decide +kernel : ∀ i, deriv (reds i)≠0) i
  obtain ⟨a,ha,close,_,unique⟩ := hensels_lemma (F:=f₂) (a:=(b:Z)) (by simpa [h'] using h)
  have iff (x : Z) : ‖x-(b:Z)‖<1 ↔ red x=reds i := by rw [←mod_eq,map_sub,redb,sub_eq_zero]
  refine ⟨a,⟨(evals a).1 ▸ ha,(iff _).mp (h' ▸ close)⟩,
    fun x hx => unique x ((evals x).1.trans hx.1) ?_⟩
  rw [h']; exact (iff _).mpr hx.2

private noncomputable abbrev A₂ := (matrices 0).map (Int.castRingHom Z)
private noncomputable abbrev A₃ := (matrices 1).map (Int.castRingHom Z)
private def vrow {R : Type*} [CommRing R] (x : R) : Fin 3 → R :=
  ![x^2-139656*x-24791508000,x+54528,-72]
private lemma first_eig (x : Z) (hx : cubic x = 0) (j : Fin 3) :
    ∑ i, vrow x i*A₂ i j=x*vrow x j := by
  unfold cubic at hx
  fin_cases j
  · change _ = x*(x^2-139656*x-24791508000)
    apply Eq.trans (b:=1467625047588864+x*34416831456)
    · simp [vrow,A₂,matrices,Fin.sum_univ_three]; ring
    · linear_combination -hx
  all_goals (simp [vrow,A₂,matrices,Fin.sum_univ_three]; ring)
private lemma second_eig (x y : Z) (hx : cubic x = 0)
    (hy : -72 * y = x ^ 2 - 194184 * x - 34416831456) (j : Fin 3) :
    ∑ i, vrow x i*A₃ i j=y*vrow x j := by
  unfold cubic at hx
  have W : ∀ t : Z, ∀ j : Fin 3, (∑ i, vrow t i*A₃ i j) =
      ![(t+54528)*5681332472832-72*113919917500913904,
        -(t+54528)*197264484+72*228302364672,
        t^2-139656*t-24791508000-(t+54528)*54528-72*92389176] j := by
    intro t j; fin_cases j <;> simp [vrow,A₃,matrices,Fin.sum_univ_three] <;> ring
  rw [W]; apply mul_left_cancel₀ (show (-72:Z)≠0 by norm_num)
  rw [←mul_assoc (-72:Z) y,hy]; fin_cases j <;> dsimp [vrow]
  · linear_combination (194184-x)*hx
  · linear_combination -hx
  · ring

private noncomputable def inverseOfUnit (a : Z) (h : IsUnit a) := (↑h.unit⁻¹ : Z)
private lemma inverse_spec (a : Z) (h : IsUnit a) : a*inverseOfUnit a h=1 := h.unit.mul_inv

private lemma diagonalize : ∃ (l m : Fin 3 → Z) (P : (Matrix (Fin 3) (Fin 3) Z)ˣ),
    (∀ i, cubic (l i)=0 ∧ red (l i)=reds i ∧ red (m i)=![3,2,7] i) ∧
    P.val*A₂=Matrix.diagonal l*P.val ∧ P.val*A₃=Matrix.diagonal m*P.val ∧
    Function.Surjective (fun f : Z[X] => fun i => f.eval (l i)) := by
  classical
  choose l hl using fun i => (lifted i).exists
  have den : IsUnit (-72:Z) := good_unit _ (by rw [map_neg,map_ofNat]; decide)
  let m (i : Fin 3) := ((l i)^2-194184*l i-34416831456)*inverseOfUnit (-72) den
  have hm (i) : -72*m i=l i^2-194184*l i-34416831456 := by
    dsimp [m]; rw [mul_left_comm,inverse_spec,mul_one]
  let P : Matrix (Fin 3) (Fin 3) Z := fun i => vrow (l i)
  have rb (i) : red (l i)=reds i := (hl i).2
  have redP : P.map red = (fun i j => vrow (reds i) j : Matrix (Fin 3) (Fin 3) F) := by
    apply Matrix.ext; intro i j; change red (vrow (l i) j)=vrow (reds i) j
    fin_cases j <;> dsimp [vrow] <;> simp [map_ofNat,rb]
  have invP : IsUnit P := P.isUnit_iff_isUnit_det.mpr (good_unit _ (by
    rw [RingHom.map_det]; change (P.map red).det≠0; rw [redP]; decide +kernel))
  have rm (i) : red (m i)=![3,2,7] i := by
    have H := congrArg red (hm i); simp only [map_sub,map_mul,map_pow,map_neg,map_ofNat,rb] at H
    exact (by decide +kernel : ∀ (i : Fin 3) (v : F),
      -72*v=reds i^2-194184*reds i-34416831456 → v=![3,2,7] i) i _ H
  refine ⟨l,m,invP.unit,fun i => ⟨(hl i).1,rb i,rm i⟩,?_,?_,?_⟩
  · rw [invP.unit_spec]; apply Matrix.ext; intro i j
    rw [Matrix.diagonal_mul,Matrix.mul_apply]
    exact first_eig _ (hl i).1 j
  · rw [invP.unit_spec]; apply Matrix.ext; intro i j
    rw [Matrix.diagonal_mul,Matrix.mul_apply]
    exact second_eig _ _ (hl i).1 (hm i) j
  · intro v
    have dif (i j : Fin 3) (ne : i≠j) : IsUnit (l i-l j) := good_unit _ (by
      rw [map_sub,rb,rb,sub_ne_zero]; exact fun h => ne ((by decide : Function.Injective reds) h))
    let w (i j : Fin 3) := if h : i=j then (1:Z[X]) else
      C (inverseOfUnit (l i-l j) (dif i j h))*(X-C (l j))
    let e (i : Fin 3) := ∏ j, w i j
    have ev (i j : Fin 3) : (e i).eval (l j)=if i=j then 1 else 0 := by
      unfold e; rw [Polynomial.eval_prod]; split_ifs with h
      · subst j; apply Finset.prod_eq_one; intro t ht; dsimp [w]; split_ifs with h
        · simp
        · rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,
            Polynomial.eval_X,Polynomial.eval_C,mul_comm,inverse_spec]
      · apply Finset.prod_eq_zero (Finset.mem_univ j); simp [w,h]
    refine ⟨∑ i, C (v i)*e i,?_⟩; funext j; simp [Polynomial.eval_finsetSum,ev]

end ThirtySixHecke

open ThirtySixHecke Polynomial in
/-- **Three eleven-adic Hecke eigensystems in weight thirty-six.**
At full level, the cusp forms of weight thirty-six have a Miller basis whose coefficients at
q, q² and q³ form the identity matrix. In this basis the characteristic polynomial of the
Hecke operator at two is X³−139656X²−59208339456X−1467625047588864. At three it is
X³+104875308X²−144593891972573904X−21175292105104984004394432.

On the lattice generated by this basis over the eleven-adic integers, the two operators have
a common basis of eigenvectors. Their three pairs of eigenvalues reduce to (1,3), (3,2) and
(7,7). Each first eigenvalue is the unique lift of the corresponding simple root of the first
polynomial. Polynomials in the operator at two realize every triple of eleven-adic scalars
on these summands, so its integral algebra is a product of three copies of the coefficient ring.

Source: Kenneth Ribet and William Stein, *Lectures on Modular Forms and Hecke Operators* (2017),
[§3.7.5, pp. 29–30](https://wstein.org/books/ribet-stein/main.pdf#page=38).
The text computes the characteristic polynomials by modular images. The integral simultaneous
decomposition at eleven is derived here. -/
public theorem three_eleven_adic_hecke_eigensystems_in_weight_thirty_six :
    letI elevenResiduePrime : Fact (Nat.Prime 11) := ⟨by decide⟩
    let g : ℤ[X] := X^3-139656*X^2-59208339456*X-1467625047588864
    let h : ℤ[X] := X^3+104875308*X^2-144593891972573904*X-21175292105104984004394432
    (∃ e : CuspForm 𝒮ℒ 36 ≃ₗ[ℂ] (Fin 3 → ℂ),
      (∀ f i, e f i=(qExpansion 1 f).coeff (i.val+1)) ∧
      (∀ j, e (forms j)=Pi.single j 1) ∧
      ∀ k j, ModularForm.heckeT 36 (![2,3] k) (forms j) =
        ⇑(∑ i : Fin 3, (matrices k i j:ℂ) • forms i)) ∧
    (matrices 0).charpoly=g ∧ (matrices 1).charpoly=h ∧
    ∃ (l m : Fin 3 → ℤ_[11]) (P : (Matrix (Fin 3) (Fin 3) ℤ_[11])ˣ),
      (∀ i, g.aeval (l i)=0 ∧ PadicInt.toZMod (l i)=![1,3,7] i ∧
        PadicInt.toZMod (m i)=![3,2,7] i ∧
        ∀ x : ℤ_[11], g.aeval x=0 → PadicInt.toZMod x=![1,3,7] i → x=l i) ∧
      P.val*(matrices 0).map (Int.castRingHom ℤ_[11])=Matrix.diagonal l*P.val ∧
      P.val*(matrices 1).map (Int.castRingHom ℤ_[11])=Matrix.diagonal m*P.val ∧
      Function.Surjective (fun f : ℤ_[11][X] => fun i => f.eval (l i)) := by
  obtain ⟨l,m,P,H,H₂,H₃,sur⟩ := diagonalize
  refine ⟨⟨E,fun _ _ => rfl,extract_forms,basis_action⟩,charpolys.1,charpolys.2,l,m,P,?_,H₂,H₃,sur⟩
  intro i; obtain ⟨ha,hb,hc⟩ := H i
  exact ⟨(evals _).1.trans ha,hb,hc,fun x h₁ h₂ => (lifted i).unique
    ⟨(evals x).1 ▸ h₁,h₂⟩ ⟨ha,hb⟩⟩

end MetaMathlibExt
