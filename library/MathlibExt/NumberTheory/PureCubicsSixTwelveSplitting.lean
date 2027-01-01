/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.FieldTheory.KummerExtension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CubicComparison
open Polynomial NumberField Module
open scoped Matrix

section DenominatorDescent
variable {K : Type*} [Field K] [CharZero K]
variable (t g : K) (W : ℚ → ℚ → ℚ → K)
variable (Wdef : ∀ a b c, W a b c = (a : K) + (b : K) * t + (c : K) * g)
variable (intW : ∀ a b c : ℤ, IsIntegral ℤ (W a b c))
variable (m l : ℤ)
variable (Nm : ∀ a b c, Algebra.norm ℚ (W a b c) = a ^ 3 + m * b ^ 3 + l * c ^ 3 - 18 * a * b * c)
variable (nZ : ∀ z : K, IsIntegral ℤ z → ∃ a : ℤ, Algebra.norm ℚ z = a)
variable (small : ∀ u v w q : ℤ, (q = 2 ∨ q = 3) → 0 ≤ u → 0 ≤ v → 0 ≤ w → u < q → v < q → w < q →
  q ^ 3 ∣ u ^ 3 + m * v ^ 3 + l * w ^ 3 - 18 * u * v * w → u = 0 ∧ v = 0 ∧ w = 0)
include intW Nm nZ small Wdef in
private lemma saturated (p : ℕ) (hp : p = 2 ∨ p = 3) (a b c : ℤ)
    (hi : IsIntegral ℤ (W (a / p) (b / p) (c / p))) :
    (p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c := by
  have pos : 0<(p:ℤ) := by rcases hp with rfl | rfl <;> decide
  let A := a % (p:ℤ); let B := b % (p:ℤ); let C := c % (p:ℤ)
  have repr (z : ℤ) : (↑(z%(p:ℤ)):ℚ)/(p:ℚ) = (z:ℚ)/p-(↑(z/(p:ℤ)):ℚ) := by
    have h : (p:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    field_simp; exact_mod_cast (by linear_combination Int.emod_add_mul_ediv z (p:ℤ) :
      z % (p:ℤ) = z-(p:ℤ)*(z/(p:ℤ)))
  have sub : W (A/p) (B/p) (C/p)=W (a/p) (b/p) (c/p)-W (a/(p:ℤ):ℤ) (b/(p:ℤ):ℤ) (c/(p:ℤ):ℤ) := by
    unfold A B C; rw [repr,repr,repr]; simp only [Wdef,Rat.cast_sub]; ring
  have h := hi.sub (intW (a/(p:ℤ)) (b/(p:ℤ)) (c/(p:ℤ))); rw [← sub] at h
  obtain ⟨n,hn⟩ := nZ _ h; rw [Nm] at hn
  have normD : (p:ℤ)^3 ∣ A^3+m*B^3+l*C^3-18*A*B*C := by
    use n; apply Int.cast_injective (α:=ℚ); push_cast
    have hnz : (p:ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    field_simp at hn; linear_combination hn
  have bound (z : ℤ) : 0≤ z%(p:ℤ) ∧ z%(p:ℤ)<p :=
    ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
  obtain ⟨a0,a1⟩ : 0≤A ∧ A<p := bound a
  obtain ⟨b0,b1⟩ : 0≤B ∧ B<p := bound b
  obtain ⟨c0,c1⟩ : 0≤C ∧ C<p := bound c
  obtain ⟨ea,eb,ec⟩ := small A B C p (by rcases hp with rfl|rfl <;> simp) a0 b0 c0 a1 b1 c1 normD
  exact ⟨Int.dvd_of_emod_eq_zero ea, Int.dvd_of_emod_eq_zero eb, Int.dvd_of_emod_eq_zero ec⟩
include intW Wdef small nZ Nm in
private lemma integralCoordinates (denominator : ∀ x : K, IsIntegral ℤ x →
      ∃ a b c : ℤ, x=W (a/18) (b/18) (c/18)) (x : K) : IsIntegral ℤ x ↔ ∃ a b c : ℤ,x=W a b c := by
  constructor
  · intro hx; obtain ⟨a,b,c,rfl⟩ := denominator x hx
    have step (a b c : ℤ) (p d : ℕ) (hp : p=2 ∨ p=3) (hd : 0<d)
        (h : IsIntegral ℤ (W (a/(p*d:ℕ)) (b/(p*d:ℕ)) (c/(p*d:ℕ)))) :
        ∃ u v w : ℤ, W (a/(p*d:ℕ)) (b/(p*d:ℕ)) (c/(p*d:ℕ))=W (u/d) (v/d) (w/d) := by
      have hn : (p:ℚ)≠0 := by rcases hp with rfl | rfl <;> decide
      have hn' : (d:ℚ)≠0 := by positivity
      have e : (d:K)*W (a/(p*d:ℕ)) (b/(p*d:ℕ)) (c/(p*d:ℕ))=W (a/p) (b/p) (c/p) := by
        rw [Wdef,Wdef]; push_cast
        have H : (p:K)≠0 := by exact_mod_cast hn
        have H' : (d:K)≠0 := by exact_mod_cast hn'
        field_simp
      obtain ⟨⟨u,au⟩,⟨v,bv⟩,⟨w,cw⟩⟩ := saturated t g W Wdef intW m l Nm nZ small p hp a b c
        (e ▸ (isIntegral_natCast d).mul h)
      use u,v,w; rw [au,bv,cw]; push_cast; field_simp
    obtain ⟨u,v,w,e⟩ := step a b c 2 9 (Or.inl rfl) (by decide) hx
    rw [show (2*9:ℕ)=18 by decide] at e; push_cast at e; rw [e] at hx ⊢
    obtain ⟨U,V,W',f⟩ := step u v w 3 3 (Or.inr rfl) (by decide) hx
    rw [show (3*3:ℕ)=9 by decide] at f; push_cast at f; rw [f] at hx ⊢
    obtain ⟨A,B,C,j⟩ := step U V W' 3 1 (Or.inr rfl) (by decide) hx
    exact ⟨A,B,C,by simpa using j⟩
  · rintro ⟨a,b,c,rfl⟩; exact intW ..

end DenominatorDescent

section RootOfNumeral

/-- If a numeral `n` at least two is not a cube modulo a prime `p`, then `X ^ 3 - n` is
irreducible over the integers. -/
private lemma irreducible_cube_sub_ofNat (n : ℕ) [n.AtLeastTwo] (p : ℕ) [hp : Fact p.Prime]
    (h : ∀ z : ZMod p, z ^ 3 - ofNat(n) ≠ 0) : Irreducible (X ^ 3 - ofNat(n) : ℤ[X]) := by
  have hC (R : Type) [CommRing R] : (X ^ 3 - ofNat(n) : R[X]) = X ^ 3 - C ofNat(n) := by
    rw [C_ofNat]
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _
    (by rw [hC]; exact monic_X_pow_sub_C _ three_ne_zero)
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
  rw [hC]
  exact irreducible_X_pow_sub_C_of_prime Nat.prime_three fun z hz => h z (sub_eq_zero.mpr hz)

/-- For a numeral `n` at least two, the adjoined root of `X ^ 3 - n` has cube `n`. -/
private lemma root_cube_eq (n : ℕ) [n.AtLeastTwo] :
    AdjoinRoot.root (X ^ 3 - ofNat(n) : ℚ[X]) ^ 3 = ofNat(n) := by
  have h := AdjoinRoot.mk_self (f := (X ^ 3 - ofNat(n) : ℚ[X]))
  rwa [map_sub, map_pow, map_ofNat, AdjoinRoot.mk_X, sub_eq_zero] at h

/-- The basis `1, x, x ^ 2` given by a root `x` of a monic rational polynomial of degree three. -/
private noncomputable def powerBasisThree (f : ℚ[X]) (hf : f.Monic) (hd : f.natDegree = 3) :
    Basis (Fin 3) ℚ (AdjoinRoot f) :=
  (AdjoinRoot.powerBasis' hf).basis.reindex (finCongr hd)

/-- For a monic rational polynomial of degree three, `powerBasisThree` lists the powers of the
adjoined root. -/
private lemma powerBasisThree_apply (f : ℚ[X]) (hf : f.Monic) (hd : f.natDegree = 3) (i : Fin 3) :
    powerBasisThree f hf hd i = AdjoinRoot.root f ^ i.val := by
  rw [powerBasisThree, Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl

/-- If the ring of integers of a field `K` maps to a commutative ring in which the numeral
`n`, at least two, is not a cube, then `n` is not a cube in `K`. -/
private lemma cube_ne_ofNat_of_hom {K A : Type*} [Field K] [CommRing A]
    (f : 𝓞 K →+* A) (n : ℕ) [n.AtLeastTwo] (h : ∀ a : A, a ^ 3 ≠ ofNat(n)) (z : K) :
    z ^ 3 ≠ ofNat(n) := by
  intro hz
  have hi : IsIntegral ℤ z := .of_pow three_pos (by rw [hz]; exact isIntegral_natCast n)
  have e : (⟨z, hi⟩ : 𝓞 K) ^ 3 = ofNat(n) := Subtype.ext hz
  exact h _ ((map_pow f _ 3).symm.trans ((congrArg f e).trans (map_ofNat f n)))

end RootOfNumeral

/-- A number field with rational basis `1, t, t ^ 2`, where `t ^ 3 = 6 * d` for natural numbers
`d` and `e` with `d * e = 6`. The condition `small` says, for `q = 2` and `q = 3`, that `q ^ 3` does
not divide `u ^ 3 + 6 * d * v ^ 3 + 6 * e * w ^ 3 - 18 * u * v * w` for any nonzero triple of
integers `u, v, w` in `[0, q)`. -/
private structure CubicModel (K : Type*) [Field K] [NumberField K] where
  t : K
  d : ℕ
  e : ℕ
  d_mul_e : d * e = 6
  t_cube : t ^ 3 = 6 * d
  pow : Basis (Fin 3) ℚ K
  pow_eq : ∀ i, pow i = t ^ i.val
  small : ∀ u v w q : ℤ, (q = 2 ∨ q = 3) → 0 ≤ u → 0 ≤ v → 0 ≤ w → u < q → v < q → w < q →
    q ^ 3 ∣ u ^ 3 + (6 * d : ℕ) * v ^ 3 + (6 * e : ℕ) * w ^ 3 - 18 * u * v * w →
      u = 0 ∧ v = 0 ∧ w = 0

namespace CubicModel
variable {K : Type*} [Field K] [NumberField K] (D : CubicModel K)

/-- The element `t ^ 2 / d`; it is the third element of the integral basis `1, t, g`. -/
private noncomputable def g : K := D.t ^ 2 / D.d
private lemma d_ne_zero : D.d ≠ 0 := fun h => by simpa [h] using D.d_mul_e
private lemma t_sq : D.t ^ 2 = D.d * D.g := by
  have := D.d_ne_zero; unfold g; field_simp
private lemma t_mul_g : D.t * D.g = 6 := by
  have := D.d_ne_zero; unfold g; field_simp; linear_combination D.t_cube
private lemma g_sq : D.g ^ 2 = D.e * D.t := by
  have hd : (D.d : K) ≠ 0 := by exact_mod_cast D.d_ne_zero
  have h : (D.d : K) * D.e = 6 := by exact_mod_cast D.d_mul_e
  apply mul_left_cancel₀ hd
  linear_combination -D.g * D.t_sq + D.t * D.t_mul_g - D.t * h
private lemma isIntegral_t : IsIntegral ℤ D.t :=
  .of_pow three_pos (by rw [D.t_cube]; exact_mod_cast isIntegral_natCast (6 * D.d))
private lemma isIntegral_g : IsIntegral ℤ D.g :=
  .of_pow two_pos (by rw [D.g_sq]; exact (isIntegral_natCast _).mul D.isIntegral_t)

/-- The element with rational coordinates `a, b, c` in the basis `1, t, g`. -/
private noncomputable def W (a b c : ℚ) : K := (a : K) + b * D.t + c * D.g
/-- The rational basis `1, t, g`. -/
private noncomputable def bas : Basis (Fin 3) ℚ K :=
  D.pow.isUnitSMul (w := ![1, 1, (D.d : ℚ)⁻¹]) fun i => by
    fin_cases i <;> simp [D.d_ne_zero]
private lemma bas_apply (i : Fin 3) : D.bas i = ![1, D.t, D.g] i := by
  rw [bas, Basis.isUnitSMul_apply, D.pow_eq]
  fin_cases i <;> simp [g, Algebra.smul_def, div_eq_inv_mul]
private lemma coord (a b c : ℚ) : D.bas.equivFun (D.W a b c) = ![a, b, c] := by
  rw [← LinearEquiv.eq_symm_apply, Basis.equivFun_symm_apply, Fin.sum_univ_three]
  simp [bas_apply, W, Algebra.smul_def]
private lemma exists_eq_W (x : K) : ∃ a b c : ℚ, x = D.W a b c := by
  let v := D.bas.equivFun x; use v 0, v 1, v 2; apply D.bas.equivFun.injective
  rw [coord]; funext i; fin_cases i <;> rfl
private lemma W_mul_t (a b c : ℚ) : D.W a b c * D.t = D.W (6 * c) a (D.d * b) := by
  unfold W; push_cast; linear_combination (b : K) * D.t_sq + (c : K) * D.t_mul_g
private lemma W_mul_g (a b c : ℚ) : D.W a b c * D.g = D.W (6 * b) (D.e * c) a := by
  unfold W; push_cast; linear_combination (b : K) * D.t_mul_g + (c : K) * D.g_sq
private lemma leftMulMatrix_W (a b c : ℚ) : Algebra.leftMulMatrix D.bas (D.W a b c) =
    !![a, 6 * c, 6 * b; b, a, D.e * c; c, D.d * b, a] := by
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul, bas_apply]
  fin_cases j
  · change D.bas.equivFun (_ * 1) i = _; rw [mul_one, coord]; fin_cases i <;> rfl
  · change D.bas.equivFun (_ * D.t) i = _; rw [W_mul_t, coord]; fin_cases i <;> rfl
  · change D.bas.equivFun (_ * D.g) i = _; rw [W_mul_g, coord]; fin_cases i <;> rfl
private lemma trace_W (a b c : ℚ) : Algebra.trace ℚ K (D.W a b c) = 3 * a := by
  rw [Algebra.trace_eq_matrix_trace D.bas, leftMulMatrix_W, Matrix.trace, Fin.sum_univ_three]
  change a + a + a = _; ring
private lemma norm_W (a b c : ℚ) : Algebra.norm ℚ (D.W a b c) =
    a ^ 3 + (6 * D.d : ℕ) * b ^ 3 + (6 * D.e : ℕ) * c ^ 3 - 18 * a * b * c := by
  have h : (D.d : ℚ) * D.e = 6 := by exact_mod_cast D.d_mul_e
  rw [Algebra.norm_eq_matrix_det D.bas, leftMulMatrix_W, Matrix.det_fin_three]; simp
  linear_combination -a * b * c * h
private lemma exists_int_trace (v : K) (h : IsIntegral ℤ v) : ∃ a : ℤ, Algebra.trace ℚ K v = a :=
  ⟨Algebra.trace ℤ (𝓞 K) (⟨v, h⟩ : 𝓞 K), (Algebra.coe_trace_int (⟨v, h⟩ : 𝓞 K)).symm⟩
private lemma exists_int_norm (v : K) (h : IsIntegral ℤ v) : ∃ a : ℤ, Algebra.norm ℚ v = a :=
  ⟨Algebra.norm ℤ (⟨v, h⟩ : 𝓞 K), (Algebra.coe_norm_int (⟨v, h⟩ : 𝓞 K)).symm⟩
private lemma isIntegral_W (a b c : ℤ) : IsIntegral ℤ (D.W a b c) := by
  unfold W; push_cast
  exact ((isIntegral_intCast a).add ((isIntegral_intCast b).mul D.isIntegral_t)).add
    ((isIntegral_intCast c).mul D.isIntegral_g)
private lemma denominator (x : K) (hx : IsIntegral ℤ x) :
    ∃ a b c : ℤ, x = D.W (a / 18) (b / 18) (c / 18) := by
  obtain ⟨u, v, w, rfl⟩ := D.exists_eq_W x
  obtain ⟨A, ha⟩ := exists_int_trace _ hx
  obtain ⟨C, hc⟩ := exists_int_trace _ (hx.mul D.isIntegral_t)
  obtain ⟨B, hb⟩ := exists_int_trace _ (hx.mul D.isIntegral_g)
  rw [trace_W] at ha; rw [W_mul_t, trace_W] at hc; rw [W_mul_g, trace_W] at hb
  refine ⟨6 * A, B, C, ?_⟩; congr 1 <;> push_cast <;> linarith
private lemma isIntegral_iff (x : K) : IsIntegral ℤ x ↔ ∃ a b c : ℤ, x = D.W a b c :=
  integralCoordinates D.t D.g D.W (fun _ _ _ => rfl) D.isIntegral_W (6 * D.d : ℕ) (6 * D.e : ℕ)
    (by simpa using D.norm_W) exists_int_norm D.small D.denominator x

private noncomputable def tO : 𝓞 K := ⟨D.t, D.isIntegral_t⟩
private noncomputable def gO : 𝓞 K := ⟨D.g, D.isIntegral_g⟩
private lemma tO_sq : D.tO ^ 2 = D.d * D.gO := Subtype.ext D.t_sq
private lemma gO_sq : D.gO ^ 2 = D.e * D.tO := Subtype.ext D.g_sq
private lemma tO_mul_gO : D.tO * D.gO = 6 := Subtype.ext D.t_mul_g
/-- The algebraic integer with integer coordinates `v` in the basis `1, t, g`. -/
private noncomputable def elem : (Fin 3 → ℤ) →ₗ[ℤ] 𝓞 K :=
  Fintype.linearCombination ℤ ![1, D.tO, D.gO]
private lemma elem_eq (v : Fin 3 → ℤ) : D.elem v = (v 0 : 𝓞 K) + v 1 * D.tO + v 2 * D.gO := by
  simp [elem, Fintype.linearCombination_apply, Fin.sum_univ_three]
private lemma coe_elem (v : Fin 3 → ℤ) : (D.elem v : K) = D.W (v 0) (v 1) (v 2) := by
  rw [elem_eq, W]; push_cast; rfl
private lemma elem_bijective : Function.Bijective D.elem := by
  constructor
  · intro x y h
    have e := congrArg (fun z : 𝓞 K => D.bas.equivFun (z : K)) h
    simp only [coe_elem, coord] at e
    have e' (i : Fin 3) : (x i : ℚ) = y i := by have := congrFun e i; fin_cases i <;> exact this
    exact funext fun i => Int.cast_injective (e' i)
  · intro x; obtain ⟨a, b, c, e⟩ := (D.isIntegral_iff x.val).mp x.property
    exact ⟨![a, b, c], Subtype.ext ((D.coe_elem _).trans e.symm)⟩
/-- The integer coordinates of an algebraic integer in the basis `1, t, g`. -/
private noncomputable def co : 𝓞 K ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  (LinearEquiv.ofBijective D.elem D.elem_bijective).symm
private lemma co_elem (v : Fin 3 → ℤ) : D.co (D.elem v) = v :=
  (LinearEquiv.ofBijective D.elem D.elem_bijective).symm_apply_apply v
/-- The integral basis `1, t, g`. -/
private noncomputable def basisZ : Basis (Fin 3) ℤ (𝓞 K) := Basis.ofEquivFun D.co
private lemma basisZ_eq_elem (i : Fin 3) : D.basisZ i = D.elem (Pi.single i 1) := by
  rw [basisZ, Basis.coe_ofEquivFun]; rfl
private lemma basisZ_apply (i : Fin 3) : D.basisZ i = ![1, D.tO, D.gO] i := by
  rw [basisZ_eq_elem, elem_eq]; fin_cases i <;> simp
/-- The coordinates of a product in the basis `1, t, g`, from the coordinates of its factors. -/
private def mult (x y : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![x 0 * y 0 + 6 * (x 1 * y 2 + x 2 * y 1), x 0 * y 1 + x 1 * y 0 + D.e * x 2 * y 2,
    x 0 * y 2 + x 2 * y 0 + D.d * x 1 * y 1]
private lemma elem_mul (x y : Fin 3 → ℤ) : D.elem x * D.elem y = D.elem (D.mult x y) := by
  simp only [elem_eq]; simp [mult]
  linear_combination (x 1 : 𝓞 K) * y 1 * D.tO_sq + (x 2 : 𝓞 K) * y 2 * D.gO_sq +
    ((x 1 : 𝓞 K) * y 2 + x 2 * y 1) * D.tO_mul_gO
private lemma trace_elem (v : Fin 3 → ℤ) : Algebra.trace ℤ (𝓞 K) (D.elem v) = 3 * v 0 := by
  apply Int.cast_injective (α := ℚ); rw [Algebra.coe_trace_int, coe_elem, trace_W]; norm_cast
private lemma norm_elem (v : Fin 3 → ℤ) : Algebra.norm ℤ (D.elem v) =
    v 0 ^ 3 + (6 * D.d : ℕ) * v 1 ^ 3 + (6 * D.e : ℕ) * v 2 ^ 3 - 18 * v 0 * v 1 * v 2 := by
  apply Int.cast_injective (α := ℚ); rw [Algebra.coe_norm_int, coe_elem, norm_W]; push_cast; rfl
include D in
private lemma discr_eq : NumberField.discr K = -972 := by
  rw [← NumberField.discr_eq_discr K D.basisZ, Algebra.discr_def]
  have M : Algebra.traceMatrix ℤ D.basisZ = !![3, 0, 0; 0, 0, 18; 0, 18, 0] := by
    ext i j; rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basisZ_eq_elem,
      basisZ_eq_elem, elem_mul, trace_elem]
    change 3 * ((Pi.single i 1 : Fin 3 → ℤ) 0 * (Pi.single j 1 : Fin 3 → ℤ) 0 +
      6 * ((Pi.single i 1 : Fin 3 → ℤ) 1 * (Pi.single j 1 : Fin 3 → ℤ) 2 +
        (Pi.single i 1 : Fin 3 → ℤ) 2 * (Pi.single j 1 : Fin 3 → ℤ) 1)) = _
    clear D; fin_cases i <;> fin_cases j <;> decide +kernel
  rw [M]; decide +kernel
/-- A natural number `p` divides an algebraic integer of `K` exactly when it divides its three
integer coordinates. -/
private lemma elem_mem_span (p : ℕ) (v : Fin 3 → ℤ) :
    D.elem v ∈ Ideal.span {(p : 𝓞 K)} ↔ ∀ i, (p : ℤ) ∣ v i := by
  have scale (u : Fin 3 → ℤ) : (p : 𝓞 K) * D.elem u = D.elem (fun i => (p : ℤ) * u i) := by
    rw [elem_eq, elem_eq]; push_cast; ring
  rw [Ideal.mem_span_singleton]; constructor
  · rintro ⟨x, e⟩; obtain ⟨u, rfl⟩ := D.elem_bijective.2 x
    rw [scale] at e; exact fun i => ⟨u i, congrFun (D.elem_bijective.1 e) i⟩
  · intro h; choose u hu using h
    exact ⟨D.elem u, by rw [scale]; exact congrArg D.elem (funext hu)⟩

/-- The ring homomorphism from the ring of integers to a commutative ring sending `t` to `r` and
`g` to `q`, for elements `r, q` with `r ^ 2 = d * q`, `q ^ 2 = e * r` and `r * q = 6`. -/
private noncomputable def ev {A : Type*} [CommRing A] (r q : A) (hr : r ^ 2 = D.d * q)
    (hq : q ^ 2 = D.e * r) (hprod : r * q = 6) : 𝓞 K →+* A where
  toFun x := D.co x 0 + D.co x 1 * r + D.co x 2 * q
  map_one' := by
    rw [show (1 : 𝓞 K) = D.elem ![1, 0, 0] by rw [elem_eq]; simp, co_elem]; simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := D.elem_bijective.2 x; obtain ⟨b, rfl⟩ := D.elem_bijective.2 y
    rw [elem_mul, co_elem, co_elem, co_elem]; simp [mult]
    linear_combination -(a 1 : A) * b 1 * hr - (a 2 : A) * b 2 * hq -
      ((a 1 : A) * b 2 + (a 2 : A) * b 1) * hprod
private lemma ev_elem {A : Type*} [CommRing A] (r q : A) (hr hq hprod) (v : Fin 3 → ℤ) :
    D.ev r q hr hq hprod (D.elem v) = v 0 + v 1 * r + v 2 * q := by
  change (D.co (D.elem v) 0 : A) + _ + _ = _; rw [co_elem]
private lemma ev_tO {A : Type*} [CommRing A] (r q : A) (hr hq hprod) :
    D.ev r q hr hq hprod D.tO = r := by
  rw [show D.tO = D.elem ![0, 1, 0] by rw [elem_eq]; simp, ev_elem]; simp

/-- Three distinct cube roots of `6 * d` modulo a natural number `p`, given by integers `root i`,
with an inverse `s` of `d` modulo `p`. The condition `indep` says that `a, b, c` modulo `p` are zero
when `a + b * x + c * (s * x ^ 2)` vanishes at all three roots `x`. -/
private structure SplitPrime (p : ℕ) where
  root : Fin 3 → ℤ
  s : ℕ
  s_mul_d : (s : ZMod p) * D.d = 1
  cube : ∀ i, (root i : ZMod p) ^ 3 = (6 * D.d : ℕ)
  inj : Function.Injective fun i => (root i : ZMod p)
  indep : ∀ a b c : ZMod p, ((a + b * root 0 + c * (s * root 0 ^ 2) = 0 ∧
    a + b * root 1 + c * (s * root 1 ^ 2) = 0) ∧ a + b * root 2 + c * (s * root 2 ^ 2) = 0) →
      a = 0 ∧ b = 0 ∧ c = 0

namespace SplitPrime
variable {D} {p : ℕ} (S : D.SplitPrime p)

private lemma root_cube (i : Fin 3) : (S.root i : ZMod p) ^ 3 = 6 * D.d := by
  simpa using S.cube i
/-- The ring homomorphism from the ring of integers to the integers modulo `p` that sends `t` to
`root i`. -/
private noncomputable def phi (i : Fin 3) : 𝓞 K →+* ZMod p :=
  D.ev (S.root i) (S.s * S.root i ^ 2) (by linear_combination -(S.root i : ZMod p) ^ 2 * S.s_mul_d)
    (by
      have h : (D.d : ZMod p) * D.e = 6 := by
        exact_mod_cast congrArg (Nat.cast (R := ZMod p)) D.d_mul_e
      linear_combination (S.s : ZMod p) ^ 2 * S.root i * S.root_cube i +
        (6 * S.s + D.e) * S.root i * S.s_mul_d - S.s * S.root i * h)
    (by linear_combination (S.s : ZMod p) * S.root_cube i + 6 * S.s_mul_d)
/-- The kernel of the homomorphism `phi i`. -/
private noncomputable def primeI (i : Fin 3) : Ideal (𝓞 K) := RingHom.ker (S.phi i)
private lemma phi_surjective (i : Fin 3) : Function.Surjective (S.phi i) := by
  intro z; obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z; exact ⟨a, map_intCast _ _⟩
private lemma phi_tO_sub (i j : Fin 3) :
    S.phi j (D.tO - (S.root i : 𝓞 K)) = (S.root j : ZMod p) - S.root i := by
  rw [map_sub, map_intCast, phi, ev_tO]
private lemma twoGen (i : Fin 3) :
    S.primeI i = Ideal.span {(p : 𝓞 K), D.tO - (S.root i : 𝓞 K)} := by
  let I := Ideal.span {(p : 𝓞 K), D.tO - (S.root i : 𝓞 K)}
  let f := Ideal.Quotient.mk I
  have hin : I ≤ S.primeI i := by
    apply Ideal.span_le.mpr; rintro x (rfl | rfl)
    · change S.phi i p = 0; rw [map_natCast, ZMod.natCast_self]
    · change S.phi i _ = 0; rw [phi_tO_sub, sub_self]
  have hp : (p : 𝓞 K ⧸ I) = 0 := by
    rw [← map_natCast f]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have cast (z : ℤ) (hz : (z : ZMod p) = 0) : (z : 𝓞 K ⧸ I) = 0 := by
    obtain ⟨j, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz
    push_cast; rw [hp, zero_mul]
  have ht : f D.tO = S.root i := by
    rw [← map_intCast f]; exact Ideal.Quotient.eq.mpr (Ideal.subset_span (by simp))
  have hg : f D.gO = S.s * S.root i ^ 2 := by
    have h := congrArg f D.tO_sq
    rw [map_pow, map_mul, map_natCast, ht] at h
    have h1 := cast (S.s * D.d - 1) (by push_cast; rw [S.s_mul_d, sub_self])
    push_cast at h1
    linear_combination -(S.s : 𝓞 K ⧸ I) * h - f D.gO * h1
  apply le_antisymm _ hin; intro x hx; obtain ⟨v, rfl⟩ := D.elem_bijective.2 x
  change S.phi i (D.elem v) = 0 at hx; rw [phi, ev_elem] at hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp; change f _ = 0
  have h := cast (v 0 + v 1 * S.root i + v 2 * (S.s * S.root i ^ 2)) (by exact_mod_cast hx)
  rw [elem_eq]; simp only [map_add, map_mul, map_intCast, ht, hg]; exact_mod_cast h
private lemma primeI_injective : Function.Injective S.primeI := by
  intro i j eq
  have hm : D.tO - (S.root i : 𝓞 K) ∈ S.primeI i := by
    rw [twoGen]; exact Ideal.subset_span (by simp)
  rw [eq] at hm; change S.phi j _ = 0 at hm; rw [phi_tO_sub, sub_eq_zero] at hm
  exact S.inj hm.symm

variable [Fact p.Prime]
private lemma primeI_isMaximal (i : Fin 3) : (S.primeI i).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (S.phi_surjective i)
private lemma absNorm_primeI (i : Fin 3) : (S.primeI i).absNorm = p := by
  rw [primeI, Ideal.absNorm_eq_natCard, Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (S.phi_surjective i)).toEquiv, Nat.card_eq_fintype_card, ZMod.card]
private lemma prod_primeI : S.primeI 0 * S.primeI 1 * S.primeI 2 = Ideal.span {(p : 𝓞 K)} := by
  have cop {i j : Fin 3} (h : i ≠ j) := Ideal.isCoprime_iff_sup_eq.mpr
    ((S.primeI_isMaximal i).coprime_of_ne (S.primeI_isMaximal j) (S.primeI_injective.ne h))
  rw [Ideal.mul_eq_inf_of_isCoprime (IsCoprime.mul_left (cop (by decide : (0 : Fin 3) ≠ 2))
    (cop (by decide : (1 : Fin 3) ≠ 2))),
    Ideal.mul_eq_inf_of_isCoprime (cop (by decide : (0 : Fin 3) ≠ 1))]
  ext x; obtain ⟨v, rfl⟩ := D.elem_bijective.2 x
  rw [elem_mem_span]
  change ((S.phi 0 (D.elem v) = 0 ∧ S.phi 1 (D.elem v) = 0) ∧ S.phi 2 (D.elem v) = 0) ↔ _
  simp only [phi, ev_elem, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; constructor
  · intro h; obtain ⟨e, f, g⟩ := S.indep _ _ _ h
    intro i; fin_cases i <;> assumption
  · intro h; simp [h]

end SplitPrime

/-- If the norm form `a ^ 3 + 6 * d * b ^ 3 + 6 * e * c ^ 3 - 18 * a * b * c` has only the trivial
zero modulo a prime `q`, then `q` generates a prime ideal of the ring of integers. -/
private lemma inert (q : ℕ) [Fact q.Prime] (test : ∀ a b c : ZMod q,
    a ^ 3 + (6 * D.d : ℕ) * b ^ 3 + (6 * D.e : ℕ) * c ^ 3 - 18 * a * b * c = 0 →
      a = 0 ∧ b = 0 ∧ c = 0) :
    (Ideal.span {(q : 𝓞 K)}).IsPrime := by
  have crit (x : 𝓞 K) : x ∈ Ideal.span {(q : 𝓞 K)} ↔ ((Algebra.norm ℤ x : ℤ) : ZMod q) = 0 := by
    obtain ⟨v, rfl⟩ := D.elem_bijective.2 x
    simp only [norm_elem, elem_mem_span, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at test ⊢
    constructor
    · intro e; simp [e]
    · intro e; obtain ⟨a, b, c⟩ := test _ _ _ e
      intro i; fin_cases i <;> assumption
  refine ⟨fun ht => ?_, fun {x y} h => ?_⟩
  · have h := (crit 1).mp (ht ▸ Submodule.mem_top)
    rw [map_one, Int.cast_one] at h; exact one_ne_zero h
  · have e := (crit _).mp h; rw [map_mul, Int.cast_mul, mul_eq_zero] at e
    exact e.imp (crit _).mpr (crit _).mpr
include D in
private lemma absNorm_span (q : ℕ) : (Ideal.span {(q : 𝓞 K)}).absNorm = q ^ 3 := by
  rw [Ideal.absNorm_span_natCast, Module.finrank_eq_card_basis D.basisZ, Fintype.card_fin]

end CubicModel

namespace Six
private noncomputable def pol (R : Type*) [CommRing R] : R[X] := X^3-6
/-- The cubic field with a generator whose cube is six. -/
public abbrev K := AdjoinRoot (X^3-6 : ℚ[X])
private lemma mon (R : Type*) [CommRing R] [Nontrivial R] : (pol R).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> unfold pol <;> compute_degree!
private lemma deg (R : Type*) [CommRing R] [Nontrivial R] : (pol R).natDegree=3 := by
  unfold pol; compute_degree!
private lemma irr : Irreducible (pol ℤ) :=
  irreducible_cube_sub_ofNat 6 13 (hp := ⟨by decide⟩) (by decide +kernel)
@[expose] public local instance irreducible6 : Fact (Irreducible (X^3-6 : ℚ[X])) := by
  constructor
  simpa [pol] using ((mon ℤ).irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp irr
@[expose] public local instance field6 : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis' (show (X^3-6 : ℚ[X]).Monic by
    apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!)).finite
private noncomputable def t : K := AdjoinRoot.root _
private lemma cube : t^3=6 := root_cube_eq 6
private lemma normTest : ∀ a b c : ZMod 13,
    a ^ 3 + 6 * b ^ 3 + 36 * c ^ 3 - 18 * a * b * c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  decide +kernel
private lemma small (u v w q : ℤ) (hq : q = 2 ∨ q = 3) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (tu : u < q) (tv : v < q) (tw : w < q)
    (h : q ^ 3 ∣ u ^ 3 + 6 * v ^ 3 + 36 * w ^ 3 - 18 * u * v * w) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  rcases hq with rfl | rfl <;> interval_cases u <;> interval_cases v <;> interval_cases w <;>
    norm_num at *
private noncomputable def model : CubicModel K where
  t := t
  d := 1
  e := 6
  d_mul_e := rfl
  t_cube := by rw [cube]; norm_num
  pow := powerBasisThree _ (mon ℚ) (deg ℚ)
  pow_eq := powerBasisThree_apply _ (mon ℚ) (deg ℚ)
  small := small
private def roots : Fin 3 → ℤ := ![3,5,6]
private lemma identities : (1 : ZMod 7) * 1 = 1 ∧ (∀ i, (roots i : ZMod 7) ^ 3 = 6) ∧
    Function.Injective fun i => (roots i : ZMod 7) := by decide +kernel
private lemma splitTest : ∀ a b c : ZMod 7, ((a + b * roots 0 + c * (1 * roots 0 ^ 2) = 0 ∧
    a + b * roots 1 + c * (1 * roots 1 ^ 2) = 0) ∧ a + b * roots 2 + c * (1 * roots 2 ^ 2) = 0) →
      a = 0 ∧ b = 0 ∧ c = 0 := by decide +kernel
private noncomputable def split : model.SplitPrime 7 where
  root := roots
  s := 1
  s_mul_d := identities.1
  cube := identities.2.1
  inj := identities.2.2
  indep := splitTest
private lemma noOther (z : K) : z^3 ≠ 12 :=
  cube_ne_ofNat_of_hom (split.phi 0) 12 (by decide +kernel) z

end Six

namespace Twelve
private noncomputable def pol (R : Type*) [CommRing R] : R[X] := X^3-12
/-- The cubic field with a generator whose cube is twelve. -/
public abbrev K := AdjoinRoot (X^3-12 : ℚ[X])
private lemma mon (R : Type*) [CommRing R] [Nontrivial R] : (pol R).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> unfold pol <;> compute_degree!
private lemma deg (R : Type*) [CommRing R] [Nontrivial R] : (pol R).natDegree=3 := by
  unfold pol; compute_degree!
private lemma irr : Irreducible (pol ℤ) :=
  irreducible_cube_sub_ofNat 12 7 (hp := ⟨by decide⟩) (by decide +kernel)
@[expose] public local instance irreducible12 : Fact (Irreducible (X^3-12 : ℚ[X])) := by
  constructor
  simpa [pol] using ((mon ℤ).irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp irr
@[expose] public local instance field12 : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis' (show (X^3-12 : ℚ[X]).Monic by
    apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!)).finite
private noncomputable def t : K := AdjoinRoot.root _
private lemma cube : t^3=12 := root_cube_eq 12
private lemma normTest : ∀ a b c : ZMod 7,
    a ^ 3 + 12 * b ^ 3 + 18 * c ^ 3 - 18 * a * b * c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  decide +kernel
private lemma small (u v w q : ℤ) (hq : q = 2 ∨ q = 3) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (tu : u < q) (tv : v < q) (tw : w < q)
    (h : q ^ 3 ∣ u ^ 3 + 12 * v ^ 3 + 18 * w ^ 3 - 18 * u * v * w) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  rcases hq with rfl | rfl <;> interval_cases u <;> interval_cases v <;> interval_cases w <;>
    norm_num at *
private noncomputable def model : CubicModel K where
  t := t
  d := 2
  e := 3
  d_mul_e := rfl
  t_cube := by rw [cube]; norm_num
  pow := powerBasisThree _ (mon ℚ) (deg ℚ)
  pow_eq := powerBasisThree_apply _ (mon ℚ) (deg ℚ)
  small := small
private def roots : Fin 3 → ℤ := ![4,10,12]
private lemma identities : (7 : ZMod 13) * 2 = 1 ∧ (∀ i, (roots i : ZMod 13) ^ 3 = 12) ∧
    Function.Injective fun i => (roots i : ZMod 13) := by decide +kernel
private lemma splitTest : ∀ a b c : ZMod 13, ((a + b * roots 0 + c * (7 * roots 0 ^ 2) = 0 ∧
    a + b * roots 1 + c * (7 * roots 1 ^ 2) = 0) ∧ a + b * roots 2 + c * (7 * roots 2 ^ 2) = 0) →
      a = 0 ∧ b = 0 ∧ c = 0 := by decide +kernel
private noncomputable def split : model.SplitPrime 13 where
  root := roots
  s := 7
  s_mul_d := identities.1
  cube := identities.2.1
  inj := identities.2.2
  indep := splitTest
private lemma noOther (z : K) : z^3 ≠ 6 :=
  cube_ne_ofNat_of_hom (split.phi 0) 6 (by decide +kernel) z

end Twelve

attribute [local instance] Six.irreducible6 Six.field6 Twelve.irreducible12 Twelve.field12
open IntermediateField
private lemma realDegree {x y : ℝ} (hx : x ^ 3 = 6) (hy : y ^ 3 = 12) :
    Module.finrank ℚ ℚ⟮x,y⟯=9 := by
  let A := ℚ⟮x⟯
  have h6 : aeval x (Six.pol ℚ)=0 := by
    simp only [Six.pol,map_sub,map_pow,aeval_X,map_ofNat,hx,sub_self]
  have hI : IsIntegral ℚ x := ⟨_,Six.mon _,h6⟩
  have eq := minpoly.eq_of_irreducible_of_monic Six.irreducible6.out h6 (Six.mon _)
  let e : Six.K ≃ₐ[ℚ] A := (AdjoinRoot.algEquivOfEq ℚ _ _ eq).trans (adjoinRootEquivAdjoin ℚ hI)
  have hA : Module.finrank ℚ A=3 := by rw [adjoin.finrank hI,←eq]; exact Six.deg ℚ
  have hy' : Irreducible (X^3-C (12:A)) := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_three
    intro z hz; apply Six.noOther (e.symm z)
    rw [← map_pow,hz,map_ofNat]
  have ae : aeval y (X^3-C (12:A))=0 := by simp only [map_sub,map_pow,aeval_X,map_ofNat,hy,sub_self]
  have mon := monic_X_pow_sub_C (12:A) (by decide : 3≠0)
  have iy : IsIntegral A y := ⟨_,mon,ae⟩
  have topdeg : Module.finrank A A⟮y⟯=3 := by
    rw [adjoin.finrank iy, ← minpoly.eq_of_irreducible_of_monic hy' ae mon,natDegree_X_pow_sub_C]
  rw [←adjoin_simple_adjoin_simple]; change Module.finrank ℚ A⟮y⟯=_
  rw [← Module.finrank_mul_finrank ℚ A A⟮y⟯,hA,topdeg]
private lemma sameField {x y : ℝ} (hx : x ^ 3 = 6) (hy : y ^ 3 = 12) :
    (y/x)^3=2 ∧ (x^2/y)^3=3 ∧ ℚ⟮x,y⟯=ℚ⟮y/x,x^2/y⟯ := by
  have a : x≠0 := by rintro rfl; norm_num at hx
  have b : y≠0 := by rintro rfl; norm_num at hy
  refine ⟨by rw [div_pow,hy,hx]; norm_num,
    by rw [div_pow,hy,show (x^2)^3=(x^3)^2 by ring,hx]; norm_num,?_⟩
  let A := ℚ⟮x,y⟯; let B := ℚ⟮y/x,x^2/y⟯
  have am : x∈A := subset_adjoin _ _ (by simp)
  have bm : y∈A := subset_adjoin _ _ (by simp)
  have cm : y/x∈B := subset_adjoin _ _ (by simp)
  have dm : x^2/y∈B := subset_adjoin _ _ (by simp)
  have xm : x∈B := by
    have eq : y/x*(x^2/y)=x := by field_simp
    exact eq ▸ B.mul_mem cm dm
  have ym : y∈B := by simpa [a] using B.mul_mem cm xm
  apply le_antisymm <;> apply adjoin_le_iff.mpr
  · exact Set.insert_subset xm (Set.singleton_subset_iff.mpr ym)
  · exact Set.insert_subset (A.div_mem bm am)
      (Set.singleton_subset_iff.mpr (A.div_mem (A.pow_mem am 2) bm))

/-- Integral basis, discriminant and the two prime factorizations of a cubic field. -/
public def factorizationProfile (L : Type*) [Field L] [NumberField L] (m d p q : ℕ)
    (r : Fin 3 → ℤ) : Prop :=
  let O := 𝓞 L
  ∃ t g : O, t^3=(m:O) ∧ t^2=(d:O)*g ∧
    (∃ b : Basis (Fin 3) ℤ O, ∀ i, b i=(![1,t,g] : Fin 3 → O) i) ∧
    NumberField.discr L = -972 ∧
    let P := fun i => Ideal.span {(p:O),t-(r i:O)}
    Function.Injective P ∧ (∀ i, (P i).IsMaximal ∧ (P i).absNorm=p) ∧
    P 0*P 1*P 2=Ideal.span {(p:O)} ∧
    (Ideal.span {(q:O)}).IsPrime ∧ (Ideal.span {(q:O)}).absNorm=q^3

/-- The factorization profile of a cubic model with a split prime `p` and a prime `q` modulo which
the norm form has only the trivial zero. -/
private lemma CubicModel.SplitPrime.profile {K : Type*} [Field K] [NumberField K]
    {D : CubicModel K} {p : ℕ} [hp : Fact p.Prime] (S : D.SplitPrime p) (q : ℕ) [hq : Fact q.Prime]
    (test : ∀ a b c : ZMod q, a ^ 3 + (6 * D.d : ℕ) * b ^ 3 + (6 * D.e : ℕ) * c ^ 3 -
      18 * a * b * c = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    factorizationProfile K (6 * D.d) D.d p q S.root := by
  refine ⟨D.tO, D.gO, Subtype.ext (by push_cast; exact D.t_cube), D.tO_sq,
    ⟨D.basisZ, D.basisZ_apply⟩, D.discr_eq, ?_⟩
  simp only [← S.twoGen]
  exact ⟨S.primeI_injective, fun i => ⟨S.primeI_isMaximal i, S.absNorm_primeI i⟩, S.prod_primeI,
    D.inert q test, D.absNorm_span q⟩

namespace Six
private lemma profile : factorizationProfile K 6 1 7 13 roots :=
  split.profile (hp := ⟨by decide⟩) (hq := ⟨by decide⟩) 13 normTest
end Six

namespace Twelve
private lemma profile : factorizationProfile K 12 2 13 7 roots :=
  split.profile (hp := ⟨by decide⟩) (hq := ⟨by decide⟩) 7 normTest
end Twelve

end CubicComparison
open CubicComparison IntermediateField
attribute [local instance] Six.irreducible6 Six.field6 Twelve.irreducible12 Twelve.field12
/-- **Opposite prime splitting in the pure cubics of six and twelve.**
Let x and y be the real cube roots of 6 and 12. The respective integral bases are 1,x,x² and
1,y,y²/2. Both field discriminants are −972. At 7 the first field has three norm-seven primes,
with x reducing to 3, 5 and 6, while 7 stays prime of norm 343 in the second. At 13 the first
field has one prime of norm 2197, while the second has three norm-thirteen primes with y reducing
to 4, 10 and 12. Neither field embeds in the other over the rationals. Their real compositum has
degree nine and is also generated by the real cube roots of 2 and 3.

Source: I. Kiming, [Arithmetic in Pure Cubic Fields after Dedekind, Thm. 1, p. 1 and remark, p. 6](https://web.math.ku.dk/~kiming/algnum/pure_cubic_fields.pdf#page=6)
(not read; unverified). The remark identifies two different fields with equal discriminant.
The prime ideals and the compositum calculation are deductions here. -/
public theorem opposite_prime_splitting_in_the_pure_cubics_of_six_and_twelve :
    factorizationProfile Six.K 6 1 7 13 ![3,5,6] ∧
    factorizationProfile Twelve.K 12 2 13 7 ![4,10,12] ∧
    IsEmpty (Six.K →ₐ[ℚ] Twelve.K) ∧ IsEmpty (Twelve.K →ₐ[ℚ] Six.K) ∧
    (∃ x y : ℝ, x^3=6 ∧ y^3=12) ∧
    ∀ x y : ℝ, x^3=6 → y^3=12 →
      Module.finrank ℚ ℚ⟮x,y⟯=9 ∧ (y/x)^3=2 ∧ (x^2/y)^3=3 ∧ ℚ⟮x,y⟯=ℚ⟮y/x,x^2/y⟯ := by
  refine ⟨Six.profile,Twelve.profile,⟨fun f => Twelve.noOther (f Six.t) ?_⟩,
    ⟨fun f => Six.noOther (f Twelve.t) ?_⟩,?_,fun _ _ h j => ⟨realDegree h j,sameField h j⟩⟩
  · rw [← map_pow,Six.cube,map_ofNat]
  · rw [← map_pow,Twelve.cube,map_ofNat]
  · exact ⟨_,_,Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ)≤6) (by decide : 3≠0),
      Real.rpow_inv_natCast_pow (by norm_num : (0:ℝ)≤12) (by decide : 3≠0)⟩
end MetaMathlibExt
