/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

/-! # The ramified five-and-seven unit lattice of a pure cubic field -/

namespace MetaMathlibExt
open NumberField Ideal FractionalIdeal
open scoped nonZeroDivisors Pointwise
private abbrev triple {R : Type*} [CommRing R] (p x y : R) :=
  Ideal.span { p, x, y }

private lemma cube {R : Type*} [CommRing R] (p q x y A B : R) (XX : x * x = p * y)
    (YY : y * y = q * x) (XY : x * y = p * q) (bez : A * p ^ 2 + B * q ^ 2 = 1) :
    (triple p x y) ^ 3 = Ideal.span { p } := by
  let I := triple p x y
  have P : p ∈ I := subset_span (by simp); have Y : y ∈ I := subset_span (by simp)
  apply le_antisymm
  · rw [show (3 : ℕ) = 1 + 1 + 1 by decide, pow_succ, pow_succ, pow_one];
    simp only [triple, span_mul_span, span_le, Set.subset_def];
    rintro w ⟨l, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    change a = p ∨ a = x ∨ a = y at ha; change b = p ∨ b = x ∨ b = y at hb;
    change c = p ∨ c = x ∨ c = y at hc
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
            rcases hc with hc | hc | hc <;>
          rw [ha, hb, hc] <;>
        apply mem_span_singleton.mpr <;>
      dsimp only
    all_goals
      first
      | exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
      | exact dvd_mul_left ..
      | exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
      | rw [XX]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
      | rw [XY]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
      | rw [mul_comm y x, XY]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
      | rw [YY, mul_assoc, XX]; use q * y; ring
      | rw [YY, mul_assoc, XY]; use q * q; ring
  · apply span_le.mpr; rintro _ ⟨⟩; have H : p ^ 3 ∈ I ^ 3 := Ideal.pow_mem_pow P 3;
    have V : y ^ 3 ∈ I ^ 3 := Ideal.pow_mem_pow Y 3
    have Y₃ : y ^ 3 = p * q ^ 2 := by linear_combination y * YY + q * XY
    rw [Y₃] at V; change p ∈ I ^ 3;
    rw [show p = A * p ^ 3 + B * (p * q ^ 2) by linear_combination -p * bez];
    exact (I ^ 3).add_mem ((I ^ 3).mul_mem_left A H) ((I ^ 3).mul_mem_left B V)

private lemma swapIdeal {R : Type*} [CommRing R] (p x y : R) : triple p x y = triple p y x :=
  by unfold triple; congr 1; ext; simp; tauto

private lemma switchIdeal {R : Type*} [CommRing R] (p q x y : R) (XX : x * x = p * y)
    (XY : x * y = p * q) :
    triple p x y * Ideal.span { x } = Ideal.span { p } * triple q x y := by
  rw [triple, triple, span_mul_span, span_mul_span]; congr 1; ext w;
  simp [XX, XY, mul_comm y x]; aesop

private lemma normFormula {R : Type*} [CommRing R] (b : Module.Basis (Fin 3) ℤ R) (x y : R)
    (b₀ : b 0 = 1) (b₁ : b 1 = x) (b₂ : b 2 = y) (XX : x * x = 5 * y) (XY : x * y = 35)
    (YY : y * y = 7 * x) (z : R) :
    let a := b.repr z 0;
    let c := b.repr z 1;
    let d := b.repr z 2
    Algebra.norm ℤ z = a ^ 3 + 175 * c ^ 3 + 245 * d ^ 3 - 105 * a * c * d := by
  intro a c d;
  have Z : z = a • 1 + c • x + d • y := by
    conv_lhs => rw [← b.sum_repr z]
    rw [Fin.sum_univ_three, b₀, b₁, b₂]
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![a, 35 * d, 35 * c; c, a, 7 * d; d, 5 * c, a]
  have V (j : Fin 3) : z * b j = ∑ i, M i j • b i := by
    rw [Z, Fin.sum_univ_three];
    fin_cases j <;>
        simp only [M, zsmul_eq_mul, mul_one, Fin.zero_eta, Fin.isValue, Fin.mk_one,
          Fin.reduceFinMk, b₀, b₁, b₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_mul,
          Int.cast_ofNat] <;>
      first
      |
        solve
        | ring
        | linear_combination (c : R) * XX + (d : R) * XY
        | linear_combination (c : R) * XY + (d : R) * YY
  have E : Algebra.leftMulMatrix b z = M := by
    apply Matrix.ext; intro i j;
    rw [Algebra.leftMulMatrix_eq_repr_mul, V];
    simp only [map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul];
    simp
  rw [Algebra.norm_eq_matrix_det b, E]; rw [Matrix.det_fin_three];
  simp [M, Matrix.cons_val_fin_one]; ring

section Cubic
variable {K : Type*} [Field K] [NumberField K] (t v : 𝓞 K)
    (b : Module.Basis (Fin 3) ℤ (𝓞 K)) (B : ∀ i, b i = ![1, t, v] i)
variable (T : t ^ 3 = 175) (V : t * t = 5 * v)
include T V in
private lemma tv : t * v = 35 := by
  apply mul_left_cancel₀ (by norm_num : (5 : 𝓞 K) ≠ 0);
  linear_combination T - t * V

include T V in
private lemma vv : v * v = 7 * t := by
  apply mul_left_cancel₀ (by norm_num : (5 : 𝓞 K) ≠ 0);
  linear_combination t * (tv t v T V) - v * V

private abbrev P :=
  triple 5 t v

private abbrev Q :=
  triple 7 t v

include T V in
private lemma cubes : P t v ^ 3 = Ideal.span { 5 } ∧ Q t v ^ 3 = Ideal.span { 7 } := by
  have H := tv t v T V; have J := vv t v T V; constructor
  · exact cube 5 7 t v 2 (-1) V J (by norm_num; exact H) (by norm_num)
  · rw [Q, swapIdeal];
    exact cube 7 5 v t (-1) 2 J V (by rw [mul_comm v t, H]; norm_num) (by norm_num)

include b T V in
private lemma normsPQ : Ideal.absNorm (P t v) = 5 ∧ Ideal.absNorm (Q t v) = 7 := by
  have d : Module.finrank ℤ (𝓞 K) = 3 := by rw [Module.finrank_eq_card_basis b]; rfl
  obtain ⟨A, B⟩ := cubes t v T V
  constructor
  · apply Nat.pow_left_injective (by decide : 3 ≠ 0); dsimp only;
    rw [← map_pow, A, show (5 : 𝓞 K) = ((5 : ℕ) : 𝓞 K) by rfl, Ideal.absNorm_span_natCast, d]
  · apply Nat.pow_left_injective (by decide : 3 ≠ 0); dsimp only;
    rw [← map_pow, B, show (7 : 𝓞 K) = ((7 : ℕ) : 𝓞 K) by rfl, Ideal.absNorm_span_natCast, d]

include B T V in
private lemma obstruction : ¬(P t v).IsPrincipal := by
  rintro ⟨z, Z⟩; change P t v = Ideal.span { z } at Z; have N := (normsPQ t v b T V).1;
  rw [Z, Ideal.absNorm_span_singleton] at N
  have F := normFormula b t v (B 0) (B 1) (B 2) V (tv t v T V) (vv t v T V) z
  have NN : Algebra.norm ℤ z = 5 ∨ Algebra.norm ℤ z = -5 :=
    Int.natAbs_eq_natAbs_iff.mp (show _ = (5 : ℤ).natAbs from N)
  rcases NN with N | N <;> rw [F] at N <;> have W := congrArg (Int.castRingHom (ZMod 7)) N <;>
    simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_mul,
      Int.cast_ofNat, Int.cast_neg, show (175 : ZMod 7) = 0 by decide,
      show (245 : ZMod 7) = 0 by decide, show (105 : ZMod 7) = 0 by decide, zero_mul,
      add_zero, sub_zero] at W
  · exact (by decide : ∀ x : ZMod 7, x ^ 3 ≠ 5) _ W
  · exact (by decide : ∀ x : ZMod 7, x ^ 3 ≠ -5) _ W

private abbrev FI :=
  FractionalIdeal (𝓞 K)⁰ K

private abbrev spn :=
  FractionalIdeal.spanSingleton (𝓞 K)⁰ (P := K)

private lemma principalTriv (g : Kˣ) : ClassGroup.mk K (toPrincipalIdeal (𝓞 K) K g) = 1 := by
  apply ClassGroup.mk_eq_one_iff.mpr; apply (FractionalIdeal.isPrincipal_iff _).mpr;
  exact ⟨g.val, coe_toPrincipalIdeal g⟩

private lemma equalSpan (x y : Kˣ) :
    (spn (K := K)) (x : K) = spn (y : K) ↔ ∃! u : (𝓞 K)ˣ, (u : 𝓞 K) * (x : K) = (y : K) := by
  rw [FractionalIdeal.spanSingleton_eq_spanSingleton]; constructor
  · rintro ⟨u, U⟩; use u; constructor
    · exact U
    · intro v V; apply Units.ext; apply RingOfIntegers.ext; apply mul_right_cancel₀ x.ne_zero;
      exact V.trans U.symm
  · rintro ⟨u, U, _⟩;
    exact
      ⟨u, U⟩
        -- The two explicit fractional-ideal products are normalized in the unit group.

set_option maxHeartbeats 1100000 in
-- Normalize the two explicit fractional-ideal products in the unit group.
include B in
/-- **The ramified five-and-seven unit lattice in the pure cubic field of radicand 175.**

Write $t^3=175$ and use the integral basis $1,t,t^2/5$. The primes above five and seven
have the same ideal class, of exact order three. Their fractional product with exponents
$a,b$ is principal precisely when $3$ divides $a+b$. In that case all its generators are
$5^{(a+b)/3}(t/5)^b$ times an integral unit, and the unit is unique. The two independent
valuation vectors are $(3,0)$ and $(-1,1)$; they generate an index-three sublattice.

Source: Keith Conrad, [*Totally Ramified Primes and Eisenstein Polynomials*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/totram.pdf#page=9),
Theorem 4.1 and Example 4.4, pp. 8–9 (integral basis and ramification). The lattice and all
its generators are derived here. -/
public theorem ramified_five_seven_s_unit_lattice (T : t ^ 3 = 175) (V : t * t = 5 * v) :
    let I := Ideal.span ({ 5, t, v } : Set (𝓞 K));
    let J := Ideal.span ({ 7, t, v } : Set (𝓞 K))
    let i : FractionalIdeal (𝓞 K)⁰ K := I;
    let j : FractionalIdeal (𝓞 K)⁰ K := J
    let pr := FractionalIdeal.spanSingleton (𝓞 K)⁰ (P := K)
    I.IsPrime ∧
      J.IsPrime ∧
        I ^ 3 = Ideal.span { 5 } ∧
          J ^ 3 = Ideal.span { 7 } ∧
            (∃ (hI : I ∈ (Ideal (𝓞 K))⁰) (hJ : J ∈ (Ideal (𝓞 K))⁰),
                ClassGroup.mk0 ⟨I, hI⟩ = ClassGroup.mk0 ⟨J, hJ⟩ ∧
                  orderOf (ClassGroup.mk0 ⟨I, hI⟩) = 3) ∧
              (Function.Injective (fun z : ℤ × ℤ ↦ i ^ z.1 * j ^ z.2)) ∧
                ∀ a b : ℤ,
                  ((∃ x : Kˣ, pr x = i ^ a * j ^ b) ↔ 3 ∣ a + b) ∧
                    ∀ x : Kˣ,
                      pr x = i ^ a * j ^ b ↔
                        3 ∣ a + b ∧
                          ∃! w : (𝓞 K)ˣ,
                            (w : 𝓞 K) * (5 : K) ^ ((a + b) / 3) * ((t : K) / 5) ^ b =
                              (x : K) := by
  classical
  let i : FI (K := K) := P t v; let j : FI (K := K) := Q t v
  obtain ⟨N, M⟩ := normsPQ t v b T V; obtain ⟨C, D⟩ := cubes t v T V
  have I :=
    Ideal.isPrime_of_irreducible_absNorm (I := P t v) (N ▸ (by decide : Irreducible (5 : ℕ)))
  have J :=
    Ideal.isPrime_of_irreducible_absNorm (I := Q t v) (M ▸ (by decide : Irreducible (7 : ℕ)))
  have PN : P t v ≠ ⊥ := by intro H; have Z := Ideal.absNorm_eq_zero_iff.mpr H; omega
  have QN : Q t v ≠ ⊥ := by intro H; have Z := Ideal.absNorm_eq_zero_iff.mpr H; omega
  let p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨_, I, PN⟩;
  let q : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨_, J, QN⟩
  have ne : p ≠ q := by
    intro E;
    have :=
      congrArg (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal) E;
    change Ideal.absNorm (P t v) = Ideal.absNorm (Q t v) at this; omega
  have hP := mem_nonZeroDivisors_of_ne_zero PN; have hQ := mem_nonZeroDivisors_of_ne_zero QN
  let A : (FI (K := K))ˣ := FractionalIdeal.mk0 K ⟨P t v, hP⟩;
  let E : (FI (K := K))ˣ := FractionalIdeal.mk0 K ⟨Q t v, hQ⟩
  let f := toPrincipalIdeal (𝓞 K) K; let five : Kˣ := Units.mk0 5 (by norm_num);
  let θ : Kˣ :=
    Units.mk0 (t : K)
      (by intro H; have h : t = 0 := RingOfIntegers.ext H; rw [h] at T; norm_num at T)
  have hA : (A : FI (K := K)) = i := FractionalIdeal.coe_mk0 K _;
  have hE : (E : FI (K := K)) = j := FractionalIdeal.coe_mk0 K _
  have U : A ^ 3 = f five := by
    apply Units.ext
    change (A.val) ^ 3 = (toPrincipalIdeal (𝓞 K) K five).val
    rw [hA, coe_toPrincipalIdeal]
    change (↑(P t v) : FI (K := K)) ^ 3 = (spn (K := K)) 5;
    rw [← coeIdeal_pow, C, coeIdeal_span_singleton, map_ofNat]
  have L : A * f θ = f five * E := by
    apply Units.ext
    change
      A.val * (toPrincipalIdeal (𝓞 K) K θ).val = (toPrincipalIdeal (𝓞 K) K five).val * E.val
    rw [hA, hE, coe_toPrincipalIdeal, coe_toPrincipalIdeal]
    change (↑(P t v) : FI (K := K)) * spn (t : K) = spn (5 : K) * (↑(Q t v) : FI (K := K));
    rw [show spn (t : K) = (↑(Ideal.span { t }) : FI (K := K)) from
        (coeIdeal_span_singleton _).symm,
      show (spn (K := K)) (5 : K) = (↑(Ideal.span {(5 : 𝓞 K)}) : FI (K := K)) by
        rw [coeIdeal_span_singleton, show algebraMap (𝓞 K) K 5 = 5 from map_ofNat _ _],
      ← coeIdeal_mul, ← coeIdeal_mul, switchIdeal 5 7 t v V (by norm_num; exact tv t v T V)]
  let g := θ / five;
  have R : E = A * f g := by
    dsimp only [g];
    rw [map_div, ← mul_div_assoc, eq_div_iff_mul_eq', mul_comm E]; exact L.symm
  have CA := congrArg (ClassGroup.mk K) U; rw [map_pow, principalTriv] at CA
  have CE := congrArg (ClassGroup.mk K) R; rw [map_mul, principalTriv, mul_one] at CE
  have Ord : orderOf (ClassGroup.mk K A) = 3 := by
    apply orderOf_eq_prime CA;
    rw [show ClassGroup.mk K A = ClassGroup.mk0 ⟨P t v, hP⟩ from ClassGroup.mk_mk0 ..];
    intro H; exact obstruction t v b B T V ((ClassGroup.mk0_eq_one_iff hP).mp H)
  have mono : Function.Injective (fun z : ℤ × ℤ ↦ i ^ z.1 * j ^ z.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ H
    have key (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
      congrArg (FractionalIdeal.count K w) H
    have cp (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (u v : ℤ) :
      FractionalIdeal.count K w (i ^ u * j ^ v) =
        u * FractionalIdeal.count K w i + v * FractionalIdeal.count K w j := by
      rw [FractionalIdeal.count_mul K w
          (zpow_ne_zero _ (show i ≠ 0 from coeIdeal_ne_zero.mpr PN))
          (zpow_ne_zero _ (show j ≠ 0 from coeIdeal_ne_zero.mpr QN)),
        FractionalIdeal.count_zpow, FractionalIdeal.count_zpow]
    have h₁ := key p; have h₂ := key q;
    change
      FractionalIdeal.count K p (i ^ a * j ^ b) =
        FractionalIdeal.count K p (i ^ c * j ^ d) at h₁;
    change
      FractionalIdeal.count K q (i ^ a * j ^ b) =
        FractionalIdeal.count K q (i ^ c * j ^ d) at h₂
    simp only [cp, show FractionalIdeal.count K p i = 1 from FractionalIdeal.count_self K p,
      show FractionalIdeal.count K p j = 0 from
          FractionalIdeal.count_maximal_coprime K p ne.symm,
      mul_one, mul_zero, add_zero] at h₁
    simp only [cp, show FractionalIdeal.count K q j = 1 from FractionalIdeal.count_self K q,
      show FractionalIdeal.count K q i = 0 from FractionalIdeal.count_maximal_coprime K q ne,
      mul_one, mul_zero, zero_add] at h₂;
    exact Prod.ext h₁ h₂
  have COP : ClassGroup.mk K A = ClassGroup.mk0 ⟨P t v, hP⟩ := ClassGroup.mk_mk0 ..;
  have COQ : ClassGroup.mk K E = ClassGroup.mk0 ⟨Q t v, hQ⟩ := ClassGroup.mk_mk0 ..
  refine ⟨I, J, C, D, ⟨hP, hQ, COP.symm.trans (CE.symm.trans COQ), COP ▸ Ord⟩, mono, ?_⟩;
  intro a b
  have cv (x : Kˣ) : spn (x : K) = i ^ a * j ^ b ↔ f x = A ^ a * E ^ b := by
    rw [Units.ext_iff];
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, hA, hE, f, coe_toPrincipalIdeal]
  have nec {x : Kˣ} (X : f x = A ^ a * E ^ b) : (3 : ℤ) ∣ a + b := by
    have H := congrArg (ClassGroup.mk K) X;
    rw [principalTriv, map_mul, map_zpow, map_zpow, CE, ← zpow_add] at H;
    have D := orderOf_dvd_iff_zpow_eq_one.mpr H.symm; simpa [Ord] using D
  let y := five ^ ((a + b) / 3) * g ^ b;
  have gen (h : (3 : ℤ) ∣ a + b) : f y = A ^ a * E ^ b := by
    dsimp only [y];
    rw [map_mul, map_zpow, map_zpow, ← U, R, mul_zpow, ← zpow_natCast, ← zpow_mul, ←
      mul_assoc, ← zpow_add];
    congr 2; have := Int.ediv_mul_cancel h; omega
  refine ⟨⟨fun ⟨x, X⟩ ↦ nec ((cv x).mp X), fun H ↦ ⟨y, (cv y).mpr (gen H)⟩⟩, ?_⟩; intro x
  have val : (y : K) = 5 ^ ((a + b) / 3) * ((t : K) / 5) ^ b := by simp [y, g, θ, five]
  constructor
  · intro X; have h := nec ((cv x).mp X); refine ⟨h, ?_⟩;
    have E := ((equalSpan y x).mp (((cv y).mpr (gen h)).trans X.symm));
    simpa only [val, mul_assoc] using E
  · rintro ⟨h, H⟩;
    have E : spn (y : K) = spn (x : K) :=
      (equalSpan y x).mpr (by simpa only [val, mul_assoc] using H);
    exact E.symm.trans ((cv y).mpr (gen h))

end Cubic
end MetaMathlibExt
