/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Conductor
import Mathlib.Tactic

/-! # The quartic order of discriminant 14400 -/

namespace MetaMathlibExt
open QuadraticAlgebra Algebra Ideal
private abbrev A :=
  QuadraticAlgebra ℤ 3 0

private abbrev F :=
  QuadraticAlgebra ℚ (↑(3 : ℤ)) (↑(0 : ℤ))

private abbrev O :=
  QuadraticAlgebra A (-2) omega

private abbrev K :=
  QuadraticAlgebra F (-2) omega

private abbrev α : O :=
  omega

private abbrev β : O :=
  algebraMap A O omega

private noncomputable abbrev ι :=
  algebraMap A F

private noncomputable def liftZ : O →+* K
    where
  toFun x := ⟨ι x.re, ι x.im⟩
  map_zero' := by ext <;> simp [ι]
  map_one' := by ext <;> simp [ι]
  map_add' x y := by ext <;> simp [ι]
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp [re_mul, im_mul, ι, map_ofNat]

private lemma Ibase (x : F) : IsIntegral ℤ x ↔ ∃ b : A, ι b = x := by
  have d : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (3 : ℤ) 0) := by
    rw [show QuadraticAlgebra.discr (3 : ℤ) 0 = 4 * 3 by
        norm_num [QuadraticAlgebra.discr_def]];
    apply Int.isFundamentalDiscr_four_mul.mpr;
    exact ⟨(Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree, Or.inr rfl⟩
  let _ := QuadraticAlgebra.Int.isIntegralClosure_iff.mpr d
  exact IsIntegralClosure.isIntegral_iff

private lemma integralLift (x : O) : IsIntegral ℤ (liftZ x) := by
  let _ : Module.Finite ℤ O := Module.Finite.trans A O
  exact (IsIntegral.of_finite ℤ x).map liftZ.toIntAlgHom

private lemma betaSq : (omega : F) ^ 2 = 3 := by
  apply QuadraticAlgebra.ext <;> norm_num [pow_two, re_mul, im_mul]

private lemma fiveSat {y : F} (v b : A) (V : ι v = 5 * y) (B : ι b = 5 * y ^ 2) :
    ∃ c : A, ι c = y := by
  have inj := FaithfulSMul.algebraMap_injective A F
  have Z : v * v = 5 * b := inj (by rw [map_mul, map_mul, V, B, map_ofNat]; ring)
  have C := congrArg QuadraticAlgebra.re Z; have D := congrArg QuadraticAlgebra.im Z
  change v.re * v.re + 3 * v.im * v.im = 5 * b.re + 3 * 0 * b.im at C
  change v.re * v.im + v.im * v.re + 0 * v.im * v.im = 5 * b.im + 0 * b.re + 0 * 0 * b.im at D
  let ρ := Int.castRingHom (ZMod 5); have C' := congrArg ρ C; have D' := congrArg ρ D
  simp only [map_mul, map_add, map_ofNat, zero_mul, mul_zero, add_zero,
    show (5 : ZMod 5) = 0 by decide] at C' D'
  have rule : ∀ x z : ZMod 5, x * x + 3 * z * z = 0 → x * z + z * x = 0 → x = 0 ∧ z = 0 := by
    decide
  obtain ⟨vr, vi⟩ := rule _ _ C' D';
  obtain ⟨u, U⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v.re 5).mp vr;
  obtain ⟨w, W⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v.im 5).mp vi
  have e : v = 5 * (⟨u, w⟩ : A) := by
    apply QuadraticAlgebra.ext <;> simp [re_mul, im_mul, U, W]
  use ⟨u, w⟩; rw [e, map_mul, map_ofNat] at V; apply QuadraticAlgebra.ext
  · have T := congrArg QuadraticAlgebra.re V; simpa [ι, re_mul] using T
  · have T := congrArg QuadraticAlgebra.im V; simpa [ι, im_mul] using T

private lemma integralCriterion (z : K) : IsIntegral ℤ z ↔ ∃ b : O, liftZ b = z := by
  refine ⟨fun H ↦ ?_, fun ⟨b, B⟩ ↦ B ▸ integralLift b⟩
  let tr (x : K) := QuadraticAlgebra.trace x
  have it {x : K} (h : IsIntegral ℤ x) : IsIntegral ℤ (tr x) := by
    apply IsIntegral.tower_bot (A := F) QuadraticAlgebra.algebraMap_injective
    rw [QuadraticAlgebra.algebraMap_trace_eq_add_star];
    exact h.add (QuadraticAlgebra.isIntegral_star_iff.mpr h)
  have ino : IsIntegral ℤ (QuadraticAlgebra.norm z) := by
    apply IsIntegral.tower_bot (A := F) QuadraticAlgebra.algebraMap_injective;
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star];
    exact H.mul (QuadraticAlgebra.isIntegral_star_iff.mpr H)
  have ha : IsIntegral ℤ (omega : K) := integralLift α
  have hb : IsIntegral ℤ (omega : F) := (Ibase _).mpr ⟨omega, rfl⟩
  have w : 5 * z.im = (omega : F) * tr z - 2 * tr ((omega : K) * z) := by
    change
      _ =
        omega * (2 * z.re + omega * z.im) -
          2 * (2 * ((omega * z : K).re) + omega * ((omega * z : K).im));
    simp only [re_mul, im_mul, re_omega, im_omega, one_mul, zero_mul, zero_add, mul_add];
    linear_combination z.im * betaSq
  have sq : 5 * z.im ^ 2 = 4 * QuadraticAlgebra.norm z - (tr z) ^ 2 := by
    rw [QuadraticAlgebra.norm_def]; change _ = 4 * _ - (2 * z.re + omega * z.im) ^ 2
    linear_combination (z.im) ^ 2 * betaSq
  have iw : IsIntegral ℤ (5 * z.im) := by
    rw [w];
    exact
      (hb.mul (it H)).sub
        ((by simpa using (isIntegral_intCast (R := ℤ) (B := F) 2) : IsIntegral ℤ (2 : F)).mul
          (it (ha.mul H)))
  have iq : IsIntegral ℤ (5 * z.im ^ 2) := by
    rw [sq];
    exact
      ((by simpa using (isIntegral_intCast (R := ℤ) (B := F) 4) : IsIntegral ℤ (4 : F)).mul
            ino).sub
        ((it H).pow 2)
  obtain ⟨v, V⟩ := (Ibase _).mp iw; obtain ⟨b, B⟩ := (Ibase _).mp iq
  obtain ⟨c, C⟩ := fiveSat v b V B
  have hir : IsIntegral ℤ (algebraMap F K (z.re)) := by
    have E : algebraMap F K z.re = z - liftZ (⟨0, c⟩ : O) := by
      apply QuadraticAlgebra.ext <;> simp [liftZ, C]
    rw [E]; exact H.sub (integralLift _)
  obtain ⟨d, D⟩ := (Ibase _).mp (hir.tower_bot QuadraticAlgebra.algebraMap_injective)
  exact ⟨⟨d, c⟩, QuadraticAlgebra.ext D C⟩

private abbrev S :=
  Algebra.adjoin ℤ { α }

private lemma alphaData : α ^ 2 = β * α - 2 ∧ α ^ 3 = α - 2 * β ∧ α ^ 4 + α ^ 2 + 4 = 0 := by
  decide +kernel

private def coord (v : Fin 4 → ℤ) : O :=
  ⟨⟨v 0 - 2 * v 2, v 3⟩, ⟨v 1, v 2⟩⟩

private def params (x : O) : Fin 4 → ℤ :=
  ![x.re.re + 2 * x.im.im, x.im.re, x.im.im, x.re.im]

private lemma expansion (a b c d : ℤ) : coord ![a, b, c, d] = a + b * α + c * α ^ 2 + d * β :=
  by ext <;> simp [coord, α, β, pow_two, re_mul, im_mul]; ring

private lemma params_inv (x : O) : coord (params x) = x := by ext <;> simp [coord, params]

private lemma inv_params (v : Fin 4 → ℤ) : params (coord v) = v := by
  ext i;
  fin_cases i <;> simp [params, coord]

private noncomputable def B4 : Module.Basis (Fin 4) ℤ O :=
  Module.Basis.ofEquivFun
    ({ toFun := params, invFun := coord, left_inv := params_inv, right_inv := inv_params,
          map_add' := by intro x y; ext k; fin_cases k <;> simp [params]; ring } :
        O ≃+ (Fin 4 → ℤ)).toIntLinearEquiv

private lemma memS (x : O) : x ∈ S ↔ (2 : ℤ) ∣ x.re.im := by
  constructor
  · intro H;
    induction H using Algebra.adjoin_induction with
    | mem x h => obtain rfl := Set.mem_singleton_iff.mp h; exact dvd_zero _
    | algebraMap r => change 2 ∣ ((r : O).re.im); simp
    | add a b _ _ ha hb => exact dvd_add ha hb
    | mul a b _ _ ha
      hb =>
      change 2 ∣ (a.re * b.re + (-2 : A) * a.im * b.im).im
      simp only [im_add, im_mul, re_mul, im_neg, re_neg, im_ofNat, re_ofNat, zero_mul,
        add_zero];
      obtain ⟨u, U⟩ := ha; obtain ⟨v, V⟩ := hb; rw [U, V];
      use a.re.re * v + u * b.re.re - a.im.re * b.im.im - a.im.im * b.im.re; ring
  · rintro ⟨d, D⟩; have H : α ∈ S := Algebra.subset_adjoin (Set.mem_singleton _);
    have T : 2 * β ∈ S := by
      rw [show 2 * β = α - α ^ 3 by linear_combination alphaData.2.1];
      exact S.sub_mem H (S.pow_mem H _)
    have R :
      x =
        (↑(x.re.re + 2 * x.im.im) : O) + (x.im.re : O) * α + (x.im.im : O) * α ^ 2 +
          (d : O) * (2 * β) := by
      have E := expansion (x.re.re + 2 * x.im.im) x.im.re x.im.im x.re.im
      change coord (params x) = _ at E; rw [params_inv, D, Int.cast_mul, Int.cast_ofNat] at E;
      convert E using 1; ring
    rw [R];
    exact
      S.add_mem
        (S.add_mem (S.add_mem (S.algebraMap_mem _) (S.mul_mem (S.algebraMap_mem _) H))
          (S.mul_mem (S.algebraMap_mem _) (S.pow_mem H _)))
        (S.mul_mem (S.algebraMap_mem _) T)

private lemma idx : S.toSubmodule.toAddSubgroup.index = 2 := by
  apply AddSubgroup.index_eq_two_iff.mpr; use β; intro b; change Xor (b + β ∈ S) (b ∈ S);
  rw [memS, memS]; change Xor ((2 : ℤ) ∣ b.re.im + 1) (2 ∣ b.re.im); unfold Xor; omega

private lemma cond (x : O) : x ∈ conductor ℤ α ↔ (2 : ℤ) ∣ x.re.re ∧ (2 : ℤ) ∣ x.re.im := by
  rw [mem_conductor_iff]; constructor
  · intro H; have A := (memS _).mp (H β); have B := (memS _).mp (H 1); rw [mul_one] at B;
    constructor
    · simpa [β, re_mul, im_mul] using A
    · exact B
  · rintro ⟨⟨u, U⟩, ⟨v, V⟩⟩ b; apply (memS _).mpr;
    simp only [re_mul, im_add, im_mul, im_neg, re_neg, im_ofNat, re_ofNat, zero_mul,
      add_zero];
    rw [U, V]; use u * b.re.im + v * b.re.re - x.im.re * b.im.im - x.im.im * b.im.re; ring

private lemma conductorIdeal : conductor ℤ α = Ideal.span { α } := by
  ext x; rw [cond, Ideal.mem_span_singleton]; constructor
  · rintro ⟨⟨a, Ua⟩, ⟨b, Ub⟩⟩; let y : A := ⟨-a, -b⟩; refine ⟨⟨x.im - omega * y, y⟩, ?_⟩;
    apply QuadraticAlgebra.ext
    · apply QuadraticAlgebra.ext <;> simp [α, y, re_mul, im_mul, Ua, Ub]
    · simp [α]
  · rintro ⟨b, rfl⟩; constructor <;> simp [α, re_mul, im_mul]

private abbrev k :=
  ZMod 2

private abbrev D :=
  QuadraticAlgebra k 0 0

private abbrev A₂ :=
  QuadraticAlgebra k ((3 : ℤ) : k) ((0 : ℤ) : k)

private abbrev f₂ : A →+* A₂ :=
  QuadraticAlgebra.mapRingHom (Int.castRingHom k) _ _

private abbrev O₂ :=
  QuadraticAlgebra A₂ (f₂ (-2)) (f₂ omega)

private abbrev g₂ : O →+* O₂ :=
  QuadraticAlgebra.mapRingHom f₂ _ _

private abbrev qf {R : Type*} [Fintype R] {a b : R} : Fintype (QuadraticAlgebra R a b) :=
  Fintype.ofEquiv (R × R)
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun z ↦ (z.re, z.im), left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl }

private instance quarticFiniteQuadratic {R : Type*} [Fintype R] {a b : R} :
    Fintype (QuadraticAlgebra R a b) :=
  qf

private def resA (a : A₂) : D :=
  ⟨a.re + a.im, a.im⟩

private def splitFun (x : O₂) : D × D :=
  (resA x.re, resA x.re + resA x.im * (1 + omega))

private def splitMap : O₂ →+* D × D
    where
  toFun := splitFun
  map_zero' := by decide
  map_one' := by decide
  map_add' := by decide +kernel
  map_mul' := by decide +kernel

private def surjQu (x : O₂) : O :=
  ⟨⟨x.re.re.val, x.re.im.val⟩, ⟨x.im.re.val, x.im.im.val⟩⟩

private lemma section₂ : ∀ x : O₂, g₂ (surjQu x) = x := by decide +kernel

private def red :=
  splitMap.comp g₂

private lemma onto : Function.Surjective red := by
  have E : ∀ y : D × D, ∃ x : O₂, splitMap x = y := by decide +kernel
  intro y; obtain ⟨x, X⟩ := E y; exact ⟨surjQu x, (congrArg splitMap (section₂ x)).trans X⟩

private lemma kerRed : RingHom.ker red = span {(2 : O)} := by
  ext x; rw [RingHom.mem_ker, Ideal.mem_span_singleton]; change splitMap (g₂ x) = 0 ↔ _
  have J : ∀ z : O₂, splitMap z = 0 ↔ z = 0 := by decide +kernel
  rw [J]; constructor
  · intro H
    have v (n : ℤ) (h : (n : k) = 0) := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp h
    obtain ⟨a, A⟩ := v x.re.re (congrArg (fun z : O₂ ↦ z.re.re) H);
    obtain ⟨b, B⟩ := v x.re.im (congrArg (fun z : O₂ ↦ z.re.im) H);
    obtain ⟨c, C⟩ := v x.im.re (congrArg (fun z : O₂ ↦ z.im.re) H);
    obtain ⟨d, D⟩ := v x.im.im (congrArg (fun z : O₂ ↦ z.im.im) H)
    exact ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, by ext <;> simp [re_mul, im_mul, A, B, C, D]⟩
  · rintro ⟨z, rfl⟩; rw [map_mul, map_ofNat, show (2 : O₂) = 0 by decide, zero_mul]

private abbrev first :=
  (RingHom.fst D D).comp red

private lemma marked (x : O) : (first x).im = (x.re.im : k) :=
  rfl

private lemma powerImage (x : O) : x ∈ S ↔ (first x).im = 0 := by
  rw [memS, marked, ZMod.intCast_zmod_eq_zero_iff_dvd]; rfl

private lemma firstKer : RingHom.ker first = conductor ℤ α := by
  ext x; rw [RingHom.mem_ker, cond];
  change (⟨(x.re.re : k) + x.re.im, (x.re.im : k)⟩ : D) = 0 ↔ _;
  have cv (j : ℤ) : (j : k) = 0 ↔ (2 : ℤ) ∣ j := ZMod.intCast_zmod_eq_zero_iff_dvd j 2;
  rw [← cv, ← cv]; constructor
  · intro H; have h := congrArg QuadraticAlgebra.im H;
    have r := congrArg QuadraticAlgebra.re H; change (x.re.im : k) = 0 at h;
    change (x.re.re : k) + x.re.im = 0 at r; exact ⟨by simpa [h] using r, h⟩
  · rintro ⟨r, h⟩; ext <;> simp [r, h]

private def fstConst : S →+* k
    where
  toFun x := (first x.val).re
  map_one' := by change (first 1).re = 1; rw [map_one]; rfl
  map_zero' := by change (first 0).re = 0; rw [map_zero]; rfl
  map_add' x y := by change (first (x.val + y.val)).re = _; rw [map_add]; rfl
  map_mul' x y := by change (first (x.val * y.val)).re = _; rw [map_mul, re_mul]; simp

private lemma kerConst : RingHom.ker fstConst = (conductor ℤ α).comap S.val.toRingHom := by
  ext x; change (first x.val).re = 0 ↔ x.val ∈ conductor ℤ α;
  rw [← firstKer, RingHom.mem_ker];
  exact
    ⟨fun h ↦ QuadraticAlgebra.ext h ((powerImage _).mp x.property),
      congrArg QuadraticAlgebra.re⟩

private abbrev π : S →+* D × D :=
  red.comp S.val.toRingHom

private noncomputable def modS : (S ⧸ span {(2 : S)}) →+* D × D :=
  Ideal.Quotient.lift _ π
    (by
      intro x h; obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp h;
      rw [map_mul, map_ofNat, show (2 : D × D) = 0 by decide, zero_mul])

private def aS : S :=
  ⟨α, Algebra.subset_adjoin (Set.mem_singleton _)⟩

private lemma kernelS : RingHom.ker modS = span {Ideal.Quotient.mk _ (aS ^ 3 - aS)} := by
  ext w; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
  let q := Ideal.Quotient.mk (span {(2 : S)}); let t := q (aS ^ 3 - aS)
  change red x.val = 0 ↔ q x ∈ Ideal.span ({ t } : Set (S ⧸ span {(2 : S)}))
  refine Iff.trans ?_ (Ideal.mem_span_singleton (x := q x) (y := t)).symm
  constructor
  · intro H;
    have D : (2 : O) ∣ (x : O) :=
      Ideal.mem_span_singleton.mp (kerRed ▸ (show x.val ∈ RingHom.ker red from H))
    obtain ⟨y, Y⟩ := D; let b := y.re.im; let z := y - (b : O) * β
    have hz : z ∈ S := (memS _).mpr (by simp [z, b, β, re_mul, im_mul])
    let c : S := ⟨z, hz⟩;
    have V : x = 2 * c + (aS ^ 3 - aS) * (-(b : S)) := by
      apply Subtype.ext;
      change (x : O) = 2 * z + (α ^ 3 - α) * (-(b : O)); rw [Y, alphaData.2.1]; dsimp [z];
      ring
    use q (-(b : S)); change q x = q (aS ^ 3 - aS) * q (-(b : S));
    have H2 : q 2 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _));
    rw [V, q.map_add, q.map_mul, H2, zero_mul, zero_add, q.map_mul]
  · rintro ⟨v, V⟩; change modS ((Ideal.Quotient.mk _) x) = 0; rw [V, map_mul];
    have E : modS ((Ideal.Quotient.mk _) (aS ^ 3 - aS)) = 0 := by decide +kernel
    rw [E, zero_mul]

private lemma fieldModel : IsField K := by
  have hF : IsField F :=
    QuadraticAlgebra.isField_iff_not_isSquare_discr.mpr
      (by
        rw [show QuadraticAlgebra.discr (↑(3 : ℤ) : ℚ) (↑(0 : ℤ) : ℚ) = (↑(12 : ℤ) : ℚ) by
            norm_num [QuadraticAlgebra.discr_def],
          Rat.isSquare_intCast_iff];
        decide +kernel)
  let _ := hF.toField
  apply QuadraticAlgebra.isField_iff_not_isSquare_discr.mpr
  have J : QuadraticAlgebra.discr (-2 : F) omega = -5 := by
    rw [QuadraticAlgebra.discr_def, betaSq]; ring
  rw [J]; rintro ⟨x, X⟩; have E := congrArg QuadraticAlgebra.re X;
  change (-5 : ℚ) = x.re * x.re + 3 * x.im * x.im at E;
  nlinarith [sq_nonneg x.re, sq_nonneg x.im]

private abbrev maximalList : Fin 4 → O :=
  ![1, α, α ^ 2, β]

private abbrev powerList : Fin 4 → O :=
  ![1, α, α ^ 2, α ^ 3]

private lemma actualBasis : ⇑B4 = maximalList := by
  rw [B4, Module.Basis.coe_ofEquivFun];
  funext i; fin_cases i <;> decide +kernel

private lemma tr0 (z : O) : Algebra.trace ℤ O z = 4 * z.re.re + 6 * z.im.im := by
  rw [← Algebra.trace_trace (S := A), Algebra.trace_quadraticAlgebra_apply,
    Algebra.trace_quadraticAlgebra_apply];
  simp [QuadraticAlgebra.trace_def, re_mul, im_mul]; ring

private lemma discs :
    Algebra.discr ℤ maximalList = 3600 ∧ Algebra.discr ℤ powerList = 14400 := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := !![4, 0, -2, 0; 0, -2, 0, 6; -2, 0, -14, 0; 0, 6, 0, 12]
  let N : Matrix (Fin 4) (Fin 4) ℤ :=
    !![4, 0, -2, 0; 0, -2, 0, -14; -2, 0, -14, 0; 0, -14, 0, 22]
  have E : Algebra.traceMatrix ℤ maximalList = M := by
    ext i j;
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, tr0];
    fin_cases i <;> fin_cases j <;> decide +kernel
  have H : Algebra.traceMatrix ℤ powerList = N := by
    ext i j;
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, tr0];
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [Algebra.discr_def, Algebra.discr_def, E, H];
  constructor <;> rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] <;>
      simp only [Matrix.det_fin_three] <;>
    decide +kernel

/-- **The maximal order and its index-two quartic power order.**

Start with $\beta^2=3$ and adjoin $\alpha$ satisfying $\alpha^2=\beta\alpha-2$.
Thus $2\alpha-\beta$ is a square root of $-5$, and $\alpha$ satisfies $T^4+T^2+4=0$.
The resulting rational algebra is a field. Its integral elements are exactly those with
integer coefficients in the basis $1,\alpha,\alpha^2,\beta$. The power order has index two:
its discriminant is 14400, while the full order has discriminant 3600.

Source: Keith Conrad, [Dedekind's Index Theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf#page=4),
Example 2.10. The integral basis and the exact index are derived here. -/
public theorem quartic_power_order_integral_basis :
    let A := QuadraticAlgebra ℤ 3 0;
    let O := QuadraticAlgebra A (-2) omega
    let F := QuadraticAlgebra ℚ (↑(3 : ℤ)) (↑(0 : ℤ));
    let K := QuadraticAlgebra F (-2) omega
    let α : O := omega;
    let β : O := algebraMap A O omega
    IsField K ∧
      α ^ 4 + α ^ 2 + 4 = 0 ∧
        (2 * α - β) ^ 2 = -5 ∧
          (∃ E : O →+* K,
              Function.Injective E ∧
                (∀ z : K, IsIntegral ℤ z ↔ z ∈ Set.range E) ∧
                  E α = omega ∧ E β = algebraMap F K omega) ∧
            (∃ b : Module.Basis (Fin 4) ℤ O, ⇑b = ![1, α, α ^ 2, β]) ∧
              (Algebra.adjoin ℤ { α }).toSubmodule.toAddSubgroup.index = 2 ∧
                Algebra.discr ℤ ![1, α, α ^ 2, β] = 3600 ∧
                  Algebra.discr ℤ ![1, α, α ^ 2, α ^ 3] = 14400 := by
  refine
    ⟨fieldModel, alphaData.2.2, by decide +kernel, ⟨liftZ, ?_, integralCriterion, rfl, rfl⟩,
      ⟨B4, actualBasis⟩, idx, discs⟩
  intro x y h; apply QuadraticAlgebra.ext
  · exact FaithfulSMul.algebraMap_injective A F (congrArg QuadraticAlgebra.re h)
  · exact FaithfulSMul.algebraMap_injective A F (congrArg QuadraticAlgebra.im h)

/-- **The dyadic conductor and its two residue branches.**

The conductor of the power order is $\alpha O$. Its residue ring is the dual numbers
$D=\mathbb F_2[\epsilon]/(\epsilon^2)$ in the maximal order and just $\mathbb F_2$ in the
power order. Modulo two, the full order is $D\times D$. The roots $\alpha$ and $\beta$ map to
$(0,1+\epsilon)$ and $(1+\epsilon,1+\epsilon)$, respectively. The map from the power order
modulo two has image $\mathbb F_2\times D$ and kernel generated by $\alpha^3-\alpha$.

Source: Keith Conrad, [Dedekind's Index Theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf#page=4),
Example 2.10 and the table after Theorem 4.1. The conductor and residue maps are derived here. -/
public theorem quartic_power_order_dyadic_conductor :
    let A := QuadraticAlgebra ℤ 3 0;
    let O := QuadraticAlgebra A (-2) omega
    let α : O := omega;
    let β : O := algebraMap A O omega;
    let S := Algebra.adjoin ℤ { α }
    let D := QuadraticAlgebra (ZMod 2) 0 0;
    let C := conductor ℤ α
    let a : S := ⟨α, Algebra.subset_adjoin (Set.mem_singleton _)⟩
    C = Ideal.span { α } ∧
      Nonempty ((O ⧸ C) ≃+* D) ∧
        Nonempty ((S ⧸ C.comap S.val.toRingHom) ≃+* ZMod 2) ∧
          ∃ e : (O ⧸ span {(2 : O)}) ≃+* D × D,
            ∃ h : (S ⧸ span {(2 : S)}) →+* D × D,
              e ((Ideal.Quotient.mk _) α) = (0, 1 + omega) ∧
                e ((Ideal.Quotient.mk _) β) = (1 + omega, 1 + omega) ∧
                  (∀ x : S, h ((Ideal.Quotient.mk _) x) = e ((Ideal.Quotient.mk _) (x : O))) ∧
                    (∀ y : D × D, y ∈ Set.range h ↔ y.1.im = 0) ∧
                      RingHom.ker h = Ideal.span {(Ideal.Quotient.mk _) (a ^ 3 - a)} := by
  have q {R T : Type} [CommRing R] [CommRing T] (h : R →+* T) (U : Function.Surjective h)
    {I : Ideal R} (E : RingHom.ker h = I) :
    ∃ e : (R ⧸ I) ≃+* T, ∀ x : R, e (Ideal.Quotient.mk I x) = h x := by
    refine ⟨(Ideal.quotEquivOfEq E.symm).trans (RingHom.quotientKerEquivOfSurjective U), ?_⟩;
    intro x;
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  obtain ⟨e, W⟩ := q red onto kerRed
  obtain ⟨s, _⟩ :=
    q first (fun y ↦ by obtain ⟨u, U⟩ := onto (y, 0); exact ⟨u, congrArg Prod.fst U⟩) firstKer
  obtain ⟨t, _⟩ :=
    q fstConst
      (by intro y; obtain ⟨v, rfl⟩ := ZMod.intCast_surjective y; exact ⟨v, map_intCast ..⟩)
      kerConst
  refine
    ⟨conductorIdeal, ⟨s⟩, ⟨t⟩, e, modS, (W α).trans (by decide +kernel),
      (W β).trans (by decide +kernel), fun x ↦ (W x.val).symm, ?_, kernelS⟩
  intro y; constructor
  · rintro ⟨u, rfl⟩; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u;
    exact (powerImage x.val).mp x.prop
  · intro H; obtain ⟨x, X⟩ := onto y;
    have T : x ∈ S := (powerImage x).mpr (by change (red x).1.im = 0; rw [X]; exact H)
    exact ⟨Ideal.Quotient.mk _ (⟨x, T⟩ : S), X⟩

end MetaMathlibExt
