/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Tactic

namespace MetaMathlibExt
/-- Thirteen is prime, so $3/4$ makes sense modulo $13$. -/
public instance ellipseThirteenPrime : Fact (Nat.Prime 13) := ⟨by decide⟩
noncomputable section
open Set MeasureTheory WeierstrassCurve
/-- The affine quartic $y^2=(1-x^2)(1-mx^2)$. -/
public abbrev ellipseAffineQuartic {K : Type*} [Field K] (m : K) :=
  {p : K × K // p.2^2=(1-p.1^2)*(1-m*p.1^2)}
/-- The affine Legendre cubic $y^2=x(x-1)(x-m)$. -/
public abbrev ellipseAffineCubic {K : Type*} [Field K] (m : K) :=
  {p : K × K // p.2^2=p.1*(p.1-1)*(p.1-m)}
/-- The map $(x,y)\mapsto(mx^2,mxy)$. -/
public def ellipseLegendreMap {K : Type*} [Field K] (m : K) (p : ellipseAffineQuartic m) :
    ellipseAffineCubic m :=
  ⟨(m*p.val.1^2,m*p.val.1*p.val.2),by
    have h := p.2
    dsimp at h ⊢
    linear_combination m^2*p.val.1^2*h⟩
private lemma fiber {K : Type*} [Field K] [DecidablePred (IsSquare : K → Prop)]
    (m : K) (hm : m ≠ 0) (nr : (2 : K) ≠ 0)
    (p : ellipseAffineCubic m) :
    Nat.card {a : ellipseAffineQuartic m // ellipseLegendreMap m a=p} =
      if IsSquare (p.val.1/m) then 2 else 0 := by
  classical
  by_cases x0 : p.val.1=0
  · have y0 : p.val.2=0 := by apply sq_eq_zero_iff.mp; rw [p.2,x0]; ring
    have p0 : p.val=(0,0) := Prod.ext x0 y0
    let f (b : Bool) : {a : ellipseAffineQuartic m // ellipseLegendreMap m a=p} :=
      ⟨⟨(0,if b then 1 else -1),by cases b <;> simp⟩,
        Subtype.ext (by rw [p0]; cases b <;> simp [ellipseLegendreMap])⟩
    have bij : Function.Bijective f := by
      constructor
      · intro l r eq
        have h := congrArg (fun t : {a : ellipseAffineQuartic m // ellipseLegendreMap m a=p} ↦
          t.val.val.2) eq
        cases l <;> cases r
        all_goals try rfl
        all_goals dsimp [f] at h
        all_goals exfalso; apply nr; first | linear_combination h | linear_combination -h
      · rintro ⟨⟨⟨t,v⟩,e⟩,h⟩; have x := congrArg (fun t : ellipseAffineCubic m ↦ t.val.1) h
        change m*t^2=_ at x; rw [x0] at x
        have t0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp x).resolve_left hm)
        subst t; change v^2=(1-0^2)*(1-m*0^2) at e; have ev : v=1 ∨ v= -1 := by simpa using e
        rcases ev with rfl|rfl <;> first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f bij),x0]; simp
  · let T := {t : K // t^2=p.val.1/m}
    let f (t : T) : {a : ellipseAffineQuartic m // ellipseLegendreMap m a=p} := by
      have x : m*t.val^2=p.val.1 := by have e := (eq_div_iff hm).mp t.property; linear_combination e
      have tn : t.val≠0 := fun e ↦ x0 (by rw [← x,e]; ring)
      refine ⟨⟨(t.val,p.val.2/(m*t.val)),?_⟩,Subtype.ext (Prod.ext x ?_)⟩
      · dsimp; field_simp; have h := p.property; rw [← x] at h; linear_combination h
      · dsimp [ellipseLegendreMap]; field_simp
    have bij : Function.Bijective f := by
      constructor
      · intro a b e
        exact Subtype.ext
          (congrArg (fun v : {a : ellipseAffineQuartic m // ellipseLegendreMap m a=p} ↦
          v.val.val.1) e)
      · rintro ⟨⟨⟨u,v⟩,e⟩,g⟩; have X := congrArg (fun a : ellipseAffineCubic m ↦ a.val.1) g
        have Y := congrArg (fun a : ellipseAffineCubic m ↦ a.val.2) g
        change m*u^2=p.val.1 at X; change m*u*v=p.val.2 at Y
        have un : u≠0 := fun h ↦ x0 (by rw [← X,h]; ring)
        refine ⟨⟨u,(eq_div_iff hm).mpr (by linear_combination X)⟩,
          Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
        change p.val.2/(m*u)=v; apply (div_eq_iff (mul_ne_zero hm un)).mpr; linear_combination -Y
    rw [← Nat.card_congr (Equiv.ofBijective f bij)]
    by_cases sq : IsSquare (p.val.1/m)
    · obtain ⟨u,h⟩ := sq; have un : u≠0 := by rintro rfl; simp [x0,hm] at h
      have ne : u≠-u := fun h ↦
        un ((mul_eq_zero.mp (show 2*u=0 by linear_combination h)).resolve_left nr)
      have S : {t : K | t^2=p.val.1/m}={u,-u} := by
        ext t
        rw [Set.mem_ofPred_eq,h,← pow_two,sq_eq_sq_iff_eq_or_eq_neg]; rfl
      change Set.ncard {t : K | t^2=p.val.1/m}=_; rw [S,Set.ncard_pair ne,ite_eq_left ⟨u,h⟩]
    · rw [ite_eq_right sq]; apply Nat.card_eq_zero.mpr; left; constructor
      exact fun t ↦ sq ⟨t.val,by simpa [pow_two] using t.property.symm⟩
private abbrev U (m t : ℝ) := Real.sqrt ((1-m*t^2)/(1-t^2))
private abbrev G (m x : ℝ) := (1-x)/Real.sqrt (x*(1-x)*(m-x))
private abbrev J (m t : ℝ) := Real.sqrt (1-m*(Real.sin t)^2)
private lemma integral (m : ℝ) (hm : 0 < m) (hm1 : m < 1) :
    IntegrableOn (U m) (Ioo 0 1) ∧ IntegrableOn (G m) (Ioo 0 m) ∧
    2*(∫ t in Ioo 0 1,U m t)=∫ x in Ioo 0 m,G m x := by
  let S := Ioo 0 (Real.pi/2)
  have cosP (t : ℝ) (h : t∈S) : 0<Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1,Real.pi_pos],h.2⟩
  have sinP (t : ℝ) (h : t∈S) : 0<Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,Real.pi_pos])
  have trig (t : ℝ) : 1-Real.sin t^2=Real.cos t^2 := by linarith [Real.sin_sq_add_cos_sq t]
  have sq (t : ℝ) : 0<1-m*Real.sin t^2 := by
    nlinarith [sq_nonneg (Real.cos t),Real.sin_sq_add_cos_sq t,
      mul_nonneg hm.le (sq_nonneg (Real.cos t))]
  have A : Real.sin '' S=Ioo 0 1 := by
    ext t; constructor
    · rintro ⟨x,h,rfl⟩
      exact ⟨sinP _ h,(Real.strictMonoOn_sin.lt_iff_lt
        (a:=x) (b:=Real.pi/2) ⟨by linarith [h.1,Real.pi_pos],h.2.le⟩
        ⟨by linarith [Real.pi_pos],le_rfl⟩).mpr h.2 |> (fun e ↦ by simpa using e)⟩
    · intro h
      exact ⟨Real.arcsin t,⟨Real.arcsin_pos.mpr h.1,Real.arcsin_lt_pi_div_two.mpr h.2⟩,
        Real.sin_arcsin (by linarith [h.1]) h.2.le⟩
  let F (t : ℝ) := m*Real.sin t^2
  have B : F '' S=Ioo 0 m := by
    ext x; constructor
    · rintro ⟨t,h,rfl⟩
      have h1 := (A ▸ (mem_image_of_mem Real.sin h) : Real.sin t∈Ioo 0 1)
      change _ ∧ _; dsimp [F]
      refine ⟨mul_pos hm (sq_pos_of_pos (sinP t h)),?_⟩
      nlinarith [mul_pos hm (mul_pos (by linarith only [h1.2] : 0<1-Real.sin t)
        (by linarith [h1.1] : 0<1+Real.sin t))]
    · intro h; let u := Real.sqrt (x/m); have po : 0<u := Real.sqrt_pos.mpr (div_pos h.1 hm)
      have ub : u<1 := (Real.sqrt_lt' zero_lt_one).mpr (by rw [div_lt_iff₀ hm]; nlinarith [h.2])
      obtain ⟨t,ht,e⟩ := A.symm ▸ (show u ∈ Ioo 0 1 from ⟨po,ub⟩)
      exact ⟨t,ht,by dsimp [F]; rw [e,Real.sq_sqrt (div_pos h.1 hm).le]; field_simp⟩
  have mono : StrictMonoOn Real.sin S :=
    Real.strictMonoOn_sin.mono (fun t h ↦ ⟨by linarith [h.1,Real.pi_pos],h.2.le⟩)
  have inj : InjOn F S := fun a ha b hb eq ↦ mono.injOn ha hb (by
    change m*Real.sin a^2=m*Real.sin b^2 at eq; have w := mul_left_cancel₀ hm.ne' eq
    nlinarith [sq_nonneg (Real.sin a-Real.sin b),sinP a ha,sinP b hb])
  have der (t : ℝ) : HasDerivAt F (2*m*Real.sin t*Real.cos t) t := by
    convert ((Real.hasDerivAt_sin t).pow 2).const_mul m using 1; ring
  have jInt : IntegrableOn (J m) S :=
    (show Continuous (J m) by unfold J; fun_prop).continuousOn.integrableOn_Icc
      |>.mono_set Ioo_subset_Icc_self
  have E (t : ℝ) (ht : t∈S) : |Real.cos t| • U m (Real.sin t)=J m t := by
    have cp := cosP _ ht
    rw [smul_eq_mul,abs_of_pos cp]
    dsimp [U,J]
    rw [trig,Real.sqrt_div (sq t).le,Real.sqrt_sq cp.le]; field_simp
  have H (t : ℝ) (ht : t∈S) : |2*m*Real.sin t*Real.cos t| • G m (F t)=2*J m t := by
    have cp := cosP _ ht; have sp := sinP _ ht
    have h := Real.sq_sqrt (sq t).le
    dsimp [G,J,F]
    rw [abs_of_pos (by positivity),
      show m*Real.sin t^2*(1-m*Real.sin t^2)*(m-m*Real.sin t^2) =
        (m*Real.sin t*Real.cos t)^2*(1-m*Real.sin t^2) by
          rw [show m-m*Real.sin t^2=m*Real.cos t^2 by
            nlinarith [congrArg (m*·) (trig t)]]
          ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    field_simp [(Real.sqrt_pos.mpr (sq t)).ne']
    nlinarith [congrArg (fun z ↦ (2*m*Real.sin t*Real.cos t)*z) h]
  have dx (t : ℝ) (_ : t∈S) := (Real.hasDerivAt_sin t).hasDerivWithinAt (s:=S)
  have dy (t : ℝ) (_ : t∈S) := (der t).hasDerivWithinAt (s:=S)
  rw [← A,← B]
  refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo dx mono.injOn _).mpr
      (jInt.congr_fun (fun t h ↦ (E t h).symm) measurableSet_Ioo),
    (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo dy inj _).mpr
      ((show IntegrableOn (fun t ↦ 2*J m t) S volume from jInt.const_mul (2:ℝ)).congr_fun
        (fun t h ↦ (H t h).symm) measurableSet_Ioo),?_⟩
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo dx mono.injOn _,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo dy inj _,
    setIntegral_congr_fun measurableSet_Ioo E,
    setIntegral_congr_fun measurableSet_Ioo H,integral_const_mul]

/-- **The ellipse circumference integral on a Legendre cubic.** Over a field of characteristic
different from two, for $m\ne0,1$ the map $(x,y)\mapsto(mx^2,\,mxy)$ sends the quartic
$y^2=(1-x^2)(1-mx^2)$ two-to-one onto its image in the Legendre cubic $y^2=x(x-1)(x-m)$. For real
$0<m<1$ it maps the positive arc with $0<x<1$ onto the positive branch with $0<X<m$ and converts
the circumference integral:
$2\int_0^1\sqrt{(1-mx^2)/(1-x^2)}\,dx=\int_0^m(1-X)\,dX/\sqrt{X(1-X)(m-X)}$, with integrable
endpoints. At $m=3/4$ in the field of thirteen elements, fourteen affine quartic points map onto
seven affine points of the sixteen-point cubic, including infinity in the last total.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 1, slide 3,
<https://math.mit.edu/classes/18.783/2017/Lecture1.pdf#page=3>. The arc-length integrand is from
the slide. The cubic map, rational fibers and transformed integral are derived. -/
public theorem ellipse_quartic_legendre_map_and_second_kind_integral :
    (∀ (K : Type*) [Field K] [DecidablePred (IsSquare : K → Prop)]
      (m : K),m ≠ 0 → m≠1 → (2 : K) ≠ 0 →
      ∃ f : {p : K × K // p.2^2=(1-p.1^2)*(1-m*p.1^2)} → {p : K × K // p.2^2=p.1*(p.1-1)*(p.1-m)},
        (∀ p,(f p).val=(m*p.val.1^2,m*p.val.1*p.val.2)) ∧
        ∀ p,Nat.card {a // f a=p}=if IsSquare (p.val.1/m) then 2 else 0) ∧
    (∀ a m : ℝ,0<a → 0<m → m<1 →
      IntegrableOn (fun t ↦ Real.sqrt ((1-m*t^2)/(1-t^2))) (Ioo 0 1) ∧
      IntegrableOn (fun X ↦ (1-X)/Real.sqrt (X*(1-X)*(m-X))) (Ioo 0 m) ∧
      4*a*(∫ t in Ioo (0:ℝ) 1, Real.sqrt ((1-m*t^2)/(1-t^2)))=
        2*a*(∫ X in Ioo 0 m, (1-X)/Real.sqrt (X*(1-X)*(m-X)))) ∧
    let m : ZMod 13 := (3:ZMod 13)/(4:ZMod 13)
    Nat.card (ellipseAffineQuartic m)=14 ∧ (Set.range (ellipseLegendreMap m)).ncard=7 ∧
    Nat.card (Option (ellipseAffineCubic m))=16 := by
  refine ⟨fun K _ _ m hm _ nr ↦ ⟨ellipseLegendreMap m,fun _ ↦ rfl,fiber m hm nr⟩,?_,?_⟩
  · intro a m _ hm h1; obtain ⟨l,r,e⟩ := integral m hm h1; exact ⟨l,r,by linear_combination 2*a*e⟩
  · dsimp only; have m0 : (3:ZMod 13)/(4:ZMod 13)=4 := (div_eq_iff (by decide)).mpr (by decide)
    rw [m0]
    have cardQ : Nat.card (ellipseAffineQuartic (4:ZMod 13))=14 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have cardC : Nat.card (Option (ellipseAffineCubic (4:ZMod 13)))=16 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have H : (Set.range (ellipseLegendreMap (4:ZMod 13))).ncard =
        (Finset.univ.image (fun t : ellipseAffineQuartic (4:ZMod 13) ↦
          (ellipseLegendreMap _ t).val)).card := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective,← Set.ncard_coe_finset]
      congr 1; simp [← Set.range_comp,Function.comp_def]
    exact ⟨cardQ,H.trans (by decide +kernel),cardC⟩

end
end MetaMathlibExt
