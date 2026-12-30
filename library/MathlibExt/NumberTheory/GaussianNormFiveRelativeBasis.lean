/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Algebra.QuadraticAlgebra.Integral
import Mathlib.NumberTheory.NumberField.Norm
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GaussianSeparant

open NumberField

private abbrev G := GaussianInt
/-- The rational Gaussian field in its Cartesian coordinates. -/
public abbrev F := QuadraticAlgebra ℚ (-1) 0
private def liftG : G →+* F where
  toFun x := ⟨x.re,x.im⟩
  map_one' := by decide +kernel
  map_zero' := rfl
  map_mul' x y := by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
  map_add' x y := by ext <;> simp
@[simp] private lemma liftApp (g : G) : liftG g=(⟨g.re,g.im⟩:F) := rfl
private abbrev tg : G := ⟨1,-1⟩
private def t : F := liftG tg
/-- The quadratic extension in the generator satisfying β²=(1−i)β+1. -/
public abbrev K := QuadraticAlgebra F (1:F) (⟨1,-1⟩:F)
/-- The integer-coefficient quadratic algebra in the same generator. -/
public abbrev A := QuadraticAlgebra GaussianInt (1:GaussianInt) (⟨1,-1⟩:GaussianInt)
private def embed : A →+* K where
  toFun x := ⟨liftG x.re,liftG x.im⟩
  map_one' := by ext <;> decide +kernel
  map_zero' := by ext <;> decide +kernel
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp [map_mul,map_add,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  map_add' x y := by ext <;> simp
@[simp] private lemma embedApp (z : A) : embed z=(⟨liftG z.re,liftG z.im⟩:K) := rfl
private lemma inject : Function.Injective embed := by
  intro x y h; apply QuadraticAlgebra.ext <;> apply Zsqrtd.ext
  all_goals first
    | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.re.re) h)
    | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.re.im) h)
    | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.im.re) h)
    | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.im.im) h)
@[expose] public local instance gaussianIrred : Fact (∀ x : ℚ,x^2≠ -1+0*x) :=
  ⟨fun x h => by nlinarith [sq_nonneg x]⟩
@[expose] public local instance gaussianField : NumberField F where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance
@[expose] public local instance secondIrred : Fact (∀ x : F,x^2≠1+(⟨1,-1⟩:F)*x) := by
  constructor; intro x h
  let y := 2*x-(⟨1,-1⟩:F)
  have eq : y^2=(⟨4,-2⟩:F) := by
    have e : (⟨1,-1⟩:F)^2+4=⟨4,-2⟩ := by decide +kernel
    rw [←e]; dsimp [y]; linear_combination 4*h
  have norm := congrArg QuadraticAlgebra.norm eq; rw [map_pow] at norm
  have q : (QuadraticAlgebra.norm y)^2=20 := norm.trans (by decide +kernel)
  exact (by decide +kernel : ¬IsSquare (20:ℕ))
    (Rat.isSquare_natCast_iff.mp ⟨_,by simpa [sq] using q.symm⟩)
@[expose] public local instance secondField : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.trans F K
private lemma gaussianInts (z : F) : IsIntegral ℤ z ↔ ∃ a : G,liftG a=z := by
  let i : F := ⟨0,1⟩; have sqr : i^2=(-1:ℤ) := by decide +kernel
  change z ∈ integralClosure ℤ F ↔ _; rw [NumberField.mem_integralClosure_iff_of_sq_eq
    (QuadraticAlgebra.finrank_eq_two ..) sqr (by rw [←Int.squarefree_natAbs]; decide +kernel)
    (by decide)]
  simp only [show (-1:ℤ)%4≠1 by decide,ite_false]; constructor
  · rintro ⟨a,b,rfl⟩; use ⟨a,b⟩; ext <;> simp [i]
  · rintro ⟨a,rfl⟩; use a.re,a.im; ext <;> simp [i]
private abbrev O := 𝓞 F
local instance intTower : @IsScalarTower ℤ O K (inferInstance : Algebra ℤ O).toSMul
    (inferInstance : Algebra O K).toSMul (inferInstance : Algebra ℤ K).toSMul :=
  IsScalarTower.of_algebraMap_eq fun n => by simp
private def base (a : G) : O := ⟨liftG a,(gaussianInts _).mpr ⟨a,rfl⟩⟩
private def beta : K := ⟨0,1⟩
private lemma integralB : IsIntegral O beta := QuadraticAlgebra.isIntegral_omega (R:=O)
  ⟨1,map_one _⟩ ⟨base tg,rfl⟩
private lemma integralA (a : A) : IsIntegral ℤ (embed a) := by
  have h (g : G) : IsIntegral O (algebraMap F K (liftG g)) := isIntegral_algebraMap (x:=base g)
  have eq : embed a=algebraMap F K (liftG a.re)+algebraMap F K (liftG a.im)*beta := by
    apply QuadraticAlgebra.ext <;> simp [beta]
  rw [eq]; exact isIntegral_trans (A:=O) _ ((h _).add ((h _).mul integralB))
private lemma obs (z : K) (h : IsIntegral ℤ z) :
    ∃ a b c : G,QuadraticAlgebra.trace z=liftG a ∧ QuadraticAlgebra.trace (z*beta)=liftG b ∧
      QuadraticAlgebra.norm z=liftG c := by
  have H : IsIntegral O z := h.tower_top
  obtain ⟨A,e⟩ := QuadraticAlgebra.trace_mem_range_of_isIntegral H
  obtain ⟨B,f⟩ := QuadraticAlgebra.trace_mem_range_of_isIntegral (H.mul integralB)
  obtain ⟨C,g⟩ := QuadraticAlgebra.norm_mem_range_of_isIntegral H
  obtain ⟨a,ha⟩ := (gaussianInts _).mp A.property; obtain ⟨b,hb⟩ := (gaussianInts _).mp B.property
  obtain ⟨c,hc⟩ := (gaussianInts _).mp C.property
  exact ⟨a,b,c,e.symm.trans ha.symm,f.symm.trans hb.symm,g.symm.trans hc.symm⟩
private abbrev V := Fin 4 → ℤ
private def frac (v : V) : K := ⟨⟨v 0/10,v 1/10⟩,⟨v 2/10,v 3/10⟩⟩
private lemma fracCover (z : K) (h : IsIntegral ℤ z) : ∃ v : V,z=frac v := by
  obtain ⟨a,b,c,A,B,_⟩ := obs z h
  have u := congrArg QuadraticAlgebra.re A; have v := congrArg QuadraticAlgebra.im A
  have w := congrArg QuadraticAlgebra.re B; have y := congrArg QuadraticAlgebra.im B
  use ![6*a.re+2*a.im-3*b.re-b.im,-2*a.re+6*a.im+b.re-3*b.im,
    -3*a.re-a.im+4*b.re-2*b.im,a.re-3*a.im+2*b.re+4*b.im]
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    norm_num [frac,beta,QuadraticAlgebra.trace_def,show (2:F).re=2 from rfl,
      show (2:F).im=0 from rfl,show (1:F).re=1 from rfl,
      show (1:F).im=0 from rfl] at u v w y ⊢ <;>
    linarith only [u,v,w,y]
private def liftV (v : V) : A := ⟨⟨v 0,v 1⟩,⟨v 2,v 3⟩⟩
private def checks (v : V) : Prop :=
  let a := v 0; let b := v 1; let c := v 2; let d := v 3
  10∣2*a+c+d ∧
  10∣2*b-c+d ∧
  10∣a+b+2*c+2*d ∧
  10∣-a+b-2*c+2*d ∧
  100∣a^2-b^2+a*c-b*d+a*d+b*c-c^2+d^2 ∧
  100∣2*a*b+a*d+b*c-a*c+b*d-2*c*d
private instance checksDec (v : V) : Decidable (checks v) := by unfold checks; infer_instance
private lemma necessary (v : V) (h : IsIntegral ℤ (frac v)) : checks v := by
  obtain ⟨x,y,z,H,J,K'⟩ := obs _ h
  have X := congrArg QuadraticAlgebra.re H; have Y := congrArg QuadraticAlgebra.im H
  have U := congrArg QuadraticAlgebra.re J; have V' := congrArg QuadraticAlgebra.im J
  have N := congrArg QuadraticAlgebra.re K'; have M := congrArg QuadraticAlgebra.im K'
  norm_num [frac,beta,QuadraticAlgebra.trace_def,QuadraticAlgebra.norm_def,
    show (2:F).re=2 from rfl,show (2:F).im=0 from rfl,
    show (1:F).re=1 from rfl,show (1:F).im=0 from rfl] at X Y U V' N M
  refine ⟨⟨x.re,?_⟩,⟨x.im,?_⟩,⟨y.re,?_⟩,⟨y.im,?_⟩,⟨z.re,?_⟩,⟨z.im,?_⟩⟩
  all_goals apply Int.cast_injective (α:=ℚ); push_cast
  all_goals first | linear_combination 10*X | linear_combination 10*Y | linear_combination 10*U
                  | linear_combination 10*V' | linear_combination 100*N | linear_combination 100*M
private lemma finiteMax : ∀ v : Fin 4 → Fin 10,
    checks (fun i => (v i:ℤ)) → ∀ i,v i=0 := by
  have tab : ∀ a b c d : Fin 10, checks ![(a:ℤ),b,c,d] → a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by decide +kernel
  intro v h i; have eq : ![(v 0:ℤ),v 1,v 2,v 3]=fun i => (v i:ℤ) := by funext j; fin_cases j <;> rfl
  obtain ⟨a,b,c,d⟩ := tab (v 0) (v 1) (v 2) (v 3) (eq.symm ▸ h)
  fin_cases i <;> assumption
private lemma full (z : K) : IsIntegral ℤ z ↔ ∃ a : A,embed a=z := by
  refine ⟨fun hz => ?_,fun ⟨a,ha⟩ => ha ▸ integralA a⟩
  obtain ⟨v,rfl⟩ := fracCover z hz
  let f : Fin 4 → Fin 10 := fun i => ⟨((v i)%10).toNat,by
    have := Int.emod_lt_of_pos (v i) (by decide : (0:ℤ)<10); omega⟩
  let w := liftV (fun i => v i/10)
  have E (i : Fin 4) : ((f i:ℤ):ℚ)+10*((v i/10:ℤ):ℚ)=v i := by
    exact_mod_cast (show (f i:ℤ)+10*(v i/10)=v i by dsimp [f]; omega)
  have eq : frac v-embed w=frac (fun i => (f i:ℤ)) := by
    ext <;> simp only [frac,embedApp,liftApp,w,liftV,QuadraticAlgebra.re_sub,
      QuadraticAlgebra.im_sub] <;>
      linarith only [E 0,E 1,E 2,E 3]
  have zero := finiteMax f (necessary _ (eq ▸ hz.sub (integralA w)))
  have h : frac (fun i => (f i:ℤ))=0 := by ext <;> simp [frac,zero]
  exact ⟨w,(sub_eq_zero.mp (eq.trans h)).symm⟩


private def ordMap : A →+* 𝓞 K := embed.codRestrict (integralClosure ℤ K).toSubring integralA
private lemma ordApply (a : A) : (ordMap a).val=embed a := rfl
private noncomputable def ordEquiv : A ≃+* 𝓞 K := RingEquiv.ofBijective ordMap
  ⟨fun _ _ h => inject (congrArg Subtype.val h),fun x => by
    obtain ⟨a,ha⟩ := (full x.val).mp x.property; exact ⟨a,Subtype.ext ha⟩⟩
private def coordZ : A ≃ₗ[ℤ] V where
  toFun x := ![x.re.re,x.re.im,x.im.re,x.im.im]
  invFun := liftV
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' n x := by funext i; fin_cases i <;> simp [zsmul_eq_mul]
private noncomputable def absBasis : Module.Basis (Fin 4) ℤ (𝓞 K) :=
  (Module.Basis.ofEquivFun coordZ).map ordEquiv.toAddEquiv.toIntLinearEquiv
private def zv (i : Fin 4) : A := liftV (Pi.single i (1:ℤ))
private lemma basisA (i : Fin 4) : (absBasis i).val=embed (zv i) := by
  simp only [absBasis,Module.Basis.map_apply,Module.Basis.coe_ofEquivFun]; rfl
private def trZ (z : K) := 4*z.re.re+2*z.im.re+2*z.im.im
private lemma traceK (z : K) : Algebra.trace ℚ K z=trZ z := by
  rw [←Algebra.trace_trace (S:=F),Algebra.trace_quadraticAlgebra_apply,
    Algebra.trace_quadraticAlgebra_apply]
  norm_num [trZ,QuadraticAlgebra.trace_def,show (2:F).re=2 from rfl,show (2:F).im=0 from rfl]; ring
private def gram : Matrix (Fin 4) (Fin 4) ℤ := !![4,0,2,2;0,-4,2,-2;2,2,4,4;2,-2,4,-4]
private lemma absDisc : discr K=320 := by
  rw [←discr_eq_discr K absBasis,Algebra.discr_def]
  have matrix : Algebra.traceMatrix ℤ absBasis=gram := by
    ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply]; apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_trace_int,show ((absBasis i*absBasis j:𝓞 K):K)=
      (absBasis i).val*(absBasis j).val from rfl,basisA,basisA,traceK]
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [matrix,Matrix.det_succ_row_zero]; norm_num [gram,Fin.sum_univ_four,Matrix.det_fin_three,
    Matrix.submatrix_apply,Fin.succAbove]
private abbrev cb : G →+* A := algebraMap G A
private def w : A := ⟨0,1⟩
private lemma basisRel (z : K) : IsIntegral O z ↔ ∃! v : G × G,z=embed ⟨v.1,v.2⟩ := by
  constructor
  · intro h; obtain ⟨u,hu⟩ := (full z).mp (isIntegral_trans (A:=O) z h)
    refine ⟨(u.re,u.im),hu.symm,?_⟩; rintro ⟨a,b⟩ e; have eq := inject (e.symm.trans hu.symm)
    exact Prod.ext (congrArg QuadraticAlgebra.re eq) (congrArg QuadraticAlgebra.im eq)
  · rintro ⟨v,h,_⟩; rw [h]; exact (integralA _).tower_top
/-- The discriminant generator and separant, in the Gaussian field. -/
@[expose] public def delta : F := ⟨-4,2⟩
private def pi : F := ⟨1,1⟩
private def mu : F := ⟨1,2⟩
private def rad : K := algebraMap F K pi*beta-1
private lemma radEq : rad^2=algebraMap F K mu := by
  change ((⟨pi,0⟩:K)*beta-1)^2=⟨mu,0⟩; decide +kernel
private lemma dloc : Algebra.discr F (![1,beta] : Fin 2 → K)=⟨4,-2⟩ := by
  rw [Algebra.discr_def,Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply,
    Algebra.trace_quadraticAlgebra_apply,QuadraticAlgebra.trace_def]; decide +kernel
private lemma roots : (algebraMap F K pi*rad)^2=algebraMap F K delta := by
  rw [mul_pow,radEq,←map_pow,←map_mul]; exact congrArg _ (by decide +kernel : pi^2*mu=delta)
private lemma gen (x : K) : x ∈ Algebra.adjoin F ({rad}:Set K) := by
  let R := Algebra.adjoin F ({rad}:Set K)
  have hr : rad ∈ R := Algebra.subset_adjoin (Set.mem_singleton _)
  have hb : beta ∈ R := by
    have hi := R.smul_mem (R.add_mem hr R.one_mem) (pi⁻¹)
    have eq : pi⁻¹ • (rad+1)=beta := by
      rw [rad,sub_add_cancel,Algebra.smul_def,←mul_assoc,←map_mul,
        inv_mul_cancel₀ (by decide +kernel : pi≠0),map_one,one_mul]
    exact eq ▸ hi
  have e : x=algebraMap F K x.re+algebraMap F K x.im*beta := by
    apply QuadraticAlgebra.ext <;> simp [beta]
  rw [e]; exact R.add_mem (R.algebraMap_mem _) (R.mul_mem (R.algebraMap_mem _) hb)

private def genI (t : Fin 3) : ℤ := ![1,2,-2] t
private def genP (t : Fin 3) : G := ⟨1,genI t⟩
private def p (t : Fin 3) : ℕ := ![2,5,5] t
private instance pPrime (t : Fin 3) : Fact (p t).Prime := ⟨by fin_cases t <;> decide⟩
private instance nzP (t : Fin 3) : NeZero (p t) := ⟨(pPrime t).out.ne_zero⟩
private abbrev k (t : Fin 3) := ZMod (p t)
private def charI (t : Fin 3) : k t := (genI t:ℤ)
private lemma giEq (t : Fin 3) : charI t^2= -1 := by fin_cases t <;> decide +kernel
private def residue (t : Fin 3) : G →+* k t where
  toFun z := (z.re:k t)+z.im*charI t
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by simp; ring
  map_mul' x y := by simp [Zsqrtd.re_mul,Zsqrtd.im_mul]; linear_combination -(x.im:k t)*y.im*giEq t
private lemma resE (t) (x : G) : residue t x=(x.re:k t)+x.im*charI t := rfl
private lemma divide (t) (x : G) : residue t x=0 ↔ ∃ y : G,genP t*y=x := by
  have n : (p t:ℤ)=1+genI t^2 := by fin_cases t <;> decide +kernel
  constructor
  · intro h; have r : (p t:ℤ)∣x.re+genI t*x.im := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
      rw [resE] at h; push_cast; simpa only [charI,mul_comm] using h)
    have i : (p t:ℤ)∣x.im-genI t*x.re := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
      rw [resE] at h; push_cast; change _-charI t*_=0
      linear_combination -charI t*h+(x.im:k t)*giEq t)
    obtain ⟨a,ha⟩ := r; obtain ⟨b,hb⟩ := i; use ⟨a,b⟩; apply Zsqrtd.ext
    all_goals apply mul_left_cancel₀ (by exact_mod_cast (pPrime t).out.ne_zero : (p t:ℤ)≠0)
    · simp only [Zsqrtd.re_mul,genP,one_mul]; linear_combination -ha+genI t*hb-x.re*n
    · simp only [Zsqrtd.im_mul,genP,one_mul]; linear_combination -hb-genI t*ha-x.im*n
  · rintro ⟨y,rfl⟩
    rw [map_mul,show residue t (genP t)=0 by fin_cases t <;> decide +kernel,zero_mul]
private lemma ontoG (t) : Function.Surjective (residue t) := by
  intro z; use ⟨z.val,0⟩; simp [resE]
private def baseIdeal (t : Fin 3) : Ideal G := Ideal.span {genP t}
private lemma gker (t) : RingHom.ker (residue t)=baseIdeal t := by
  ext x; exact (divide t x).trans (by
    simp only [baseIdeal,Ideal.mem_span_singleton]
    exact exists_congr fun y => eq_comm)
private lemma maximalG (t) : (baseIdeal t).IsMaximal :=
  gker t ▸ (RingHom.ker_isMaximal_of_surjective _ (ontoG t))
private def principal (t : Fin 3) : Ideal A := Ideal.span {cb (genP t)}
private abbrev Delta (t : Fin 3) := QuadraticAlgebra (k t) (residue t 1) (residue t tg)
private def project (t : Fin 3) : A →+* Delta t := QuadraticAlgebra.mapRingHom (residue t) 1 tg
private lemma projE (t : Fin 3) (z : A) : project t z=⟨residue t z.re,residue t z.im⟩ := rfl
private lemma kerA (t : Fin 3) : RingHom.ker (project t)=principal t := by
  ext z; rw [principal,Ideal.mem_span_singleton]; constructor
  · intro h; change project t z=0 at h
    obtain ⟨a,ha⟩ := (divide t z.re).mp (congrArg QuadraticAlgebra.re h)
    obtain ⟨b,hb⟩ := (divide t z.im).mp (congrArg QuadraticAlgebra.im h)
    use ⟨a,b⟩; apply QuadraticAlgebra.ext <;> simp [cb,ha,hb]
  · rintro ⟨x,rfl⟩; change project t (cb (genP t)*x)=0
    rw [map_mul,show project t (cb (genP t))=0 by fin_cases t <;> decide +kernel,zero_mul]
private instance otherField : Fact (∀ r : k 2,r^2≠residue 2 1+residue 2 tg*r) := ⟨by decide +kernel⟩
private lemma inert : (principal 2).IsMaximal := by
  rw [←kerA]; apply RingHom.ker_isMaximal_of_surjective; intro z
  obtain ⟨a,ha⟩ := ontoG 2 z.re; obtain ⟨b,hb⟩ := ontoG 2 z.im
  exact ⟨⟨a,b⟩,QuadraticAlgebra.ext ha hb⟩
private def idx (e : Bool) : Fin 3 := if e then 1 else 0
private def root (e : Bool) : ℤ := if e then 2 else 1
private def evaluation (e : Bool) : A →+* k (idx e) where
  toFun z := residue (idx e) z.re+residue (idx e) z.im*(root e:k (idx e))
  map_zero' := by simp
  map_one' := by
    change residue _ 1+residue _ 0*(root e:k (idx e))=1; rw [map_zero,map_one,zero_mul,add_zero]
  map_add' _ _ := by simp; ring
  map_mul' x y := by
    have h : ((root e:ℤ):k (idx e))^2=1+residue (idx e) tg*(root e:k (idx e)) := by
      cases e <;> decide +kernel
    change residue (idx e) (x.re*y.re+1*x.im*y.im)+
      residue (idx e) (x.re*y.im+x.im*y.re+tg*x.im*y.im)*(root e:k (idx e))=_
    simp only [map_add,map_mul,map_one]
    linear_combination -(residue (idx e) x.im)*(residue (idx e) y.im)*h
private def lin (e : Bool) : A := w-(root e:ℤ)
private def ramIdeal (e : Bool) : Ideal A := Ideal.span {cb (genP (idx e)),lin e}
private lemma ramKer (e : Bool) : RingHom.ker (evaluation e)=ramIdeal e := by
  apply le_antisymm
  · intro x h; change residue (idx e) x.re+residue (idx e) x.im*(root e:ℤ)=0 at h
    obtain ⟨g,hg⟩ := (divide (idx e) (x.re+x.im*(root e:ℤ))).mp
      (by rwa [map_add,map_mul,map_intCast])
    have a : cb (genP (idx e)) ∈ ramIdeal e := Ideal.subset_span (Set.mem_insert ..)
    have b : lin e ∈ ramIdeal e := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have E : cb g*cb (genP (idx e))+cb x.im*lin e=x := by
      rw [←map_mul,mul_comm g,hg,map_add,map_mul]; apply QuadraticAlgebra.ext <;> simp [cb,lin,w]
    exact E ▸ (ramIdeal e).add_mem ((ramIdeal e).mul_mem_left _ a) ((ramIdeal e).mul_mem_left _ b)
  · apply Ideal.span_le.mpr; intro x hx; rcases hx with h|h
    · rw [h]; change evaluation e (cb (genP (idx e)))=0; cases e <;> decide +kernel
    · obtain rfl : x=lin e := h; change evaluation e (lin e)=0; cases e <;> decide +kernel
private lemma maximalRam (e : Bool) : (ramIdeal e).IsMaximal := by
  rw [←ramKer]; apply RingHom.ker_isMaximal_of_surjective; intro y; obtain ⟨x,hx⟩ := ontoG (idx e) y
  exact ⟨cb x,by
    change residue (idx e) x+residue (idx e) 0*(root e:k (idx e))=y
    rwa [map_zero,zero_mul,add_zero]⟩
private def c1 (e : Bool) : A := cb (if e then (⟨-1,1⟩:G) else -1)
private def c0 (e : Bool) : Aˣ :=
  if e then -1 else ⟨cb (⟨0,-1⟩:G),cb (⟨0,1⟩:G),by decide +kernel,by decide +kernel⟩
private lemma sqIdeal (e : Bool) : (ramIdeal e)^2=principal (idx e) := by
  let g := cb (genP (idx e)); let v := lin e
  have E : v*v=g*(c1 e*v+(c0 e).val) := by cases e <;> decide +kernel
  have a : g ∈ ramIdeal e := Ideal.subset_span (Set.mem_insert ..)
  have b : v ∈ ramIdeal e := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [sq]; apply le_antisymm
  · rw [ramIdeal,Ideal.span_pair_mul_span_pair]; apply Ideal.span_le.mpr
    intro x hx; change x ∈ ({g*g,g*v,v*g,v*v}:Set A) at hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    change x ∈ (Ideal.span {g}:Ideal A); rw [Ideal.mem_span_singleton]
    rcases hx with rfl|rfl|rfl|rfl; exacts [dvd_mul_right ..,dvd_mul_right ..,dvd_mul_left ..,⟨_,E⟩]
  · apply Ideal.span_le.mpr; intro x hx; obtain rfl : x=g := hx
    let I := ramIdeal e*ramIdeal e
    have vv : v*v ∈ I := Ideal.mul_mem_mul b b
    have gv : g*v ∈ I := Ideal.mul_mem_mul a b
    have h := I.sub_mem vv (I.mul_mem_left (c1 e) gv)
    rw [E,show g*(c1 e*v+(c0 e).val)-c1 e*(g*v)=g*(c0 e).val by ring] at h
    simpa [mul_comm,mul_assoc] using I.mul_mem_left (↑(c0 e)⁻¹:A) h

private lemma reduced {R : Type*} [CommRing R] [IsDomain R] {a b : R} (D : b ^ 2 + 4 * a ≠ 0)
    (x : QuadraticAlgebra R a b) (h : x ^ 2 = 0) : x=0 := by
  have ne := congrArg QuadraticAlgebra.norm h
  rw [map_pow,show QuadraticAlgebra.norm (0:QuadraticAlgebra R a b)=0 by
    simp [QuadraticAlgebra.norm_def]] at ne
  have n : QuadraticAlgebra.norm x=0 := by by_contra z; exact (pow_ne_zero _ z) ne
  have annih := QuadraticAlgebra.sq_sub_trace_smul_add_norm_eq_zero (z:=x)
  rw [h,n,map_zero,add_zero,zero_sub,neg_eq_zero] at annih
  have hh := congrArg QuadraticAlgebra.im annih; change QuadraticAlgebra.trace x*x.im=0 at hh
  have im : x.im=0 := by
    rcases mul_eq_zero.mp hh with t|t
    · have e := QuadraticAlgebra.four_mul_norm_eq x
      rw [n,t,zero_pow (by decide),zero_sub,mul_zero] at e
      have nz : QuadraticAlgebra.discr a b≠0 := by
        simpa [QuadraticAlgebra.discr_def,add_comm] using D
      by_contra z
      exact (pow_ne_zero _ z) ((mul_eq_zero.mp (neg_eq_zero.mp e.symm)).resolve_left nz)
    · exact t
  apply QuadraticAlgebra.ext
  · simpa [QuadraticAlgebra.norm_def,im] using n
  · exact im
private lemma fiberKer (P : Ideal G) :
    RingHom.ker (QuadraticAlgebra.mapRingHom (Ideal.Quotient.mk P) 1 tg)=P.map cb := by
  let f := QuadraticAlgebra.mapRingHom (Ideal.Quotient.mk P) 1 tg
  apply le_antisymm
  · intro z hz; change f z=0 at hz
    have a : z.re ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg QuadraticAlgebra.re hz)
    have b : z.im ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg QuadraticAlgebra.im hz)
    have eq : z=cb z.re+w*cb z.im := by apply QuadraticAlgebra.ext <;> simp [cb,w]
    exact eq ▸ (P.map cb).add_mem (Ideal.mem_map_of_mem cb a)
      ((P.map cb).mul_mem_left _ (Ideal.mem_map_of_mem cb b))
  · apply (Ideal.map_le_iff_le_comap (f:=cb) (K:=RingHom.ker f)).mpr; intro g hg; change f (cb g)=0
    exact QuadraticAlgebra.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hg) (map_zero _)
private lemma away {P : Ideal G} (hP : P.IsPrime) (h₀ : P ≠ baseIdeal 0) (h₁ : P ≠ baseIdeal 1) :
    (P.map cb).IsRadical := by
  let pr : P.IsPrime := hP
  have non (i : Fin 3) (h : P≠baseIdeal i) : genP i ∉ P :=
    fun m => h ((maximalG i).eq_of_le hP.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr m)).symm
  let q := Ideal.Quotient.mk P; let f := QuadraticAlgebra.mapRingHom q 1 tg
  have D : (q tg)^2+4*q 1≠0 := by
    rw [←map_pow,map_one,mul_one,←map_ofNat q 4,←map_add]; intro hz
    have h := Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [show tg^2+4= -(genP 0*genP 0*genP 1) by decide +kernel, P.neg_mem_iff] at h
    rcases hP.mem_or_mem h with h|h
    · exact (hP.mem_or_mem h).elim (non 0 h₀) (non 0 h₀)
    · exact non 1 h₁ h
  apply (Ideal.isRadical_iff_pow_one_lt (I:=P.map cb) 2 (by decide)).mpr
  intro z hz
  have hz' : z^2 ∈ RingHom.ker f := (fiberKer P).symm ▸ hz
  have zz : (f z)^2=0 := (map_pow f z 2).symm.trans hz'
  exact (fiberKer P) ▸ (show z ∈ RingHom.ker f from reduced D _ zz)
private lemma ramified (e : Bool) : ¬(principal (idx e)).IsRadical := by
  intro H
  have mem : lin e ∈ ramIdeal e := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h : lin e^2 ∈ principal (idx e) := by rw [←sqIdeal,sq,sq]; exact Ideal.mul_mem_mul mem mem
  have z := (Ideal.isRadical_iff_pow_one_lt 2 (by decide)).mp H _ h
  rw [←kerA] at z; change project (idx e) (lin e)=0 at z
  exact (by cases e <;> decide +kernel : project (idx e) (lin e)≠0) z
private lemma idealMap (j : Fin 3) : (baseIdeal j).map cb=principal j := by
  rw [baseIdeal,Ideal.map_span,Set.image_singleton]; rfl
private lemma genDelta : Algebra.adjoin F ({algebraMap F K pi*rad}:Set K)=⊤ := by
  apply top_unique; intro x _; have le : Algebra.adjoin F ({rad}:Set K)≤
      Algebra.adjoin F ({algebraMap F K pi*rad}:Set K) := by
    apply Algebra.adjoin_le; intro y h; obtain rfl : y=rad := h
    let S := Algebra.adjoin F ({algebraMap F K pi*rad}:Set K)
    have hr : algebraMap F K pi*rad ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
    have hi := S.mul_mem (S.algebraMap_mem pi⁻¹) hr
    change rad ∈ S
    simpa only [←mul_assoc,←map_mul,inv_mul_cancel₀ (by decide +kernel : pi≠0),
      map_one,one_mul] using hi
  exact le (gen x)

/-- **A Gaussian relative integral basis and its separant at norm five.**
Let F be the Gaussian rational field and adjoin a square root of μ=1+2i. Over the Gaussian
integers the full integer ring has basis one and β=(1+√μ)/(1+i), with β²=(1−i)β+1.
The relative discriminant ideal is generated by δ=2i(1+2i), and adjoining √δ gives the same
field. Thus δ is a separant representative; changing the chosen square root by a Gaussian unit
changes its square by a unit square. The absolute field discriminant is 320. The primes
(1+i) and (1+2i) each extend to the square of a maximal ideal, the conjugate (1−2i) stays
prime, and every other prime is unramified. The repeated roots of the basis polynomial
are one at the dyadic prime and two at (1+2i).

Source: Franz Lemmermeyer, *Dirichlet’s Lemma in Number Fields*, [Example 3, p. 18](https://arxiv.org/pdf/2502.00526#page=18).
The absolute discriminant and the contrasting behavior of the conjugate prime are deduced here. -/
public theorem
    _root_.MetaMathlibExt.a_gaussian_relative_integral_basis_and_its_separant_at_norm_five :
    let O := 𝓞 F
    let pi : F := ⟨1,1⟩; let mu : F := ⟨1,2⟩
    let beta : K := ⟨0,1⟩; let r := algebraMap F K pi*beta-1
    let e (z : A) : K := ⟨⟨z.re.re,z.re.im⟩,⟨z.im.re,z.im.im⟩⟩
    let B (g : GaussianInt) : A := ⟨g,0⟩
    let I (g : GaussianInt) := (Ideal.span {B g}:Ideal A)
    let p₀ : GaussianInt := ⟨1,1⟩; let p₁ : GaussianInt := ⟨1,2⟩; let p₂ : GaussianInt := ⟨1,-2⟩
    let basisPolynomialRoot : A := ⟨0,1⟩
    let P₀ := (Ideal.span {B p₀,basisPolynomialRoot-1}:Ideal A)
    let P₁ := (Ideal.span {B p₁,basisPolynomialRoot-2}:Ideal A)
    (∃ f : A ≃+* 𝓞 K,∀ z,(f z).val=e z) ∧ Function.Injective e ∧
    (∀ x : K, IsIntegral ℤ x ↔ ∃ z,e z=x) ∧
    (∀ x : K, IsIntegral O x ↔ ∃! v : GaussianInt × GaussianInt,x=e ⟨v.1,v.2⟩) ∧
    beta^2=algebraMap F K (⟨1,-1⟩:F)*beta+1 ∧ r^2=algebraMap F K mu ∧
    Algebra.adjoin F ({r}:Set K)=⊤ ∧ (algebraMap F K pi*r)^2=algebraMap F K delta ∧
    Algebra.adjoin F ({algebraMap F K pi*r}:Set K)=⊤ ∧
    Algebra.discr F (![1,beta]:Fin 2 → K)= -delta ∧ delta=pi^2*mu ∧
    (Ideal.span {(⟨4,-2⟩:GaussianInt)}:Ideal GaussianInt)=Ideal.span {p₀^2*p₁} ∧
    NumberField.discr K=320 ∧ P₀.IsMaximal ∧ P₁.IsMaximal ∧ P₀^2=I p₀ ∧ P₁^2=I p₁ ∧
    (I p₂).IsMaximal ∧ (∀ P : Ideal GaussianInt,P.IsPrime →
      ((P.map (algebraMap GaussianInt A)).IsRadical ↔ P≠Ideal.span {p₀} ∧ P≠Ideal.span {p₁})) := by
  refine ⟨⟨ordEquiv,fun _ => rfl⟩,inject,full,basisRel,by decide +kernel,radEq,
    top_unique (fun x _ => gen x),roots,genDelta,
    dloc.trans (by decide +kernel),by decide +kernel,?_,absDisc,maximalRam false,maximalRam true,
    sqIdeal false,sqIdeal true,inert,?_⟩
  · rw [show ((⟨1,1⟩:GaussianInt)^2*(⟨1,2⟩:GaussianInt))= -(⟨4,-2⟩:GaussianInt) by decide +kernel,
      Ideal.span_singleton_neg]
  · intro P h; refine ⟨fun H => ⟨?_,?_⟩,fun ⟨h₀,h₁⟩ => away h h₀ h₁⟩
    · rintro rfl; exact ramified false ((idealMap 0) ▸ H)
    · rintro rfl; exact ramified true ((idealMap 1) ▸ H)

end GaussianSeparant
end MetaMathlibExt
