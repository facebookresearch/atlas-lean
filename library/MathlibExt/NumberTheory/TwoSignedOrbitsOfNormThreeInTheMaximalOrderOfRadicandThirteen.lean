/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Two signed orbits on an indefinite norm-three conic -/

namespace MetaMathlibExt
open QuadraticAlgebra Ideal
private abbrev R := QuadraticAlgebra ℤ 3 1
private def unit : Rˣ := Units.mkOfMulEqOne ⟨4,3⟩ ⟨7,-3⟩ (by decide)
private def rep (i : Bool) : R := if i then ⟨5,-2⟩ else ⟨3,2⟩
private def signed (s : Bool) (z : R) := if s then -z else z
private def F (p : Bool × Bool × ℤ) : R := signed p.1 (rep p.2.1)*(unit^p.2.2).val
private lemma normpow (k : ℤ) : norm (unit^k).val=1 := by
  have H (v : Rˣ) (n : ℕ) (h : norm v.val=1) : norm (v^n).val=1 := by
    induction n with
    | zero => rfl
    | succ n hn => rw [pow_succ,Units.val_mul,map_mul,hn,h,one_mul]
  cases k with
  | ofNat n => exact H _ _ (by decide)
  | negSucc n => rw [zpow_negSucc,← inv_pow]; exact H _ _ (by decide)
private def smallSeed (s i : Bool) : R := signed s (if i then ⟨2,1⟩ else ⟨3,-1⟩)
private lemma reduced (z : R) (N : norm z = 1 ∨ norm z = 3) : ∃ k : ℤ,
    let w := z*(unit^k).val; |w.im|≤1 ∧ |w.re|≤4 := by
  classical
  let W (k : ℤ) := z*(unit^k).val; let P (n : ℕ) := ∃ k : ℤ, (W k).im.natAbs=n
  have ex : ∃ n, P n := ⟨_,0,rfl⟩; obtain ⟨k,K⟩ := Nat.find_spec ex
  let w := W k; let t := 2*w.re+w.im
  have E : t^2=4*norm z+13*w.im^2 := by
    have n : norm w=norm z := by rw [show w=z*(unit^k).val from rfl,map_mul,normpow,mul_one]
    rw [← n]; dsimp [t,norm_def]; ring
  have min (u : ℤ) : |w.im|≤|(W u).im| := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs]; exact_mod_cast K.trans_le
      (Nat.find_min' ex (show P (W u).im.natAbs from ⟨u,rfl⟩))
  have plus : 2*(W (k+1)).im=3*t+11*w.im := by
    dsimp only [W]; rw [zpow_add,zpow_one,Units.val_mul,← mul_assoc]
    change 2*(w.re*3+w.im*4+1*w.im*3)=_; dsimp [t]; ring
  have minus : 2*(W (k-1)).im=11*w.im-3*t := by
    dsimp only [W]; rw [zpow_sub,zpow_one,Units.val_mul,← mul_assoc]
    change 2*(w.re*(-3)+w.im*7+1*w.im*(-3))=_; dsimp [t]; ring
  have Y : |w.im|≤1 := by
    by_contra! h; have sq : (2:ℤ)^2≤|w.im|^2 := pow_le_pow_left₀ (by decide) (by omega) 2
    have eq : |t|^2=4*norm z+13*|w.im|^2 := by simpa only [sq_abs] using E
    have lo : 9*|w.im|<3*|t| := (sq_lt_sq₀ (by positivity) (by positivity)).mp
      (by rcases N with n|n <;> nlinarith only [eq,sq,n])
    have hi : 3*|t|<13*|w.im| := (sq_lt_sq₀ (by positivity) (by positivity)).mp
      (by rcases N with n|n <;> nlinarith only [eq,sq,n])
    have a := min (k+1); have b := min (k-1); rw [le_abs] at a b
    cases le_total 0 t <;> cases le_total 0 w.im <;>
      simp_all only [abs_of_nonneg,abs_of_nonpos] <;> omega
  have T : |t|≤5 := (sq_le_sq₀ (abs_nonneg _) (by decide)).mp (by
    have B := pow_le_pow_left₀ (abs_nonneg w.im) Y 2; rw [sq_abs] at B ⊢
    rcases N with n|n <;> nlinarith only [B,E,n])
  refine ⟨k,Y,?_⟩; change |w.re|≤4; dsimp only [t] at T; rw [abs_le] at T Y ⊢; omega
private lemma unwind (z w : R) (k m : ℤ) (E : z * (unit ^ k).val = w * (unit ^ m).val) :
    z=w*(unit^(m-k)).val := by
  have U := congrArg (fun v : R ↦ v*(unit^(-k)).val) E
  simpa only [mul_assoc,← Units.val_mul,← zpow_add,add_neg_cancel,zpow_zero,Units.val_one,mul_one,
    sub_eq_add_neg] using U
private lemma classify (z : R) (h : norm z = 1 ∨ norm z = 3) :
    (norm z=1 → ∃ s : Bool, ∃ k : ℤ, z=signed s 1*(unit^k).val) ∧
    (norm z=3 → ∃ p, F p=z) := by
  obtain ⟨k,Y,X⟩ := reduced z h; let w := z*(unit^k).val
  have N : norm w=norm z := by simp only [w,map_mul,normpow,mul_one]
  change |w.re|≤4 at X; change |w.im|≤1 at Y; rw [abs_le] at X Y
  let i : Fin 9 := ⟨(w.re+4).toNat,by omega⟩; let j : Fin 3 := ⟨(w.im+1).toNat,by omega⟩
  have eq : w=(⟨(i:ℤ)-4,(j:ℤ)-1⟩:R) := by apply QuadraticAlgebra.ext <;> dsimp [i,j] <;> omega
  constructor
  · intro n; have T : ∀ i : Fin 9, ∀ j : Fin 3, let w : R := ⟨(i:ℤ)-4,(j:ℤ)-1⟩
        norm w=1 → ∃ s : Bool, w=signed s 1 := by decide +kernel
    obtain ⟨s,S⟩ := T i j (eq ▸ N.trans n); refine ⟨s,0-k,unwind _ _ _ 0 ?_⟩
    simpa only [zpow_zero,Units.val_one,mul_one] using eq.trans S
  · intro n; have T : ∀ i : Fin 9, ∀ j : Fin 3, let w : R := ⟨(i:ℤ)-4,(j:ℤ)-1⟩
        norm w=3 → ∃ s b : Bool, w=smallSeed s b := by decide +kernel
    obtain ⟨s,b,S⟩ := T i j (eq ▸ N.trans n)
    let m : ℤ := if b then 1 else -1
    have SS : smallSeed s b=signed s (rep b)*(unit^m).val := by
      cases s <;> cases b <;> decide +kernel
    exact ⟨(s,b,m-k),(unwind _ _ _ _ (eq.trans (S.trans SS))).symm⟩
private def zeroMap : R →+* ZMod 3 where
  toFun z := (z.re:ZMod 3)
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun x y ↦ Int.cast_add ..
  map_mul' x y := by
    change ((x.re*y.re+3*x.im*y.im:ℤ):ZMod 3)=_; push_cast; rw [show (3:ZMod 3)=0 by decide]; ring
private def oneMap : R →+* ZMod 3 where
  toFun z := ((z.re+z.im:ℤ):ZMod 3)
  map_zero' := by decide
  map_one' := by decide
  map_add' x y := by dsimp; push_cast; ring
  map_mul' x y := by dsimp; push_cast; rw [show (3:ZMod 3)=0 by decide]; ring
private lemma primes : (span {rep false}=RingHom.ker zeroMap ∧ span {rep true}=RingHom.ker oneMap) ∧
    (span {rep false}).IsMaximal ∧ (span {rep true}).IsMaximal ∧
      span {rep false}≠span {rep true} := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have k0 : span {rep false}=RingHom.ker zeroMap := by
    refine le_antisymm ((span_singleton_le_iff_mem _).mpr (by change zeroMap _=0; decide)) ?_
    rintro ⟨x,y⟩ h; change (x:ZMod 3)=0 at h
    obtain ⟨m,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
    exact mem_span_singleton.mpr ⟨⟨5*m-2*y,y-2*m⟩,by
      apply QuadraticAlgebra.ext <;> dsimp [rep] <;> ring⟩
  have k1 : span {rep true}=RingHom.ker oneMap := by
    refine le_antisymm ((span_singleton_le_iff_mem _).mpr (by change oneMap _=0; decide)) ?_
    rintro ⟨x,y⟩ h; change ((x+y:ℤ):ZMod 3)=0 at h
    obtain ⟨m,M⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
    exact mem_span_singleton.mpr ⟨⟨x+2*y,2*m+y⟩,by
      apply QuadraticAlgebra.ext <;> dsimp [rep] <;> omega⟩
  have sur (f : R →+* ZMod 3) : Function.Surjective f := by
    intro z; obtain ⟨x,rfl⟩ := ZMod.intCast_surjective z; exact ⟨x,map_intCast ..⟩
  refine ⟨⟨k0,k1⟩,k0.symm ▸ RingHom.ker_isMaximal_of_surjective _ (sur zeroMap),
    k1.symm ▸ RingHom.ker_isMaximal_of_surjective _ (sur oneMap),?_⟩
  intro E; have H : rep false∈span {rep true} := E ▸ subset_span (Set.mem_singleton _)
  rw [k1] at H; exact (by decide : oneMap (rep false)≠0) H
private noncomputable def emb : R →+* ℝ where
  toFun z := z.re+z.im*((1+Real.sqrt 13)/2)
  map_one' := by norm_num
  map_zero' := by norm_num
  map_add' x y := by dsimp; push_cast; ring
  map_mul' x y := by
    dsimp; push_cast; linear_combination -(x.im:ℝ)*y.im/4*(Real.sq_sqrt (by norm_num : (0:ℝ)≤13))
private lemma inject : Function.Injective F := by
  rintro ⟨s,b,k⟩ ⟨q,c,l⟩ H
  have ev (s b : Bool) (k : ℤ) : zeroMap (F (s,b,k))=0 ↔ zeroMap (rep b)=0 := by
    have ne := ((unit^k).isUnit.map zeroMap).ne_zero
    cases s <;> simp [F,signed,mul_eq_zero,ne]
  have E := (ev s b k).symm.trans ((congrArg (fun z ↦ zeroMap z=0) H) ▸ ev q c l)
  have eq : b=c :=
    (show ∀ b c : Bool, (zeroMap (rep b)=0 ↔ zeroMap (rep c)=0) → b=c by decide) b c E
  subst c
  have pos : 0<emb (rep b) := by
    cases b <;> norm_num [emb,rep] <;>
      nlinarith [Real.sqrt_nonneg 13,Real.sq_sqrt (by norm_num : (0:ℝ)≤13)]
  have gt : 1<emb unit.val := by norm_num [emb,unit]; nlinarith [Real.sqrt_nonneg 13]
  have val (n : ℤ) : emb (unit^n).val=(emb unit.val)^n := by
    change (Units.map emb.toMonoidHom (unit^n)).val=_; rw [map_zpow,Units.val_zpow_eq_zpow_val]; rfl
  have D := congrArg emb H; change emb (signed s (rep b)*_)=emb (signed q (rep b)*_) at D
  rw [map_mul,map_mul,val,val] at D; have P := zpow_pos (by linarith : 0<emb unit.val) k
  have Q := zpow_pos (by linarith : 0<emb unit.val) l
  cases s <;> cases q <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,map_neg] at D
  all_goals first | exact False.elim (by nlinarith only [D,mul_pos pos P,mul_pos pos Q]) |
    congr 2; exact (zpow_right_strictMono₀ gt).injective (by nlinarith only [D,pos])

/-- **Norm three has two signed orbits in the maximal quadratic order of radicand thirteen.**
Let $\omega=(1+\sqrt{13})/2$, so $\omega^2=\omega+3$, and let $F(x,y)=x^2+xy-3y^2$ be the norm form
on $\mathbb Z+\mathbb Z\omega$. Let $u=4+3\omega$, a unit with inverse $7-3\omega$; multiplication
by $u$ sends $x+y\omega$ to $(4x+9y)+(3x+7y)\omega$. The principal ideals generated by
$4+\sqrt{13}=3+2\omega$ and $4-\sqrt{13}=5-2\omega$ are distinct maximal ideals with product $(3)$.
Every element of norm $1$ is $\pm u^k$ for some $k\in\mathbb Z$. For integers $x,y$, $F(x,y)=3$ iff
$x+y\omega=s\,v\,u^k$ for a unique
$(s,v,k)\in\{1,-1\}\times\{4+\sqrt{13},4-\sqrt{13}\}\times\mathbb Z$.

Source: K. Conrad, [*Ideal classes and the Kronecker bound*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgroupKronecker.pdf),
Example 4.1 and Table 1, p. 10. The fundamental step, orbit classification and uniqueness are
derived here from the two stated prime generators. -/
public theorem two_signed_orbits_of_norm_three_in_the_maximal_order_of_radicand_thirteen :
    let R := QuadraticAlgebra ℤ 3 1
    let u : Rˣ := Units.mkOfMulEqOne ⟨4,3⟩ ⟨7,-3⟩ (by decide)
    let v (b : Bool) : R := if b then ⟨5,-2⟩ else ⟨3,2⟩
    (∀ z : R, z*u.val=⟨4*z.re+9*z.im,3*z.re+7*z.im⟩) ∧
    (span {v false}).IsMaximal ∧ (span {v true}).IsMaximal ∧ span {v false}≠span {v true} ∧
    span {v false}*span {v true}=span {(3:R)} ∧
    (∀ z : R, norm z=1 → ∃ s : Bool, ∃ k : ℤ, z=(if s then -(1:R) else 1)*(u^k).val) ∧
    ∀ x y : ℤ, x^2+x*y-3*y^2=3 ↔ ∃! p : Bool × Bool × ℤ,
      (if p.1 then -v p.2.1 else v p.2.1)*(u^p.2.2).val=⟨x,y⟩ := by
  refine ⟨fun z ↦ by apply QuadraticAlgebra.ext <;> dsimp <;> ring,primes.2.1,primes.2.2.1,
    primes.2.2.2,?_,fun z h ↦ (classify z (Or.inl h)).1 h,?_⟩
  · rw [span_singleton_mul_span_singleton]; rfl
  · intro x y; change _ ↔ ∃! p, F p=⟨x,y⟩
    have E : norm (⟨x,y⟩:R)=x^2+x*y-3*y^2 := by dsimp [norm_def]; ring
    rw [← E]; constructor
    · intro N; exact inject.existsUnique_of_mem_range ((classify _ (Or.inr N)).2 N)
    · rintro ⟨⟨s,b,k⟩,H,_⟩; rw [← H]; change norm (signed s (rep b)*(unit^k).val)=3
      rw [map_mul,normpow,mul_one]; cases s <;> cases b <;> decide

end MetaMathlibExt
