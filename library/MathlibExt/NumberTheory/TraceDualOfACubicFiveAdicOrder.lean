/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic

/-! # A trace dual requiring two generators over a nonmaximal five-adic cubic order -/

namespace MetaMathlibExt
open Polynomial Module PadicInt
local instance traceDualFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev Z := ℤ_[5]
private abbrev K := ℚ_[5]
private noncomputable abbrev P (R : Type*) [CommRing R] : R[X] := X^3-X-2
private abbrev E := AdjoinRoot (P K)
private lemma coeNum (n : ℕ) [n.AtLeastTwo] : ((OfNat.ofNat n:Z):K)=(OfNat.ofNat n:K) := rfl
private noncomputable abbrev t : E := AdjoinRoot.root (P K)
private noncomputable abbrev cK := AdjoinRoot.of (P K)
private noncomputable abbrev v (a b c : K) : E := cK a+cK b*t+cK c*(3*t^2-2)
private lemma irred : Irreducible (P K) := by
  have mon : (P Z).Monic := by dsimp [P,map_ofNat]; monicity!
  have modp : (P Z).map (toZMod (p:=5))=P (ZMod 5) := by simp [P]
  have i : Irreducible (P (ZMod 5)) := irreducible_of_degree_le_three_of_not_isRoot (by
    rw [show (P (ZMod 5)).natDegree=3 by dsimp [P,map_ofNat]; compute_degree!]; decide) (by
    intro x; simp only [IsRoot,P,eval_sub,eval_pow,eval_X,eval_ofNat]; revert x; decide)
  have f := (mon.irreducible_iff_irreducible_map_fraction_map (K:=K)).mp
    (Polynomial.Monic.irreducible_of_irreducible_map toZMod _ mon (by rw [modp]; exact i))
  simpa [P] using f
private local instance cubicTraceIrreducible : Fact (Irreducible (P K)) := ⟨irred⟩
private lemma eqn : t^3=t+2 := by
  have H := AdjoinRoot.mk_self (f:=P K)
  simp only [P,map_sub,map_pow,map_ofNat,AdjoinRoot.mk_X] at H; linear_combination H
private noncomputable def basis : Basis (Fin 3) K E :=
  ((AdjoinRoot.powerBasis' (show (P K).Monic by dsimp [P,map_ofNat]; monicity!)).basis).reindex
    (finCongr (show (P K).natDegree=3 by dsimp [P,map_ofNat]; compute_degree!))
private lemma base (i : Fin 3) : basis i=t^i.val := by
  rw [basis,Basis.reindex_apply,PowerBasis.basis_eq_pow]; rfl
private noncomputable def raw (a b c : K) := cK a+cK b*t+cK c*t^2
private lemma rawSum (a b c : K) : raw a b c=a • basis 0+b • basis 1+c • basis 2 := by
  simp [base,raw,Algebra.smul_def]
private lemma rawCoords (a b c : K) : basis.equivFun (raw a b c)=![a,b,c] := by
  rw [rawSum]; funext i
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,Basis.equivFun_apply,Basis.repr_self]
  fin_cases i <;> simp
private lemma rawAll (x : E) : ∃ a b c : K, x=raw a b c := by
  refine ⟨basis.repr x 0,basis.repr x 1,basis.repr x 2,?_⟩; rw [rawSum]
  simpa only [Fin.sum_univ_three] using (basis.sum_repr x).symm
private lemma cv (a b c : K) : v a b c=raw (a-2*c) b (3*c) := by
  dsimp only [v,raw]; simp only [map_sub,map_mul,map_ofNat]; ring
private lemma allV (x : E) : ∃ a b c : K, x=v a b c := by
  obtain ⟨a,b,c,rfl⟩ := rawAll x; exact ⟨a+2*c/3,b,c/3,by rw [cv]; congr <;> ring⟩
private lemma eqV {a b c d e f : K} (H : v a b c = v d e f) : a=d ∧ b=e ∧ c=f := by
  rw [cv,cv] at H; have h := congrArg basis.equivFun H; rw [rawCoords,rawCoords] at h
  have A := congrFun h 0; have B := congrFun h 1; have C := congrFun h 2
  change a-2*c=d-2*f at A; change b=e at B; change 3*c=3*f at C
  exact ⟨by linear_combination A+(2/3)*C,B,by linear_combination C/3⟩
private lemma addV (a b c d e f : K) : v a b c+v d e f=v (a+d) (b+e) (c+f) := by simp [v]; ring
private lemma negV (a b c : K) : -v a b c=v (-a) (-b) (-c) := by simp [v]; ring
private lemma rawMul (a b c d e f : K) : raw a b c*raw d e f=
    raw (a*d+2*(b*f+c*e)) (a*e+b*d+b*f+c*e+2*c*f) (a*f+c*d+b*e+c*f) := by
  dsimp only [raw]; simp only [map_add,map_mul,map_ofNat]
  linear_combination (cK b*cK f+cK c*cK e+cK c*cK f*t)*eqn
private lemma mulV (a b c d e f : K) : v a b c*v d e f=
    v (a*d+2/3*b*e+6*(b*f+c*e)+2*c*f) (a*e+b*d+b*f+c*e+18*c*f) (a*f+c*d+b*e/3-c*f) := by
  rw [cv,cv,cv,rawMul]; congr 1 <;> ring
private lemma trace (a b c : K) : Algebra.trace K E (v a b c)=3*a := by
  let x := a-2*c; let z := 3*c
  let M : Matrix (Fin 3) (Fin 3) K := !![x,2*z,2*b;b,x+z,b+2*z;z,b,x+z]
  have H (j : Fin 3) : v a b c*basis j=M 0 j • basis 0+M 1 j • basis 1+M 2 j • basis 2 := by
    rw [cv]; change raw x b z*basis j=_; rw [← rawSum,base]; fin_cases j <;> dsimp [M,raw] <;>
      (try simp only [map_add,map_mul,map_ofNat]) <;> first
      | (ring; done)
      | linear_combination (cK z)*eqn
      | linear_combination (cK b+cK z*t)*eqn
  have J : Algebra.leftMulMatrix basis (v a b c)=M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]
    simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,Basis.repr_self]
    fin_cases i <;> simp
  rw [Algebra.trace_eq_matrix_trace basis,J,Matrix.trace_fin_three]
  change x+(x+z)+(x+z)=_; dsimp [x,z]; ring
private noncomputable abbrev Rng (w : K) := w ∈ Set.range (algebraMap Z K)
private lemma third : ∃ j : Z, (j:K)=1/3 := by
  have H : ‖(1/3:K)‖≤1 := by
    rw [norm_div,norm_one,show ‖(3:K)‖=1 from
      Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 3)]; norm_num
  exact ⟨⟨1/3,H⟩,rfl⟩
private noncomputable abbrev d (n : ℕ) := (5:K)^(n+1)
private noncomputable abbrev Dv (n : ℕ) (a b c : Z) := v a ((b:K)/d n) ((c:K)/d n)
private noncomputable abbrev Rv (n : ℕ) (a b c : Z) := v a (d n*b) (d n*c)
private noncomputable abbrev Ov (a b c : Z) := v (a:K) (b:K) (c:K)
private def ringSet (n : ℕ) : Set E := {x | ∃ a b c : Z, x=Rv n a b c}
private def dualSet (n : ℕ) : Set E := {x | ∃ a b c : Z, x=Dv n a b c}
private lemma duality (n : ℕ) (x : E) :
    (∀ y∈ringSet n, Rng (Algebra.trace K E (x*y))) ↔ x∈dualSet n := by
  obtain ⟨a,b,c,rfl⟩ := allV x
  have h (i j k : Z) : Algebra.trace K E (v a b c*Rv n i j k)=
      3*a*i+(2*b*d n+18*c*d n)*j+(18*b*d n+6*c*d n)*k := by rw [mulV,trace]; ring
  have dn : d n≠0 := pow_ne_zero _ (by norm_num : (5:K)≠0)
  constructor
  · intro H; have A (i j k : Z) := H _ (show Rv n i j k∈ringSet n from ⟨i,j,k,rfl⟩)
    simp only [h] at A
    obtain ⟨s,S⟩ := A 1 0 0; obtain ⟨u,U⟩ := A 0 1 0; obtain ⟨v',V⟩ := A 0 0 1
    change (s:K)=_ at S; change (u:K)=_ at U; change (v':K)=_ at V; push_cast at S U V
    have unit (q : ℕ) (Q : Nat.Coprime 5 q) : ∃ x : Z, (x:K)=(q:K)⁻¹ := by
      exact ⟨⟨_,by change ‖(q:K)⁻¹‖≤1; rw [norm_inv,Padic.norm_natCast_eq_one_iff.mpr Q]; simp⟩,rfl⟩
    obtain ⟨l,L⟩ := unit 3 (by decide); obtain ⟨m,M⟩ := unit 312 (by decide)
    refine ⟨s*l,(18*v'-6*u)*m,(18*u-2*v')*m,?_⟩; dsimp only [Dv]
    congr 1 <;> push_cast
    · rw [L]; norm_num; linear_combination -S/3
    · change b=(18*(v':K)-6*(u:K))*(m:K)/d n
      rw [M]; norm_num; field_simp; linear_combination 6*U-18*V
    · change c=(18*(u:K)-2*(v':K))*(m:K)/d n
      rw [M]; norm_num; field_simp; linear_combination 2*V-18*U
  · rintro ⟨i,j,k,H⟩ y ⟨l,m,o,rfl⟩; obtain ⟨A,B,C⟩ := eqV H
    rw [h,A,B,C]; refine ⟨3*i*l+(2*j+18*k)*m+(18*j+6*k)*o,?_⟩
    change 3*(i:K)*l+(2*(j:K)+18*(k:K))*m+(18*(j:K)+6*(k:K))*o=_
    field_simp

private abbrev W := Z × Z × Z
private noncomputable abbrev kZ (n : ℕ) : Z := 5^(n+1)
private lemma dn (n : ℕ) : d n≠0 := pow_ne_zero _ (by norm_num)
private lemma kcoe (n : ℕ) : (kZ n:K)=d n := rfl
private noncomputable def emb (l : K) : W →+ E where
  toFun w := v w.1 (l*w.2.1) (l*w.2.2)
  map_zero' := by simp [v]
  map_add' x y := by rw [addV]; simp only [Prod.fst_add,Prod.snd_add,PadicInt.coe_add,mul_add]
private lemma bij {l : K} (L : l ≠ 0) : Function.Bijective (emb l).rangeRestrict := by
  refine ⟨?_,fun ⟨_,w,H⟩ ↦ ⟨w,Subtype.ext H⟩⟩
  intro a b H; obtain ⟨A,B,C⟩ := eqV (congrArg Subtype.val H)
  apply Prod.ext (Subtype.ext A); exact Prod.ext (Subtype.ext (mul_left_cancel₀ L B))
    (Subtype.ext (mul_left_cancel₀ L C))
private noncomputable abbrev lat (n : ℕ) := (emb (d n)⁻¹).range
private lemma memD (n : ℕ) (x : E) : x∈lat n ↔ x∈dualSet n := by
  constructor
  · rintro ⟨⟨a,b,c⟩,rfl⟩; exact ⟨a,b,c,by dsimp [emb,Dv]; rw [div_eq_inv_mul,div_eq_inv_mul]⟩
  · rintro ⟨a,b,c,rfl⟩; exact ⟨(a,b,c),by dsimp [emb,Dv]; rw [div_eq_inv_mul,div_eq_inv_mul]⟩
private noncomputable def piD (n k : ℕ) : lat n →+ ZMod (5^k) × ZMod (5^k) :=
  let e := AddEquiv.ofBijective (emb (d n)⁻¹).rangeRestrict (bij (inv_ne_zero (dn n)))
  let q := (toZModPow (p:=5) k).toAddMonoidHom
  ((q.comp (AddMonoidHom.fst Z Z)).prod (q.comp (AddMonoidHom.snd Z Z))).comp
    ((AddMonoidHom.snd Z (Z × Z)).comp e.symm.toAddMonoidHom)
private lemma piVal (n k : ℕ) (a b c : Z) {x : lat n} (X : x.val = Dv n a b c) :
    piD n k x=(toZModPow k b,toZModPow k c) := by
  let e := AddEquiv.ofBijective (emb (d n)⁻¹).rangeRestrict (bij (inv_ne_zero (dn n)))
  have eq : e (a,b,c)=x := by
    apply Subtype.ext; rw [X]; change v (a:K) ((d n)⁻¹*b) ((d n)⁻¹*c)=_
    dsimp only [Dv]; rw [div_eq_inv_mul,div_eq_inv_mul]
  change (toZModPow k (e.symm x).2.1,toZModPow k (e.symm x).2.2)=_
  rw [← eq,e.symm_apply_apply]
private lemma piOnto (n k : ℕ) : Function.Surjective (piD n k) := by
  rintro ⟨b,c⟩; obtain ⟨i,I⟩ := ZMod.ringHom_surjective (toZModPow (p:=5) k) b
  obtain ⟨j,J⟩ := ZMod.ringHom_surjective (toZModPow (p:=5) k) c
  let x : lat n := ⟨Dv n 0 i j,(memD ..).mpr ⟨_,_,_,rfl⟩⟩
  exact ⟨x,(piVal n k 0 i j rfl).trans (Prod.ext I J)⟩
private lemma zeroRes (k : ℕ) (a : Z) : toZModPow k a=0 ↔ (5:Z)^k∣a := by
  rw [← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton]; rfl
private lemma ker (n k : ℕ) (x : lat n) : piD n k x=0 ↔
    ∃ a b c : Z, x.val=Dv n a (5^k*b) (5^k*c) := by
  obtain ⟨a,b,c,H⟩ := (memD ..).mp x.prop; rw [piVal n k a b c H]
  change ((_,_)=(0,0)) ↔ _; rw [Prod.ext_iff]; dsimp only; rw [zeroRes,zeroRes]
  constructor
  · rintro ⟨⟨j,rfl⟩,⟨l,rfl⟩⟩; exact ⟨a,j,l,H⟩
  · rintro ⟨i,j,l,J⟩; obtain ⟨_,B,C⟩ := eqV (H.symm.trans J)
    exact ⟨⟨j,Subtype.ext ((div_left_inj₀ (dn n)).mp B)⟩,
      ⟨l,Subtype.ext ((div_left_inj₀ (dn n)).mp C)⟩⟩
private lemma act (n : ℕ) (a b c i j k : Z) : ∃ e h l : Z,
    Rv n a b c*Dv n i j k=Dv n e (a*j+kZ n*h) (a*k+kZ n*l) := by
  obtain ⟨u,U⟩ := third; let m := kZ n
  refine ⟨a*i+2*u*b*j+6*(b*k+c*j)+2*c*k,m*b*i+b*k+c*j+18*c*k,m*c*i+u*b*j-c*k,?_⟩
  rw [mulV]; dsimp only [Dv]; congr 1
  · change _=(a:K)*i+2*(u:K)*b*j+6*(b*k+c*j)+2*c*k; rw [U]; field_simp [dn n]
  · change _=((a:K)*j+d n*(d n*b*i+b*k+c*j+18*c*k))/d n; field_simp [dn n]; ring
  · change _=((a:K)*k+d n*(d n*c*i+(u:K)*b*j-c*k))/d n; rw [U]; field_simp [dn n]; ring
private lemma prodD (n : ℕ) {r x : E} (R : r ∈ ringSet n) (X : x ∈ lat n) : r*x∈lat n := by
  obtain ⟨a,b,c,rfl⟩ := R; obtain ⟨i,j,k,rfl⟩ := (memD ..).mp X
  obtain ⟨l,h,o,T⟩ := act n a b c i j k; exact (memD ..).mpr ⟨_,_,_,T⟩
private noncomputable abbrev g1 (n : ℕ) := Dv n 0 1 0
private noncomputable abbrev g2 (n : ℕ) := Dv n 0 0 1
private lemma gen (n : ℕ) (a b c : Z) : ∃ r∈ringSet n, ∃ s∈ringSet n,
    Dv n a b c=r*g1 n+s*g2 n := by
  have isU (q : ℕ) (Q : Nat.Coprime 5 q) : IsUnit (q:Z) :=
    PadicInt.isUnit_iff.mpr (norm_natCast_eq_one_iff.mpr Q)
  obtain ⟨u,U⟩ := isU 6 (by decide); let f := u⁻¹.val
  have F : 6*(f:K)=1 := by
    have J : (u.val:Z)=6 := U; have h : 6*f=1 := by rw [← J]; exact u.mul_inv
    exact_mod_cast congrArg PadicInt.Coe.ringHom h
  -- (3t²−2−1)t=6 gives the constant term using a coefficient in 5ⁿS.
  refine ⟨Rv n (b-kZ n*a*f) 0 (a*f),⟨_,_,_,rfl⟩,Rv n c 0 0,⟨_,_,_,rfl⟩,?_⟩
  rw [mulV,mulV,addV]; dsimp only [Dv]; congr 1
  · push_cast; field_simp [dn n]; linear_combination -3*(a:K)*F
  · simp only [PadicInt.coe_one,PadicInt.coe_zero,PadicInt.coe_sub,PadicInt.coe_mul,kcoe]
    field_simp [dn n]; ring
  · push_cast; field_simp [dn n]; ring
private noncomputable abbrev M (n : ℕ) : Set E := {x | ∃ a b c : Z, x=Rv n (5*a) b c}
private noncomputable abbrev mD (n : ℕ) := AddSubgroup.closure {x : E | ∃ r∈M n, ∃ y∈lat n, x=r*y}
private lemma imageK (n : ℕ) (x : lat n) : piD n 1 x=0 ↔ x.val∈mD n := by
  let D := lat n; let H := (piD n 1).ker.map D.subtype
  have U : mD n≤H := by
    apply (AddSubgroup.closure_le _).mpr; rintro z ⟨_,⟨a,b,c,rfl⟩,y,Y,rfl⟩
    obtain ⟨i,j,k,rfl⟩ := (memD ..).mp Y; obtain ⟨v,h,l,T⟩ := act n (5*a) b c i j k
    have e : kZ n=5*(5:Z)^n := pow_succ' ..
    have W : _∈D := (memD ..).mpr ⟨_,_,_,T⟩; refine ⟨⟨_,W⟩,?_,rfl⟩
    change piD n 1 _=0; rw [ker]; refine ⟨v,a*j+5^n*h,a*k+5^n*l,?_⟩
    change Rv n (5*a) b c*Dv n i j k=_; rw [T,e,pow_one]; congr 1 <;> ring
  constructor
  · intro p; obtain ⟨a,b,c,h⟩ := (ker ..).mp p; rw [h,pow_one]
    have shift (a b c : Z) : Dv n a (5*b) (5*c)=Dv n a 0 0+Dv n 0 (5*b) (5*c) := by
      rw [addV]; dsimp only [Dv]; simp
    rw [shift]; apply (mD n).add_mem
    · obtain ⟨u,U⟩ := PadicInt.isUnit_iff.mpr (show ‖(6:Z)‖=1 from
        norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 6))
      let f := u⁻¹.val; have F : 6*(f:K)=1 := by
        have J : 6*f=1 := by rw [← U]; exact u.mul_inv
        exact_mod_cast congrArg PadicInt.Coe.ringHom J
      let r := Rv n (-kZ n*a*f) 0 (a*f)
      have A : r∈M n := ⟨-(5^n)*a*f,0,a*f,by
        dsimp only [r,kZ]; rw [pow_succ' (5:Z)]; congr 1; ring⟩
      have T : Dv n a 0 0=r*g1 n := by
        dsimp only [r]; rw [mulV]; dsimp only [Dv]; congr 1
        · push_cast; field_simp [dn n]; linear_combination -3*(a:K)*F
        · simp only [PadicInt.coe_one,PadicInt.coe_zero,PadicInt.coe_neg,PadicInt.coe_mul,kcoe]
          field_simp [dn n]; ring
        · push_cast; field_simp [dn n]; ring
      rw [T]; exact AddSubgroup.subset_closure ⟨_,A,_,(memD ..).mpr ⟨_,_,_,rfl⟩,rfl⟩
    · have A : Rv n 5 0 0∈M n := ⟨1,0,0,by rw [mul_one]⟩
      have T : Dv n 0 (5*b) (5*c)=Rv n 5 0 0*Dv n 0 b c := by
        rw [mulV]; dsimp only [Dv]; congr 1 <;>
          simp only [PadicInt.coe_zero,PadicInt.coe_mul] <;> field_simp [dn n] <;> ring
      rw [T]; exact AddSubgroup.subset_closure ⟨_,A,_,(memD ..).mpr ⟨_,_,_,rfl⟩,rfl⟩
  · intro h; obtain ⟨w,W,q⟩ := U h; exact (Subtype.ext q : w=x) ▸ W

private abbrev F5 := ZMod (5^1)
private noncomputable abbrev red5 := toZModPow (p:=5) 1
private lemma action (n : ℕ) (a b c : Z) (y z : lat n) (H : z.val = Rv n a b c * y.val) :
    piD n 1 z=red5 a • piD n 1 y := by
  obtain ⟨i,j,k,Y⟩ := (memD ..).mp y.prop; obtain ⟨e,h,l,T⟩ := act n a b c i j k
  have V := H.trans ((congrArg (Rv n a b c*·) Y).trans T); rw [piVal n 1 _ _ _ V,piVal n 1 i j k Y]
  have zero : red5 (kZ n)=0 := by rw [kZ,map_pow,map_ofNat,show (5:F5)=0 by decide]; simp
  simp only [map_add,map_mul,zero,zero_mul,add_zero]; rfl
private lemma line {a b c : F5} {v : F5 × F5}
    (A : (a, (0 : F5)) = b • v) (B : ((0 : F5), a) = c • v) : a=0 := by
  obtain ⟨x,y⟩ := v
  exact (show ∀ a b c x y : F5, (a,0)=b • (x,y) → (0,a)=c • (x,y) → a=0 by
    decide +kernel) _ _ _ _ _ A B
private lemma notCyclic (n : ℕ) (w : E) (W : w ∈ lat n) : ¬∀ y∈lat n, ∃ r∈ringSet n, y=r*w := by
  intro G; obtain ⟨x,X⟩ := piOnto n 1 (1,0); obtain ⟨y,Y⟩ := piOnto n 1 (0,1)
  obtain ⟨_,⟨a,b,c,rfl⟩,A⟩ := G x.val x.prop; obtain ⟨_,⟨d,e,f,rfl⟩,B⟩ := G y.val y.prop
  have J := line (X.symm.trans (action n a b c ⟨w,W⟩ x A)) (Y.symm.trans (action n d e f ⟨w,W⟩ y B))
  exact (by decide : (1:F5)≠0) J
private lemma noInverse (n : ℕ) : ¬∃ J : Set E,
    (AddSubgroup.closure {z | ∃ u∈J, ∃ w∈lat n,z=u*w}:Set E)=ringSet n := by
  rintro ⟨J,H⟩; let S := AddSubgroup.closure {z : E | ∃ u∈J, ∃ w∈lat n,z=u*w}
  have mulR (u : E) (U : u∈J) (x : lat n) : u*x.val∈ringSet n := by
    rw [← H]; exact AddSubgroup.subset_closure ⟨u,U,x.val,x.prop,rfl⟩
  let small : AddSubgroup E :=
    ((red5.toAddMonoidHom.comp (AddMonoidHom.fst Z (Z × Z))).ker).map (emb (d n))
  have le : S≤small := by
    apply (AddSubgroup.closure_le _).mpr; rintro z ⟨u,U,w,W,rfl⟩
    obtain ⟨a,b,c,R⟩ := mulR u U ⟨w,W⟩
    have scalar (x : lat n) : ∃ e : F5, red5 a • piD n 1 x=e • piD n 1 ⟨w,W⟩ := by
      obtain ⟨i,j,k,T⟩ := mulR u U x
      have Z : Rv n a b c*x.val∈lat n := prodD n ⟨_,_,_,rfl⟩ x.prop
      let z : lat n := ⟨_,Z⟩
      have eq : z.val=Rv n i j k*w := by change Rv n a b c*_=_; rw [← R,← T]; ring
      exact ⟨_,(action n a b c x z rfl).symm.trans (action n i j k ⟨w,W⟩ z eq)⟩
    obtain ⟨x,X⟩ := piOnto n 1 (1,0); obtain ⟨y,Y⟩ := piOnto n 1 (0,1)
    obtain ⟨s,A⟩ := scalar x; obtain ⟨t,B⟩ := scalar y; rw [X] at A; rw [Y] at B
    have h := line (by simpa using A) (by simpa using B)
    exact ⟨(a,b,c),h,R.symm⟩
  have one : (1:E)∈S := by
    change (1:E)∈(S:Set E); rw [show (S:Set E)=ringSet n from H]; exact ⟨1,0,0,by simp [Rv,v]⟩
  obtain ⟨⟨a,b,c⟩,D,T⟩ := le one
  have eq : Rv n a b c=v 1 0 0 := by rw [show v 1 0 0=1 by simp [v]]; exact T
  have A := (eqV eq).1; change (a:K)=1 at A; obtain rfl : a=1 := Subtype.ext A
  exact (by decide : (1:F5)≠0) ((map_one red5).symm.trans D)
private lemma qS (n : ℕ) (x : lat n) : piD n (n+1) x=0 ↔ ∃ a b c : Z, x.val=Ov a b c := by
  rw [ker]; constructor <;> rintro ⟨a,b,c,H⟩ <;> refine ⟨a,b,c,H.trans ?_⟩ <;>
    dsimp only [Dv,Ov] <;> congr 1 <;> simp only [PadicInt.coe_mul,kcoe] <;> field_simp [dn n]

/-- **The trace dual of $\mathbb Z_5+5^{n+1}\mathbb Z_5[t]$, where $t^3=t+2$, needs two
generators.**
Let $t^3=t+2$, $S=\mathbb Z_5[t]$, and $R=\mathbb Z_5+5^{n+1}S$. Its dual for the field
trace is generated over $R$ by $t/5^{n+1}$ and $(3t^2-2)/5^{n+1}$, not by one element.
Modulo $S$ it has two cyclic factors of order $5^{n+1}$. Modulo $\mathfrak m$ times the
dual, where $\mathfrak m=5\mathbb Z_5+5^{n+1}S$, it has two independent residue coordinates.
It has no fractional-ideal inverse.

Source: K. Conrad, [*The different ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf),
Theorems 3.9–3.10 and Example 3.12, p. 8, for the trace-dual construction. The entire
five-adic calculation for this cubic and its nonmaximal orders is derived here. -/
public theorem traceDual_five_adic_order_of_t_cubed_eq_t_add_two_needs_two_generators (n : ℕ) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let K := ℚ_[5]; let Z := ℤ_[5]; let P : K[X] := X^3-X-2; let E := AdjoinRoot P
    let t := AdjoinRoot.root P; let d := (5:K)^(n+1)
    let v (a b c : K) := AdjoinRoot.of P a+AdjoinRoot.of P b*t+AdjoinRoot.of P c*(3*t^2-2)
    let S := {x | ∃ a b c : Z, x=v a b c}; let R := {x | ∃ a b c : Z, x=v a (d*b) (d*c)}
    let m := {x | ∃ a b c : Z,x=v (5*a) (d*b) (d*c)}
    ∃ D : AddSubgroup E, Irreducible P ∧
      (∀ x, x∈D ↔ ∀ y∈R, Algebra.trace K E (x*y) ∈ Set.range (algebraMap Z K)) ∧
      (∀ x, x∈D ↔ ∃ a b c : Z, x=v a (b/d) (c/d)) ∧
      (∀ x, x∈D ↔ ∃ r∈R, ∃ s∈R,x=r*v 0 (1/d) 0+s*v 0 0 (1/d)) ∧
      (¬∃ w∈D, ∀ y∈D, ∃ r∈R,y=r*w) ∧
      (¬∃ J : Set E, (AddSubgroup.closure {z | ∃ u∈J, ∃ w∈D,z=u*w}:Set E)=R) ∧
      ∃ (s : D →+ ZMod (5^(n+1)) × ZMod (5^(n+1))) (q : D →+ ZMod (5^1) × ZMod (5^1)),
        Function.Surjective s ∧ Function.Surjective q ∧
        (∀ x : D,s x=0 ↔ x.val∈S) ∧
        (∀ x : D,q x=0 ↔ x.val∈AddSubgroup.closure {z | ∃ r∈m, ∃ y∈D,z=r*y}) ∧
        (∀ a b c : Z, ∀ x : D, x.val=v a (b/d) (c/d) → q x=(toZModPow 1 b,toZModPow 1 c)) := by
  classical
  refine ⟨lat n,irred,fun x ↦ (memD ..).trans (duality ..).symm,memD n,?_,?_,noInverse n,
    piD n (n+1),piD n 1,piOnto n (n+1),piOnto n 1,qS n,imageK n,piVal n 1⟩
  · intro x
    change x∈lat n ↔ ∃ r∈ringSet n, ∃ s∈ringSet n, x=r*v 0 (1/d n) 0+s*v 0 0 (1/d n)
    have A : g1 n=v 0 (1/d n) 0 := by
      dsimp only [g1,Dv]; rw [PadicInt.coe_zero,PadicInt.coe_one,zero_div]
    have B : g2 n=v 0 0 (1/d n) := by
      dsimp only [g2,Dv]; rw [PadicInt.coe_zero,PadicInt.coe_one,zero_div]
    rw [← A,← B]; constructor
    · intro X; obtain ⟨a,b,c,rfl⟩ := (memD ..).mp X; exact gen n a b c
    · rintro ⟨r,R,s,S,rfl⟩; exact (lat n).add_mem (prodD n R ((memD ..).mpr ⟨0,1,0,rfl⟩))
        (prodD n S ((memD ..).mpr ⟨0,0,1,rfl⟩))
  · rintro ⟨w,W,H⟩; exact notCyclic n w W H

end MetaMathlibExt
