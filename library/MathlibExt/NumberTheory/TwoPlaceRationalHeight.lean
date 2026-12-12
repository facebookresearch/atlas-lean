/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic

namespace MetaMathlibExt
open Polynomial
open scoped Polynomial
variable {F : Type*} [Field F]
private abbrev Pair (F : Type*) [Field F] := F[X] × F[X]
private def point (a : Option F) : F × F := a.elim (1,0) (fun z => (z,1))
private lemma point_ne (a : Option F) : point a ≠ 0 := by cases a <;> simp [point]
private def atC (P : Pair F) (i : ℕ) := (P.1.coeff i,P.2.coeff i)
private def dataR (A B : Option F) (d : ℕ) (P : Pair F) :=
  P.1.natDegree ≤ d ∧ P.2.natDegree ≤ d ∧ atC P d=point B ∧ ∃ u : Fˣ, atC P 0=(u : F) • point A
private abbrev Raw (A B : Option F) (d : ℕ) := {P : Pair F // dataR A B d P}
private abbrev Prim (A B : Option F) (d : ℕ) := {P : Raw A B d // IsCoprime P.val.1 P.val.2}
private abbrev Con (F : Type*) [Field F] (d : ℕ) := {g : F[X] // g.Monic ∧ g.natDegree=d ∧
    g.coeff 0≠0}
private lemma scaleInj (A : Option F) {u v : F} (eq : u • point A = v • point A) : u=v := by
  cases A with
  | none => simpa [point] using congrArg Prod.fst eq
  | some a => simpa [point] using congrArg Prod.snd eq
private lemma pointEq (A B : Option F) {u : Fˣ} (h : point B = (u : F) • point A) : A=B := by
  cases A <;> cases B <;> simp [point,Prod.ext_iff,smul_eq_mul] at h ⊢ <;> grind [Units.ne_zero]
private noncomputable def coords (d : ℕ) : {P : Pair F // P.1.natDegree ≤ d ∧ P.2.natDegree ≤ d} ≃
    (Fin (d+1) → F × F) := by
  let E := degreeLTEquiv F (d+1)
  have bd (p : F[X]) : p ∈ degreeLT F (d+1) ↔ p.natDegree ≤ d := by
    rw [degreeLT_succ_eq_degreeLE,mem_degreeLE,natDegree_le_iff_degree_le]
  exact
    { toFun := fun v j => atC v.val j.val
      invFun := fun w => ⟨((E.symm (fun j => (w j).1)).val,(E.symm (fun j => (w j).2)).val),
        (bd _).mp (E.symm _).2,(bd _).mp (E.symm _).2⟩
      left_inv := fun v => by
        apply Subtype.ext; apply Prod.ext
        · exact congrArg Subtype.val (E.symm_apply_apply ⟨v.val.1,(bd _).mpr v.2.1⟩)
        · exact congrArg Subtype.val (E.symm_apply_apply ⟨v.val.2,(bd _).mpr v.2.2⟩)
      right_inv := fun w => by
        funext j; apply Prod.ext
        · exact congrFun (E.apply_symm_apply (fun j => (w j).1)) j
        · exact congrFun (E.apply_symm_apply (fun j => (w j).2)) j }
private abbrev Ends (A B : Option F) (d : ℕ) := {w : Fin (d+1) → F × F //
  w (Fin.last d)=point B ∧ ∃ u : Fˣ, w 0=(u : F) • point A}
private noncomputable def rawEq (A B : Option F) (d : ℕ) : Raw A B d ≃ Ends A B d := by
  let E := @coords F _ d
  exact
    { toFun := fun x => ⟨E ⟨x.val,x.2.1,x.2.2.1⟩,x.2.2.2⟩
      invFun := fun w => let z := E.symm w.val; ⟨z.val,z.2.1,z.2.2,by
        have e := E.apply_symm_apply w.val
        exact ⟨(congrFun e (Fin.last d)).trans w.2.1, w.2.2.imp (fun u h => (congrFun e
            0).trans h)⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        let z : {P : Pair F // P.1.natDegree ≤ d ∧ P.2.natDegree ≤ d} := ⟨x.val,x.2.1,x.2.2.1⟩
        change (E.symm (E z)).val=z.val
        exact congrArg (fun t : {P : Pair F // P.1.natDegree ≤ d ∧ P.2.natDegree ≤ d} =>
            t.val) (E.symm_apply_apply z)
      right_inv := fun w => Subtype.ext (E.apply_symm_apply w.val) }
private noncomputable def packEnds {d : ℕ} (a b : F × F) (v : Fin d → F × F) : Fin (d+2) → F × F :=
  Fin.snoc (Fin.cons a v) b
omit [Field F] in
private lemma packMid {d : ℕ} (a b : F × F) (v : Fin d → F × F) (j : Fin d) :
    packEnds a b v j.succ.castSucc = v j := by unfold packEnds; rw [Fin.snoc_castSucc,Fin.cons_succ]
private noncomputable def endsPos (A B : Option F) (d : ℕ) : Ends A B (d+1) ≃ Fˣ × (Fin d →
    F × F) where
  toFun w := (w.2.2.choose,fun j => w.val j.succ.castSucc)
  invFun z := ⟨packEnds ((z.1:F) • point A) (point B) z.2,by simp [packEnds],z.1,by simp [packEnds]⟩
  left_inv w := by
    apply Subtype.ext; funext j; refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa [packEnds] using w.2.1.symm
    · refine Fin.cases ?_ (fun i => ?_) k
      · simpa [packEnds] using w.2.2.choose_spec.symm
      · exact packMid ..
  right_inv z := by
    apply Prod.ext
    · apply Units.ext; apply scaleInj A
      let w : Ends A B (d+1) := ⟨packEnds ((z.1:F) • point A) (point B) z.2,by simp [packEnds],
        z.1,by simp [packEnds]⟩
      exact w.2.2.choose_spec.symm.trans (by simp [w,packEnds])
    · funext j; exact packMid ..
private lemma rawCount (A B : Option F) (d : ℕ) [Fintype F] :
    Nat.card (Raw A B (d+1)) = (Fintype.card F-1)*(Fintype.card F)^(2*d) := by
  classical
  rw [Nat.card_congr ((rawEq A B _).trans (endsPos A B d)),Nat.card_prod,Nat.card_eq_fintype_card]
  simp [Nat.card_eq_fintype_card, Fintype.card_units, pow_mul,pow_two]
private lemma rawZero (A B : Option F) [DecidableEq F] : Nat.card (Raw A B 0) = if A=B then
    1 else 0 := by
  classical
  rw [Nat.card_congr (rawEq A B 0)]; split_ifs with h
  · subst B; apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨fun _ => point A,rfl,1,by simp⟩,fun w => ?_⟩; apply Subtype.ext; funext j
    exact (congrArg w.val (show j=Fin.last 0 by apply Fin.ext; omega)).trans w.2.1
  · have emp : IsEmpty (Ends A B 0) := ⟨fun w => h (pointEq A B (w.2.1.symm.trans
      w.2.2.choose_spec))⟩
    simp

private noncomputable def scaleP (g : F[X]) (P : Pair F) := (g*P.1,g*P.2)
private lemma mulRaw (A B : Option F) {e d : ℕ} (g : Con F e) (v : Raw A B d) :
    dataR A B (e+d) (scaleP g.val v.val) := by
  obtain ⟨gm,gd,g0⟩ := g.2
  obtain ⟨ha,hb,top,u,low⟩ := v.2
  refine ⟨le_trans natDegree_mul_le (Nat.add_le_add gd.le ha),
    le_trans natDegree_mul_le (Nat.add_le_add gd.le hb),?_,?_,?_⟩
  · change ((g.val*v.val.1).coeff _,(g.val*v.val.2).coeff _)=_
    rw [coeff_mul_add_eq_of_natDegree_le gd.le ha,coeff_mul_add_eq_of_natDegree_le gd.le hb,
      show g.val.coeff e=1 from (congrArg g.val.coeff gd).symm.trans gm.coeff_natDegree,
      one_mul,one_mul]; exact top
  · exact Units.mk0 _ g0*u
  · change ((g.val*v.val.1).coeff 0,(g.val*v.val.2).coeff 0)=_
    rw [mul_coeff_zero,mul_coeff_zero]; change (g.val.coeff 0) • atC v.val 0=_
    rw [low,smul_smul]; rfl
open scoped Classical in
private lemma commonMonic {g : F[X]} (hm : g.Monic) {u v : F[X]} (hc : IsCoprime u v) :
    GCDMonoid.gcd (g*u) (g*v)=g := by
  rw [gcd_mul_left, hm.normalize_eq_self, show GCDMonoid.gcd u v=1 from (normalize_gcd u
      v).symm.trans (normalize_eq_one.mpr ((gcd_isUnit_iff _ _).mpr hc)), mul_one]
private noncomputable def mulAll (A B : Option F) (d : ℕ) :
    (Σ i : Fin (d+1), Con F i.val × Prim A B (d-i.val)) → Raw A B d := fun ⟨i,g,v⟩ =>
  ⟨scaleP g.val v.val.val,by
    have h := mulRaw A B g v.val
    simpa [Nat.add_sub_of_le (show i.val≤d by omega)] using h⟩
private lemma mulBij (A B : Option F) (d : ℕ) : Function.Bijective (mulAll A B d) := by
  classical
  constructor
  · rintro ⟨i,⟨g,v⟩⟩ ⟨j,⟨h,w⟩⟩ eq
    have fst := congrArg (fun z : Raw A B d => z.val.1) eq
    have snd := congrArg (fun z : Raw A B d => z.val.2) eq
    change g.val*v.val.val.1=h.val*w.val.val.1 at fst
    change g.val*v.val.val.2=h.val*w.val.val.2 at snd
    have G : g.val=h.val := by rw [← commonMonic g.2.1 v.2,fst,snd,commonMonic h.2.1 w.2]
    have ij : i=j := Fin.ext (g.2.2.1.symm.trans ((congrArg natDegree G).trans h.2.2.1))
    subst j; have gh : g=h := Subtype.ext G; subst h
    have vw : v=w := Subtype.ext (Subtype.ext (Prod.ext (mul_left_cancel₀ g.2.1.ne_zero fst)
      (mul_left_cancel₀ g.2.1.ne_zero snd))); subst w; rfl
  · rintro ⟨⟨P,Q⟩,pd,qd,top,u,low⟩
    let g := GCDMonoid.gcd P Q
    have gz : g≠0 := by
      intro hz; obtain ⟨rfl,rfl⟩ := (gcd_eq_zero_iff _ _).mp hz
      apply point_ne B; change point B = (0,0); simpa [atC] using top.symm
    have gm : g.Monic := by
      rw [show g = normalize g from (normalize_gcd P Q).symm]; exact monic_normalize gz
    let U := P/g; let V := Q/g
    have pu : g*U=P := EuclideanDomain.mul_div_cancel' gz (gcd_dvd_left P Q)
    have qv : g*V=Q := EuclideanDomain.mul_div_cancel' gz (gcd_dvd_right P Q)
    have gi : g.natDegree ≤ d := by
      by_cases pz : P=0
      · have qn : Q≠0 := fun qz => gz (by simp [g,pz,qz])
        exact (natDegree_le_of_dvd (gcd_dvd_right P Q) qn).trans qd
      · exact (natDegree_le_of_dvd (gcd_dvd_left P Q) pz).trans pd
    have bound (Z : F[X]) (h : (g*Z).natDegree ≤ d) : Z.natDegree ≤ d-g.natDegree := by
      rcases eq_or_ne Z 0 with rfl|zn
      · simp
      · rw [natDegree_mul gz zn] at h; omega
    have du := bound U (pu ▸ pd); have dv := bound V (qv ▸ qd)
    have gd := Nat.add_sub_of_le gi
    have hi : atC (U,V) (d-g.natDegree) = point B := by
      rw [← top]; change (_,_) = (P.coeff d,Q.coeff d); rw [← pu,← qv]
      conv_rhs => rw [← gd]
      rw [coeff_mul_add_eq_of_natDegree_le le_rfl du, coeff_mul_add_eq_of_natDegree_le
          le_rfl dv, gm.coeff_natDegree, one_mul, one_mul]
    have low' : g.coeff 0 • atC (U,V) 0 = (u : F) • point A := by
      rw [← low]
      change (_,_) = (P.coeff 0,Q.coeff 0)
      rw [← pu,← qv,mul_coeff_zero,mul_coeff_zero]
      rfl
    have ne0 : g.coeff 0 ≠ 0 := by
      intro z; rw [z,zero_smul] at low'; apply point_ne A
      simpa [smul_smul] using congrArg (fun v : F × F => (↑u⁻¹ : F) • v) low'.symm
    let a := Units.mk0 _ ne0
    have lo : atC (U,V) 0 = (↑(a⁻¹*u):F) • point A := by
      change (a:F) • _ = _ at low'
      simpa [smul_smul] using congrArg (fun v : F × F => (↑a⁻¹:F) • v) low'
    refine ⟨⟨⟨g.natDegree,by omega⟩,⟨g,gm,rfl,ne0⟩,⟨⟨(U,V),du,dv,hi,_,lo⟩,
      isCoprime_div_gcd_div_gcd_of_gcd_ne_zero gz⟩⟩,Subtype.ext (Prod.ext pu qv)⟩


private abbrev Mon (F : Type*) [Field F] (d : ℕ) := {g : F[X] // g.Monic ∧ g.natDegree=d}
private noncomputable def monE (d : ℕ) : Mon F d ≃ (Fin d → F) :=
  (monicEquivDegreeLT d).trans (degreeLTEquiv F d).toEquiv
private instance monFinite [Finite F] (d : ℕ) : Finite (Mon F d) := Finite.of_equiv _ (monE d).symm
private instance conFinite [Finite F] (d : ℕ) : Finite (Con F d) :=
  Finite.of_injective (fun g => (⟨g.val, g.2.1, g.2.2.1⟩ : Mon F d)) (fun _ _ e =>
      Subtype.ext (congrArg (fun t : Mon F d => t.val) e))
private instance rawFinite [Finite F] (A B : Option F) (d : ℕ) : Finite (Raw A B d) :=
  Finite.of_equiv _ (rawEq A B d).symm
private lemma conZero : Nat.card (Con F 0)=1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨1, monic_one, natDegree_one, by simp⟩, fun g => Subtype.ext
      (eq_one_of_monic_natDegree_zero g.2.1 g.2.2.1)⟩
private lemma conCount [Fintype F] (d : ℕ) : Nat.card (Con F (d+1))=(Fintype.card
    F-1)*Fintype.card F^d := by
  classical
  let Z := {g : Mon F (d+1) // g.val.coeff 0 = 0}
  let O := {g : Mon F (d+1) // g.val.coeff 0 ≠ 0}
  let push (g : Mon F d) : Z := ⟨⟨X*g.val,monic_X.mul g.2.1,by
    rw [natDegree_mul X_ne_zero g.2.1.ne_zero,natDegree_X,g.2.2]; omega⟩,by simp [mul_coeff_zero]⟩
  have ep : Function.Bijective push := by
    constructor
    · exact fun a b h => Subtype.ext (mul_left_cancel₀ X_ne_zero (congrArg (fun u : Z =>
        u.val.val) h))
    · rintro ⟨g,hg⟩; obtain ⟨h,e⟩ := X_dvd_iff.mpr hg
      have hn : h≠0 := fun hz => g.2.1.ne_zero (by simp [e,hz])
      have mo : h.Monic := by
        have m := g.2.1; rw [e,Monic,leadingCoeff_mul,leadingCoeff_X,one_mul] at m; exact m
      have rd := g.2.2; rw [e,natDegree_mul X_ne_zero hn,natDegree_X] at rd
      exact ⟨⟨h,mo,by omega⟩,Subtype.ext (Subtype.ext e.symm)⟩
  let eqv : Con F (d+1) ≃ O := ⟨fun g => ⟨⟨g.val,g.2.1,g.2.2.1⟩,g.2.2.2⟩,
    fun g => ⟨g.val.val,g.val.2.1,g.val.2.2,g.2⟩,fun _ => rfl,fun _ => rfl⟩
  have mc (k : ℕ) : Nat.card (Mon F k) = Fintype.card F^k := by
    simp [Nat.card_congr (monE k), Nat.card_eq_fintype_card]
  have zc : Nat.card Z=Fintype.card F^d := (Nat.card_congr (Equiv.ofBijective push
      ep)).symm.trans (mc d)
  have sum := Nat.card_congr (Equiv.sumCompl fun g : Mon F (d+1) => g.val.coeff 0=0)
  rw [Nat.card_sum,mc] at sum
  change Nat.card Z+Nat.card O=_ at sum
  have qq := Fintype.card_pos (α := F); have pred : Fintype.card F-1+1=Fintype.card F := by omega
  rw [Nat.card_congr eqv]; rw [zc,pow_succ] at sum
  nlinarith [congrArg (fun t => t * Fintype.card F ^ d) pred]
private lemma convolution [Finite F] (A B : Option F) (d : ℕ) :
    Nat.card (Raw A B d) = ∑ i ∈ Finset.range (d+1), Nat.card (Con F i)*Nat.card (Prim A B
        (d-i)) := by
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ (mulBij A B d)),Nat.card_sigma]
  simp only [Nat.card_prod]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => Nat.card (Con F i)*Nat.card (Prim A B (d-i))) _
private lemma recCount [Fintype F] (A B : Option F) (d : ℕ) :
    let q := Fintype.card F
    let T (n : ℕ) := Nat.card (Raw A B n)
    let U (n : ℕ) := Nat.card (Prim A B n)
    U (d+1)+q*T d=T (d+1)+U d := by
  classical
  let q := Fintype.card F
  let T (n : ℕ) := Nat.card (Raw A B n)
  let U (n : ℕ) := Nat.card (Prim A B n)
  let G (i : ℕ) := Nat.card (Con F i)
  have convSucc (j : ℕ) : T (j+1)=U (j+1)+(∑ i ∈ Finset.range (j+1),G (i+1)*U (j-i)) := by
    dsimp only [T,U,G]
    rw [convolution, Finset.sum_range_succ']
    simp only [conZero,one_mul,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    omega
  cases d with
  | zero =>
    have r : T 1 = U 1 + (q-1)*U 0 := by simpa [G,q,conCount] using convSucc 0
    have t : T 0=U 0 := by simpa [T,U,conZero] using convolution (F := F) A B 0
    change U 1+q*T 0=T 1+U 0
    rw [r,t]
    have pos : 0<q := Fintype.card_pos
    nlinarith [Nat.sub_add_cancel (show 1≤q by omega),Nat.add_mul (q-1) 1 (U 0)]
  | succ d =>
    have r := convSucc (d+1); rw [Finset.sum_range_succ'] at r
    have c (i : ℕ) : G (i+1+1)=q*G (i+1) := by simp [G,q,conCount,pow_succ]; ring
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,c,mul_assoc,← Finset.mul_sum] at r
    have rhs := convSucc d
    change U (d+1+1)+q*T (d+1)=T (d+1+1)+U (d+1)
    rw [r,rhs,show G 1=q-1 by simpa [G,q] using conCount (F := F) 0]
    have pos : 0<q := Fintype.card_pos
    have e : q=(q-1)+1 := by omega
    nlinarith [congrArg (fun t => t*U (d+1)) e]
private lemma countDone [Fintype F] [DecidableEq F] (A B : Option F) (d : ℕ) :
    let q := Fintype.card F
    (q+1)*Nat.card (Prim A B (d+1)) + (if A=B then (q-1)*q else 0) =
      (q-1)*q^(2*d+1) + (if A=B then 0 else q-1) := by
  let q := Fintype.card F; let U (k : ℕ) := Nat.card (Prim A B k)
  have qp : 0<q := Fintype.card_pos
  have r (k : ℕ) := recCount (F := F) A B k
  have raw (k : ℕ) := rawCount (F := F) A B k
  have re (k : ℕ) : U (k+2) + q*((q-1)*q^(2*k))=(q-1)*q^(2*(k+1))+U (k+1) := by
    simpa only [raw] using r (k+1)
  have r0 : Nat.card (Raw A B 0) = Nat.card (Prim A B 0) := by
    simpa [conZero] using convolution (F := F) A B 0
  change (q+1)*U (d+1)+_= (q-1)*q^(2*d+1)+_
  induction d with
  | zero =>
    have h := r 0; simp only [raw 0, Nat.mul_zero,pow_zero,mul_one,rawZero,← r0] at h
    change U 1+q*(if A=B then 1 else 0)=q-1+(if A=B then 1 else 0) at h
    by_cases eq : A=B <;> simp [eq] at h ⊢ <;> nlinarith [Nat.sub_add_cancel (show 1≤q by omega)]
  | succ k ih =>
    have h := re k
    rw [show 2*(k+1)=2*k+2 by omega,pow_add] at h
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
    rw [pow_succ] at ih; rw [pow_succ q (2*k)]
    nlinarith [congrArg (fun t => (q+1)*t) h, Nat.sub_add_cancel (show 1≤q by omega)]

private noncomputable def value (A B : Option F) (d : ℕ) (v : Prim A B (d + 1)) : RatFunc F :=
  algebraMap F[X] (RatFunc F) v.val.val.1 / algebraMap F[X] (RatFunc F) v.val.val.2
private lemma denNZ (A B : Option F) (d : ℕ) (v : Prim A B (d + 1)) : v.val.val.2≠0 := by
  obtain ⟨_,_,hi,_,_⟩ := v.val.2
  intro h; have iu := v.2; rw [h,isCoprime_zero_right] at iu
  have deg := natDegree_eq_zero_of_isUnit iu
  have ne : point B ≠ 0 := point_ne B
  apply ne
  rw [← hi]
  change (_,_)=(0,0)
  rw [h,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega : v.val.val.1.natDegree < d+1)]
private lemma valueInj (A B : Option F) (d : ℕ) : Function.Injective (value A B d) := by
  classical
  intro x y e
  let P := x.val.val.1; let Q := x.val.val.2; let S := y.val.val.1; let T := y.val.val.2
  let ι := algebraMap F[X] (RatFunc F); have ii := IsFractionRing.injective F[X] (RatFunc F)
  have qn : Q≠0 := denNZ A B d x; have tn : T≠0 := denNZ A B d y
  have eq : P*T=S*Q := ii (by
    rw [map_mul,map_mul]
    exact (div_eq_div_iff ((map_ne_zero_iff ι ii).mpr qn) ((map_ne_zero_iff ι ii).mpr tn)).mp e)
  have cop : IsCoprime Q P := x.2.symm
  have cop' : IsCoprime T S := y.2.symm
  have dv : Q∣T := cop.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left Q S)
  have dv' : T∣Q := cop'.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_left T P)
  obtain ⟨h,et⟩ := dv
  have hu : IsUnit h := by
    apply isUnit_iff_dvd_one.mpr; apply (mul_dvd_mul_iff_left qn).mp; simpa [et] using dv'
  let c := h.coeff 0
  have hc : C c=h := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu) |>.symm
  have ep : S=P*h := mul_left_cancel₀ qn (by rw [et] at eq; linear_combination -eq)
  have htop := y.val.2.2.2.1.trans x.val.2.2.2.1.symm
  change atC (S,T) (d+1)=atC (P,Q) (d+1) at htop
  rw [ep,et,← hc] at htop
  have mult : c • point B = (1:F) • point B := by
    rw [one_smul,← x.val.2.2.2.1]; change (c*P.coeff _,c*Q.coeff _)=_
    simpa [atC,coeff_mul_C,mul_comm] using htop
  have c1 := scaleInj B mult
  have h1 : h=1 := hc.symm.trans (by rw [c1,map_one])
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · exact (ep.trans (by rw [h1,mul_one])).symm
  · exact (et.trans (by rw [h1,mul_one])).symm

/-- **Two prescribed values of a rational function of exact degree.**
In $\mathbb F_q(T)$, prescribe the projective
values at zero and infinity, allowing a pole at either point. Among maps of degree $d>0$, the
number with those values is $(q-1)(q^{2d-1}-q)/(q+1)$ if the two targets are equal and
$(q-1)(q^{2d-1}+1)/(q+1)$ otherwise. Degree means the maximum of the two reduced polynomial
degrees.
For degree three over $\mathbb F_3$ the counts are respectively 120 and 122.

Source: background on valuations and approximation only, Andrew Sutherland, MIT 18.785 Number Theory
I, Fall 2021, Problem Set 1, Problem 2(a)–(f), p. 2,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet1.pdf#page=2>, on the absolute values, and
Problem Set 4, Problem 2(c), p. 2,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet4.pdf#page=2>, on weak approximation. The
exact two-place interpolation count is derived here. -/
public theorem two_place_evaluation_fibers_at_exact_rational_height {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (A B : Option F) (d : ℕ) :
    let v (a : Option F) := a.elim (1,0) (fun z => (z,1))
    let q := Fintype.card F
    let count := Nat.card {f : RatFunc F // ∃ P Q : F[X], IsCoprime P Q ∧
      P.natDegree ≤ d+1 ∧ Q.natDegree ≤ d+1 ∧ (P.coeff (d+1),Q.coeff (d+1))=v B ∧
      (∃ u : Fˣ, (P.coeff 0,Q.coeff 0)=(u : F) • v A) ∧
      f = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) Q}
    (q+1)*count + (if A=B then (q-1)*q else 0) = (q-1)*q^(2*d+1)+(if A=B then 0 else q-1) := by
  dsimp only
  let S := {f : RatFunc F | ∃ P Q : F[X], IsCoprime P Q ∧ P.natDegree ≤ d+1 ∧ Q.natDegree ≤ d+1 ∧
      (P.coeff (d+1),Q.coeff (d+1))=point B ∧ (∃ u : Fˣ,(P.coeff 0,Q.coeff 0)=(u : F) • point A) ∧
      f=algebraMap F[X] (RatFunc F) P/algebraMap F[X] (RatFunc F) Q}
  have set : S=Set.range (value A B d) := by
    ext f; constructor
    · rintro ⟨P,Q,c,h₁,h₂,h₃,h₄,rfl⟩; exact ⟨⟨⟨(P,Q),h₁,h₂,h₃,h₄⟩,c⟩,rfl⟩
    · rintro ⟨v,rfl⟩; exact ⟨_,_,v.2,v.val.2.1,v.val.2.2.1,v.val.2.2.2.1,v.val.2.2.2.2,rfl⟩
  have card : Nat.card S=Nat.card (Prim A B (d+1)) := by
    rw [set]; exact (Nat.card_congr (Equiv.ofInjective _ (valueInj A B d))).symm
  exact card ▸ countDone A B d
end MetaMathlibExt
