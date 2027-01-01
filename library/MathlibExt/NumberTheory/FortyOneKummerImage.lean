/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CongruentNumber
public import MathlibExt.NumberTheory.CongruentNumberRationalTorsion
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

namespace MetaMathlibExt
local notation "curve" => WeierstrassCurve.toAffine (WeierstrassCurve.congruentNumberCurve (41 : ℚ))
namespace FortyOneDescent
open WeierstrassCurve WeierstrassCurve.Affine
private abbrev G := (curve).Point
private def pt (x y : ℚ) (h : y ^ 2 = x ^ 3 - 41 ^ 2 * x) : G := by
  apply Point.some x y; rw [Affine.nonsingular_iff,Affine.equation_iff]
  change (y^2+0*x*y+0*y=x^3+0*x^2+(-(41:ℚ)^2)*x+0) ∧ _
  constructor
  · linear_combination h
  · by_contra! bad; obtain ⟨e,f⟩ := bad
    dsimp [WeierstrassCurve.congruentNumberCurve, WeierstrassCurve.toAffine] at e f; have hy : y=0 := by linarith
    rw [hy] at h; have roots : x*(x-41)*(x+41)=0 := by linear_combination -h
    rcases mul_eq_zero.mp roots with t|t
    · rcases mul_eq_zero.mp t with t|t <;> nlinarith
    · nlinarith
/-- The two coordinates of full two-descent, using the derivative at a zero factor. -/
@[expose] public def pair : (curve).Point → ℚ × ℚ
  | .zero => (1,1)
  | .some x _ _ => (if x=0 then -1681 else x,if x= -41 then 3362 else x+41)
private def sgn (a : Bool) : ℚ := if a then -1 else 1
private def factor (a : Bool) (p : ℕ) : ℚ := if a then p else 1
/-- The sixteen descent representatives indexed by sign and parity coordinates. -/
@[expose] public def representatives (i : Fin 4 → Bool) : ℚ × ℚ :=
  ((if i 0 then -1 else 1)*(if i 1 then 41 else 1),
   (if i 2 then 2 else 1)*(if i 3 then 41 else 1))
/-- Test whether both ratios are squares. For pairs with all coordinates nonzero,
this is equality modulo nonzero rational squares. -/
@[expose] public def same (a b : ℚ × ℚ) := IsSquare (a.1/b.1) ∧ IsSquare (a.2/b.2)
private noncomputable def bit (a : ℚ) (p : ℕ) := decide (padicValRat p a % 2=1)
private noncomputable def bits (a : ℚ × ℚ) : Fin 4 → Bool :=
  ![decide (a.1<0),bit a.1 41,bit a.2 2,bit a.2 41]
private lemma evenAt (p : ℕ) [Fact p.Prime] (u b c y : ℚ) (hb : b ≠ 0) (hc : c ≠ 0)
    (ub : u + b ≠ 0) (uc : u + c ≠ 0) (un : u ≠ 0) (vb : padicValRat p b = 0)
    (vc : padicValRat p c = 0)
    (eq : y ^ 2 = u * (u + b) * (u + c)) : Even (padicValRat p u) := by
  have h := congrArg (padicValRat p) eq
  rw [padicValRat.pow,padicValRat.mul (mul_ne_zero un ub) uc,padicValRat.mul un ub] at h
  rcases lt_trichotomy (padicValRat p u) 0 with neg|z|pos
  · have a := padicValRat.add_eq_of_lt ub un hb (vb ▸ neg)
    have d := padicValRat.add_eq_of_lt uc un hc (vc ▸ neg)
    rw [a,d] at h; unfold Even; exact ⟨padicValRat p y-padicValRat p u,by omega⟩
  · rw [z]; exact ⟨0,rfl⟩
  · have a := padicValRat.add_eq_of_lt ((add_comm b u) ▸ ub) hb un (vb ▸ pos)
    have d := padicValRat.add_eq_of_lt ((add_comm c u) ▸ uc) hc un (vc ▸ pos)
    rw [add_comm b u,vb] at a; rw [add_comm c u,vc] at d; rw [a,d] at h
    exact ⟨padicValRat p y,by omega⟩
private lemma vp (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    padicValRat p (q:ℚ)=if p=q then 1 else 0 := by
  split_ifs with e
  · subst q; exact padicValRat.self hp.one_lt
  · rw [padicValRat.of_nat,Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr
      (fun h => e ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))))]; rfl
private lemma squareRep (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q) (a : ℚ) (ha : a ≠ 0)
    (outside : ∀ r : ℕ,r.Prime → r≠p → r≠q → Even (padicValRat r a)) :
    IsSquare (a/(sgn (decide (a<0))*factor (bit a p) p*factor (bit a q) q)) := by
  have nz (i) (r : ℕ) (h : r.Prime) : factor i r≠0 := by cases i <;> simp [factor,h.ne_zero]
  have sn : sgn (decide (a<0))≠0 := by unfold sgn; split_ifs <;> norm_num
  apply Rat.isSquare_iff_even_factorization.mpr; constructor
  · have fp (i) (r : ℕ) (h : r.Prime) : 0<factor i r := by cases i <;> simp [factor,h.pos]
    rw [div_mul_eq_div_div,div_mul_eq_div_div]; apply div_nonneg _ (fp _ _ hq).le
    apply div_nonneg _ (fp _ _ hp).le; by_cases h : a<0
    · simp only [sgn,decide_eq_true h,ite_true]; exact div_nonneg_of_nonpos h.le (by norm_num)
    · simp [sgn,h,not_lt.mp h]
  · intro r hr; let inst : Fact r.Prime := ⟨hr⟩
    have vs : padicValRat r (sgn (decide (a<0)))=0 := by unfold sgn; split_ifs <;> simp
    have vf (i : Bool) (n : ℕ) (hn : n.Prime) : padicValRat r (factor i n)=
        if i=true ∧ r=n then 1 else 0 := by cases i <;> simp [factor,vp r n hr hn]
    rw [padicValRat.div ha (mul_ne_zero (mul_ne_zero sn (nz _ _ hp)) (nz _ _ hq)),
      padicValRat.mul (mul_ne_zero sn (nz _ _ hp)) (nz _ _ hq),padicValRat.mul sn (nz _ _ hp),
      vs,vf _ p hp,vf _ q hq]; unfold bit
    by_cases rp : r=p <;> by_cases rq : r=q
    · exact False.elim (pq (rp.symm.trans rq))
    · subst r
      simp only [decide_eq_true_eq,eq_self,and_true,rq,and_false,ite_false,zero_add,add_zero]
      split_ifs <;> exact ⟨padicValRat p a / 2,by omega⟩
    · subst r
      simp only [decide_eq_true_eq,eq_self,and_true,rp,and_false,ite_false,zero_add,add_zero]
      split_ifs <;> exact ⟨padicValRat q a / 2,by omega⟩
    · simpa only [rp,rq,and_false,ite_false,zero_add,sub_zero] using outside r hr rp rq
private lemma upper (x y : ℚ) (h : y ^ 2 = x * (x + 41) * (x - 41))
    (nx : x ≠ 0) (np : x + 41 ≠ 0) (nm : x - 41 ≠ 0) :
    same (x,x+41) (representatives (bits (x,x+41))) := by
  have plus : 0<x+41 := by
    by_contra! he; have n := lt_of_le_of_ne he np
    have m := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith : x<0) n)
      (by linarith : x-41<0)
    nlinarith
  have v41 (p) (hp : p.Prime) (n : p≠41) : padicValRat p 41=0 := by
    simpa [n] using vp p 41 hp (by decide)
  have ev (p) (hp : p.Prime) (n : p≠41) : Even (padicValRat p x) := by
    let primeP : Fact p.Prime := ⟨hp⟩
    apply evenAt p x 41 (-41) y (by norm_num) (by norm_num) np
      (by simpa [sub_eq_add_neg] using nm) nx (v41 _ hp n)
    · rw [padicValRat.neg,v41 _ hp n]
    · simpa only [sub_eq_add_neg] using h
  have other (p) (hp : p.Prime) (r : p≠2) (s : p≠41) : Even (padicValRat p (x+41)) := by
    let primeP : Fact p.Prime := ⟨hp⟩
    apply evenAt p (x+41) (-41) (-82) y (by norm_num) (by norm_num) (by simpa using nx)
      (by convert nm using 1; ring) np (by rw [padicValRat.neg,v41 _ hp s])
    · rw [padicValRat.neg,show (82:ℚ)=2*41 by norm_num,
        padicValRat.mul (by norm_num) (by norm_num),v41 _ hp s]
      simpa [r] using vp p 2 hp (by decide)
    · convert h using 1; ring
  have h2 : bit x 2=false := by obtain ⟨a,ha⟩ := ev 2 (by decide) (by decide); simp [bit,ha]; omega
  have e := squareRep 2 41 (by decide) (by decide) (by decide) x nx (fun p hp _ n => ev p hp n)
  have f := squareRep 2 41 (by decide) (by decide) (by decide) (x+41) np other
  change IsSquare (x/(sgn (decide (x<0))*factor (bit x 41) 41)) ∧
    IsSquare ((x+41)/(factor (bit (x+41) 2) 2*factor (bit (x+41) 41) 41))
  exact ⟨by simpa [h2,factor] using e,by simpa [sgn,not_lt_of_ge plus.le] using f⟩

private abbrev Ix := Fin 4 → Bool
private def t0 := pt 0 0 (by norm_num)
private def t1 := pt (-41) 0 (by norm_num)
private def p := pt (-9) 120 (by norm_num)
private def q := pt (-64/25) (8184/125) (by norm_num)
private def gen : Fin 4 → G := ![t0,t1,p,q]
private def witness (i : Ix) := (if i 0 then t0 else 0)+(if i 1 then t1 else 0)+
  (if i 2 then p else 0)+(if i 3 then q else 0)
private def truth (b : Bool) (P : Prop) [Decidable P] := decide P=b
private instance decSame (a b : ℚ × ℚ) : Decidable (same a b) := by unfold same; infer_instance
private lemma nzRep (i : Ix) : (representatives i).1≠0 ∧ (representatives i).2≠0 :=
  (by decide +kernel : ∀ j : Ix, (representatives j).1≠0 ∧ (representatives j).2≠0) i
private lemma nzPair (x : G) : (pair x).1≠0 ∧ (pair x).2≠0 := by
  cases x with
  | zero => decide +kernel
  | some x y h =>
    simp only [pair]; constructor <;> split_ifs <;> first
    | assumption
    | (solve | norm_num)
    | intro k; apply ‹x≠ -41›; linarith
private lemma sameRefl (a : ℚ × ℚ) (h : a.1 ≠ 0 ∧ a.2 ≠ 0) : same a a := by
  unfold same; simp [h.1,h.2]
private lemma flip {a b : ℚ × ℚ} (h : same a b) : same b a := by
  exact ⟨by simpa only [inv_div] using h.1.inv,by simpa only [inv_div] using h.2.inv⟩
private lemma join {a b c : ℚ × ℚ} (h : same a b) (k : same b c)
    (nb : b.1 ≠ 0 ∧ b.2 ≠ 0) : same a c := by
  exact ⟨by simpa only [div_mul_div_cancel₀ nb.1] using h.1.mul k.1,
    by simpa only [div_mul_div_cancel₀ nb.2] using h.2.mul k.2⟩
private lemma realize (i : Ix) : ∃ j : Ix,same (pair (witness j)) (representatives i) :=
  (by decide +kernel : ∀ i : Ix, ∃ j : Ix,same (pair (witness j)) (representatives i)) i
private lemma uniqueRep (i j : Ix) (h : same (representatives i) (representatives j)) : i=j :=
  (by decide +kernel : ∀ i j : Ix,same (representatives i) (representatives j) → i=j) i j h
private lemma isRep (z : G) : ∃ i : Ix,same (pair z) (representatives i) := by
  cases z with
  | zero => exact ⟨![false,false,false,false],by decide +kernel⟩
  | some x y h =>
    have eq := (Affine.equation_iff ..).mp h.1
    have he : y^2=x*(x+41)*(x-41) := by simp only [WeierstrassCurve.congruentNumberCurve, WeierstrassCurve.toAffine] at eq; linear_combination eq
    by_cases a : x=0
    · subst x; exact ⟨![true,false,false,true],by dsimp only [pair]; decide +kernel⟩
    by_cases b : x= -41
    · subst x; exact ⟨![true,true,true,false],by change same (-41,3362) _; decide +kernel⟩
    by_cases c : x=41
    · subst x; exact ⟨![false,true,true,true],by dsimp only [pair]; decide +kernel⟩
    refine ⟨bits (x,x+41),?_⟩; simpa only [pair,ite_eq_right a,ite_eq_right b] using
      upper x y he a (by intro h; apply b; linarith) (sub_ne_zero.mpr c)
private noncomputable def label (z : G) := (isRep z).choose
private lemma labelIff (a b : G) : same (pair a) (pair b) ↔ label a=label b := by
  have ha := (isRep a).choose_spec; have hb := (isRep b).choose_spec
  constructor
  · intro h; exact uniqueRep _ _ (join (join (flip ha) h (nzPair _)) hb (nzPair _))
  · intro e; change same (pair a) (representatives (label a)) at ha
    rw [e] at ha; exact join ha (flip hb) (nzRep _)
private abbrev twice (A : Type*) [AddCommGroup A] := (nsmulAddMonoidHom (α:=A) 2).range
private abbrev Descent := ∀ x y : G, same (pair x) (pair y) ↔ ∃ z : G, x-y=2 • z
private lemma quotientSize (hd : Descent) : (twice G).index=16 := by
  have key (x y : G) : ((x : G ⧸ twice G)=y) ↔ label x=label y := by
    rw [←labelIff,hd,QuotientAddGroup.eq_iff_sub_mem]; exact exists_congr fun _ => eq_comm
  let f : G ⧸ twice G → Ix := Quotient.lift label fun a b h => (key a b).mp (Quotient.sound h)
  have fi : Function.Injective f := by
    intro u v; induction u using QuotientAddGroup.induction_on with | H u =>
      induction v using QuotientAddGroup.induction_on with | H v => exact (key u v).mpr
  have su : Function.Surjective f := by
    intro i; obtain ⟨j,h⟩ := realize i; refine ⟨(witness j : G ⧸ twice G),?_⟩
    exact uniqueRep _ _ (join (flip (isRep _).choose_spec) h (nzPair _))
  exact (Nat.card_congr (Equiv.ofBijective f ⟨fi,su⟩)).trans
    (by rw [Nat.card_eq_fintype_card]; decide +kernel : Nat.card Ix=16)
private abbrev T := ZMod 2 × ZMod 2
private def modTwo (r : ℕ) : (T × (Fin r → ℤ)) →+ (T × (Fin r → ZMod 2)) :=
  (AddMonoidHom.id T).prodMap (AddMonoidHom.pi fun i =>
    (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom _ i))
private lemma rankOf (hd : Descent) (r : ℕ) (e : G ≃+ T × (Fin r → ℤ)) : r=2 := by
  let f := (modTwo r).comp e.toAddMonoidHom
  have sur : Function.Surjective f := fun ⟨a,z⟩ => ⟨e.symm (a,fun i => ((z i).val:ℤ)),by
    change modTwo r (e (e.symm _))=_; rw [e.apply_symm_apply]; refine Prod.ext (by rfl) ?_; funext i
    change (((z i).val:ℤ):ZMod 2)=z i; simp⟩
  have ker : f.ker=twice G := by
    ext x
    constructor
    · intro h; change modTwo r (e x)=0 at h
      have a : (e x).1=0 := congrArg Prod.fst h
      have b (i : Fin r) : (2:ℤ)∣(e x).2 i := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
        (congrArg (fun z : T × (Fin r → ZMod 2) => z.2 i) h)
      choose y hy using b; refine ⟨e.symm (0,y),e.injective ?_⟩
      change e ((2:ℕ) • e.symm (0,y))=e x
      rw [map_nsmul,e.apply_symm_apply]; apply Prod.ext
      · change (2:ℕ) • (0:T)=(e x).1; rw [a,nsmul_zero]
      · funext i; change (2:ℕ) • y i=(e x).2 i
        simpa only [nsmul_eq_mul,Nat.cast_ofNat] using (hy i).symm
    · rintro ⟨y,rfl⟩; change f ((2:ℕ) • y)=0; rw [map_nsmul]
      apply Prod.ext
      · apply Prod.ext <;> change (2:ℕ) • (_:ZMod 2)=0 <;>
          simp [nsmul_eq_mul,show (2:ZMod 2)=0 by decide]
      · funext i; change (2:ℕ) • (_:ZMod 2)=0; simp [nsmul_eq_mul,show (2:ZMod 2)=0 by decide]
  have k := quotientSize hd; rw [←ker] at k; change Nat.card (G ⧸ f.ker)=16 at k
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f sur).toEquiv] at k
  simp [T] at k
  have eq : (2:ℕ)^r=2^2 := by omega
  exact Nat.pow_right_injective (by decide) eq


private lemma decomp (A : Type) [AddCommGroup A] [AddGroup.FG A] :
    ∃ r : ℕ, Nonempty (A ≃+ (AddCommGroup.torsion A) × (Fin r → ℤ)) := by
  let inst : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let S := Submodule.torsion ℤ A
  obtain ⟨r,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R:=ℤ) (M:=A ⧸ S)
  let e := b.equivFun
  let fr : Module.Free ℤ (A ⧸ S) := Module.Free.of_basis b
  obtain ⟨f,hf⟩ := Module.projective_lifting_property S.mkQ LinearMap.id S.mkQ_surjective
  have split := lequivProdOfRightSplitExact S.injective_subtype
    (show LinearMap.range S.subtype=LinearMap.ker S.mkQ by
      rw [Submodule.range_subtype,Submodule.ker_mkQ]) hf
  have hS : S.toAddSubgroup=AddCommGroup.torsion A := Submodule.torsion_int
  let re : S ≃+ AddCommGroup.torsion A := hS ▸ AddEquiv.refl _
  exact ⟨r,⟨split.symm.toAddEquiv.trans (re.prodCongr e.toAddEquiv)⟩⟩
private lemma groupStructure (fg : AddGroup.FG G) (hd : Descent) :
    Nonempty (G ≃+ T × (Fin 2 → ℤ)) := by
  obtain ⟨r,⟨e⟩⟩ := decomp G
  obtain ⟨t⟩ := (rationalTorsion_congruentNumberCurve_structure 41 (by norm_num)).2
  let ψ := e.trans (t.prodCongr (AddEquiv.refl _))
  have eq := rankOf hd r ψ; subst r; exact ⟨ψ⟩
private lemma oddOfDouble (A : Type) [AddCommGroup A] [AddGroup.FG A]
    (h : Function.Surjective (fun x : A => (2:ℕ) • x)) : Odd (Nat.card A) := by
  classical
  obtain ⟨r,⟨e⟩⟩ := decomp A
  have er : r=0 := by
    by_contra ne; let i : Fin r := ⟨0,by omega⟩
    obtain ⟨x,hx⟩ := h (e.symm (0,fun _ => 1))
    have eq := congrArg (fun z : A => (e z).2 i) hx
    rw [map_nsmul,e.apply_symm_apply] at eq
    change 2*(e x).2 i=1 at eq; omega
  subst r
  let proj := (AddMonoidHom.fst (AddCommGroup.torsion A) (Fin 0 → ℤ)).comp e.toAddMonoidHom
  have fgT : AddGroup.FG (AddCommGroup.torsion A) := AddGroup.fg_of_surjective (f:=proj)
    (fun t => ⟨e.symm (t,0),by change (e (e.symm _)).1=_; rw [e.apply_symm_apply]⟩)
  have finT : Finite (AddCommGroup.torsion A) := AddCommGroup.finite_of_fg_isAddTorsion _
    (by intro x; exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr (by
      obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.prop
      exact ⟨n,hn,Subtype.ext he⟩))
  have fin : Finite A := Finite.of_equiv _ e.symm.toEquiv
  let ft := Fintype.ofFinite A; rw [Nat.card_eq_fintype_card]
  apply Nat.not_even_iff_odd.mp; intro ev; obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card 2
    (even_iff_two_dvd.mp ev : 2∣Fintype.card A)
  have zero : (2:ℕ) • x=0 := hx ▸ addOrderOf_nsmul_eq_zero x
  have inj := Finite.injective_iff_surjective.mpr h
  have e := inj (show (2:ℕ) • x=2 • (0:A) by rw [zero,nsmul_zero])
  rw [e,addOrderOf_zero] at hx; contradiction
private noncomputable def H := AddSubgroup.closure (Set.range gen)
private lemma subgroupIndex (fg : AddGroup.FG G) (hd : Descent) : Odd H.index := by
  have belongs (i : Ix) : witness i∈H := by
    have base (j : Fin 4) : gen j∈H := AddSubgroup.subset_closure ⟨j,rfl⟩
    have b (j : Fin 4) : (if i j then gen j else 0)∈H := by
      split_ifs
      · exact base _
      · exact H.zero_mem
    exact H.add_mem (H.add_mem (H.add_mem (b 0) (b 1)) (b 2)) (b 3)
  apply oddOfDouble; intro x; obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective H x
  obtain ⟨i,h⟩ := isRep z; obtain ⟨j,k⟩ := realize i
  obtain ⟨y,hy⟩ := (hd z (witness j)).mp (join h (flip k) (nzRep _))
  refine ⟨QuotientAddGroup.mk' H y,?_⟩; change (2:ℕ) • (QuotientAddGroup.mk' H y)=_
  rw [←map_nsmul,←hy,map_sub]
  rw [show QuotientAddGroup.mk' H (witness j)=0 from
    (QuotientAddGroup.eq_zero_iff ..).mpr (belongs j),sub_zero]
end FortyOneDescent
open FortyOneDescent WeierstrassCurve WeierstrassCurve.Affine

/-- **The sixteen rational Kummer classes of the congruent-number curve for forty-one.**
On y²=x(x−41)(x+41) take δ=(x,x+41) modulo rational squares, using the derivative
at a vanishing factor and (1,1) at infinity. Its exact image is
{1,−1,41,−41} × {1,2,41,82}. The two-torsion points (0,0),(−41,0) and the points
P=(−9,120), Q=(−64/25,8184/125) represent (−1,41),(−41,2),(−1,2),(−1,1).
The sums over the sixteen subsets of these four points realize distinct classes.
No odd prime except 41 can have
odd valuation in either coordinate, and the valuation of the first coordinate at 2 is even.
Assume Mordell–Weil finite generation and full rational two-descent: δ(R)=δ(S) exactly when
R−S is twice a rational point. The computation gives |E(ℚ)/2E(ℚ)|=16; E(ℚ)ₜₒᵣₛ≅(ℤ/2)²,
so E(ℚ) has rank two. P,Q and the two-torsion generate a subgroup of finite odd index,
not necessarily index one.

Source: J. S. Milne, *Elliptic Curves* (2006),
[IV, Remark 3.7, p. 113](https://www.jmilne.org/math/Books/ectext6.pdf#page=121) and
[IV, Proposition 5.6 and Exercise 5.9(2), pp. 129–131](https://www.jmilne.org/math/Books/ectext6.pdf#page=137).
The full descent image and its representatives at 41 are deduced here. -/
public theorem the_sixteen_rational_kummer_classes_of_the_congruent_number_curve_for_forty_one :
    (∀ x : (curve).Point, ∃! i : Fin 4 → Bool, same (pair x) (representatives i)) ∧
    (∀ i : Fin 4 → Bool, ∃ x : (curve).Point,same (pair x) (representatives i)) ∧
    ∃ (hA : (curve).Nonsingular 0 0) (hB : (curve).Nonsingular (-41) 0)
      (hP : (curve).Nonsingular (-9) 120) (hQ : (curve).Nonsingular (-64/25) (8184/125)),
      let points : Fin 4 → (curve).Point := ![Point.some _ _ hA,Point.some _ _ hB,
        Point.some _ _ hP,Point.some _ _ hQ]
      (∀ i : Fin 4 → Bool, ∃ b : Fin 4 → Bool,same (pair ((if b 0 then points 0 else 0)+
        (if b 1 then points 1 else 0)+(if b 2 then points 2 else 0)+(if b 3 then points 3 else 0)))
        (representatives i)) ∧
      (AddGroup.FG (curve).Point → (∀ x y : (curve).Point,same (pair x) (pair y) ↔
        ∃ z : (curve).Point, x-y=2 • z) →
        (nsmulAddMonoidHom (α:=(curve).Point) 2).range.index=16 ∧
        Nonempty ((curve).Point ≃+ (ZMod 2 × ZMod 2) × (Fin 2 → ℤ)) ∧
        Odd (AddSubgroup.closure (Set.range points)).index) := by
  refine ⟨?_,?_,?_,?_,?_,?_,realize,
    fun fg hd => ⟨quotientSize hd,groupStructure fg hd,subgroupIndex fg hd⟩⟩
  · intro x; obtain ⟨i,h⟩ := isRep x
    exact ⟨i,h,fun j k => uniqueRep _ _ (join (flip k) h (nzPair x))⟩
  · intro i; obtain ⟨j,h⟩ := realize i; exact ⟨witness j,h⟩
  all_goals rw [Affine.nonsingular_iff,Affine.equation_iff]; norm_num [WeierstrassCurve.congruentNumberCurve, WeierstrassCurve.toAffine]

end MetaMathlibExt
