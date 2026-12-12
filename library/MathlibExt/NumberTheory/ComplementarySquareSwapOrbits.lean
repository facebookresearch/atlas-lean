/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Finset


private abbrev circle (F : Type*) [Field F] := {v : F × F // v.1^2 + v.2^2 = 1}
private abbrev slopes (F : Type*) [Field F] := {t : F // 1 + t^2 ≠ 0}
private abbrev sqPairs (F : Type*) [Field F] :=
  {v : F × F // v.1≠0 ∧ v.2≠0 ∧ IsSquare v.1 ∧ IsSquare v.2 ∧ v.1+v.2=1}
private abbrev nonaxes (F : Type*) [Field F] := {v : circle F // v.1.1≠0 ∧ v.1.2≠0}
private def mapSlope {F : Type*} [Field F] : Option (slopes F) → circle F
  | none => ⟨(-1,0),by simp⟩
  | some ⟨t,h⟩ => ⟨((1-t^2)/(1+t^2),2*t/(1+t^2)),by dsimp; field_simp; ring⟩
private lemma parametrization {F : Type*} [Field F] (h : (2 : F) ≠ 0) :
    Function.Bijective (@mapSlope F _) := by
  classical
  have recover (t : slopes F) : (mapSlope (some t)).val.2 / ((mapSlope (some t)).val.1+1) = t := by
    dsimp [mapSlope]; field_simp [t.property,h]; ring_nf; field_simp [h]
  have finiteChart (t : slopes F) : (mapSlope (some t)).val.1 ≠ -1 := by
    change (1-t.val^2)/(1+t.val^2)≠-1; intro e; apply h
    have eq := (div_eq_iff t.property).mp e; linear_combination eq
  constructor
  · rintro (_|s) (_|t) eq
    · rfl
    · exact (finiteChart t (congrArg (fun c : circle F ↦ c.val.1) eq.symm)).elim
    · exact (finiteChart s (congrArg (fun c : circle F ↦ c.val.1) eq)).elim
    · congr 1; apply Subtype.ext; rw [← recover s,← recover t,eq]
  · rintro ⟨⟨x,y⟩,xy⟩; change x^2+y^2=1 at xy; by_cases ex : x= -1
    · subst x; have ey : y=0 := by apply sq_eq_zero_iff.mp; linear_combination xy
      subst y; exact ⟨none,rfl⟩
    · have nx : x+1≠0 := by simpa only [ne_eq,add_eq_zero_iff_eq_neg] using ex
      let t := y/(x+1); have id : (1+t^2)*(x+1)=2 := by dsimp [t]; field_simp; linear_combination xy
      have ht : 1+t^2≠0 := left_ne_zero_of_mul (id.trans_ne h)
      refine ⟨some ⟨t,ht⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
      · change (1-t^2)/(1+t^2)=x; apply (div_eq_iff ht).mpr
        dsimp [t]; field_simp; linear_combination -(x+1)*xy
      · change 2*t/(1+t^2)=y; apply (div_eq_iff ht).mpr
        dsimp [t] at id ⊢; field_simp [nx] at id ⊢; linear_combination -y*xy

private lemma rootSize {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (odd : ringChar F ≠ 2) (x : F) :
    (Nat.card {v : F // v^2=x}:ℤ)=quadraticChar F x+1 := by
  classical
  have H := quadraticChar_card_sqrts odd x
  rw [Set.toFinset_card] at H; convert H using 2; exact Nat.card_eq_fintype_card
private lemma circleSize {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (odd : ringChar F ≠ 2) : (Nat.card (circle F):ℤ)=Fintype.card F-quadraticChar F (-1) := by
  classical
  have sq := rootSize odd (-1:F)
  have eq : slopes F ≃ {t : F // ¬t^2=(-1:F)} := Equiv.subtypeEquivRight (fun t ↦ by
    change (1+t^2≠0) ↔ t^2≠-1; constructor <;> intro h e <;> apply h <;> linear_combination e)
  have le := Fintype.card_subtype_le (fun t : F ↦ t^2=(-1:F))
  rw [← Nat.card_congr (Equiv.ofBijective mapSlope (parametrization (Ring.two_ne_zero odd))),
    Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card (α:=slopes F),
    Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  rw [Nat.card_eq_fintype_card] at sq; omega

private def axis {F : Type*} [Field F] (i : Fin 4) : F × F := ![(1,0),(-1,0),(0,1),(0,-1)] i
private lemma axisSize {F : Type*} [Field F] [Finite F] (h : (2 : F) ≠ 0) :
    Nat.card (nonaxes F)+4=Nat.card (circle F) := by
  classical
  let axisEnumeration : Fintype F := Fintype.ofFinite F
  let Axis := {v : circle F // ¬(v.1.1≠0 ∧ v.1.2≠0)}
  let f (i : Fin 4) : Axis :=
    ⟨⟨axis i,by fin_cases i <;> simp [axis]⟩,by fin_cases i <;> simp [axis]⟩
  have ne : (1:F)≠ -1 := fun e ↦ h (by linear_combination e)
  have bij : Function.Bijective f := by
    constructor
    · intro i j e; have H := congrArg (fun v : Axis ↦ v.val.val) e
      fin_cases i <;> fin_cases j <;> first | rfl | simp [f,axis,ne,ne.symm] at H
    · rintro ⟨⟨⟨x,y⟩,xy⟩,ax⟩; change x^2+y^2=1 at xy; change ¬(x≠0 ∧ y≠0) at ax
      by_cases x0 : x=0
      · subst x; simp only [zero_pow,zero_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at xy
        rcases sq_eq_one_iff.mp xy with rfl|rfl <;> first | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩
      · have y0 : y=0 := by tauto
        subst y
        have cases := sq_eq_one_iff.mp (show x^2=1 by simpa using xy)
        rcases cases with rfl|rfl <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩
  have E := Nat.card_congr (Equiv.ofBijective f bij); rw [Nat.card_fin] at E
  have h0 := Fintype.card_subtype_compl (fun v : circle F ↦ v.1.1≠0 ∧ v.1.2≠0)
  change Fintype.card Axis=_ at h0
  have le := Fintype.card_subtype_le (fun v : circle F ↦ v.1.1≠0 ∧ v.1.2≠0)
  rw [Nat.card_eq_fintype_card] at E; rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  change Fintype.card {v : circle F // v.val.1≠0 ∧ v.val.2≠0}+4=Fintype.card (circle F); omega

private def squares {F : Type*} [Field F] (v : nonaxes F) : sqPairs F :=
  ⟨(v.1.1.1^2,v.1.1.2^2),pow_ne_zero _ v.2.1,pow_ne_zero _ v.2.2,
    ⟨_,pow_two _⟩,⟨_,pow_two _⟩,v.1.2⟩
private lemma sqSize {F : Type*} [Field F] [Finite F] (odd : ringChar F ≠ 2) :
    4*Nat.card (sqPairs F)=Nat.card (nonaxes F) := by
  classical
  let squareEnumeration : Fintype F := Fintype.ofFinite F
  have two (a : F) (ha : a≠0) (sa : IsSquare a) : Nat.card {x : F // x^2=a}=2 := by
    have H := rootSize odd a; rw [(quadraticChar_one_iff_isSquare ha).mpr sa] at H; omega
  have fiber (u : sqPairs F) : Nat.card {v : nonaxes F // squares v=u}=4 := by
    let e : {v : nonaxes F // squares v=u} ≃ {x : F // x^2=u.val.1} × {y : F // y^2=u.val.2} :=
      { toFun := fun v ↦ (⟨v.1.1.1.1,congrArg (fun z : sqPairs F ↦ z.val.1) v.2⟩,
                           ⟨v.1.1.1.2,congrArg (fun z : sqPairs F ↦ z.val.2) v.2⟩)
        invFun := fun ⟨x,y⟩ ↦ ⟨⟨⟨(x.val,y.val),by
          change x.val^2+y.val^2=1; rw [x.2,y.2]; exact u.2.2.2.2.2⟩,
          fun h ↦ u.2.1 (x.2.symm.trans (by change x.val=0 at h; rw [h]; norm_num)),
          fun h ↦ u.2.2.1 (y.2.symm.trans (by change y.val=0 at h; rw [h]; norm_num))⟩,
          Subtype.ext (Prod.ext x.2 y.2)⟩
        left_inv := by rintro ⟨⟨⟨⟨x,y⟩,_⟩,_⟩,_⟩; rfl
        right_inv := by rintro ⟨⟨x,h⟩,⟨y,g⟩⟩; rfl }
    rw [Nat.card_congr e,Nat.card_prod,two _ u.2.1 u.2.2.2.1,two _ u.2.2.1 u.2.2.2.2.1]
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (@squares F _)).symm,Nat.card_sigma]
  simp only [fiber,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  rw [mul_comm]; rfl

private def flip {F : Type*} [Field F] (v : sqPairs F) : sqPairs F :=
  ⟨v.1.swap,v.2.2.1,v.2.1,v.2.2.2.2.1,v.2.2.2.1,(add_comm ..).trans v.2.2.2.2.2⟩
private abbrev objects (F : Type*) [Field F] :=
  Set.range (fun v : sqPairs F ↦ Sym2.mk v.val.1 v.val.2)
private def forget {F : Type*} [Field F] (v : sqPairs F) : objects F := ⟨_,v,rfl⟩
private lemma swapped {F : Type*} [Field F] (v w : sqPairs F) :
    forget v=forget w ↔ v=w ∨ v=flip w := by
  rw [Subtype.ext_iff]; change Sym2.mk v.val.1 v.val.2=Sym2.mk w.val.1 w.val.2 ↔ _
  have hs : v.val=w.val.swap ↔ v=flip w := by
    change v.val=(flip w).val ↔ v=flip w; exact Subtype.ext_iff.symm
  have ht : v.val=w.val ↔ v=w := Subtype.ext_iff.symm
  exact (Sym2.mk_eq_mk_iff (p:=v.val) (q:=w.val)).trans (or_congr ht hs)
private lemma orbitSize {F : Type*} [Field F] [Fintype F] [DecidableEq F] (odd : ringChar F ≠ 2) :
    2*Nat.card (objects F)=Nat.card (sqPairs F)+(if IsSquare ((2:F)⁻¹) then 1 else 0) := by
  classical
  let rep (o : objects F) : sqPairs F := o.property.choose
  have good (o : objects F) : forget (rep o)=o := Subtype.ext o.property.choose_spec
  let diag (o : objects F) := rep o = flip (rep o)
  have fixed (o : objects F) : diag o ↔ (rep o).val.1=(rep o).val.2 := by
    change _=_ ↔ _; rw [Subtype.ext_iff]; change _=Prod.swap _ ↔ _
    exact ⟨fun h ↦ congrArg Prod.fst h,fun h ↦ Prod.ext h h.symm⟩
  have fiber (o : objects F) : Nat.card {v : sqPairs F // forget v=o} =
      if diag o then 1 else 2 := by
    have eq : {v : sqPairs F | forget v=o}={rep o,flip (rep o)} := by
      ext v; change forget v=o ↔ _; calc
        _ ↔ forget v=forget (rep o) := by rw [good o]
        _ ↔ _ := swapped v (rep o)
    change Set.ncard {v : sqPairs F | forget v=o}=_; rw [eq]; by_cases d : diag o
    · rw [ite_eq_left d]; change rep o=flip (rep o) at d; rw [← d]; simp
    · rw [ite_eq_right d,Set.ncard_pair d]
  have nr : (2:F)≠0 := Ring.two_ne_zero odd
  have val (v : sqPairs F) (d : v.val.1=v.val.2) : v.val=((2:F)⁻¹,(2:F)⁻¹) := by
    have eq := v.2.2.2.2.2; rw [← d] at eq
    have z : v.val.1=(2:F)⁻¹ := by field_simp; linear_combination eq
    exact Prod.ext z (d ▸ z)
  let O := {o : objects F // diag o}
  have sub : Subsingleton O := ⟨fun x y ↦ Subtype.ext (by
    rw [← good x.val,← good y.val]; apply congrArg forget; apply Subtype.ext
    exact (val _ ((fixed _).mp x.property)).trans (val _ ((fixed _).mp y.property)).symm)⟩
  have nd : Nonempty O ↔ IsSquare ((2:F)⁻¹) := by
    constructor
    · rintro ⟨o⟩; have e := congrArg Prod.fst (val _ ((fixed _).mp o.2))
      change (rep o.val).val.1=(2:F)⁻¹ at e
      rw [← e]; exact (rep o.val).2.2.2.1
    · intro sq; let w : sqPairs F := ⟨((2:F)⁻¹,(2:F)⁻¹),inv_ne_zero nr,inv_ne_zero nr,sq,sq,by
        field_simp; ring⟩
      refine ⟨⟨forget w,(fixed _).mpr ?_⟩⟩
      rcases (swapped ..).mp (good (forget w)) with e|e
      · rw [e]
      · rw [e]; rfl
  have ds : Nat.card O = if IsSquare ((2:F)⁻¹) then 1 else 0 := by
    by_cases e : IsSquare ((2:F)⁻¹)
    · rw [ite_eq_left e]; have dne := nd.mpr e; exact Nat.card_unique
    · rw [ite_eq_right e]; exact Nat.card_eq_zero.mpr (Or.inl ⟨fun o ↦ e (nd.mp ⟨o⟩)⟩)
  rw [← ds,Nat.card_congr (Equiv.sigmaFiberEquiv (@forget F _)).symm,Nat.card_sigma]
  have indicator : (∑ o : objects F,if diag o then 1 else 0)=Nat.card O := by
    rw [Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]; rfl
  rw [← indicator,← Finset.sum_add_distrib]; simp_rw [fiber]
  calc 2 * Nat.card (objects F) = ∑ _o : objects F, (2:ℕ) := by
         simp [Nat.card_eq_fintype_card,mul_comm]
       _ = _ := by apply sum_congr rfl; intro o _; split_ifs <;> decide

-- Count the fixed orbits to obtain the supplement, without assuming the square test for two.
private lemma diagChar {F : Type*} [Field F] [Fintype F] (odd : ringChar F ≠ 2) :
    IsSquare ((2:F)⁻¹) ↔ Fintype.card F%8=1 ∨ Fintype.card F%8=7 := by
  classical
  have orbit := orbitSize odd; have axis := axisSize (Ring.two_ne_zero odd)
  have sq := sqSize odd; have total := circleSize odd
  have parity := FiniteField.odd_card_of_char_ne_two odd
  rw [quadraticChar_neg_one odd,ZMod.χ₄_nat_eq_if_mod_four,ite_eq_right (by omega)] at total
  have full : (4:ℤ)*Nat.card (sqPairs F)+4 = (Nat.card (circle F):ℤ) := by omega
  have twice : (2:ℤ)*Nat.card (objects F)=(Nat.card (sqPairs F):ℤ)+
      (if IsSquare ((2:F)⁻¹) then 1 else 0) := by exact_mod_cast orbit
  have div := Nat.mod_add_div (Fintype.card F) 8
  have mod4 := Nat.mod_mod_of_dvd (Fintype.card F) (by decide : 4∣8)
  split_ifs at total with h <;> split_ifs at twice with v <;>
    simp only [v,true_iff,false_iff] <;> omega

/-- **Complementary square pairs and their swap orbits over a finite field.**
Let $q$ be the number of elements of a finite field of odd cardinality. Lines through $(-1,0)$
parametrize the affine unit circle over the field by the finite slopes $t$ with $1+t^2\ne0$
together with the infinite slope, which represents the base point. Squaring both coordinates gives
four preimages for each ordered pair of nonzero squares summing to one. So the number $N$ of ordered
pairs $(a,b)$ of nonzero squares with $a+b=1$ satisfies $4N=q-\chi(-1)-4$, where $\chi$ is the
quadratic character of the field. Swapping fixes only $(1/2,1/2)$, which occurs exactly when
$q\equiv\pm1\pmod8$, so there are $(N+1)/2$ or $N/2$ unordered pairs accordingly.

Source: posed as an exercise in William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §4.6, Exercise 4.6(a–e), p. 90,
<https://wstein.org/ent/ent.pdf#page=97>. The exercise treats prime fields. The extension to
arbitrary odd finite fields and the count of unordered pairs are derived. -/
public theorem complementary_square_pairs_and_swap_orbits (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (odd : ringChar F ≠ 2) :
    let C := {v : F × F // v.1^2+v.2^2=1}
    let S := {v : F × F // v.1≠0 ∧ v.2≠0 ∧ IsSquare v.1 ∧ IsSquare v.2 ∧ v.1+v.2=1}
    let q := Fintype.card F
    (∃ e : Option {t : F // 1+t^2≠0} ≃ C, (e none).val=(-1,0) ∧
      ∀ t, (e (some t)).val=((1-t.val^2)/(1+t.val^2),2*t.val/(1+t.val^2))) ∧
    (Nat.card C:ℤ)=q-quadraticChar F (-1) ∧
    (4:ℤ)*Nat.card S=q-quadraticChar F (-1)-4 ∧
    (∀ v : F × F, (v.1≠0 ∧ v.2≠0 ∧ IsSquare v.1 ∧ IsSquare v.2 ∧ v.1+v.2=1) ∧ v.swap=v ↔
      v=((2:F)⁻¹,(2:F)⁻¹) ∧ (q%8=1 ∨ q%8=7)) ∧
    (IsSquare (2:F) ↔ q%8=1 ∨ q%8=7) ∧
    2*(Set.range (fun v : S ↦ Sym2.mk v.val.1 v.val.2)).ncard=
      Nat.card S+(if q%8=1 ∨ q%8=7 then 1 else 0) := by
  have nr := Ring.two_ne_zero odd
  refine ⟨⟨Equiv.ofBijective mapSlope (parametrization nr),rfl,fun _ ↦ rfl⟩,
    circleSize odd,?_,?_,?_,?_⟩
  · have a := axisSize nr; have b := sqSize odd; have c := circleSize odd
    change (4:ℤ)*Nat.card (sqPairs F)=_; omega
  · rintro ⟨x,y⟩; constructor
    · rintro ⟨⟨nx,ny,sx,sy,eq⟩,e⟩; have xy := congrArg Prod.snd e; change x=y at xy; subst y
      have u : x=(2:F)⁻¹ := by field_simp; linear_combination eq
      exact ⟨Prod.ext u u,(diagChar odd).mp (u ▸ sx)⟩
    · rintro ⟨e,ok⟩; have xeq := congrArg Prod.fst e; have yeq := congrArg Prod.snd e
      change x=_ at xeq; change y=_ at yeq; subst x; subst y
      have s := (diagChar odd).mpr ok
      exact ⟨⟨inv_ne_zero nr,inv_ne_zero nr,s,s,by dsimp; field_simp; ring⟩,rfl⟩
  · simpa only [isSquare_inv] using diagChar odd
  · change 2*Nat.card (objects F)=Nat.card (sqPairs F)+_
    simpa only [diagChar odd] using orbitSize odd

end
end MetaMathlibExt
