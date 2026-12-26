/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import MathlibExt.NumberTheory.ModularForms.CuspTiles
import Mathlib.Tactic
import Mathlib.Data.ZMod.Units

/-!
# Denominator-divisor classification of rational cusps of Γ₀(N)

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §6, pp. 87–88.
-/

namespace CongruenceSubgroup
open Matrix Matrix.SpecialLinearGroup ModularGroup OnePoint
open scoped MatrixGroups
private abbrev G := SL(2, ℤ)
private noncomputable abbrev pt (g : G) : OnePoint ℚ := mapGL ℚ g • ∞
private abbrev same (N : ℕ) (g h : G) := ∃ A ∈ Gamma0 N, mapGL ℚ A • pt g = pt h
private lemma elem (g h : G) (n : ℤ) : (h*T^n*g⁻¹ : G) 1 0 =
    h 1 0*g 1 1-h 1 1*g 1 0-n*(h 1 0*g 1 0) := by
  simp [adjugate_fin_two,
    coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]; ring
private lemma arith (N : ℕ) (g h : G) : same N g h ↔ ∃ n : ℤ,
    (N:ℤ) ∣ h 1 0*g 1 1-h 1 1*g 1 0-n*(h 1 0*g 1 0) := by
  have mem (n : ℤ) : h*T^n*g⁻¹ ∈ Gamma0 N ↔
      (N:ℤ) ∣ h 1 0*g 1 1-h 1 1*g 1 0-n*(h 1 0*g 1 0) := by
    rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,elem]
  have fix (B : G) : pt B=∞ ↔ B∈GammaInf := by
    rw [OnePoint.smul_infty_eq_self_iff,Gamma0_mem]; change ((B 1 0:ℤ):ℚ)=0 ↔ _
    norm_cast
  constructor
  · rintro ⟨A,hA,e⟩; let B := h⁻¹*A*g
    have ee : pt B=∞ := by
      dsimp [B,pt]; rw [map_mul,map_mul,mul_smul,mul_smul]
      change _ • (mapGL ℚ A • pt g)=_; rw [e]; simp [pt,←mul_smul]
    obtain ⟨n,eq|eq⟩ := mem_GammaInf_iff.mp ((fix B).mp ee)
    · use n; apply (mem n).mp; have eA : h*B*g⁻¹=A := by dsimp [B]; group
      rwa [←eq,eA]
    · use n; apply (mem n).mp; have eA : h*B*g⁻¹=A := by dsimp [B]; group
      rw [←eA,eq] at hA; simpa using hA
  · rintro ⟨n,hn⟩; refine ⟨_,(mem n).mpr hn,?_⟩
    have hT : pt (T^n)=∞ := (fix _).mpr (T_zpow_mem_GammaInf n)
    simp only [pt,map_mul,map_inv,mul_smul,inv_smul_smul]; exact congrArg (mapGL ℚ h • ·) hT
private abbrev den (N : ℕ) (g : G) := (g 1 0).gcd (N:ℤ)
private abbrev wid (N d : ℕ) := d.gcd (N/d)
private abbrev tailC (N : ℕ) (g : G) := g 1 0 / (den N g : ℤ)
private abbrev label (N : ℕ) (g : G) := g 0 0 * tailC N g
private lemma determinant (g : G) : g 0 0*g 1 1-g 0 1*g 1 0=1 :=
  (det_fin_two g.val).symm.trans g.property
private lemma denN (N : ℕ) (g : G) : den N g ∣ N := by
  exact_mod_cast Int.gcd_dvd_right (g 1 0) (N:ℤ)
private lemma denpos {N : ℕ} (hN : 0 < N) (g : G) : 0 < den N g :=
  Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hN.ne')
private lemma denSym {N : ℕ} {g h : G} (rel : same N g h) : den N g ∣ den N h := by
  obtain ⟨t,ht⟩ := (arith ..).mp rel
  let d : ℤ := den N g
  have dc : d∣g 1 0 := Int.gcd_dvd_left ..
  have dN : d∣(N:ℤ) := Int.gcd_dvd_right ..
  have cross : d ∣ h 1 0 * g 1 1 := by
    convert dvd_add (dvd_add (dN.trans ht) (dc.mul_left (h 1 1)))
      (dc.mul_left (t * h 1 0)) using 1; ring
  have cop : IsCoprime (g 1 1) (g 1 0) := ⟨g 0 0,-g 0 1,by linear_combination determinant g⟩
  have cp := cop.of_isCoprime_of_dvd_right dc
  exact Int.dvd_gcd (cp.symm.dvd_of_dvd_mul_right cross) dN
private lemma lincong (w a b : ℤ) : (∃ n : ℤ, w ∣ b-n*a) ↔ (w.gcd a:ℤ) ∣ b := by
  constructor
  · rintro ⟨n,h⟩; have e := (Int.gcd_dvd_left w a).trans h
    convert dvd_add e ((Int.gcd_dvd_right w a).mul_left n) using 1; ring
  · rintro ⟨z,hz⟩; refine ⟨z*w.gcdB a,z*w.gcdA a,?_⟩
    rw [hz,Int.gcd_eq_gcd_ab]; ring
private lemma reduced {N : ℕ} (hN : 0 < N) (g : G) :
    IsCoprime (tailC N g) ((N/den N g:ℕ):ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  rw [Int.natCast_div]; exact Int.gcd_div_gcd_div_gcd (denpos hN g)
private lemma normRel {N : ℕ} (hN : 0 < N) (g h : G) (ed : den N h = den N g) :
    same N g h ↔ (label N g : ZMod (wid N (den N g))) = (label N h : ZMod (wid N (den N g))) := by
  let d := den N g; let w := N/d; let s := tailC N g; let t := tailC N h
  have dd : (d:ℤ)≠0 := by exact_mod_cast (denpos hN g).ne'
  have Nw : (N:ℤ)=(d:ℤ)*w := by exact_mod_cast (Nat.mul_div_cancel' (denN N g)).symm
  have cg : g 1 0=(d:ℤ)*s := (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm
  have ch : h 1 0=(d:ℤ)*t := by
    dsimp only [d,t,tailC]; rw [←ed]; exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm
  have st : (s*t).natAbs.Coprime w := Int.isCoprime_iff_nat_coprime.mp
    ((reduced hN g).mul_left (by simpa only [ed] using reduced hN h))
  have gd : ((w:ℤ).gcd ((d:ℤ)*(s*t))) = wid N d := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_comm,
      Nat.Coprime.gcd_mul_right_cancel _ st]
  have div (n : ℤ) : (N:ℤ) ∣ h 1 0*g 1 1-h 1 1*g 1 0-n*(h 1 0*g 1 0) ↔
      (w:ℤ) ∣ (t*g 1 1-h 1 1*s)-n*((d:ℤ)*(s*t)) := by
    rw [cg,ch,Nw]
    convert (mul_dvd_mul_iff_left dd :
      (d:ℤ)*w ∣ d*((t*g 1 1-h 1 1*s)-n*(d*(s*t))) ↔ _) using 1; ring
  rw [arith]; simp_rw [div]; rw [lincong,gd]
  let K := ZMod (wid N d)
  have dc0 : (d:K)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (Nat.gcd_dvd_left ..)
  have g0 : (g 1 0:K)=0 := by rw [cg]; push_cast; simp [dc0]
  have h0 : (h 1 0:K)=0 := by rw [ch]; push_cast; simp [dc0]
  have det (x : G) (hx : (x 1 0:K)=0) : (x 0 0:K)*(x 1 1:K)=1 := by
    have E := congrArg (Int.castRingHom K) (determinant x); simpa [hx] using E
  have dg := det g g0; have dh := det h h0
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  change (t:K)*(g 1 1:K)-(h 1 1:K)*(s:K)=0 ↔ (g 0 0:K)*(s:K)=(h 0 0:K)*(t:K)
  constructor <;> intro e
  · linear_combination -(g 0 0:K)*(h 0 0:K)*e - (g 0 0:K)*(s:K)*dh+(h 0 0:K)*(t:K)*dg
  · linear_combination -(g 1 1:K)*(h 1 1:K)*e + (s:K)*(h 1 1:K)*dg-(t:K)*(g 1 1:K)*dh
private lemma unitLabel {N : ℕ} (hN : 0 < N) (g : G) :
    IsUnit (label N g : ZMod (wid N (den N g))) := by
  let d := den N g; let m := wid N d; apply (ZMod.isUnit_intCast_iff_isCoprime ..).mpr
  have a : IsCoprime (g 0 0) (g 1 0) := ⟨g 1 1,-g 0 1,by linear_combination determinant g⟩
  have da : (m:ℤ)∣(d:ℤ) := by exact_mod_cast Nat.gcd_dvd_left d (N/d)
  have db : (m:ℤ)∣((N/d:ℕ):ℤ) := by exact_mod_cast Nat.gcd_dvd_right d (N/d)
  symm
  exact (a.of_isCoprime_of_dvd_right (da.trans (Int.gcd_dvd_left ..))).mul_left
    ((reduced hN g).of_isCoprime_of_dvd_right db)
private abbrev Labels (N : ℕ) := Σ d : N.divisors, (ZMod (wid N d.val))ˣ
private noncomputable def key {N : ℕ} (hN : 0 < N) (g : G) : Labels N :=
  ⟨⟨den N g,Nat.mem_divisors.mpr ⟨denN N g,hN.ne'⟩⟩,(unitLabel hN g).unit⟩
private lemma keyeq {N : ℕ} (hN : 0 < N) (g h : G) : same N g h ↔ key hN g=key hN h := by
  have split {d e : N.divisors} (v : (ZMod (wid N d.val))ˣ) (w : (ZMod (wid N e.val))ˣ) :
      (Sigma.mk d v : Labels N)=⟨e,w⟩ ↔
        ∃ h : e.val=d.val, (v.val : ZMod (wid N d.val))=h ▸ w.val := by
    constructor
    · intro eq; cases eq; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,u⟩; have es := Subtype.ext eq; subst e; exact congrArg (Sigma.mk d) (Units.ext u)
  have castVal {i j : ℕ} (e : i=j) (z : ℤ) :
      (e ▸ (z : ZMod (wid N i)) : ZMod (wid N j)) = z := by cases e; rfl
  unfold key; rw [split]; constructor
  · intro rel; have symm : same N h g := by
      obtain ⟨u,hu,eq⟩ := rel; exact ⟨u⁻¹,(Gamma0 N).inv_mem hu,by rw [map_inv,←eq,inv_smul_smul]⟩
    have eq := Nat.dvd_antisymm (denSym symm) (denSym rel); use eq
    have v := (normRel hN g h eq).mp rel
    simpa only [IsUnit.unit_spec,castVal] using v
  · rintro ⟨eq,hv⟩; apply (normRel hN g h eq).mpr; simpa only [IsUnit.unit_spec,castVal] using hv
private lemma surKey {N : ℕ} (hN : 0 < N) : Function.Surjective (key hN) := by
  rintro ⟨⟨d,hd⟩,u⟩; have dv := Nat.dvd_of_mem_divisors hd
  let dpos : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  let m := wid N d
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective (show m∣d from Nat.gcd_dvd_left ..) u
  let a := (v.val : ZMod d).val
  have cp : a.Coprime d := (ZMod.isUnit_iff_coprime a d).mp
    (by simpa only [a,ZMod.natCast_zmod_val] using v.isUnit)
  have cop : IsCoprime (a:ℤ) (d:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using cp)
  obtain ⟨g,ga,gc⟩ := cop.exists_SL2_col 0
  have ed : den N g=d := by simp [den,gc,Int.gcd_eq_natAbs,Nat.gcd_eq_left dv]
  have e1 : tailC N g=1 := by
    dsimp only [tailC]; rw [ed,gc]; exact Int.ediv_self (by exact_mod_cast dpos.out)
  have e2 : label N g=(a:ℤ) := by rw [label,e1,ga,mul_one]
  have val : (a : ZMod m)=u.val := by
    rw [←hv,ZMod.unitsMap_def]
    change (a:ZMod m)=(ZMod.castHom (Nat.gcd_dvd_left d _) (ZMod m)) v.val
    rw [←ZMod.natCast_zmod_val v.val,map_natCast]
  refine ⟨g,Sigma.ext (Subtype.ext ed) ?_⟩
  have un (i j : ℕ) (h : i=j) (v : (ZMod (wid N i))ˣ) (w : (ZMod (wid N j))ˣ)
      (a : ℤ) (x : v.val=(a:ZMod (wid N i))) (y : w.val=(a:ZMod (wid N j))) : HEq v w := by
    subst j; exact heq_of_eq (Units.ext (x.trans y.symm))
  apply un _ _ ed _ _ (a:ℤ)
  · change (unitLabel hN g).unit.val=_; rw [IsUnit.unit_spec,e2]
  · simpa using val.symm
private abbrev Orb (N : ℕ) := MulAction.orbitRel.Quotient ((Gamma0 N).map (mapGL ℚ)) (OnePoint ℚ)
private noncomputable def orb (N : ℕ) (g : G) : Orb N :=
  Quotient.mk (MulAction.orbitRel ((Gamma0 N).map (mapGL ℚ)) _) (pt g)
private lemma orbEq (N : ℕ) (g h : G) : orb N g=orb N h ↔ same N g h := by
  rw [eq_comm,orb,orb,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨_,A,hA,rfl⟩,e⟩; exact ⟨A,hA,e⟩
  · rintro ⟨A,hA,e⟩; exact ⟨⟨_,A,hA,rfl⟩,e⟩
private lemma orbSur (N : ℕ) : Function.Surjective (orb N) := by
  intro q; induction q using Quotient.inductionOn with
  | _ x =>
    obtain ⟨g,hg⟩ := OnePoint.exists_mem_SL2 ℤ x
    exact ⟨g,congrArg (Quotient.mk (MulAction.orbitRel ((Gamma0 N).map (mapGL ℚ)) _)) hg⟩

/-- **The rational cusps of Γ₀(N) are classified by denominator divisors and unit residues.**
For a primitive first column $(a,c)$, let $d=\gcd(c,N)$. The label in the stratum above $d$ is
$a(c/d)$ modulo $\gcd(d,N/d)$. Every unit label occurs and no two different labels represent the
same cusp, giving $\sum_{d\mid N}\varphi(\gcd(d,N/d))$ cusps for every level, including $N=1$.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
version 1.31, §6, pp. 87–88, the cusp count before Theorem 6.1. The explicit primitive-column
invariant is derived here. -/
public theorem gamma_zero_cusps_by_denominator_divisor (N : ℕ) (hN : 0 < N) :
    let O := MulAction.orbitRel.Quotient ((Gamma0 N).map (mapGL ℚ)) (OnePoint ℚ)
    (∃ e : O ≃ (Σ d : N.divisors, (ZMod (d.val.gcd (N/d.val)))ˣ), ∀ g : SL(2,ℤ),
      let d := (g 1 0).gcd (N:ℤ)
      let x : O := Quotient.mk (MulAction.orbitRel ((Gamma0 N).map (mapGL ℚ)) _)
        (mapGL ℚ g • (∞ : OnePoint ℚ))
      (e x).1.val=d ∧ (e x).2.val = ((g 0 0 * (g 1 0 / (d:ℤ)) : ℤ) : ZMod _)) ∧
    Nat.card O = ∑ d ∈ N.divisors, (d.gcd (N/d)).totient := by
  classical
  intro O
  let g := (orbSur N).hasRightInverse.choose
  have hg := (orbSur N).hasRightInverse.choose_spec
  let f (x : O) := key hN (g x)
  have eq (h : G) : f (orb N h)=key hN h := by
    apply (keyeq ..).mp; apply (orbEq ..).mp; exact hg _
  let e := Equiv.ofBijective f (by
    constructor
    · intro x y h; rw [←hg x,←hg y]; exact (orbEq ..).mpr ((keyeq ..).mpr h)
    · intro y; obtain ⟨h,rfl⟩ := surKey hN y; exact ⟨orb N h,eq h⟩)
  refine ⟨⟨e,?_⟩,?_⟩
  · intro h
    let pred (l : Labels N) := l.1.val = den N h ∧ l.2.val = (label N h : ZMod (wid N l.1.val))
    exact Eq.mpr (congrArg pred (eq h)) ⟨rfl,IsUnit.unit_spec _⟩
  · have pos (d : N.divisors) : 0 < wid N d.val :=
      Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors d.2)
    let (d : N.divisors) : NeZero (wid N d.val) := ⟨(pos d).ne'⟩
    rw [Nat.card_congr e,Nat.card_sigma]; conv_rhs => rw [←Finset.sum_attach]
    apply Finset.sum_congr rfl; intro d _
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
end CongruenceSubgroup
