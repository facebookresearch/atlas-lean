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

/-!
# Primitive-column invariants for cusps of prime-square level

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §6, pp. 87–88.
-/

namespace CongruenceSubgroup
open Matrix Matrix.SpecialLinearGroup ModularGroup OnePoint
open scoped MatrixGroups
private abbrev G := SL(2, ℤ)
private def lab (p : ℕ) (g : G) : Option (ZMod p) :=
  if (p:ℤ) ∣ g 1 0 then Option.some (((g 0 0 : ℤ) * (g 1 0 / (p:ℤ)) : ℤ) : ZMod p) else none
private noncomputable abbrev pt (g : G) : OnePoint ℚ := mapGL ℚ g • ∞
private abbrev same (p : ℕ) (g h : G) := ∃ A ∈ Gamma0 (p^2), mapGL ℚ A • pt g = pt h
private lemma elem (g h : G) (n : ℤ) : (h*T^n*g⁻¹ : G) 1 0 =
    h 1 0*g 1 1-h 1 1*g 1 0-n*(h 1 0*g 1 0) := by
  simp [adjugate_fin_two,
    coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]; ring
private lemma arith (p : ℕ) (g h : G) : same p g h ↔ ∃ n : ℤ,
    (p:ℤ)^2 ∣ h 1 0*g 1 1-h 1 1*g 1 0-n*(h 1 0*g 1 0) := by
  have mem (n : ℤ) : h*T^n*g⁻¹ ∈ Gamma0 (p^2) ↔
      (p:ℤ)^2 ∣ h 1 0*g 1 1-h 1 1*g 1 0-n*(h 1 0*g 1 0) := by
    rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,elem,Nat.cast_pow]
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
private lemma rel (p : ℕ) [hp : Fact p.Prime] (g h : G) : same p g h ↔ lab p g=lab p h := by
  let k := ZMod p; let P : ℤ := p
  have pos : P≠0 := by dsimp [P]; exact_mod_cast hp.out.ne_zero
  have D (z : G) : (z 0 0:k)*(z 1 1:k)-(z 0 1:k)*(z 1 0:k)=1 := by
    have H := congrArg (Int.castRingHom (ZMod p))
      (show z 0 0*z 1 1-z 0 1*z 1 0=1 from (det_fin_two z.val).symm.trans z.property)
    simpa [k] using H
  have tc (z : ℤ) : (z:k)=0 ↔ P∣z := ZMod.intCast_zmod_eq_zero_iff_dvd ..
  have pc : (P:k)=0 := (tc P).mpr dvd_rfl
  have cop {c : ℤ} (h : ¬P∣c) : IsCoprime P c := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa [P,Int.natAbs_natCast] using hp.out.coprime_iff_not_dvd.mpr
      (fun d => h (by exact_mod_cast Int.natAbs_dvd_natAbs.mp (by simpa [P] using d))))
  have cross {g h : G} (cg : P∣g 1 0) (ch : ¬P∣h 1 0) (n : ℤ)
      (dv : P^2∣h 1 0*g 1 1-h 1 1*g 1 0-n*(h 1 0*g 1 0)) : False := by
    have v := (tc _).mpr ((dvd_pow_self P (by decide : 2≠0)).trans dv)
    have z := (tc _).mpr cg; have nz := mt (tc _).mp ch; have dg := D g
    push_cast at v; rw [z] at v dg; simp only [mul_zero,sub_zero,mul_eq_zero] at v dg
    exact v.elim nz (right_ne_zero_of_mul_eq_one dg)
  rw [arith]; change (∃ n : ℤ, P^2 ∣ _) ↔ _
  dsimp only [P] at *
  by_cases cg : (p:ℤ)∣g 1 0 <;> by_cases ch : (p:ℤ)∣h 1 0
  · let a := g 1 0/P; let b := h 1 0/P
    have eg : g 1 0=P*a := (Int.mul_ediv_cancel' cg).symm
    have eh : h 1 0=P*b := (Int.mul_ediv_cancel' ch).symm
    have dg := D g; have dh := D h; have cg0 := (tc _).mpr cg; have ch0 := (tc _).mpr ch
    rw [cg0,mul_zero,sub_zero] at dg; rw [ch0,mul_zero,sub_zero] at dh
    have e (n : ℤ) : h 1 0*g 1 1-h 1 1*g 1 0-n*(h 1 0*g 1 0)=
        P*(b*g 1 1-h 1 1*a)-P^2*(n*b*a) := by rw [eg,eh]; ring
    simp only [lab,ite_eq_left cg,ite_eq_left ch,Option.some.injEq]
    change _ ↔ ((g 0 0*a:ℤ):k)=((h 0 0*b:ℤ):k)
    have eq : P∣b*g 1 1-h 1 1*a ↔ ((g 0 0*a:ℤ):k)=((h 0 0*b:ℤ):k) := by
      rw [←tc]; push_cast; constructor <;> intro v
      · linear_combination -(g 0 0:k)*(h 0 0:k)*v - (g 0 0:k)*(a:k)*dh+(h 0 0:k)*(b:k)*dg
      · linear_combination -(g 1 1:k)*(h 1 1:k)*v - (b:k)*(g 1 1:k)*dh+(a:k)*(h 1 1:k)*dg
    rw [←eq]; constructor
    · rintro ⟨n,hn⟩
      rw [e,dvd_sub_left (dvd_mul_right ..),pow_two,mul_dvd_mul_iff_left pos] at hn; exact hn
    · rintro ⟨k,hk⟩; use 0,k; rw [e,hk]; ring
  · simp only [lab,ite_eq_left cg,ite_eq_right ch,reduceCtorEq,iff_false,not_exists]
    exact fun n => cross cg ch n
  · simp only [lab,ite_eq_right cg,ite_eq_left ch,reduceCtorEq,iff_false,not_exists]; intro n hn
    apply cross ch cg (-n)
    simpa only [show g 1 0*h 1 1-g 1 1*h 1 0- -n*(g 1 0*h 1 0)=
      -(h 1 0*g 1 1-h 1 1*g 1 0-n*(h 1 0*g 1 0)) by ring,dvd_neg] using hn
  · simp only [lab,ite_eq_right cg,ite_eq_right ch,iff_true]
    obtain ⟨u,v,e⟩ := ((cop ch).mul_right (cop cg)).pow_left (m := 2)
    let z := h 1 0*g 1 1-h 1 1*g 1 0; exact ⟨v*z,u*z,by linear_combination -z*e⟩

/-- **The rational cusps and translation widths at prime-square level.**
Let $p$ be prime and represent a cusp of $\Gamma_0(p^2)$ by a primitive column $(a,c)$. It is
equivalent to the cusp $0$ exactly when $p\nmid c$. If $c=pv$, its label is $av$ modulo $p$: label
$0$ is the cusp $\infty$, and a nonzero label $u$ is represented by $u/p$. These $p+1$ labels
classify the cusps. The width is $p^2$ at cusps with $p\nmid c$ and $1$ at the others.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), §6, pp. 87–88. The prime-square invariant and widths are derived here. -/
public theorem gamma_zero_prime_square_cusp_invariant_and_widths (p : ℕ) [hp : Fact p.Prime] :
    let G := SL(2, ℤ); let point := fun g : G => mapGL ℚ g • (∞ : OnePoint ℚ)
    let tag := fun g : G => if (p:ℤ) ∣ g 1 0 then
      Option.some ((g 0 0*(g 1 0/(p:ℤ)):ℤ):ZMod p) else none
    let rep := fun i : Option (ZMod p) => i.elim ((0:ℚ):OnePoint ℚ) fun u =>
      if u=0 then ∞ else ((u.val:ℚ)/p:ℚ)
    (∀ g h : G, (∃ A ∈ Gamma0 (p^2), mapGL ℚ A • point g = point h) ↔ tag g=tag h) ∧
      (∀ i, ∃ g : G, point g=rep i ∧ tag g=i) ∧
      (∀ x : OnePoint ℚ, ∃! i, ∃ A ∈ Gamma0 (p^2), mapGL ℚ A • x=rep i) ∧
      ∀ (g : G) (n : ℤ), g*T^n*g⁻¹ ∈ Gamma0 (p^2) ↔
        (if (p:ℤ) ∣ g 1 0 then 1 else (p:ℤ)^2) ∣ n := by
  intro G point tag rep; classical
  have nd : ¬(p:ℤ) ∣ 1 := by exact_mod_cast hp.out.not_dvd_one
  have reps (i) : ∃ g : G, point g=rep i ∧ tag g=i := by
    cases i with
    | none => refine ⟨S,?_,?_⟩ <;>
        simp [point,rep,tag,ModularGroup.coe_S,OnePoint.smul_infty_eq_ite,nd]
    | some u =>
      by_cases h : u=0
      · subst u; exact ⟨1,by simp [point,rep],by simp [tag]⟩
      · have cp := hp.out.coprime_iff_not_dvd.mpr (show ¬p∣u.val from fun d => h (by
          rw [←ZMod.natCast_zmod_val u]; exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr d))
        obtain ⟨g,hg,hc⟩ := (Int.isCoprime_iff_nat_coprime.mpr cp.symm :
          IsCoprime (u.val:ℤ) (p:ℤ)).exists_SL2_col 0
        refine ⟨g,?_,?_⟩
        · simp [point,rep,h,OnePoint.smul_infty_eq_ite,hg,hc,hp.out.ne_zero]
        · simp [tag,hg,hc,hp.out.ne_zero]
  refine ⟨rel p,reps,?_,?_⟩
  · intro x; obtain ⟨g,rfl⟩ := OnePoint.exists_mem_SL2 ℤ x; obtain ⟨h,ph,th⟩ := reps (tag g)
    refine ⟨tag g,?_,?_⟩
    · change ∃ A ∈ Gamma0 (p^2),mapGL ℚ A • pt g = rep (tag g)
      rw [←ph]; exact (rel p g h).mpr th.symm
    · rintro i e; obtain ⟨j,pj,tj⟩ := reps i; rw [←pj] at e
      exact tj.symm.trans ((rel p g j).mp e).symm
  · intro g n; rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,elem]
    by_cases h : (p:ℤ)∣g 1 0
    · rw [ite_eq_left h]; obtain ⟨z,hz⟩ := h; rw [hz]
      simp only [one_dvd,iff_true]; use -n*z*z; ring
    · rw [ite_eq_right h]
      have cp : IsCoprime (p:ℤ) (g 1 0) := Int.isCoprime_iff_nat_coprime.mpr
        (hp.out.coprime_iff_not_dvd.mpr (fun d => h (Int.natAbs_dvd_natAbs.mp (by simpa using d))))
      rw [show g 1 0*g 1 1-g 1 1*g 1 0-n*(g 1 0*g 1 0)= -(n*(g 1 0)^2) by ring,dvd_neg]
      exact ⟨cp.pow_left.pow_right.dvd_of_dvd_mul_right,fun d => d.mul_right _⟩

end CongruenceSubgroup
