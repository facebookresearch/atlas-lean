/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-! # Frobenius acting on the complex roots of a rational polynomial -/

namespace MetaMathlibExt
open Polynomial NumberField Ideal Module Equiv
open scoped NumberField Pointwise
private lemma fixed {p : ℕ} [Fact p.Prime] {T : Type*} [Field T] (j : ZMod p →+* T) (a : T) :
    a^p=a ↔ a∈j.range := by
  let F : (ZMod p)[X] := X^p-X
  have sp : F.Splits := by simpa [F] using FiniteField.splits_X_pow_card_sub_X (K:=ZMod p) p
  have nz : F≠0 := X_pow_sub_X_ne_zero (Fact.out : Nat.Prime p).one_lt
  constructor
  · intro H; apply sp.mem_range_of_isRoot nz
    simpa [F,Polynomial.IsRoot] using sub_eq_zero.mpr H
  · rintro ⟨b,rfl⟩; rw [← map_pow,ZMod.pow_card]
open Classical in
/-- **Frobenius elements and roots modulo $p$.** Let $F \in \mathbb{Z}[X]$ be monic and let $p$ be
a prime such that $F$ is separable over $\mathbb{Q}$ and its reduction $\bar F$ modulo $p$ is
separable over $\mathbb{Z}/p\mathbb{Z}$. Let $L$ be the splitting field of $F$ over $\mathbb{Q}$,
with ring of integers $\mathcal{O}_L$. Then there are a maximal ideal $Q$ of $\mathcal{O}_L$ lying
over $p\mathbb{Z}$ and an element $g$ of the Galois group of $F$ over $\mathbb{Q}$ with
$g(x) - x^{p} \in Q$ for every $x \in \mathcal{O}_L$, such that the permutation $\pi$ of the
complex roots of $F$ induced by $g$ has as many fixed points as $\bar F$ has roots in
$\mathbb{Z}/p\mathbb{Z}$, and $\pi^n = 1$ for every natural number $n$ such that $\bar F$ divides
$X^{p^n} - X$. -/
public theorem exists_isArithFrobAt_card_fixedPoints_eq_card_roots {F : ℤ[X]} (hm : F.Monic)
    (p : ℕ) [Fact p.Prime]
    (hsep : (F.map (Int.castRingHom (ZMod p))).Separable)
    (sep : (F.map (Int.castRingHom ℚ)).Separable) :
    let f := F.map (Int.castRingHom ℚ); let L := f.SplittingField
    letI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    letI : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    let h := F.map (Int.castRingHom (ZMod p))
    ∃ (Q : Ideal (𝓞 L)) (g : f.Gal), Q.IsMaximal ∧ Q.LiesOver (span {(p:ℤ)}) ∧ IsArithFrobAt ℤ g Q ∧
      let π := Gal.galActionHom f ℂ g
      Fintype.card (Function.fixedPoints π)=Fintype.card {b : ZMod p // h.IsRoot b} ∧
      (∀ n : ℕ, h ∣ X^(p^n)-X → π^n=1) := by
  classical
  let f := F.map (Int.castRingHom ℚ); let L := f.SplittingField; let G := L ≃ₐ[ℚ] L
  let _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let _ : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field sep
  let _ := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 L) ℚ L
  let P := span {(p:ℤ)}; let _ := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q,M,LO⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let _ := M; let _ := LO; let _ := M.isPrime; let _ := Ideal.Quotient.field Q
  let T := 𝓞 L ⧸ Q; let m := Ideal.Quotient.mk Q; have ov := Q.over_def P
  have nz : Q ≠ ⊥ := by
    have hp := Ideal.map_le_of_le_comap ov.le
    intro h; rw [h] at hp; simp [P,Ideal.map_span,NeZero.ne p] at hp
  obtain ⟨g,H⟩ := IsArithFrobAt.exists_of_isInvariant ℤ G Q
  refine ⟨Q,g,M,LO,H,?_⟩
  let j : ZMod p →+* T :=
    (algebraMap (ℤ ⧸ P) T).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  let _ : Algebra (ZMod p) T := j.toAlgebra
  let h := F.map (Int.castRingHom (ZMod p)); let hO := F.map (algebraMap ℤ (𝓞 L))
  let π := Gal.galActionHom f ℂ g
  let e := Gal.rootsEquivRootsAux f ℂ
  have evalL (z : f.rootSet ℂ) : aeval ((e.symm z).val) F=0 := by
    rw [← aeval_map_algebraMap ℚ]; exact aeval_eq_zero_of_mem_rootSet (e.symm z).property
  let u (z : f.rootSet ℂ) : 𝓞 L := ⟨_,F,hm,evalL z⟩
  have mem (z : f.rootSet ℂ) : u z∈hO.roots := by
    apply (mem_roots (hm.map _).ne_zero).mpr
    apply IsFractionRing.injective (𝓞 L) L; rw [map_zero,eval_map,hom_eval₂]; exact evalL z
  have eq : hO.map m=h.map j := by
    simp only [hO,h,Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _
  have pr : (hO.map m).Separable := eq ▸ hsep.map
  have no := Multiset.nodup_of_le (map_roots_le ((hm.map _).map _).ne_zero) (nodup_roots pr)
  have nod := Multiset.Nodup.of_map _ no
  let red (z : f.rootSet ℂ) := m (u z)
  have inj : Function.Injective red := by
    intro z v B; have b := (Multiset.nodup_map_iff_inj_on nod).mp no _ (mem z) _ (mem v) B
    exact e.symm.injective (Subtype.ext (congrArg (fun a : 𝓞 L ↦ (a:L)) b))
  have rv (z : f.rootSet ℂ) : (h.map j).IsRoot (red z) := by
    rw [← eq]; change (hO.map m).eval (m (u z))=0; rw [eval_map,eval₂_at_apply,
      (mem_roots (hm.map _).ne_zero |>.mp (mem z)),map_zero]
  let red' (z : f.rootSet ℂ) : h.rootSet T := ⟨red z,(mem_rootSet_of_ne (hm.map _).ne_zero).mpr (by
    rw [aeval_def,← eval_map]; exact rv z)⟩
  have cr : Fintype.card (f.rootSet ℂ)=F.natDegree :=
    (card_rootSet_eq_natDegree sep (IsAlgClosed.splits _)).trans (hm.natDegree_map _)
  have up : Fintype.card (h.rootSet T) ≤ F.natDegree := by
    simp only [rootSet_def,Finset.coe_sort_coe,Fintype.card_coe,aroots_def]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq
      (((hm.map _).natDegree_map _).trans (hm.natDegree_map _)))
  have ri : Function.Injective red' := fun _ _ b ↦ inj (Subtype.ext_iff.mp b)
  have onto : Function.Surjective red' := ((Fintype.bijective_iff_injective_and_card red').mpr
    ⟨ri,Nat.le_antisymm (Fintype.card_le_of_injective red' ri) (cr ▸ up)⟩).2
  have card : Nat.card (ℤ ⧸ Q.under ℤ)=p := by
    rw [← ov,Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,Nat.card_zmod]
  have key (z : f.rootSet ℂ) : red (π z)=red z^p := by
    have T : u (π z)=g • u z := by
      apply RingOfIntegers.ext; change ((e.symm (e _)).val:L)=_; rw [e.symm_apply_apply]; rfl
    change m (u (π z))=_; rw [T,← map_pow,Ideal.Quotient.eq,← card]; exact H (u z)
  let V := {z : ZMod p // h.IsRoot z}; let U := Function.fixedPoints π
  have lift (b : V) : ∃ z : U, red z.1=j b.1 := by
    have hh : j b.1∈h.rootSet T := (mem_rootSet_of_ne (hm.map _).ne_zero).mpr (by
      rw [aeval_def,← eval_map]; change (h.map j).eval (j b.1)=0
      rw [eval_map,eval₂_at_apply,b.property,map_zero])
    obtain ⟨z,B⟩ := onto ⟨_,hh⟩; have Z : red z=j b.1 := Subtype.ext_iff.mp B
    exact ⟨⟨z,inj ((key z).trans (Z ▸ (fixed j (j b.1)).mpr ⟨_,rfl⟩))⟩,Z⟩
  choose l hl using lift
  have bij : Function.Bijective l := by
    constructor
    · intro b c e; apply Subtype.ext; apply j.injective; rw [← hl,← hl,e]
    · intro z; have W : (red z.1)^p=red z.1 := (key z.1).symm.trans (congrArg red z.property)
      obtain ⟨a,A⟩ := (fixed j _).mp W; have R : h.IsRoot a := by
        apply j.injective; rw [map_zero,← eval₂_at_apply,← eval_map,A]; exact rv z.1
      refine ⟨⟨a,R⟩,Subtype.ext (inj ((hl ⟨a,R⟩).trans A))⟩
  refine ⟨(Fintype.card_congr (Equiv.ofBijective l bij)).symm,?_⟩
  intro n dvd; apply Equiv.ext; intro z; apply inj; change red ((π^n) z)=red z
  have N (n : ℕ) : red ((π^n) z)=red z^(p^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Perm.mul_apply,key,ih,← pow_mul,pow_succ]
  have E : ((X^(p^n)-X:(ZMod p)[X]).map j).IsRoot (red z) := (rv z).dvd (map_dvd j dvd)
  rw [N]; simpa [IsRoot,sub_eq_zero] using E

private abbrev quint {R : Type*} [Ring R] (x : R) := x^5-4*x-1
private lemma quinticIrreducible : Irreducible (quint (X:ℚ[X])) := by
  let h := quint (X:(ZMod 3)[X]); let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have deg : h.natDegree=5 := by dsimp [h,quint]; compute_degree!
  have nz : h≠0 := by intro h; simp [h] at deg
  have cop : IsCoprime h (X^9-X) := by
    dsimp [h,quint]; have ch : (3:(ZMod 3)[X])=0 := CharP.cast_eq_zero _ 3
    use 2 + 2*X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 + X^6 + X^7 + X^8,2 + 2*X + 2*X^2 + 2*X^3 + 2*X^4
    linear_combination (- 1 - 4*X - 4*X^2 - 4*X^3 - 4*X^4 - 3*X^5 - X^6 - X^7 - X^8 + X^10 +
        X^11 + X^12 + X^13)*ch
  have irr : Irreducible h := by
    apply (irreducible_iff_lt_natDegree_lt nz (h.not_isUnit_of_natDegree_pos (by omega))).mpr
    intro g mon hd D; rw [Finset.mem_Ioc,deg] at hd
    obtain ⟨a,I,div⟩ := WfDvdMonoid.exists_irreducible_factor (g.not_isUnit_of_natDegree_pos
        hd.1) mon.ne_zero
    have L := natDegree_le_of_dvd div mon.ne_zero; have P := I.natDegree_pos
    have lim : a.natDegree≤2 := by omega
    have Z : a.natDegree∣2 := by interval_cases v : a.natDegree <;> decide
    have dvd := (I.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=2)).mp Z
    exact I.not_isUnit (cop.isUnit_of_dvd' (div.trans D) (by simpa [Nat.card_eq_fintype_card]
        using dvd))
  have mon : (quint (X:ℤ[X])).Monic := by dsimp [quint]; monicity!
  simpa [quint] using (mon.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
    (Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ mon (by simpa [quint,h]
        using irr))
private lemma separable19 : (quint (X:(ZMod 19)[X])).Separable := by
  have ch : (19:(ZMod 19)[X])=0 := CharP.cast_eq_zero _ 19
  change IsCoprime _ _; rw [show derivative (quint (X:(ZMod 19)[X]))=5*X^4-4 by
    simp only [quint,derivative_sub,derivative_X_pow,derivative_one,derivative_mul,derivative_X,
      derivative_ofNat,zero_mul,mul_one,zero_add,sub_zero]; norm_num [map_ofNat]]
  dsimp [quint]; use 6 + 15*X + 9*X^2 + 13*X^3,3 + 14*X + 16*X^2 + 2*X^3 + 5*X^4
  linear_combination (- 1 - 5*X - 7*X^2 - 3*X^3 - 3*X^4 + 4*X^5 + 5*X^6 + X^7 + 2*X^8)*ch
private lemma realCount : Fintype.card ((quint (X:ℚ[X])).rootSet ℝ)=3 := by
  classical
  let f := quint (X:ℚ[X]); let h (x : ℝ) := quint x
  have cp : Continuous h := by dsimp [h,quint]; fun_prop
  have NZ := quinticIrreducible.ne_zero
  have root (x : ℝ) : x∈f.rootSet ℝ ↔ h x=0 := by rw [mem_rootSet_of_ne NZ]; simp
      [h,quint,map_ofNat]
  obtain ⟨a,ha,A⟩ := intermediate_value_Ioo (f:=h) (a:= -2) (b:= -1) (by norm_num) cp.continuousOn
    (show (0:ℝ)∈Set.Ioo (h (-2)) (h (-1)) by norm_num [h,quint])
  obtain ⟨b,hb,B⟩ := intermediate_value_Ioo' (f:=h) (a:= -1) (b:=0) (by norm_num) cp.continuousOn
    (show (0:ℝ)∈Set.Ioo (h 0) (h (-1)) by norm_num [h,quint])
  obtain ⟨c,hc,C⟩ := intermediate_value_Ioo (f:=h) (a:=1) (b:=2) (by norm_num) cp.continuousOn
    (show (0:ℝ)∈Set.Ioo (h 1) (h 2) by norm_num [h,quint])
  have lower : 3≤Fintype.card (f.rootSet ℝ) := by
    let g : Fin 3 → f.rootSet ℝ := ![⟨a,(root a).mpr A⟩,⟨b,(root b).mpr B⟩,⟨c,(root c).mpr C⟩]
    have inj : Function.Injective g := by
      have ab : a≠b := ne_of_lt (ha.2.trans hb.1); have bc : b≠c := by linarith [hb.2,hc.1]
      have ac : a≠c := by linarith [ha.2,hc.1]
      intro i j H; have J := congrArg Subtype.val H; fin_cases i <;> fin_cases j <;>
        simp_all [g,ab.symm,bc.symm,ac.symm]
    simpa using Fintype.card_le_of_injective g inj
  let v : ℝ := √(√(4/5)); have H : v^4=4/5 := by
    calc
      _ = (v^2)^2 := by ring
      _ = _ := by dsimp [v]; rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]
  have incl : (f.derivative.rootSet ℝ).toFinset⊆{v,-v} := by
    intro x X; have Q := aeval_eq_zero_of_mem_rootSet (Set.mem_toFinset.mp X)
    have D : 5*x^4-4=0 := by norm_num [f,quint,map_ofNat] at Q; linarith
    have even : Even 4 := ⟨2,rfl⟩
    have eq : |x|^4=|v|^4 := by rw [even.pow_abs,even.pow_abs,H]; linarith
    have e := (pow_left_inj₀ (abs_nonneg x) (abs_nonneg v) (by decide : 4≠0)).mp eq
    simpa using (abs_eq_abs.mp e)
  have upper := f.card_rootSet_le_derivative
  have d := (Finset.card_le_card incl).trans (Finset.card_le_two (a:=v) (b:= -v))
  rw [Set.toFinset_card] at d; change Fintype.card (f.rootSet ℝ)=3; omega
private lemma three19 : Nat.card {b : ZMod 19 // quint b=0}=3 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; decide +kernel
private lemma first19 (l : ℕ) (L : l.Prime) (le : l < 19) :
    Nat.card {b : ZMod l // quint b=0}≠3 := by
  have h : l=2 ∨ l=3 ∨ l=5 ∨ l=7 ∨ l=11 ∨ l=13 ∨ l=17 := by
    interval_cases l <;> first | exact (False.elim ((by decide : ¬Nat.Prime _) L)) | decide
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw
      [Nat.card_eq_fintype_card,Fintype.card_subtype] <;> decide +kernel


open Classical in
/-- **Complex conjugation and Frobenius at nineteen give the same transposition class.**
The quintic $X⁵-4X-1$ has full symmetric group. Three of its roots are real. Nineteen
is the first prime where exactly three roots lie in the prime field. Modulo $19$,
$X^5-4X-1=(X-4)(X-10)(X-11)(X^2+6X+13)$ with the quadratic irreducible.

Source: K. Conrad, [*Galois groups as permutation groups*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisaspermgp.pdf),
Examples 3.7 and 4.20, pp. 5, 9. The least prime, this factorization and the conjugacy are derived
here. -/
public theorem
  complex_conjugation_and_frobenius_at_nineteen_on_the_quintic_x_five_minus_four_x_minus_one :
    let f := (X^5-4*X-1:ℤ[X]).map (Int.castRingHom ℚ); let L := f.SplittingField
    letI : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    letI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    let h := Gal.galActionHom f ℂ; let c := Gal.restrict f ℂ (Complex.conjAe.restrictScalars ℚ)
    Irreducible f ∧ Fintype.card (f.rootSet ℝ)=3 ∧ Function.Bijective h ∧ (h c).IsSwap ∧
      (∀ p : ℕ, p.Prime → Nat.card {b : ZMod p // b^5-4*b-1=0}=3 → 19≤p) ∧
      (X^5-4*X-1:(ZMod 19)[X])=(X-4)*(X-10)*(X-11)*(X^2+6*X+13) ∧
      Irreducible (X^2+6*X+13 : (ZMod 19)[X]) ∧
      ∃ (Q : Ideal (𝓞 L)) (g : f.Gal), Q.IsMaximal ∧ Q.LiesOver (span {(19:ℤ)}) ∧
        IsArithFrobAt ℤ g Q ∧ (h g).IsSwap ∧ IsConj g c := by
  classical
  let F := quint (X:ℤ[X]); let f := F.map (Int.castRingHom ℚ); let L := f.SplittingField
  let _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let _ : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let h := Gal.galActionHom f ℂ; let c := Gal.restrict f ℂ (Complex.conjAe.restrictScalars ℚ)
  have eq : f=quint X := by simp [f,F,quint]
  have I : Irreducible f := eq ▸ quinticIrreducible
  have N : f.natDegree=5 := by rw [eq]; dsimp [quint]; compute_degree!
  have C : Fintype.card (f.rootSet ℂ)=5  :=
    (card_rootSet_eq_natDegree I.separable (IsAlgClosed.splits _)).trans N
  have R : Fintype.card (f.rootSet ℝ)=3 := eq ▸ realCount
  have B := Gal.galActionHom_bijective_of_prime_degree I (by rw [N]; decide) (by omega)
  have S := Gal.card_complex_roots_eq_card_real_add_card_not_gal_inv f
  rw [Set.toFinset_card,Set.toFinset_card,C,R] at S
  change 5=3+(h c).support.card at S
  have cs : (h c).IsSwap := Perm.card_support_eq_two.mp (by omega)
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have se : (F.map (Int.castRingHom (ZMod 19))).Separable := by simpa [F,quint] using separable19
  obtain ⟨Q,g,M,LO,fg,fc,_⟩ := exists_isArithFrobAt_card_fixedPoints_eq_card_roots (F:=F)
    (by dsimp [F,quint]; monicity!) 19 se I.separable
  have s : Fintype.card (Function.fixedPoints (h g))=3 := by
    rw [fc,← Nat.card_eq_fintype_card]; simpa [F,quint,IsRoot] using three19
  have swap : (h g).IsSwap := by
    rw [← Perm.card_support_eq_two,← Perm.sum_cycleType]; rw [Perm.card_fixedPoints,C] at s; omega
  have ic := Perm.isConj_iff_cycleType_eq.mpr
    ((Perm.isSwap_iff_cycleType.mp swap).trans (Perm.isSwap_iff_cycleType.mp cs).symm)
  have conj : IsConj g c := by
    obtain ⟨τ,Z⟩ := isConj_iff.mp ic; obtain ⟨d,rfl⟩ := B.2 τ
    exact isConj_iff.mpr ⟨d,B.1 (by rw [map_mul,map_mul,map_inv]; exact Z)⟩
  have fac : quint (X:(ZMod 19)[X])=(X-4)*(X-10)*(X-11)*(X^2+6*X+13) := by
    dsimp [quint]; have ch : (19:(ZMod 19)[X])=0 := CharP.cast_eq_zero _ 19
    linear_combination (301 + 6*X - 21*X^2 - 3*X^3 + X^4)*ch
  have irr : Irreducible (X^2+6*X+13:(ZMod 19)[X]) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X^2+6*X+13:(ZMod 19)[X]).natDegree=2 by compute_degree!]; decide
    · intro z; simpa [IsRoot] using (show ∀ z : ZMod 19, z^2+6*z+13≠0 by decide) z
  have all : Irreducible f ∧ Fintype.card (f.rootSet ℝ)=3 ∧ Function.Bijective h ∧ (h c).IsSwap ∧
      (∀ p : ℕ, p.Prime → Nat.card {b : ZMod p // quint b=0}=3 → 19≤p) ∧
      quint (X:(ZMod 19)[X])=(X-4)*(X-10)*(X-11)*(X^2+6*X+13) ∧
      Irreducible (X^2+6*X+13:(ZMod 19)[X]) ∧
      ∃ (Q : Ideal (𝓞 L)) (g : f.Gal), Q.IsMaximal ∧ Q.LiesOver (span {(19:ℤ)}) ∧
        IsArithFrobAt ℤ g Q ∧ (h g).IsSwap ∧ IsConj g c := by
    refine ⟨I,R,B,cs,fun p P H ↦ le_of_not_gt (fun L ↦ first19 p P L H),
      fac,irr,Q,g,M,LO,fg,swap,conj⟩
  exact all

end MetaMathlibExt
