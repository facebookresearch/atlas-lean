/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# The vertical factorizations for the cubic polynomial X³ + 10X + 1

The prime discriminant proves that the power order is maximal. Dedekind–Kummer then
translates the two factorizations of the reduced polynomial into ideal factorizations.

## References

* Brian Conrad, Math 248A, *Some vertical factorizations*, §2, p. 2,
  <https://math.stanford.edu/~conrad/248APage/handouts/factorize.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial Module Matrix NumberField Ideal NumberField.Ideal NumberField.RingOfIntegers
open scoped nonZeroDivisors

private lemma prime4027 : Nat.Prime 4027 := by norm_num

private lemma monogenic {K : Type*} [Field K] [NumberField K] (b : Basis (Fin 3) ℚ K)
    (t : 𝓞 K) (bt : ∀ i : Fin 3, b i = (t : K) ^ (i : ℕ)) (rel : t ^ 3 + 10 * t + 1 = 0) :
    Algebra.adjoin ℤ {t}=⊤ := by
  classical
  let T : K := t
  have H : T^3+10*T+1=0 := congrArg Subtype.val rel
  let v (a c d : ℚ) : K := (a:K)+(c:K)*T+(d:K)*T^2
  have coords (a c d : ℚ) (i : Fin 3) : b.repr (v a c d) i = ![a,c,d] i := by
    have E : v a c d = ∑ j : Fin 3, ![a,c,d] j • b j := by
      simp [Fin.sum_univ_three,bt,Algebra.smul_def,v,T]
    rw [E]; fin_cases i <;> simp [Fin.sum_univ_three]
  have m1 (a c d : ℚ) : v a c d*T=v (-d) (a-10*d) c := by
    dsimp [v]; push_cast; linear_combination (d:K)*H
  have m2 (a c d : ℚ) : v a c d*T^2=v (-c) (-10*c-d) (a-10*d) := by
    rw [sq,← mul_assoc,m1,m1]; congr 1; ring
  let D (a c d : ℚ) := !![a,-d,-c; c,a-10*d,-10*c-d; d,c,a-10*d]
  have mat (a c d : ℚ) : Algebra.leftMulMatrix b (v a c d)=D a c d := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,bt]; fin_cases j
    · simp only [pow_zero,mul_one,coords]; fin_cases i <;> rfl
    · change b.repr (v a c d*T^1) i = _; rw [pow_one,m1,coords]; fin_cases i <;> rfl
    · change b.repr (v a c d*T^2) i = _; rw [m2,coords]; fin_cases i <;> rfl
  have trace (a c d : ℚ) : Algebra.trace ℚ K (v a c d) = 3*a-20*d := by
    rw [Algebra.trace_eq_matrix_trace b,mat,Matrix.trace,Fin.sum_univ_three]; simp [D]; ring
  let z : Fin 3 → 𝓞 K := fun i ↦ t^(i:ℕ)
  have tracePow (n : ℕ) (hn : n ≤ 4) : Algebra.trace ℤ (𝓞 K) (t^n) =
      ![3,0,-20,-3,200] ⟨n,by omega⟩ := by
    apply Rat.intCast_injective; rw [Algebra.coe_trace_int]; change Algebra.trace ℚ K (T^n)=_
    have t0 : T^0 = v 1 0 0 := by simp [v]
    have t1 : T^1 = v 0 1 0 := by simp [v]
    have t2 : T^2 = v 0 0 1 := by simp [v]
    have t3 : T^3 = v (-1) (-10) 0 := by dsimp [v]; push_cast; linear_combination H
    have t4 : T^4 = v 0 (-1) (-10) := by dsimp [v]; push_cast; linear_combination T*H
    interval_cases n <;> simp only [t0,t1,t2,t3,t4,trace] <;> norm_num
  have gram : Algebra.traceMatrix ℤ z = !![3,0,-20;0,-20,-3;-20,-3,200] := by
    ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply]; dsimp [z]; rw [← pow_add]
    rw [tracePow _ (by omega)]; fin_cases i <;> fin_cases j <;> decide
  have fieldRank : finrank ℚ K=3 := by rw [finrank_eq_card_basis b]; rfl
  let c := (RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq (by
    rw [← finrank_eq_card_basis (RingOfIntegers.basis K),RingOfIntegers.rank,fieldRank]))
  have dd : (c.toMatrix z).det^2 * NumberField.discr K = -4027 := by
    rw [← NumberField.discr_eq_discr K c,← Algebra.discr_of_matrix_vecMul,c.toMatrix_map_vecMul,
      Algebra.discr_def,gram,det_fin_three]; decide
  let M := c.toMatrix z
  have sqf : Squarefree (-4027 : ℤ) :=
    (show Prime (-4027:ℤ) from Int.prime_iff_natAbs_prime.mpr prime4027).squarefree
  have unit : IsUnit M.det := sqf _ ⟨NumberField.discr K, by rw [← dd]; dsimp [M]; ring⟩
  let g := c.constr ℕ z
  have gu : IsUnit g := (LinearMap.isUnit_iff_isUnit_det g).mpr (by
    rw [← LinearMap.det_toMatrix c,← Basis.toMatrix_eq_toMatrix_constr]; exact unit)
  obtain ⟨u,hu⟩ := gu
  apply top_unique; intro x _
  let y := (u⁻¹ : (Module.End ℤ (𝓞 K))ˣ).val x
  have e : g y=x := by rw [← hu]; change (u.val*(u⁻¹).val) x=x; simp
  rw [← e]; change c.constr ℕ z y ∈ _
  rw [Basis.constr_apply_fintype]
  exact Submodule.sum_mem (Algebra.adjoin ℤ {t}).toSubmodule fun i _ ↦
    (Algebra.adjoin ℤ {t}).smul_mem ((Algebra.adjoin ℤ {t}).pow_mem (Algebra.subset_adjoin rfl) _) _

private lemma twoFactors {K : Type*} [Field K] [NumberField K] (t : 𝓞 K) (p : ℕ) [hp : Fact p.Prime]
    (ex : ¬p ∣ exponent t) (f g : ℤ[X]) (n : ℕ) (hn : 0 < n)
    (a b : (ZMod p)[X]) (ea : f.map (Int.castRingHom (ZMod p)) = a)
    (eb : g.map (Int.castRingHom (ZMod p)) = b) (ha : Irreducible a) (hb : Irreducible b)
    (ma : a.Monic) (mb : b.Monic) (ne : a ≠ b)
    (fac : (minpoly ℤ t).map (Int.castRingHom (ZMod p)) = a ^ n * b) :
    let P := span {(p:𝓞 K),aeval t f}; let Q := span {(p:𝓞 K),aeval t g}
    (span {(p:𝓞 K)} : Ideal (𝓞 K))=P^n*Q ∧ P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧
    P.ramificationIdx ℤ = n ∧ Q.ramificationIdx ℤ = 1 ∧
      P.inertiaDeg ℤ = a.natDegree ∧ Q.inertiaDeg ℤ = b.natDegree := by
  classical
  intro P Q
  let q := span {(p:ℤ)}
  let e := primesOverSpanEquivMonicFactorsMod ex
  have mem (z : (ZMod p)[X]) : z ∈ monicFactorsMod t p ↔ z=a ∨ z=b := by
    rw [mem_monicFactorsMod_iff,fac]; constructor
    · rintro ⟨hz,hm,hd⟩; rcases hz.prime.dvd_mul.mp hd with h|h
      · exact Or.inl (eq_of_monic_of_associated hm ma
          (hz.associated_of_dvd ha (hz.prime.dvd_of_dvd_pow h)))
      · exact Or.inr (eq_of_monic_of_associated hm mb (hz.associated_of_dvd hb h))
    · rintro (rfl|rfl)
      · exact ⟨ha,ma,dvd_mul_of_dvd_left (dvd_pow_self _ hn.ne') _⟩
      · exact ⟨hb,mb,dvd_mul_left ..⟩
  let A : monicFactorsMod t p := ⟨a,(mem a).mpr (Or.inl rfl)⟩
  let B : monicFactorsMod t p := ⟨b,(mem b).mpr (Or.inr rfl)⟩
  have pA : (e.symm A).val=P := by
    subst a; exact primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span ex A.prop
  have pB : (e.symm B).val=Q := by
    subst b; exact primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span ex B.prop
  have diff : P≠Q := by
    intro h; rw [← pA,← pB] at h; exact ne (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
  have na : ¬a∣b := fun h ↦ ne (eq_of_monic_of_associated ma mb (ha.associated_of_dvd hb h))
  have nb : ¬b∣a := fun h ↦ ne.symm (eq_of_monic_of_associated mb ma (hb.associated_of_dvd ha h))
  have m1 : P.ramificationIdx ℤ=n := by
    rw [← pA,ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply' ex A.prop,fac]
    change multiplicity a (a^n*b)=n
    rw [multiplicity_mul ha.prime (FiniteMultiplicity.of_prime_left ha.prime
      (mul_ne_zero (pow_ne_zero _ ha.ne_zero) hb.ne_zero)),
      multiplicity_eq_zero_of_not_dvd na,add_zero,multiplicity_pow_self ha.ne_zero ha.not_isUnit n]
  have m2 : Q.ramificationIdx ℤ=1 := by
    rw [← pB,ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply' ex B.prop,fac]
    change multiplicity b (a^n*b)=1
    rw [multiplicity_mul hb.prime (FiniteMultiplicity.of_prime_left hb.prime
      (mul_ne_zero (pow_ne_zero _ ha.ne_zero) hb.ne_zero)),
      multiplicity_eq_zero_of_not_dvd (fun h ↦ nb (hb.prime.dvd_of_dvd_pow h)),
      zero_add,hb.multiplicity_self]
  refine ⟨?_,pA ▸ (e.symm A).prop.1,pB ▸ (e.symm B).prop.1,diff,m1,m2,?_,?_⟩
  · have S : q.primesOver (𝓞 K) = {P,Q} := by
      ext J; constructor
      · intro h; let x : q.primesOver (𝓞 K) := ⟨J,h⟩
        rcases (mem _).mp (e x).prop with h|h
        · exact Or.inl (by
          have H : e x=A := Subtype.ext h
          exact (congrArg Subtype.val (e.symm_apply_apply x).symm).trans
            ((congrArg (fun v ↦ (e.symm v).val) H).trans pA))
        · exact Or.inr (by
          have H : e x=B := Subtype.ext h
          exact (congrArg Subtype.val (e.symm_apply_apply x).symm).trans
            ((congrArg (fun v ↦ (e.symm v).val) H).trans pB))
      · rintro (rfl|rfl)
        · exact pA ▸ (e.symm A).prop
        · exact pB ▸ (e.symm B).prop
    have fact := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 K) (p := span {(p:ℤ)})
      (by simp [hp.out.ne_zero])
    change _ = ∏ J ∈ q.primesOver (𝓞 K), J ^ J.ramificationIdx ℤ at fact
    have sets : (q.primesOver (𝓞 K)).toFinset = {P,Q} := by ext J; simpa using Set.ext_iff.mp S J
    rw [sets] at fact; simpa [q,map_span,Set.image_singleton,diff,m1,m2] using fact
  · rw [← pA]; exact inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' ex A.prop
  · rw [← pB]; exact inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' ex B.prop

/-- **The ideal factorizations at two and 4027 in the cubic field defined by $X^3+10X+1$.**
Let $K$ be a number field with a power basis over $\mathbb Q$ whose generator is an integer $t$
of $K$ with minimal polynomial $X^3+10X+1$. In the ring of integers $\mathcal O_K$, the ideals
$P=(2,t+1)$ and $Q=(2,t^2+t+1)$ are distinct primes with $2\mathcal O_K=PQ$; both have
ramification index one, and their residue degrees are 1 and 2. The ideals $U=(4027,t+2215)$ and
$V=(4027,t+3624)$ are distinct primes with $4027\mathcal O_K=U^2V$; their ramification indices
are 2 and 1, and both have residue degree 1.

Source: Brian Conrad, Math 248A, *Some vertical factorizations*, §2, p. 2,
<https://math.stanford.edu/~conrad/248APage/handouts/factorize.pdf>. -/
public theorem cubic_vertical_4027 (K : Type*) [Field K] [NumberField K] (p : PowerBasis ℚ K)
    (t : 𝓞 K) (ht : (t : K) = p.gen) (h : minpoly ℚ p.gen = X ^ 3 + 10 * X + 1) :
    let P := span {(2:𝓞 K),t+1}; let Q := span {(2:𝓞 K),t^2+t+1}
    let U := span {(4027:𝓞 K),t+2215}; let V := span {(4027:𝓞 K),t+3624}
    (span {(2:𝓞 K)}=P*Q ∧ P.IsPrime ∧ Q.IsPrime ∧ P≠Q ∧ P.ramificationIdx ℤ=1 ∧
      Q.ramificationIdx ℤ=1 ∧ P.inertiaDeg ℤ=1 ∧ Q.inertiaDeg ℤ=2) ∧
    (span {(4027:𝓞 K)}=U^2*V ∧ U.IsPrime ∧ V.IsPrime ∧ U≠V ∧ U.ramificationIdx ℤ=2 ∧
      V.ramificationIdx ℤ=1 ∧ U.inertiaDeg ℤ=1 ∧ V.inertiaDeg ℤ=1) := by
  intro P Q U V
  have poly : minpoly ℤ t=X^3+10*X+1 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    change (minpoly ℤ t).map (algebraMap ℤ ℚ)=_
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K t.isIntegral]
    change minpoly ℚ (t:K)=_; rw [ht,h]
    simp
  have eq : t^3+10*t+1=0 := by
    have H := minpoly.aeval ℤ t; rw [poly] at H
    simpa only [map_add,map_pow,map_mul,map_one,map_ofNat,aeval_X] using H
  have deg : p.dim=3 := by rw [← p.natDegree_minpoly,h]; compute_degree!
  let b := p.basis.reindex (finCongr deg)
  have full := monogenic b t (fun i ↦ by
    dsimp only [b]; rw [Basis.reindex_apply,p.basis_eq_pow]; simp [ht]) eq
  have ex (q : ℕ) (h : q.Prime) : ¬q∣exponent t := by
    rw [exponent_eq_one_iff.mpr full]; exact h.not_dvd_one
  let : Fact (Nat.Prime 4027) := ⟨prime4027⟩
  let A : (ZMod 2)[X] := X+1; let B : (ZMod 2)[X] := X^2+X+1
  let C : (ZMod 4027)[X] := X+2215; let D : (ZMod 4027)[X] := X+3624
  have da : A.natDegree=1 := by dsimp [A]; compute_degree!
  have db : B.natDegree=2 := by dsimp [B]; compute_degree!
  have dc : C.natDegree=1 := by dsimp [C]; compute_degree!
  have dd : D.natDegree=1 := by dsimp [D]; compute_degree!
  have iB : Irreducible B := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [db]; decide)
    intro x hx; exact (by decide : ∀ y : ZMod 2, y^2+y+1 ≠ 0) x (by simpa [B,IsRoot] using hx)
  have cert2 : ((2:ℕ) : (ZMod 2)[X])=0 := by
    simpa only [map_natCast,map_zero] using congrArg (Polynomial.C (R := ZMod 2))
      (ZMod.natCast_self 2)
  have cert : ((4027:ℕ) : (ZMod 4027)[X])=0 := by
    simpa only [map_natCast,map_zero] using congrArg (Polynomial.C (R := ZMod 4027))
      (ZMod.natCast_self 4027)
  constructor
  · have F := twoFactors t 2 (ex _ Nat.prime_two) (X+1) (X^2+X+1) 1 (by decide) A B
      (by simp [A]) (by simp [B]) (irreducible_of_degree_eq_one (by dsimp [A]; compute_degree!))
      iB (by dsimp [A]; monicity!) (by dsimp [B]; monicity!)
      (fun e ↦ by have au := congrArg natDegree e; omega)
      (by
          rw [poly]; simp only [Polynomial.map_add,Polynomial.map_mul,
            Polynomial.map_pow,
            Polynomial.map_one,Polynomial.map_ofNat,map_X,A,B,pow_one]
          linear_combination (4*X-X^2)*cert2)
    simpa only [P,Q,da,db,pow_one,Nat.cast_ofNat,map_add,aeval_X,map_pow,map_one] using F
  · have F := twoFactors t 4027 (ex _ prime4027) (X+2215) (X+3624) 2 (by decide) C D
      (by simp [C]) (by simp [D]) (irreducible_of_degree_eq_one (by dsimp [C]; compute_degree!))
      (irreducible_of_degree_eq_one (by dsimp [D]; compute_degree!)) (by dsimp [C]; monicity!)
      (by dsimp [D]; monicity!) (fun e ↦ by
        have he := congrArg (fun f : (ZMod 4027)[X] ↦ f.eval 0) e
        apply (by decide : (2215:ZMod 4027)≠3624); simpa [C,D] using he)
      (by
          rw [poly]; simp only [Polynomial.map_add,Polynomial.map_mul,
            Polynomial.map_pow,
            Polynomial.map_one,Polynomial.map_ofNat,map_X,C,D]
          linear_combination -(2*X^2+5205*X+4415237)*cert)
    simpa only [U,V,dc,dd,Nat.cast_ofNat,map_add,aeval_X,map_ofNat] using F

end MathlibExt.NumberTheory
