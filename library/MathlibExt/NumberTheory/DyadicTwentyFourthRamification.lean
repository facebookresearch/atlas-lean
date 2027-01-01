/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import MathlibExt.RingTheory.RamificationInertia.LowerRamificationGroups
public import MathlibExt.RingTheory.DedekindDomain.AdicCompletionQuotient
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open NumberField Ideal IsCyclotomicExtension Polynomial IsDedekindDomain
open scoped NumberField nonZeroDivisors
variable {F : Type*} [Field F] [NumberField F] [IsCyclotomicExtension {24} ℚ F]
local notation "O" => 𝓞 F
local notation "G" => Gal(F/ℚ)
private abbrev p : Ideal ℤ := span {(2:ℤ)}
private instance dyadicTwoMax : p.IsMaximal :=
  ((Ideal.span_singleton_prime (by decide : (2:ℤ)≠0)).mpr Int.prime_two).isMaximal (by simp)
private instance dyadicCycloGalois : IsGalois ℚ F := IsCyclotomicExtension.isGalois {24} ℚ F
private def label : G ≃* (ZMod 24)ˣ :=
  autEquivPow F (cyclotomic.irreducible_rat (n := 24) (by decide))
private lemma ordTwo : orderOf (2:ZMod 3)=2 := orderOf_eq_prime (by decide) (by decide)
private lemma data (P : Ideal O) [P.IsPrime] [P.LiesOver p] :
    (p.primesOver O)={P} ∧ P.inertiaDeg ℤ=2 ∧ P.ramificationIdx ℤ=4 ∧ P.absNorm=4 := by
  have fe := IsCyclotomicExtension.Rat.inertiaDeg_eq 24 F P (p:=2) (m:=3) (k:=2)
    (by decide) (by decide)
  change P.inertiaDeg ℤ = orderOf (2:ZMod 3) at fe
  rw [ordTwo] at fe
  have ee := IsCyclotomicExtension.Rat.ramificationIdx_eq 24 F P (p:=2) (m:=3) (k:=2)
    (by decide) (by decide)
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p O G
  rw [ramificationIdxIn_eq_ramificationIdx p P G,inertiaDegIn_eq_inertiaDeg p P G,fe,ee,
    IsGalois.card_aut_eq_finrank,IsCyclotomicExtension.Rat.finrank 24] at h
  have card : (p.primesOver O).ncard=1 := by
    change (p.primesOver O).ncard * (2^2*(2-1)*2) = Nat.totient 24 at h
    rw [show Nat.totient 24 = 8 by decide] at h; omega
  obtain ⟨Q,hQ⟩ := Set.ncard_eq_one.mp card
  have mem : P∈p.primesOver O := ⟨inferInstance,inferInstance⟩
  rw [hQ,Set.mem_singleton_iff] at mem
  refine ⟨mem ▸ hQ,fe,ee,?_⟩
  rw [← Ideal.natAbs_pow_inertiaDeg (2:ℤ) P,fe]; decide
private lemma powers (P : Ideal O) [P.IsPrime] [P.LiesOver p] (I : Ideal O) (n : ℕ) :
    P^n ∣ I ↔ 4^n ∣ I.absNorm := by
  obtain ⟨single,_,_,normP⟩ := data P
  constructor
  · intro h; simpa only [map_pow,normP] using map_dvd Ideal.absNorm h
  · induction n generalizing I with
    | zero => simp
    | succ n ih =>
      intro h; obtain ⟨d,hd⟩ := h
      have two : 2∣I.absNorm := by
        rw [hd,pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 2∣4) _) _
      obtain ⟨Q,hmax,under,hQ⟩ := exists_isMaximal_dvd_of_dvd_absNorm' Nat.prime_two I two
      have mem : Q∈p.primesOver O := ⟨hmax.isPrime,⟨under.symm⟩⟩
      rw [single,Set.mem_singleton_iff] at mem; subst Q
      obtain ⟨J,rfl⟩ := hQ; rw [map_mul,normP,pow_succ] at hd
      have recur := ih J ⟨d,by nlinarith [hd]⟩
      simpa only [pow_succ',mul_comm] using mul_dvd_mul_left P recur
private lemma atPrime (P : Ideal O) [P.IsPrime] [P.LiesOver p] : P≠⊥ := by
  intro h; have := (data P).2.2.2; rw [h] at this; norm_num at this
private lemma localDifferent (v : HeightOneSpectrum O) [v.asIdeal.LiesOver p] :
    (differentIdeal ℤ O).map (algebraMap O (v.adicCompletionIntegers F))=
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)^8 := by
  let P := v.asIdeal; let D := differentIdeal ℤ O
  have normD : D.absNorm=2^16*3^4 := by
    dsimp only [D]
    rw [absNorm_differentIdeal F,IsCyclotomicExtension.Rat.natAbs_discr 24 F]
    decide +kernel
  have d8 := (powers P D 8).mpr (normD ▸ (by decide))
  obtain ⟨J,hJ⟩ := d8
  have notDvd : ¬P∣J := by
    intro e; have z : P^9∣D := by rw [hJ,show 9=8+1 by decide,pow_succ]; exact mul_dvd_mul_left _ e
    have := (powers P D 9).mp z; rw [normD] at this; norm_num at this
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (Ideal.dvd_iff_le.not.mp notDvd)
  let A := v.adicCompletionIntegers F; let f := algebraMap O A
  have unit : IsUnit (f x) := by
    rw [← IsLocalRing.notMem_maximalIdeal]; intro hx
    apply nx
    exact v.comap_maximalIdeal_pow_le (K:=F) 1 (by simpa using hx)
      |> fun h ↦ by simpa using h
  have top : J.map f=⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f hx) unit
  change D.map f=_; rw [hJ,Ideal.map_mul,top,← Ideal.one_eq_top,mul_one]
  rw [Ideal.map_pow, v.map_asIdeal_eq_maximalIdeal]
private lemma moving (P : Ideal O) [P.IsPrime] [P.LiesOver p] (σ : G) :
    let a := ((label σ : (ZMod 24)ˣ) : ZMod 24).val
    ∀ n : ℕ, σ∈Ideal.ramificationGroup G P (n:ℤ) ↔ a=1 ∨ ((a=7 ∨ a=19) ∧ n≤1) ∨ (a=13 ∧ n≤3) := by
  classical
  let z := (zeta_spec 24 ℚ F).toInteger; let a := ((label σ : (ZMod 24)ˣ) : ZMod 24).val
  have hz : IsPrimitiveRoot z 24 := (zeta_spec 24 ℚ F).toInteger_isPrimitiveRoot
  have h24 := hz.pow_eq_one
  have h12 : z^12= -1 := (hz.pow (by decide : 0<24) (by decide : 24=12*2)).eq_neg_one_of_two_right
  have act : σ • z=z^a := by
    apply RingOfIntegers.ext
    exact autEquivPow_spec (L:=F) (cyclotomic.irreducible_rat (by decide)) σ
  have hzunit := hz.isUnit (by decide : 24≠0)
  have znorm : (Ideal.span {z}).absNorm=1 := by
    rw [Ideal.span_singleton_eq_top.mpr hzunit,← Ideal.one_eq_top,map_one]
  have norm2 : (Ideal.span {(2:O)}).absNorm=256 := by
    rw [show (2:O)=((2:ℕ):O) by rfl,absNorm_span_natCast,
      RingOfIntegers.rank,IsCyclotomicExtension.Rat.finrank 24]; decide +kernel
  have even2 : (2:O)∈P := by
    simpa using (Ideal.mem_of_liesOver P p (2:ℤ)).mp (Ideal.subset_span (by simp))
  have chord (b : ℕ) (bb : z^b=z*z^6 ∨ z^b=z*z^18) : (span {z^b-z}).absNorm=16 := by
    obtain ⟨r,hr,eq⟩ : ∃ r : ℕ, (z^r)^2= -1 ∧ z^b=z*z^r := by
      rcases bb with h|h
      · exact ⟨6,by simpa only [← pow_mul] using h12,h⟩
      · refine ⟨18,?_,h⟩; rw [← pow_mul,show 18*2=24+12 by decide,pow_add,h24,one_mul,h12]
    have e : (z^b-z)^2= -(2:O)*z^(r+2) := by rw [eq,pow_add]; linear_combination (z^2)*hr
    have unit := hzunit.pow (r+2)
    have a := congrArg (fun t : O ↦ (span {t}).absNorm) e
    rw [← Ideal.span_singleton_pow, map_pow,← span_singleton_mul_span_singleton,map_mul,
      Ideal.span_singleton_eq_top.mpr unit,← Ideal.one_eq_top,map_one,mul_one,
      Ideal.span_singleton_neg,norm2] at a
    nlinarith
  have minus (b : ℕ) (eq : z^b=z*(-1)) : (span {z^b-z}).absNorm=256 := by
    rw [eq,show z*(-1)-z= -(2:O)*z by ring,← span_singleton_mul_span_singleton,map_mul,znorm,
      mul_one,Ideal.span_singleton_neg,norm2]
  let Q := O ⧸ P; let q := Ideal.Quotient.mk P; let y := q z
  have two : (2:Q)=0 := by exact_mod_cast (Ideal.Quotient.eq_zero_iff_mem.mpr even2 : q 2=0)
  have y8 : y^8≠1 := by
    intro e; have k : z^16+z^8+1=0 := by
      have orig :=
        (hz.pow (by decide : 0<24) (by decide : 24=8*3)).isRoot_cyclotomic (by decide : 0<3)
      have e : 1+z^8+z^16=0 := by simpa [cyclotomic_prime,Finset.sum_range_succ,←pow_mul] using orig
      linear_combination e
    have eq := congrArg q k; simp only [map_add,map_pow,map_one,map_zero] at eq
    change y^16+y^8+1=0 at eq; rw [show 16=8*2 by decide,pow_mul,e,one_pow] at eq
    exact one_ne_zero (by linear_combination eq-two)
  have nonfix (b : ℕ) (d : ℕ) (hd : (b*d)%24=8+d%24 ∨ (b*d)%24=d%24-8 ∧ 8≤d%24)
      (hy : y^b=y) : False := by
    have per (t : ℕ) : y^(t%24)=y^t := by
      have h : y^24=1 := by change (q z)^24=1; rw [← map_pow,h24,map_one]
      calc _ = y^(t%24) * (y^24)^(t/24) := by rw [h,one_pow,mul_one]
           _ = y^t := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    have h : y^((b*d)%24)=y^(d%24) := by rw [per,per,pow_mul,hy]
    have nz : y≠0 := (hzunit.map q).ne_zero
    apply y8; rcases hd with h1|⟨h1,h2⟩
    · rw [h1,pow_add] at h; exact (mul_eq_right₀ (pow_ne_zero _ nz)).mp h
    · have e : d%24=8+((b*d)%24) := by omega
      rw [e,pow_add] at h; exact (mul_eq_right₀ (pow_ne_zero _ nz)).mp h.symm
  change ∀ n : ℕ, σ∈Ideal.ramificationGroup G P (n:ℤ) ↔ a=1 ∨ ((a=7 ∨ a=19) ∧ n≤1) ∨ (a=13 ∧ n≤3)
  intro n
  rw [Ideal.mem_ramificationGroup_iff_of_adjoin_eq_top
    (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top (zeta_spec 24 ℚ F)),act]
  simp only [Int.toNat_natCast_add_one]; change z^a-z∈P^(n+1) ↔ _
  have possible : ∀ c : (ZMod 24)ˣ, (c:ZMod 24).val ∈ [1,5,7,11,13,17,19,23] := by decide +kernel
  have alts := possible (label σ); change a∈_ at alts
  simp only [List.mem_cons,List.not_mem_nil,or_false] at alts
  have normTest : z^a-z∈P^(n+1) ↔ 4^(n+1) ∣ (Ideal.span {z^a-z}).absNorm := by
    rw [← span_singleton_le_iff_mem,← Ideal.dvd_iff_le,powers]
  have outside (ne : y^a≠y) : z^a-z∉P^(n+1) := by
    intro e; apply ne; apply sub_eq_zero.mp; change (q z)^a-q z=0
    rw [← map_pow,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.pow_le_self (by omega : n+1≠0)) e
  have small (k : ℕ) : 4^(n+1)∣4^k ↔ n+1≤k := Nat.pow_dvd_pow_iff_le_right (by decide : 1<(4:ℕ))
  rcases alts with h|h|h|h|h|h|h|h
  · simp [h]
  · have := outside (h ▸ nonfix 5 2 (by decide)); simpa [h] using this
  · rw [normTest,h,chord 7 (Or.inl (by ring)),show 16=4^2 by decide,small]; simp
  · have := outside (h ▸ nonfix 11 8 (by decide)); simpa [h] using this
  · rw [normTest,h,minus 13 (by rw [← h12]; ring),show 256=4^4 by decide,small]; simp; omega
  · have := outside (h ▸ nonfix 17 2 (by decide)); simpa [h] using this
  · rw [normTest,h,chord 19 (Or.inr (by ring)),show 16=4^2 by decide,small]; simp
  · have := outside (h ▸ nonfix 23 8 (by decide)); simpa [h] using this

omit [IsCyclotomicExtension {24} ℚ F] in
private lemma completedTest (v : HeightOneSpectrum O) (σ : G) (n : ℕ) :
    let B := v.adicCompletionIntegers F; let f := algebraMap O B
    let J := IsLocalRing.maximalIdeal B ^ (n+1)
    σ ∈ Ideal.ramificationGroup G v.asIdeal (n:ℤ) ↔
      ∀ (x : B) (b : O), f b-x ∈ J → f (σ • b)-x ∈ J := by
  intro B f J
  rw [Ideal.mem_ramificationGroup]
  constructor
  · intro h x b eq
    have mem := v.asIdeal_pow_le_comap_maximalIdeal_pow (K:=F) (n+1) (h b)
    change f (σ • b-b)∈J at mem
    rw [map_sub] at mem
    simpa only [sub_add_sub_cancel] using J.add_mem mem eq
  · intro h b
    have e := h (f b) b (by simp)
    apply v.comap_maximalIdeal_pow_le (K:=F) (n+1)
    change f (σ • b-b)∈J; rwa [map_sub]

variable (F) in
/-- **The lower ramification groups at two of the twenty-fourth cyclotomic field.**
There is one dyadic place, with residue degree two and ramification index four. Writing $\sigma_a$
for $\zeta_{24}\mapsto\zeta_{24}^a$, the decomposition group is all of $\mathrm{Gal}(\mathbb
Q(\zeta_{24})/\mathbb Q)$, of order eight; $G_0=G_1=\{\sigma_1,\sigma_7,\sigma_{13},\sigma_{19}\}$,
$G_2=G_3=\{\sigma_1,\sigma_{13}\}$, the fourth and all higher groups are trivial. The different at
this place has exponent eight, and the discriminant exponent is sixteen.

Source: A. V. Sutherland, MIT 18.785, Fall 2021, Lecture 20, Remark 20.9, p. 4,
<https://math.mit.edu/classes/18.785/2021fa/LectureNotes20.pdf#page=4>. The cyclotomic example
is stated there. The lower groups and the different at its unique dyadic place are derived. -/
public theorem dyadic_twenty_fourth_cyclotomic_ramification_groups :
    let lab := IsCyclotomicExtension.autEquivPow F (cyclotomic.irreducible_rat (n:=24) (by decide))
    ∃ v : HeightOneSpectrum O, (Ideal.span {(2:ℤ)}).primesOver O={v.asIdeal} ∧
      v.asIdeal.inertiaDeg ℤ=2 ∧
      v.asIdeal.ramificationIdx ℤ=4 ∧ (discr F).natAbs.factorization 2=16 ∧
      (differentIdeal ℤ O).map (algebraMap O (v.adicCompletionIntegers F))=
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)^8 ∧
      Ideal.ramificationGroup Gal(F/ℚ) v.asIdeal (-1)=⊤ ∧
      (∀ (σ : Gal(F/ℚ)) (n : ℕ), let B := v.adicCompletionIntegers F
        let f := algebraMap O B; let J := IsLocalRing.maximalIdeal B ^ (n+1)
        σ ∈ Ideal.ramificationGroup Gal(F/ℚ) v.asIdeal (n:ℤ) ↔
          ∀ (x : B) (b : O), f b-x ∈ J → f (σ • b)-x ∈ J) ∧
      ∀ σ : Gal(F/ℚ), let a := ((lab σ : (ZMod 24)ˣ) : ZMod 24).val
        ∀ n : ℕ, σ∈Ideal.ramificationGroup Gal(F/ℚ) v.asIdeal (n:ℤ) ↔
          a=1 ∨ ((a=7 ∨ a=19) ∧ n≤1) ∨ (a=13 ∧ n≤3) := by
  intro lab; obtain ⟨P,hmax,hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral p (S:=O)
  let primeAbove : P.IsPrime := hmax.isPrime
  let v : HeightOneSpectrum O := ⟨P,primeAbove,atPrime P⟩
  refine ⟨v,(data P).1,(data P).2.1,(data P).2.2.1,?_,localDifferent v,
    Ideal.ramificationGroup_neg_one ..,completedTest v,moving P⟩
  rw [IsCyclotomicExtension.Rat.natAbs_discr 24 F]; decide +kernel

variable (F) in
/-- **The unramified quadratic and totally ramified quartic parts at two.**
The third and eighth roots of unity generate the full twenty-fourth cyclotomic field together.
At two the first subfield has ramification index one and residue degree two; the second has
ramification index four and residue degree one.

Source: A. V. Sutherland, MIT 18.785, Fall 2021, Lecture 20, Remark 20.9, p. 4,
<https://math.mit.edu/classes/18.785/2021fa/LectureNotes20.pdf#page=4>. The two fields in the
stated local compositum are identified here by their local degrees. -/
public theorem dyadic_twenty_fourth_unramified_and_ramified_parts :
    let z := zeta 24 ℚ F
    let A := IntermediateField.adjoin ℚ {z^8}; let B := IntermediateField.adjoin ℚ {z^3}
    let q := Ideal.span {(2:ℤ)}
    A ⊔ B = ⊤ ∧ Module.finrank ℚ A = 2 ∧ Module.finrank ℚ B = 4 ∧
      q.inertiaDegIn (𝓞 A) = 2 ∧ q.ramificationIdxIn (𝓞 A) = 1 ∧
      q.inertiaDegIn (𝓞 B) = 1 ∧ q.ramificationIdxIn (𝓞 B) = 4 := by
  intro z A B q
  have hz := zeta_spec 24 ℚ F
  have third : IsPrimitiveRoot (z^8) 3 := hz.pow (by decide) (by decide)
  have eighth : IsPrimitiveRoot (z^3) 8 := hz.pow (by decide) (by decide)
  let quadraticCyclo : IsCyclotomicExtension {3} ℚ A :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ _ third).mpr rfl
  let quarticCyclo : IsCyclotomicExtension {2^(2+1)} ℚ B :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ _ eighth).mpr rfl
  refine ⟨?_,IsCyclotomicExtension.Rat.finrank 3 A,IsCyclotomicExtension.Rat.finrank 8 B,
    (IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd 2 A (m:=3) (by decide)).trans ordTwo,
    IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd 2 A (m:=3) (by decide),
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_prime_pow 2 2 B,
    IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime_pow 2 2 B⟩
  have gen : IntermediateField.adjoin ℚ {z} = ⊤ := by
    apply top_unique; intro x _
    obtain ⟨f,ef⟩ := (hz.powerBasis ℚ).exists_eq_aeval x
    have h : z∈IntermediateField.adjoin ℚ {z} := IntermediateField.mem_adjoin_simple_self ℚ z
    rw [ef.2]
    change aeval z f ∈ IntermediateField.adjoin ℚ {z}
    exact IntermediateField.algebra_adjoin_le_adjoin ℚ {z} (f.aeval_mem_adjoin_singleton ℚ z)
  apply top_unique; rw [← gen]; apply IntermediateField.adjoin_simple_le_iff.mpr
  have a : z^8 ∈ A ⊔ B := (le_sup_left : A≤A⊔B) (IntermediateField.mem_adjoin_simple_self ℚ _)
  have b : z^3 ∈ A ⊔ B := (le_sup_right : B≤A⊔B) (IntermediateField.mem_adjoin_simple_self ℚ _)
  have eq : z=(z^3)^3/z^8 := by field_simp [hz.ne_zero (by decide : 24≠0)]
  rw [eq]; exact (A⊔B).div_mem ((A⊔B).toSubalgebra.pow_mem b 3) a

end
end MetaMathlibExt
