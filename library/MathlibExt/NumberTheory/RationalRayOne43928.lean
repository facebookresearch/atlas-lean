/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


import MathlibExt.NumberTheory.NumberField.RayClass.FiniteCongruence

/-!
# The rational ray-one subgroup for a modulus with three finite primes

## References

* J. S. Milne, *Class Field Theory*, v4.03, V Example 1.4.
-/

namespace NumberField.Modulus
open NumberField
open scoped nonZeroDivisors
private abbrev R := 𝓞 ℚ
private abbrev N : ℕ := 43928
private lemma crt (t : ℤ) : (43928:ℤ) ∣ t ↔ 8∣t ∧ 289∣t ∧ 19∣t := by
  constructor
  · rintro ⟨k,rfl⟩; exact ⟨⟨5491*k,by ring⟩,⟨152*k,by ring⟩,⟨2312*k,by ring⟩⟩
  · rintro ⟨a,b,c⟩
    have h : IsCoprime (8:ℤ) 289 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
    have h' : IsCoprime (8*289:ℤ) 19 := Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
    exact h'.mul_dvd (h.mul_dvd a b) c

/-- **Positive rational ray generators for the modulus eight times 289 times nineteen.**
Take the rational modulus with finite part $(2)^3(17)^2(19)$ and the real place at infinity.
For a nonzero rational $x=b/c$ in lowest terms with $c>0$, ray-one membership is equivalent
to $b>0$, $c$ coprime to $43928$, and $b\equiv c$ modulo each of $8,289,19$. The three
congruences can equally be checked modulo $43928$ alone.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03, V, Example 1.4, p. 149, specifies positivity and the three finite-place conditions. The single congruence modulo $43928$ is derived here. -/
theorem rational_ray_one_eight_seventeen_squared_nineteen (m : Modulus ℚ)
    (h₀ : (m.finitePart : Ideal (𝓞 ℚ)) = Ideal.span {(43928 : 𝓞 ℚ)})
    (hInf : m.infinitePart = {⟨Rat.infinitePlace,Rat.isReal_infinitePlace⟩}) (x : ℚˣ) :
    let b := (x:ℚ).num
    let c := (x:ℚ).den
    (IsRayElementOne m x ↔ 0 < b ∧ c.Coprime 43928 ∧
      (8:ℤ) ∣ b-c ∧ (289:ℤ) ∣ b-c ∧ (19:ℤ) ∣ b-c) ∧
    (((8:ℤ) ∣ b-c ∧ (289:ℤ) ∣ b-c ∧ (19:ℤ) ∣ b-c) ↔ (43928:ℤ) ∣ b-c) := by
  classical
  intro b c
  let I : Ideal R := m.finitePart
  let q := Ideal.Quotient.mk I
  let B : R := b
  let C : R := c
  have hn : b ≠ 0 := Rat.num_ne_zero.mpr x.ne_zero
  have cn : c ≠ 0 := (x:ℚ).den_nz
  have ratio : algebraMap R ℚ B / algebraMap R ℚ C = (x:ℚ) := by
    simpa [B,C,b,c] using (x:ℚ).num_div_den
  have HC : algebraMap R ℚ C ≠ 0 := by simpa [C] using cn
  have dif : q B=q C ↔ (43928:ℤ) ∣ b-c := by
    rw [Ideal.Quotient.eq,show I=Ideal.span {(43928:R)} from h₀,Ideal.mem_span_singleton]
    constructor
    · intro h; simpa [B,C,map_ofNat] using map_dvd Rat.ringOfIntegersEquiv h
    · intro h; simpa [B,C,map_ofNat] using map_dvd Rat.ringOfIntegersEquiv.symm h
  have P : PositiveAtInfinitePart m x ↔ 0<b := by
    have pos (w : RealPlace ℚ) :
        InfinitePlace.embedding_of_isReal w.property (x:ℚ) = ((x:ℚ):ℝ) := by
      exact map_ratCast _ _
    change (∀ w ∈ m.infinitePart, _) ↔ _; simp only [hInf,Finset.mem_singleton,forall_eq,pos]
    exact_mod_cast (Rat.num_pos (a := (x:ℚ))).symm
  have gcdBC : IsCoprime b (c:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [b,c] using (x:ℚ).reduced)
  have UC (he : q B=q C) : IsUnit (q C) := by
    obtain ⟨u,v,hu⟩ := gcdBC
    have H := congrArg (q.comp (Int.castRingHom R)) hu
    simp only [map_add,map_mul,map_one,RingHom.comp_apply,Int.coe_castRingHom] at H
    change _*q B+_*q C=1 at H; rw [he,←add_mul] at H
    exact isUnit_iff_exists_inv.mpr ⟨_,(mul_comm ..).trans H⟩
  have cop (hu : IsUnit (q C)) : c.Coprime N := by
    let f := (Int.castRingHom (ZMod N)).comp Rat.ringOfIntegersEquiv.toRingHom
    have hf : I ≤ RingHom.ker f := by
      rw [show I=Ideal.span {(43928:R)} from h₀,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
      change f (43928:R)=0; rw [map_ofNat]; decide
    have H := hu.map (Ideal.Quotient.lift I f hf)
    change IsUnit (Ideal.Quotient.lift I f hf (Ideal.Quotient.mk I C)) at H
    change IsUnit (f C) at H
    exact (ZMod.isUnit_iff_coprime c N).mp (by simpa [C] using H)
  have eqResidue (u : rayElements m) (a d : R) (ua : IsUnit (q a)) (ud : IsUnit (q d))
      (eqn : algebraMap R ℚ a/algebraMap R ℚ d=((u:ℚˣ):ℚ)) :
      CongruentOneAtFinitePart m (u:ℚˣ) ↔ q a=q d := by
    rw [←finiteResidueMap_eq_one_iff,finiteResidueMap_apply_of_div_eq m u a d ua ud eqn,
      mul_inv_eq_one,←Units.val_inj]; rfl
  refine ⟨?_,(crt _).symm⟩
  constructor
  · intro h; let u : rayElements m := ⟨x,h.1⟩
    obtain ⟨a,d,ua,ud,f⟩ := exists_isUnit_mod_finitePart_div_eq m u
    have de : algebraMap R ℚ d ≠ 0 := by intro e; rw [e,div_zero] at f; exact x.ne_zero f.symm
    have e : q a=q d := (eqResidue u a d ua ud f).mp h.2.1
    have prod : B*d=a*C := (IsFractionRing.injective R ℚ) (by
      rw [map_mul,map_mul]; exact (div_eq_div_iff HC de).mp (ratio.trans f.symm))
    have v := congrArg q prod; rw [map_mul,map_mul,e,mul_comm (q d)] at v
    have eq := ud.mul_left_inj.mp v
    exact ⟨P.mp h.2.2,cop (UC eq),(crt _).mp (dif.mp eq)⟩
  · rintro ⟨pos,_,conds⟩; have e := dif.mpr ((crt _).mpr conds)
    have ud := UC e; have ua : IsUnit (q B) := e.symm ▸ ud
    have vx : x ∈ rayElements m := by
      apply mem_rayElements_of_valuation_eq_one; intro v hv
      have unitAt (t : R) (h : IsUnit (q t)) : v.valuation ℚ (algebraMap R ℚ t)=1 := by
        apply v.valuation_eq_one_iff_notMem.mpr
        let _ : Nontrivial (R ⧸ v.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr v.isPrime.ne_top
        have u' := h.map (Ideal.Quotient.factor hv)
        intro ht; apply u'.ne_zero; exact (Ideal.Quotient.eq_zero_iff_mem).mpr ht
      rw [←ratio,map_div₀,unitAt B ua,unitAt C ud,div_one]
    exact ⟨vx,(eqResidue ⟨x,vx⟩ B C ua ud ratio).mpr e,P.mpr pos⟩

end NumberField.Modulus
