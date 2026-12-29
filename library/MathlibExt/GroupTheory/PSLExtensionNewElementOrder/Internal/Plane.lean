/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Basic

/-!
# Orders in dimension four

Let `q` be the size of a finite field and suppose `q - 1` divides `4 * h`. A determinant-one
endomorphism in dimension four, of finite order prime to the characteristic and commuting with a
nonzero square-zero endomorphism, has `q - 1` or `(q + 1) * h` as a period up to scalars. In
characteristic `p ≥ 5`, a projective order prime to `p` dividing neither period cannot gain a
factor of `p` (`missing`).
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Four

open Module LinearMap
open LinearMap (det)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m h : ℕ}

private lemma join_pow (T : End F V) {U W : Submodule F V} (hc : IsCompl U W)
    (hu : ∀ v ∈ U, T v ∈ U) (hw : ∀ v ∈ W, T v ∈ W) {a : F}
    (h₁ : T.restrict hu ^ m = a • (1 : End F U)) (h₂ : T.restrict hw ^ m = a • (1 : End F W)) :
    T ^ m = a • (1 : End F V) := by
  apply LinearMap.ext; intro v
  obtain ⟨u,hu',w,hw',rfl⟩ := Submodule.mem_sup.mp (show v ∈ U ⊔ W by rw [hc.sup_eq_top]; trivial)
  rw [map_add,← restrict_power T U hu m ⟨u,hu'⟩,← restrict_power T W hw m ⟨w,hw'⟩,h₁,h₂,
    LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  change a • u + a • w = a • (u+w)
  rw [smul_add]

variable [FiniteDimensional F V]

private lemma join_det (T : End F V) {U W : Submodule F V} (hc : IsCompl U W)
    (hu : ∀ v ∈ U, T v ∈ U) (hw : ∀ v ∈ W, T v ∈ W) :
    det T = det (T.restrict hu) * det (T.restrict hw) := by
  let e := U.prodEquivOfIsCompl W hc
  let L := (T.restrict hu).prodMap (T.restrict hw)
  have h : e.toLinearMap ∘ₗ L ∘ₗ e.symm.toLinearMap = T := by
    ext v
    obtain ⟨x,rfl⟩ := e.surjective v
    change e (L (e.symm (e x))) = T (e x)
    rw [e.symm_apply_apply]
    simp only [e,Submodule.coe_prodEquivOfIsCompl',map_add]
    rfl
  rw [← det_prodMap,← det_conj _ e]; exact congrArg det h.symm

omit [FiniteDimensional F V] in
private lemma conj_det {W : Type} [AddCommGroup W] [Module F W]
    (T : End F V) (S : End F W) (e : V ≃ₗ[F] W) (he : ∀ x, e (T x) = S (e x)) :
    det T = det S := by
  rw [← det_conj T e]; congr 1; ext x; simp [he]

omit [FiniteDimensional F V] in
private lemma conj_power {W : Type} [AddCommGroup W] [Module F W]
    (T : End F V) (S : End F W) (e : V ≃ₗ[F] W) (he : ∀ x, e (T x) = S (e x))
    {a : F} (ht : T ^ m = a • (1 : End F V)) : S ^ m = a • (1 : End F W) := by
  have h (x : V) (i : ℕ) : (S^i) (e x) = e ((T^i) x) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ',pow_succ' T,mul_apply_eq_comp,mul_apply_eq_comp,ih,he]
  ext y; obtain ⟨x,rfl⟩ := e.surjective y; rw [h,ht]; simp

variable [Finite F] [Finite V]

omit [Finite F] [Finite V] in
private lemma line (T : End F V) (hd : finrank F V = 1) : T = det T • (1 : End F V) := by
  have : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank F V)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one hd hv (T v)
  have ht : T = a • (1 : End F V) := by
    ext w; obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one hd hv w
    rw [map_smul,← ha,LinearMap.smul_apply,one_apply_eq_self,smul_comm]
  have hd' := congrArg det ht
  rw [det_smul,hd,map_one,pow_one,mul_one] at hd'
  rwa [hd']

private lemma field_power {c : F} (hc : c ≠ 0) : c ^ (Nat.card F - 1) = 1 := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one _ hc

omit [FiniteDimensional F V] [Finite F] [Finite V] in
private lemma det_ne (T : End F V) (hm : (m : F) ≠ 0) (ht : T ^ m = 1) : det T ≠ 0 := by
  have hm' : m ≠ 0 := fun h => hm (by rw [h,Nat.cast_zero])
  have he := congrArg det ht
  rw [map_pow,map_one] at he
  intro hz; rw [hz,zero_pow hm'] at he; exact zero_ne_one he

omit [Finite V] in
private lemma fixed_line (T : End F V) (hm : (m : F) ≠ 0) (ht : T ^ m = 1) (hd : finrank F V = 1) :
    T ^ (Nat.card F - 1) = 1 := by
  conv_lhs => arg 1; rw [line T hd]
  rw [smul_pow,field_power (det_ne T hm ht),one_smul,one_pow]

private lemma plane (T : End F V) (hm : (m : F) ≠ 0) (ht : T ^ m = 1) (hd : finrank F V = 2) :
    T ^ (Nat.card F - 1) = 1 ∨ T ^ (Nat.card F + 1) = det T • (1 : End F V) := by
  have : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank F V)
  by_cases hi : ∀ W : Submodule F V, (∀ v ∈ W, T v ∈ W) → W ≠ ⊥ → W = ⊤
  · right
    simpa [hd,Finset.sum_range_succ,add_comm] using (irreducible_with_norm T hi).1
  simp only [not_forall,exists_prop] at hi
  obtain ⟨W,hw,hw₀,hw₁⟩ := hi
  obtain ⟨U,hc,hu⟩ := cyclic_complement T hm ht W hw
  have hw₂ := Submodule.finrank_lt hw₁
  have hw₃ : finrank F W ≠ 0 := mt Submodule.finrank_eq_zero.mp hw₀
  have he : finrank F W + finrank F U = 2 := by
    rw [← finrank_prod,(W.prodEquivOfIsCompl U hc).finrank_eq,hd]
  left
  have h₁ := fixed_line _ hm (period_restrict T W hw ht) (by omega)
  have h₂ := fixed_line _ hm (period_restrict T U hu ht) (by omega)
  simpa using (join_pow T hc hw hu (a := 1) (m := Nat.card F - 1)
    (by simpa using h₁) (by simpa using h₂))

private lemma scalar_power (T : End F V) (hm : (m : F) ≠ 0) (ht : T ^ m = 1)
    (hd : finrank F V = 4) (hdet : det T = 1) (hh : Nat.card F - 1 ∣ 4 * h)
    (N : End F V) (hn : N ≠ 0) (hz : N ^ 2 = 0) (hc : Commute N T) :
    T ^ (Nat.card F - 1) = 1 ∨ ∃ c : F, T ^ ((Nat.card F + 1) * h) = c • (1 : End F V) := by
  let K := N.ker
  have hk (v) (hv : v ∈ K) : T v ∈ K := by
    change N (T v) = 0
    rw [← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,show N v = 0 from hv,map_zero]
  let A := T.restrict hk
  obtain ⟨U,hKU,hu⟩ := cyclic_complement T hm ht K hk
  let B := T.restrict hu
  have hKU' : finrank F K + finrank F U = 4 := by
    rw [← finrank_prod,(K.prodEquivOfIsCompl U hKU).finrank_eq,hd]
  have hN (u : U) : N u ∈ K := by
    change N (N u) = 0; rw [← mul_apply_eq_comp,← sq,hz]; rfl
  let f : U →ₗ[F] K := (N.comp U.subtype).codRestrict K hN
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro x hx; apply Subtype.ext
    exact Submodule.disjoint_def.mp hKU.disjoint x.val (show N x.val =
      0 from congrArg Subtype.val hx) x.property
  let W := f.range
  let e : U ≃ₗ[F] W := LinearEquiv.ofInjective f hf
  have hcomm (x : U) : A (f x) = f (B x) := by
    apply Subtype.ext
    change T (N x.val) = N (T x.val)
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,hc.eq]
  have hw (x) (hx : x ∈ W) : A x ∈ W := by
    obtain ⟨y,rfl⟩ := hx; exact ⟨B y,(hcomm y).symm⟩
  let C := A.restrict hw
  have he (x) : e (B x) = C (e x) := Subtype.ext (hcomm x).symm
  have htA : A^m=1 := period_restrict T _ hk ht
  obtain ⟨P,hWP,hp⟩ := cyclic_complement A hm htA W hw
  let D := A.restrict hp
  have hWP' : finrank F W + finrank F P = finrank F K := by
    rw [← finrank_prod,(W.prodEquivOfIsCompl P hWP).finrank_eq]
  have hdim := e.finrank_eq
  have hk' : K ≠ ⊤ := mt LinearMap.ker_eq_top.mp hn
  have hkt := Submodule.finrank_lt hk'
  have hd' : det B * det D * det B = 1 := by
    rw [join_det T hKU hk hu,join_det A hWP hw hp,← conj_det B C e he] at hdet
    exact hdet
  have htB : B^m=1 := period_restrict T _ hu ht
  have htD : D^m=1 := period_restrict A _ hp htA
  have glue {l : ℕ} {a : F} (hb : B^l = a • (1 : End F U)) (hd : D^l = a • (1 : End F P)) :
      T^l = a • (1 : End F V) :=
    join_pow T hKU hk hu (join_pow A hWP hw hp (conj_power B C e he hb) hd) hb
  have glue₁ (hb : B^(Nat.card F-1)=1) (hd : D^(Nat.card F-1)=1) : T^(Nat.card F-1)=1 := by
    simpa using (glue (l := Nat.card F-1) (a := 1) (by simpa using hb) (by simpa using hd))
  by_cases h₂ : finrank F U = 2
  · have : Subsingleton P := finrank_zero_iff.mp (by omega : finrank F P = 0)
    rcases plane B hm htB h₂ with hb|hb
    · exact Or.inl (glue₁ hb (Subsingleton.elim _ _))
    right; refine ⟨det B ^ h,glue ?_ (Subsingleton.elim _ _)⟩
    rw [pow_mul,hb,smul_pow,one_pow]
  have h₁ : finrank F U = 1 := by omega
  rcases plane D hm htD (by omega) with hD|hD
  · exact Or.inl (glue₁ (fixed_line B hm htB h₁) hD)
  right
  have h₀ := fixed_line B hm htB h₁
  have hB : B^(Nat.card F+1) = det B^2 • (1 : End F U) := by
    rw [show Nat.card F + 1 = Nat.card F-1+2 by have := Nat.card_pos (α := F);omega,
      pow_add,h₀,one_mul]
    conv_lhs => arg 1; rw [line B h₁]
    rw [smul_pow,one_pow]
  have hx : (det B ^ 2)^h = det D ^ h := by
    have hc' : det B^2 * det D = 1 := by rw [← hd']; ring
    have ha : (det B ^ 2)^h * det D ^ h = 1 := by rw [← mul_pow,hc',one_pow]
    have hb : (det B ^ 2)^h * (det B ^ 2)^h = 1 := by
      rw [← pow_mul,← pow_add,show 2*h + 2*h = 4*h by omega]
      exact orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_of_pow_eq_one
        (field_power (det_ne B hm htB))) hh)
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (det_ne B hm htB))) (hb.trans ha.symm)
  exact ⟨det D ^ h, glue (by rw [pow_mul, hB, smul_pow, one_pow, hx])
    (by rw [pow_mul, hD, smul_pow, one_pow])⟩

omit [FiniteDimensional F V] [Finite F] [Finite V] in
private lemma square_zero (T N : End F V) (hc : Commute N T) (hne : N ≠ 0)
    (hz : N ^ m = 0) : ∃ D : End F V, D ≠ 0 ∧ D ^ 2 = 0 ∧ Commute D T := by
  classical
  have hex : ∃ n : ℕ, N^n = 0 := ⟨m,hz⟩
  let j := Nat.find hex
  have hj : N^j = 0 := Nat.find_spec hex
  have h₂ : 2 ≤ j := by
    by_contra! hs
    have : N^1 = 0 := by
      rw [show 1 = j+(1-j) by omega,pow_add,hj,zero_mul]
    exact hne (by simpa using this)
  refine ⟨N ^ (j-1),Nat.find_min hex (show j-1 < j by omega),?_,hc.pow_left _⟩
  rw [← pow_mul,show (j-1)*2=j+(j-2) by omega,pow_add,hj,zero_mul]

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- In dimension four over a field of order `q` and characteristic `p ≥ 5` with `q - 1` dividing
`4 * h`, a projective order prime to `p` dividing neither `q - 1` nor `(q + 1) * h` cannot gain
a factor of `p`. -/
theorem missing (hp : 5 ≤ p) (hh : Nat.card F - 1 ∣ 4 * h) (x : PSL(4, F))
    (hm : ¬ p ∣ orderOf x) (h₁ : ¬ orderOf x ∣ Nat.card F - 1)
    (h₂ : ¬ orderOf x ∣ (Nat.card F + 1) * h) : Missing p x := by
  intro z hz
  let r := orderOf x
  let π := QuotientGroup.mk' (Subgroup.center SL(4, F))
  obtain ⟨A,hA⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(4, F)) (z^(orderOf z / (p*r)))
  have ho : orderOf (π A) = p*r := by
    rw [show π A = _ from hA]; exact orderOf_pow_orderOf_div (orderOf_pos z).ne' hz
  have hZ : A^(p*r) ∈ Subgroup.center SL(4, F) := (QuotientGroup.eq_one_iff _).mp (by
    change π (A^(p*r)) = 1; rw [map_pow,← ho,pow_orderOf_eq_one])
  have hpow : A ^ (p*r*4) = 1 := by
    obtain ⟨c,hc,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hZ
    rw [Fintype.card_fin] at hc
    apply Subtype.ext
    rw [pow_mul,Matrix.SpecialLinearGroup.coe_pow,← he,← map_pow,hc,map_one,
      Matrix.SpecialLinearGroup.coe_one]
  let L := linSL 4 F
  have hi : Function.Injective L := fun _ _ he => Subtype.ext (Matrix.toLin'.injective he)
  let T := L A ^ p
  let N := L A ^ (r*4) - 1
  have hc : Commute N T := ((Commute.refl (L A)).pow_pow _ _).sub_left (Commute.one_left _)
  have hpr : ¬p ∣ r*4 := (Fact.out : p.Prime).not_dvd_mul hm (Nat.not_dvd_of_pos_of_lt
    (by decide) hp)
  have hn : N ≠ 0 := by
    intro he
    have he' : A^(r*4) = 1 := hi (by rw [map_pow,map_one];exact sub_eq_zero.mp he)
    have hv : orderOf (π A) ∣ r*4 := orderOf_dvd_of_pow_eq_one (by rw [←map_pow,he',map_one])
    rw [ho] at hv
    exact hpr (dvd_trans (dvd_mul_right _ _) hv)
  have ht : T ^ (r*4) = 1 := by
    unfold T; rw [← pow_mul,← mul_assoc,← map_pow,hpow,map_one]
  have hd : det T = 1 := by
    rw [show T = L (A^p) by rw [map_pow]]
    exact (LinearMap.det_toLin' _).trans (A^p).det_coe
  have hz' : N ^ p = 0 := by
    have : CharP (End F (Fin 4 → F)) p := charP_of_injective_algebraMap' F p
    unfold N
    rw [sub_pow_char_of_commute p (Commute.one_right _),one_pow,← pow_mul,mul_comm _ p,pow_mul,
      show (L A ^ p) ^ (r*4) = 1 from ht,sub_self]
  obtain ⟨D,hD,hD',hC⟩ := square_zero T N hc hn hz'
  have hdv {i} {a : F} (he : T^i = a • (1 : End F (Fin 4 → F))) : r ∣ i := by
    have hmat : (A^(p*i)).val = Matrix.scalar (Fin 4) a := by
      apply Matrix.toLin'.injective
      change L (A^(p*i)) = _
      rw [map_pow,pow_mul,show L A ^ p = T from rfl,he]
      rw [show Matrix.scalar (Fin 4) a = a • (1 : Matrix (Fin 4) (Fin 4) F) from
        (Matrix.smul_one_eq_diagonal a).symm,map_smul,Matrix.toLin'_one]; rfl
    have hZ' : A^(p*i) ∈ Subgroup.center SL(4, F) := by
      apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
      refine ⟨a,?_,hmat.symm⟩
      have hv := (A^(p*i)).det_coe
      rw [hmat,Matrix.scalar_apply,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ] at hv
      exact hv
    have he' : (π A)^(p*i) = 1 := by
      rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hZ'
    have hv := orderOf_dvd_of_pow_eq_one he'
    rw [ho] at hv
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) hv
  rcases scalar_power T (mt (CharP.cast_eq_zero_iff F p _).mp hpr) ht
    (by simp) hd hh D hD hD' hC with h|⟨c,h⟩
  · exact h₁ (hdv (a := 1) (by rw [one_smul];exact h))
  exact h₂ (hdv h)

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Four
