/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Forms
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Flags

/-!
# The norm test in characteristic two

Over a finite field of characteristic two and in dimension at least four, `defining_two` proves
the norm test outside the dimensions of `Covered`. Transposition relates the two terms indexed by
opposite powers of a suitable isometry. In characteristic two these pairs cancel, leaving the
terms at the self-inverse indices.
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder

open Matrix.SpecialLinearGroup

namespace Alt

variable {n k : ℕ} {F : Type} [Field F] [Finite F] [CharP F 2]

open Module
open scoped Matrix

omit [Finite F] [CharP F 2] in
private lemma cancel_double {G : Type} [Group G] (x : G) (m : ℕ) (hm : 0 < m)
    (hx : x ^ (2 * m) = 1) (f : G → ZMod 2) (hs : ∀ i : ℕ, f ((x ^ i)⁻¹) = f (x ^ i))
    (hz : (∑ i ∈ Finset.range (2 * m), f (x ^ i)) = 0) : f 1 + f (x ^ m) = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [two_mul, Finset.sum_range_add, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero,
    Nat.add_zero] at hz
  have he : (∑ i ∈ Finset.range a, f (x ^ (a + 1 + (i + 1)))) =
      ∑ i ∈ Finset.range a, f (x ^ (i + 1)) := by
    rw [← Finset.sum_range_reflect (fun i => f (x ^ (i + 1))) a]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [← hs (a + 1 + (i + 1))]
    congr 1
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show a + 1 + (i + 1) + (a - 1 - i + 1) = 2 * (a + 1) by omega, hx]
  rwa [he, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add] at hz

omit [Finite F] [CharP F 2] in
private lemma faithful : Function.Injective (linSL n F) :=
  fun _ _ h => Subtype.ext (Matrix.toLin'.injective h)

omit [Finite F] [CharP F 2] in
private lemma adjoint (A J : SL(n, F)) (hJ : transpose J = J)
    (h : ∀ u v, dotProduct (linSL n F J (linSL n F A u)) (linSL n F A v) =
      dotProduct (linSL n F J u) v) : transpose (J * A) = J * A⁻¹ := by
  rw [Flags.tr_mul, hJ, eq_mul_inv_iff_mul_eq]
  apply faithful
  rw [map_mul, map_mul]
  apply LinearMap.ext
  intro u
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero
  intro v
  rw [sub_dotProduct, sub_eq_zero]
  change dotProduct (A.val.transpose *ᵥ (linSL n F J (linSL n F A u))) v = _
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  exact h _ _

omit [Finite F] in
omit [CharP F 2] in
private lemma adjoint_pow (A J : SL(n, F)) (hJ : transpose J = J)
    (h : ∀ u v, dotProduct (linSL n F J (linSL n F A u)) (linSL n F A v) =
      dotProduct (linSL n F J u) v) (i : ℕ) : transpose (J * A ^ i) = J * (A ^ i)⁻¹ := by
  apply adjoint _ _ hJ
  intro u v
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

omit [Finite F] [CharP F 2] in
private lemma quotient_order (A : SL(n, F)) (h : (orderOf A).Coprime (Nat.card Fˣ)) :
    orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) A) = orderOf A := by
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  apply Nat.dvd_antisymm (orderOf_map_dvd π A)
  have hZ : A ^ orderOf (π A) ∈ Subgroup.center SL(n, F) := (QuotientGroup.eq_one_iff _).mp (by
    change π (A ^ orderOf (π A)) = 1
    rw [map_pow]; exact pow_orderOf_eq_one (π A))
  apply h.dvd_of_dvd_mul_right
  rw [orderOf_dvd_iff_pow_eq_one, pow_mul]
  apply Subtype.ext
  rw [coe_pow, eq_scalar_center_equiv_rootsOfUnity ⟨_, hZ⟩,
    ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one, coe_one]

omit [Finite F] [CharP F 2] in
private lemma lift_order {m : ℕ} (hm : 0 < m) (hc : m.Coprime (Nat.card Fˣ))
    (T : End F (Fin n → F)) (ht : orderOf T = m) :
    ∃ A : SL(n, F), linSL n F A = T ∧ orderOf A = m ∧
        orderOf (QuotientGroup.mk' (Subgroup.center SL(n, F)) A) = m := by
  have hpow : T ^ m = 1 := ht ▸ pow_orderOf_eq_one T
  have hdet : LinearMap.det T ^ m = 1 := by rw [← map_pow, hpow, map_one]
  have hz : LinearMap.det T ≠ 0 := fun hz => by
    rw [hz, zero_pow hm.ne'] at hdet
    exact zero_ne_one hdet
  let a := Units.mk0 _ hz
  have ha : a = 1 := (pow_eq_one_iff_of_coprime hc).mp
    ⟨Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hdet), pow_card_eq_one'⟩
  let A : SL(n, F) := ⟨LinearMap.toMatrix' T, by
    rw [LinearMap.det_toMatrix']; exact congrArg Units.val ha⟩
  have hA : linSL n F A = T := Matrix.toLin'_toMatrix' _
  have ho := (orderOf_injective _ faithful A).symm.trans ((congrArg orderOf hA).trans ht)
  exact ⟨A, hA, ho, (quotient_order A (by rwa [ho])).trans ho⟩

omit [Finite F] [CharP F 2] in
private lemma on_block {U V W : Type} [AddCommGroup U] [Module F U] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (e : (U × V) ≃ₗ[F] W) (T : End F U) :
    ∃ S : End F W, orderOf S = orderOf T ∧ ∀ u v, S (e (u, v)) = e (T u, v) := by
  let L : End F U →* End F (U × V) := {
    toFun x := LinearMap.prodMap x 1
    map_one' := LinearMap.prodMap_one
    map_mul' := fun x y => by rw [LinearMap.prodMap_mul, one_mul] }
  have hi : Function.Injective L := by
    intro x y he
    apply LinearMap.ext
    intro u
    exact congrArg Prod.fst (DFunLike.congr_fun he (u,0))
  let M := (e.conjAlgEquiv F).toAlgHom.toMonoidHom.comp L
  refine ⟨M T, orderOf_injective M ((e.conjAlgEquiv F).injective.comp hi) T, ?_⟩
  intro u v
  change e (L T (e.symm (e (u,v)))) = _
  rw [e.symm_apply_apply]; rfl

omit [Finite F] [CharP F 2] in
private lemma no_two (hk : 0 < k) (hF : Nat.card F = 2 ^ k) : ¬ 2 ∣ Nat.card Fˣ := by
  rw [Nat.card_units, hF]
  have h := dvd_pow_self 2 hk.ne'
  have : 0 < 2 ^ k := pow_pos (by decide) _
  omega

private lemma pure (hn : 0 < n) (hk : 0 < k) (hF : Nat.card F = 2 ^ k)
    (f : SL(n, F) → ZMod 2) (hd : Flags.Detects 2 f) (hs : ∀ g, f (transpose g) = f g)
    (J : SL(n, F)) (hJ : transpose J = J) {b : ℕ} (hb : 0 < b) (hbn : n ≤ 2 * b + 1)
    (hhalf : n < 2 * b + 2 * b) {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (B : Pairing F U) (hdim : finrank F U = 2 * b)
    (extend : ∀ T : End F U, (∀ u v, B.form (T u) (T v) = B.form u v) →
        ∃ S : End F (Fin n → F), orderOf S = orderOf T ∧
          ∀ u v, dotProduct (linSL n F J (S u)) (S v) = dotProduct (linSL n F J u) v) :
    f J = 0 := by
  obtain ⟨r,a,hr,hr₂,hrq,hprim,T,hT,hT',hiso⟩ := long_isometry k hk hF B hb hdim
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨S,hS,hS'⟩ := extend T hiso
  let m := r ^ (a+1)
  have hm : 0 < m := pow_pos hr.pos _
  have hc : m.Coprime (Nat.card Fˣ) := (hr.coprime_iff_not_dvd.mpr hrq).pow_left _
  obtain ⟨A,hA,ho,hπ⟩ := lift_order hm hc S (hS.trans (orderOf_eq_prime_pow hT' hT))
  have hmiss := full_degree_missing (p := 2) (j := 0) hn hhalf (by simpa using hbn) hr hr₂
    hrq (no_two hk hF) hprim _ (by simpa using hπ : orderOf (QuotientGroup.mk'
      (Subgroup.center SL(n, F)) A) = 2^0 * r^(a+1))
  have hz := hd A hmiss J 1
  simp only [hπ, mul_one] at hz
  have h : ∀ i : ℕ, f (J * (A ^ i)⁻¹) = f (J * A ^ i) := by
    intro i
    rw [← adjoint_pow A J hJ (by rwa [hA]) i, hs]
  simpa only [mul_one] using cancel_odd A m (hr.odd_of_ne_two hr₂).pow
    (orderOf_dvd_iff_pow_eq_one.mp ho.dvd) (fun x => f (J * x)) h hz

private theorem odd_dim (hn : 3 ≤ n) (ho : Odd n) (hk : 0 < k) (hF : Nat.card F = 2 ^ k)
    (f : SL(n, F) → ZMod 2) (hd : Flags.Detects 2 f) (hs : ∀ g,
      f (transpose g) = f g) : f 1 = 0 := by
  obtain ⟨L,hL,B,e,_,he⟩ := dot_decomp (F := F) ho
  obtain ⟨b,hb⟩ := ho
  apply pure (by omega) hk hF f hd hs 1 (Subtype.ext Matrix.transpose_one)
    (b := b) (by omega) (by omega) (by omega) B (by omega)
  intro T hT
  obtain ⟨S,hS,hS'⟩ := on_block e T
  refine ⟨S,hS,?_⟩
  intro u v
  obtain ⟨⟨x,z⟩,rfl⟩ := e.surjective u
  obtain ⟨⟨y,w⟩,rfl⟩ := e.surjective v
  simp only [map_one, one_apply_eq_self, hS', he, hT]

omit [Finite F] in
private lemma alt_twist (hn : 0 < n) (he : Even n) :
    ∃ (J : SL(n, F)) (B : Pairing F (Fin n → F)),
      transpose J = J ∧ orderOf (linSL n F J) = 2 ∧
      (∀ u, linSL n F J u = u + total F n u • 1) ∧
      (∀ u v, B.form u v = dotProduct (linSL n F J u) v) ∧
      (∀ v, B.form 1 v = total F n v) := by
  let : NeZero n := ⟨hn.ne'⟩
  let s := total F n
  have hz : s 1 = 0 := by
    change (∑ _ : Fin n, (1 : F)) = 0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (CharP.cast_eq_zero_iff F 2 n).mpr he.two_dvd
  let T := shear s 1
  have ht2 : T ^ 2 = 1 := by
    have h : (1 : Fin n → F) + 1 = 0 := funext fun i => CharTwo.add_self_eq_zero (1 : F)
    rw [sq, show T = shear s 1 from rfl, shear_mul _ _ _ hz, h, shear_zero]
  have hne : T ≠ 1 := by
    intro heq
    let x : Fin n → F := Pi.single (0 : Fin n) (1 : F)
    have hx : s x = 1 := by simp [s, total, x, Pi.single_apply]
    have h : x + s x • (1 : Fin n → F) = x := DFunLike.congr_fun heq x
    rw [hx, one_smul, add_eq_left] at h
    exact one_ne_zero h
  let J : SL(n, F) := ⟨LinearMap.toMatrix' T, by
    rw [LinearMap.det_toMatrix']; exact shear_det s _ hz⟩
  have hJ : linSL n F J = T := Matrix.toLin'_toMatrix' _
  have hd (u v : Fin n → F) : dotProduct (T u) v = dotProduct u v + s u * s v := by
    rw [show T = shear s 1 from rfl, LinearMap.transvection.apply, add_dotProduct, smul_dotProduct,
        one_dotProduct, smul_eq_mul]; rfl
  have hsym (u v : Fin n → F) : dotProduct (T u) v = dotProduct (T v) u := by
    rw [hd, hd, dotProduct_comm u v, mul_comm]
  let B : Pairing F (Fin n → F) := {
    form := (dotProductBilin (m := Fin n) (A := F) F F).comp T
    symm := hsym
    alt := fun x => by
      change dotProduct (T x) x = 0
      rw [hd, dot_sum, sq]; exact CharTwo.add_self_eq_zero _
    nondeg := fun x hx => by
      have h : T x = 0 := dotProduct_eq_zero _ hx
      exact (show T (T x) = x by rw [← mul_apply_eq_comp, ← sq, ht2]; rfl).symm.trans
        (by rw [h, map_zero]) }
  refine ⟨J, B, ?_, by rw [hJ]; exact orderOf_eq_prime ht2 hne, ?_, ?_, ?_⟩
  · apply faithful
    apply LinearMap.ext
    intro u
    apply sub_eq_zero.mp
    apply dotProduct_eq_zero
    intro v
    rw [sub_dotProduct, sub_eq_zero]
    change dotProduct (J.val.transpose *ᵥ u) v = dotProduct (linSL n F J u) v
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm u]
    change dotProduct (linSL n F J v) u = _
    rw [hJ]; exact hsym v u
  · intro u; rw [hJ]; rfl
  · intro u v; rw [hJ]; rfl
  intro v
  change dotProduct (T 1) v = s v
  rw [hd, hz, zero_mul, add_zero, one_dotProduct]; rfl

omit [Finite F] [CharP F 2] in
private lemma twist_iso (J : SL(n, F)) (B : Pairing F (Fin n → F))
    (hJ : ∀ u, linSL n F J u = u + total F n u • 1)
    (hB : ∀ u v, B.form u v = dotProduct (linSL n F J u) v)
    (hone : ∀ v, B.form 1 v = total F n v)
    (S : End F (Fin n → F)) (hS : S 1 = 1) (hiso : ∀ u v, B.form (S u) (S v) = B.form u v) :
    Commute (linSL n F J) S ∧ ∀ u v, dotProduct (S u) (S v) = dotProduct u v := by
  have hc (v) : total F n (S v) = total F n v := by
    rw [← hone, ← hone]; exact (by simpa only [hS] using hiso 1 v)
  constructor
  · change linSL n F J * S = S * linSL n F J
    apply LinearMap.ext; intro u
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hJ, hJ, hc, map_add, map_smul, hS]
  intro u v
  have h := hiso u v
  rw [hB, hB, hJ, hJ, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
    one_dotProduct, one_dotProduct] at h
  change dotProduct (S u) (S v) + total F n (S u) • total F n (S v) =
    dotProduct u v + total F n u • total F n v at h
  rw [hc, hc, add_left_inj] at h
  exact h

private theorem even_dim (hn : 6 ≤ n) (he : Even n) (hk : 0 < k) (hF : Nat.card F = 2 ^ k)
    (f : SL(n, F) → ZMod 2) (hd : Flags.Detects 2 f) (hs : ∀ g,
      f (transpose g) = f g) : f 1 = 0 := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨J,B,hjt,hjo,hj,hb,h1⟩ := alt_twist (F := F) (by omega : 0 < n) he
  obtain ⟨l,hl⟩ := he
  have hfJ : f J = 0 := by
    apply pure (by omega) hk hF f hd hs J hjt (b := l) (by omega) (by omega) (by omega)
      B (by rw [finrank_pi, Fintype.card_fin]; omega)
    intro T hT
    exact ⟨T,rfl,fun u v => by rw [← hb, ← hb, hT]⟩
  obtain ⟨L,C,e,he,he'⟩ := splitAt B 1 one_ne_zero
  let b := l - 1
  have hb' : 0 < b := by unfold b; omega
  have hdL : finrank F L = 2 * b := by
    have h := e.finrank_eq
    rw [finrank_prod, finrank_prod, finrank_self, finrank_pi, Fintype.card_fin] at h
    unfold b; omega
  obtain ⟨r,a,hr,hr₂,hrq,hprim,T,hT,hT',hiso⟩ := long_isometry k hk hF C hb' hdL
  have : Fact r.Prime := ⟨hr⟩
  let m := r ^ (a+1)
  have hm : 0 < m := pow_pos hr.pos _
  have hodd : Odd m := (hr.odd_of_ne_two hr₂).pow
  obtain ⟨S,hS,hSe⟩ := on_block ((LinearEquiv.prodComm F L (F × F)).trans e) T
  have hs' (x y) : S (e (x,y)) = e (x,T y) := hSe y x
  have hs1 : S 1 = 1 := by rw [← he, hs', map_zero]
  have hsi (u v) : B.form (S u) (S v) = B.form u v := by
    obtain ⟨⟨x,z⟩,rfl⟩ := e.surjective u
    obtain ⟨⟨y,w⟩,rfl⟩ := e.surjective v
    simp only [hs', he', hiso]
  obtain ⟨hcomm,horth⟩ := twist_iso J B hj hb h1 S hs1 hsi
  let R := linSL n F J
  have hR : R ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hjo.dvd
  have hsym (u v) : dotProduct (R u) v = dotProduct (R v) u := by
    unfold R; rw [← hb, ← hb, B.symm]
  have hRR (u v) : dotProduct (R u) (R v) = dotProduct u v := by
    rw [hsym, ← mul_apply_eq_comp, ← sq, hR, one_apply_eq_self, dotProduct_comm]
  have hso : orderOf S = m := hS.trans (orderOf_eq_prime_pow hT' hT)
  have hprod : orderOf (R * S) = 2 * m := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime, hjo, hso]
    rw [hjo, hso]; exact (Nat.coprime_two_right.mpr hodd).symm
  have hc : (2 * m).Coprime (Nat.card Fˣ) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (no_two hk hF)).mul_left
      ((hr.coprime_iff_not_dvd.mpr hrq).pow_left _)
  obtain ⟨A,hA,ho,hπ⟩ := lift_order (by omega) hc _ hprod
  have ham : A ^ m = J := by
    apply faithful
    rw [map_pow, hA, hcomm.mul_pow, orderOf_dvd_iff_pow_eq_one.mp hso.dvd, mul_one]
    obtain ⟨s,hs⟩ := hodd
    rw [hs, pow_succ, pow_mul, hR, one_pow, one_mul]
  have hmiss := full_degree_missing (p := 2) (j := 1) (by omega : 0 < n)
    (by unfold b; omega : n < 2*b + 2*b) (by unfold b; omega) hr hr₂ hrq (no_two hk hF)
    hprim (QuotientGroup.mk' (Subgroup.center SL(n, F)) A) (by simpa using hπ)
  have hz := hd A hmiss 1 1
  simp only [hπ, one_mul, mul_one] at hz
  have hi (u v) : dotProduct (linSL n F 1 (linSL n F A u)) (linSL n F A v) =
      dotProduct (linSL n F 1 u) v := by
    rw [map_one, one_apply_eq_self, one_apply_eq_self, hA, mul_apply_eq_comp,
      mul_apply_eq_comp, hRR, horth]
  have hsym' (i : ℕ) : f ((A ^ i)⁻¹) = f (A ^ i) := by
    have h := adjoint_pow A 1 (Subtype.ext Matrix.transpose_one) hi i
    simp only [one_mul] at h
    rw [← h, hs]
  have h := cancel_double A m hm (orderOf_dvd_iff_pow_eq_one.mp ho.dvd) f hsym' hz
  rwa [ham, hfJ, add_zero] at h

/-- The norm test at two over `𝔽_(2^k)` for `k > 0` and `n ≥ 4` outside `Covered`. -/
theorem defining_two (hn : 4 ≤ n) (hk : 0 < k) (hc : ¬ Covered n 2 k) :
    NormTest (PSL(n, GaloisField 2 k)) 2 := by
  have hq : Nat.card (GaloisField 2 k) = 2 ^ k := GaloisField.card 2 k hk.ne'
  apply Flags.reduce_symmetric hq hk
  intro f hd _ hs
  rcases Nat.even_or_odd n with he | ho
  · have hn4 : n ≠ 4 := fun h => hc (Or.inr (Or.inl ⟨1,h⟩))
    exact even_dim (by obtain ⟨m,hm⟩ := he; omega) he hk hq f hd hs
  · exact odd_dim (by omega) ho hk hq f hd hs

end Alt

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder
