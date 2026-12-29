/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Tori

/-!
# The norm test at the characteristic in special dimensions

Over a finite field, using an extension of degree equal to the dimension `n ≥ 3`, the
defining-characteristic norm test holds for the binary group in dimension three (`binary_three`),
for dimensions that are powers of the characteristic (`power_dimension`), and for prime dimensions
modulo which the field size is a primitive root (`primitive_dimension`). These tests use the
action of Frobenius on a cyclic subgroup.
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder

section Small

open Subgroup Module

private theorem norm_of_seven_three {Q : Type} [Group Q] [Finite Q] (x y : Q)
    (hx : orderOf x = 3) (hy : orderOf y = 7) (hxy : x * y = y ^ 2 * x)
    (hmx : Missing 2 x) (hmy : Missing 2 y) : NormTest Q 2 := by
  apply norm_of_complement (by decide)
  let U := zpowers y
  have hU : Nat.card U = 7 := (Nat.card_zpowers y).trans hy
  refine ⟨U, x, by rw [hU]; decide, hmx, ?_, y, subset_normalClosure (mem_zpowers _),
    by rw [hy]; decide, hmy⟩
  have hcon (u : U) : x * u.val * x⁻¹ = u.val ^ 2 := by
    have hyy : MulAut.conj x y = y ^ 2 := by
      change x * y * x⁻¹ = _
      rw [hxy, mul_inv_cancel_right]
    obtain ⟨z, hz⟩ := u.2
    change MulAut.conj x u.val = _
    rw [← hz, map_zpow, hyy, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have hs (u : U) : u.val ^ 7 = 1 := by
    have h : u ^ Nat.card U = 1 := pow_card_eq_one'
    rw [hU] at h
    exact congrArg Subtype.val h
  intro i hi hi'
  rw [hx] at hi'
  have hi' : i = 1 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl
  · refine ⟨Equiv.inv U, ?_⟩
    intro u
    change u.val * x ^ 1 * u.val⁻¹ = u.val⁻¹ * x ^ 1
    have h := hcon u⁻¹
    rw [Subgroup.coe_inv, pow_two] at h
    rw [pow_one, mul_assoc, show x * u.val⁻¹ = u.val⁻¹ * u.val⁻¹ * x from
      mul_inv_eq_iff_eq_mul.mp h]
    group
  · let f (u : U) := u ^ 4
    have hh (u : U) : f (u ^ 2) = u := by
      have h : u ^ Nat.card U = 1 := pow_card_eq_one'
      rw [hU] at h
      unfold f
      rw [← pow_mul, show 2 * 4 = 7 + 1 by decide, pow_succ, h, one_mul]
    have hsurj : Function.Surjective f := fun u => ⟨_, hh u⟩
    refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, ?_⟩
    intro u
    change u.val * x ^ 2 * u.val⁻¹ = u.val ^ 4 * x ^ 2
    have h := mul_inv_eq_iff_eq_mul.mp (hcon u⁻¹)
    have h' := mul_inv_eq_iff_eq_mul.mp (hcon (u⁻¹ ^ 2))
    rw [Subgroup.coe_inv] at h
    simp only [Subgroup.coe_pow, Subgroup.coe_inv, ← pow_mul] at h'
    have hu : u.val * (u.val⁻¹) ^ 4 = u.val ^ 4 := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul, ← pow_add, show 4 + 4 = 7 + 1 by decide,
        pow_succ, hs, one_mul]
    rw [pow_two, mul_assoc, mul_assoc x x, h, ← mul_assoc x, h', mul_assoc _ x x,
      ← mul_assoc, hu]

/-- The norm test in dimension three over two elements, using a cubic extension. -/
theorem binary_three {F : Type} [Field F] [Finite F] [CharP F 2] (hF : Nat.card F = 2)
    (E : Type) [Field E] [Finite E] [Algebra F E] (he : finrank F E = 3) :
    NormTest (PSL(3, F)) 2 := by
  classical
  let _ := Fintype.ofFinite F
  have hF' : Fintype.card F = 2 := by rwa [← Nat.card_eq_fintype_card]
  have h₁ : Nat.card Fˣ = 1 := by rw [Nat.card_units, hF]
  have : Subsingleton Fˣ := Finite.card_le_one_iff_subsingleton.mp h₁.le
  have hz : Subgroup.center SL(3, F) = ⊥ :=
    (Subgroup.center SL(3, F)).eq_bot_of_card_eq (by rw [center_card (by decide), hF]; decide)
  let b := finBasisOfFinrankEq F E he
  let L : (E ≃ₗ[F] E) →* End F E := {
    toFun e := e.toLinearMap
    map_one' := rfl
    map_mul' _ _ := rfl }
  have hdet (g : E ≃ₗ[F] E) : LinearMap.det (L g) = 1 := by
    have h := (Group.isUnit g).map L
    have hu := (LinearMap.isUnit_iff_isUnit_det _).mp h
    exact congrArg Units.val (Subsingleton.elim hu.unit 1)
  have hL : Function.Injective L := fun _ _ h => LinearEquiv.toLinearMap_injective h
  let π := QuotientGroup.mk' (Subgroup.center SL(3, F))
  let φ := π.comp (slRep b L hdet)
  have hπ : Function.Injective π := (MonoidHom.ker_eq_bot_iff _).mp
    ((QuotientGroup.ker_mk' _).trans hz)
  have hφ : Function.Injective φ := hπ.comp (slRep_inj b L hdet hL)
  let D : (E ≃ₐ[F] E) →* (E ≃ₗ[F] E) := {
    toFun e := e.toLinearEquiv
    map_one' := rfl
    map_mul' _ _ := rfl }
  have hiD : Function.Injective D := fun _ _ h => AlgEquiv.ext fun v =>
    congrArg (fun l : E ≃ₗ[F] E => l v) h
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let x := φ (D f)
  have hx : orderOf x = 3 := by
    unfold x f
    rw [orderOf_injective φ hφ, orderOf_injective D hiD,
      FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, he]
  let M : Eˣ →* (E ≃ₗ[F] E) := {
    toFun u := {
      toFun v := u.val * v
      invFun v := u⁻¹.val * v
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      map_add' v w := mul_add _ _ _
      map_smul' c v := mul_smul_comm _ _ _ }
    map_one' := by ext v; exact one_mul _
    map_mul' u w := by ext v; exact mul_assoc _ _ _ }
  have hiM : Function.Injective M := by
    intro u w h
    have h' : u.val * 1 = w.val * 1 := congrArg (fun l : E ≃ₗ[F] E => l 1) h
    exact Units.ext (by simpa using h')
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  let y := φ (M u)
  have hy : orderOf y = 7 := by
    unfold y
    rw [orderOf_injective φ hφ, orderOf_injective M hiM, hu, Nat.card_units,
      Module.natCard_eq_pow_finrank (K := F), hF, he]
    decide
  have hxy : x * y = y ^ 2 * x := by
    unfold x y
    rw [← map_pow, ← map_mul, ← map_mul, ← map_pow]
    apply congrArg φ
    apply LinearEquiv.ext
    intro v
    change f (u.val * v) = (u ^ 2).val * f v
    rw [map_mul, Units.val_pow_eq_pow_val]
    exact congrArg (· * f v) (by simp [f, hF'])
  apply norm_of_seven_three x y hx hy hxy
  · apply mixed_missing (by decide) _ (by rw [hx]; decide) (by rw [h₁]; decide)
    rw [hx, h₁, hF]; decide
  · apply mixed_missing (by decide) _ (by rw [hy]; decide) (by rw [h₁]; decide)
    rw [hy, h₁, hF]; decide

end Small

section DefiningPrime
open Subgroup Module

variable {Q : Type} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]

private theorem norm_free_complement (U : Subgroup Q) (x y : Q)
    (hy : y ∈ U) (hcard : ¬ p ∣ Nat.card U) (hnorm : ∀ u ∈ U, x * u * x⁻¹ ∈ U)
    (hfree : ∀ i : ℕ, 0 < i → i < orderOf x → ∀ u ∈ U, Commute (x ^ i) u → u = 1)
    (hmx : Missing p x) (hmy : Missing p y) :
    NormTest Q p := by
  have hd : orderOf y ∣ Nat.card U := by
    rw [← show orderOf (⟨y, hy⟩ : U) = orderOf y from
      (orderOf_injective U.subtype U.subtype_injective _).symm]
    exact orderOf_dvd_natCard _
  apply norm_of_complement Fact.out
  refine ⟨U, x, hcard, hmx, ?_, y, subset_normalClosure hy, fun h => hcard (h.trans hd), hmy⟩
  intro i hi hi'
  have hcomm := hfree i hi hi'
  have hcon (j : ℕ) (w : Q) (hw : w ∈ U) : x ^ j * w * (x ^ j)⁻¹ ∈ U := by
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      rw [pow_succ', mul_inv_rev, mul_assoc, mul_assoc]
      convert hnorm _ ih using 1
      group
  let f (u : U) : U := ⟨u.val * x ^ i * u.val⁻¹ * (x ^ i)⁻¹, by
    rw [mul_assoc, mul_assoc, ← mul_assoc (x ^ i)]
    exact U.mul_mem u.2 (hcon i _ (U.inv_mem u.2))⟩
  have hf : Function.Injective f := by
    intro a b he
    have h : a.val * x ^ i * a.val⁻¹ = b.val * x ^ i * b.val⁻¹ :=
      mul_right_cancel (show a.val * x ^ i * a.val⁻¹ * (x ^ i)⁻¹ = b.val * x ^ i * b.val⁻¹ *
        (x ^ i)⁻¹ from congrArg Subtype.val he)
    have hc : Commute (x ^ i) (b.val⁻¹ * a.val) := by
      change x ^ i * _ = _ * x ^ i
      calc
        _ = b.val⁻¹ * (b.val * x ^ i * b.val⁻¹) * a.val := by group
        _ = b.val⁻¹ * (a.val * x ^ i * a.val⁻¹) * a.val := by rw [h]
        _ = _ := by group
    exact Subtype.ext (inv_mul_eq_one.mp (hcomm _ (U.mul_mem (U.inv_mem b.2) a.2) hc)).symm
  refine ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, ?_⟩
  intro u
  change _ = u.val * x ^ i * u.val⁻¹ * (x ^ i)⁻¹ * x ^ i
  rw [inv_mul_cancel_right]

variable {F : Type} [Field F] [Finite F] [CharP F p]

private theorem missing_dim_order {n a : ℕ} (hn : n = p ^ a) (hZ :
    Subgroup.center SL(n, F) = ⊥) (x : PSL(n, F))
    (hx : orderOf x = n) :
    Missing p x := by
  have hn₀ : 0 < n := hn.symm ▸ pow_pos (Fact.out : p.Prime).pos a
  have : NeZero n := ⟨hn₀.ne'⟩
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  have hπ : Function.Injective π := (MonoidHom.ker_eq_bot_iff _).mp
    ((QuotientGroup.ker_mk' _).trans hZ)
  intro y hy
  rw [hx] at hy
  obtain ⟨A, ha⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center SL(n, F)) (y ^ (orderOf y / (p * n)))
  have hord : orderOf A = p * n := by
    rw [← orderOf_injective π hπ, show π A = _ from ha,
      orderOf_pow_orderOf_div (orderOf_pos y).ne' hy]
  let T := linSL n F A
  have hpow : T ^ (p * n) = 1 := by
    unfold T
    rw [← map_pow, ← hord, pow_orderOf_eq_one, map_one]
  have : CharP (End F (Fin n → F)) p := charP_of_injective_algebraMap' F p
  have hnil : (T - 1) ^ (p * n) = 0 := by
    have hex : p * n = p ^ (a + 1) := by rw [pow_succ', hn]
    rw [hex, sub_pow_char_pow_of_commute p (a + 1) (Commute.one_right _), ← hex, hpow,
      one_pow, sub_self]
  have hk := Module.End.ker_pow_le_ker_pow_finrank (T - 1) (p * n)
  have haux := sub_pow_char_pow_of_commute p a (Commute.one_right T)
  rw [← hn] at haux
  rw [hnil, LinearMap.ker_zero, finrank_pi, Fintype.card_fin, top_le_iff, LinearMap.ker_eq_top,
    haux, one_pow, sub_eq_zero] at hk
  have hh : A ^ n = 1 := by
    have hL : Function.Injective (linSL n F) := fun _ _ h => Subtype.ext (Matrix.toLin'.injective h)
    exact hL (by rw [map_pow, map_one]; exact hk)
  have hp : p.Prime := Fact.out
  have hle := orderOf_le_of_pow_eq_one hn₀ hh
  exact (not_lt_of_ge (hord ▸ hle : p * n ≤ n))
    (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hn₀)

end DefiningPrime

section PrimePower

open Module Subgroup

private lemma relative_prime {q p a : ℕ} [Fact p.Prime] (hq : 1 < q) (hpq : ¬ p ∣ q ^ (p ^ a) - 1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ q ^ (p ^ (a + 1)) - 1 ∧
      ∀ i, 0 < i → i < p ^ (a + 1) → ¬ r ∣ q ^ i - 1 := by
  let t := q ^ p ^ a
  have hp : p.Prime := Fact.out
  have ht : 1 < t := Nat.one_lt_pow (pow_ne_zero _ hp.ne_zero) hq
  have hd : t - 1 ∣ t ^ p - 1 := by simpa using Nat.sub_dvd_pow_sub_pow t 1 p
  let s := (t ^ p - 1) / (t - 1)
  have hs : s * (t - 1) = t ^ p - 1 := Nat.div_mul_cancel hd
  have hbig : 1 < s := by
    have h := Nat.pow_lt_pow_right ht hp.one_lt
    rw [pow_one] at h
    by_contra! he
    have := Nat.mul_le_mul_right (t - 1) he
    rw [one_mul, hs] at this
    omega
  obtain ⟨r, hr, hrs⟩ := Nat.exists_prime_and_dvd hbig.ne'
  have hnot : ¬ r ∣ t - 1 := by
    have hc : ¬ p ∣ t - 1 := hpq
    exact fun h => no_common_prime hp.two_le ht hr
      (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one.symm (mul_one _)
      (by rw [mul_one]; exact hs) (h.trans (by
        simpa using Nat.sub_dvd_pow_sub_pow t 1 (p - 1))) hrs
  have hmain : r ∣ q ^ (p ^ (a + 1)) - 1 := by
    rw [pow_succ, pow_mul]
    exact hs ▸ dvd_mul_of_dvd_left hrs _
  refine ⟨r, hr, hmain, ?_⟩
  intro i hi hi' hri
  have hg := Nat.dvd_gcd hmain hri
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ (a + 1)) i)
  have hjle : j ≤ a := by
    by_contra! h
    have hja : j = a + 1 := by omega
    rw [hja] at hj'
    exact hi'.not_ge (hj' ▸ Nat.gcd_le_right (p ^ (a + 1)) hi)
  rw [hj'] at hg
  apply hnot
  exact hg.trans (Nat.pow_sub_one_dvd_pow_sub_one q (pow_dvd_pow p hjle))

variable {F : Type} [Field F] [Finite F] {n p r : ℕ} [Fact p.Prime] [CharP F p]

private lemma small_space_trivial {V : Type} [AddCommGroup V] [Module F V] [Finite V]
    [FiniteDimensional F V] (hr : r.Prime) (hrq : ¬ r ∣ Nat.card F)
    (hprim : ∀ i, 0 < i → i < n → ¬ r ∣ Nat.card F ^ i - 1)
    (T : End F V) (ht : T ^ r = 1)
    (hd : finrank F V - finrank F (LinearMap.ker (T - 1)) < n) : T = 1 := by
  classical
  let _ := Fintype.ofFinite V
  have : Fact r.Prime := ⟨hr⟩
  have hit : (T : V → V)^[r ^ 1] = id := by rw [pow_one, ← FunLike.coe_pow_eq_iterate, ht]; rfl
  have hm := (Equiv.Perm.card_fixedPoints_modEq hit).symm
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at hm
  let W := LinearMap.ker (T - 1)
  have hW : (Function.fixedPoints (T : V → V)) = (W : Set V) := by
    ext v
    exact (sub_eq_zero (a := T v) (b := v)).symm
  rw [hW, SetLike.coe_sort_coe, Module.natCard_eq_pow_finrank (K := F) (V := W),
    Module.natCard_eq_pow_finrank (K := F) (V := V)] at hm
  by_contra h
  have hne : W ≠ ⊤ := fun h' => h (sub_eq_zero.mp (LinearMap.ker_eq_top.mp h'))
  have hlt := Submodule.finrank_lt hne
  have h₁ : 0 < Nat.card F := Nat.card_pos
  have hdv := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right h₁ hlt.le)).mp hm
  let j := finrank F V - finrank F W
  apply hprim j (by unfold j; omega) hd
  have he : Nat.card F ^ finrank F V - Nat.card F ^ finrank F W =
      (Nat.card F ^ j - 1) * Nat.card F ^ finrank F W := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
  rw [he] at hdv
  exact (hr.dvd_mul.mp hdv).resolve_right fun hh => hrq (hr.dvd_of_dvd_pow hh)

private theorem primitive_missing (hn : 3 ≤ n) (hz : Subgroup.center SL(n, F) = ⊥) (hr : r.Prime)
    (hrq : ¬ r ∣ Nat.card F) (hrp : r ≠ p)
    (hprim : ∀ i, 0 < i → i < n - 1 → ¬ r ∣ Nat.card F ^ i - 1)
    (x : PSL(n, F)) (hx : orderOf x = r) : Missing p x := by
  have : NeZero n := ⟨by omega⟩
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  have hπ : Function.Injective π := (MonoidHom.ker_eq_bot_iff _).mp
    ((QuotientGroup.ker_mk' _).trans hz)
  intro y hy
  rw [hx] at hy
  obtain ⟨A, ha⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center SL(n, F)) (y ^ (orderOf y / (p * r)))
  have hord : orderOf A = p * r := by
    rw [← orderOf_injective π hπ, show π A = _ from ha,
      orderOf_pow_orderOf_div (orderOf_pos y).ne' hy]
  let T := linSL n F A
  have hL : Function.Injective (linSL n F) := fun _ _ h => Subtype.ext (Matrix.toLin'.injective h)
  have ho : orderOf T = p * r := (orderOf_injective _ hL A).trans hord
  have ht : T ^ (p * r) = 1 := by rw [← ho, pow_orderOf_eq_one]
  let N := T ^ r - 1
  have : CharP (End F (Fin n → F)) p := charP_of_injective_algebraMap' F p
  have hnil : N ^ p = 0 := by
    unfold N
    rw [sub_pow_char_of_commute p (Commute.one_right _), ← pow_mul, mul_comm r,
      ht, one_pow, sub_self]
  have hne : N ≠ 0 := by
    intro h
    have hle := orderOf_le_of_pow_eq_one hr.pos (show T ^ r = 1 from sub_eq_zero.mp h)
    rw [ho] at hle
    exact hle.not_gt (by simpa using Nat.mul_lt_mul_of_pos_right (Fact.out : p.Prime).one_lt hr.pos)
  let W := LinearMap.ker N
  have hW : W ≠ ⊤ := mt LinearMap.ker_eq_top.mp hne
  have hd : finrank F W < n := by simpa using Submodule.finrank_lt hW
  let S := T ^ p
  have hs : S ^ r = 1 := by unfold S; rwa [← pow_mul]
  have hc : Commute N S := ((Commute.refl T).pow_pow r p).sub_left (Commute.one_left _)
  have hw (v : Fin n → F) (hv : v ∈ W) : S v ∈ W := by
    change N (S v) = 0
    rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, show N v = 0 from hv, map_zero]
  have hsr : S.restrict hw ^ r = 1 := by
    ext v
    rw [restrict_power, hs]
    rfl
  have htriv : S.restrict hw = 1 := by
    apply small_space_trivial hr hrq hprim _ hsr
    by_cases hlt : finrank F W < n - 1
    · omega
    let R := LinearMap.range N
    have hrk : finrank F R + finrank F W = n := by
      simpa only [finrank_pi, Fintype.card_fin] using LinearMap.finrank_range_add_finrank_ker N
    have hR (v : Fin n → F) (hv : v ∈ R) : S v ∈ R := by
      obtain ⟨w, hw'⟩ := hv
      exact ⟨S w, by rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, hw']⟩
    have hsr' : S.restrict hR ^ r = 1 := by
      ext v
      rw [restrict_power, hs]
      rfl
    have hfix := small_space_trivial hr hrq hprim _ hsr' (by omega)
    have hex : ∃ v : W, v ≠ 0 ∧ v.val ∈ R := by
      by_contra! h
      have hstep (x : Fin n → F) (hx : N (N x) = 0) : N x = 0 := by
        let v : W := ⟨N x, hx⟩
        by_contra hx'
        exact h v (fun he => hx' (congrArg Subtype.val he)) ⟨x, rfl⟩
      have hzero (i : ℕ) (x : Fin n → F) (h : (N ^ i) x = 0) : N x = 0 := by
        induction i generalizing x with
        | zero => change x = 0 at h; rw [h, map_zero]
        | succ i ih =>
          rw [pow_succ, mul_apply_eq_comp] at h
          exact hstep x (ih (N x) h)
      exact hne (LinearMap.ext (fun x => hzero p x (by rw [hnil]; rfl)))
    obtain ⟨v, hv, hvR⟩ := hex
    have hneq : LinearMap.ker (S.restrict hw - 1) ≠ ⊥ := by
      intro he
      apply hv
      apply LinearMap.ker_eq_bot.mp he
      rw [map_zero]
      apply sub_eq_zero.mpr
      apply Subtype.ext
      have heq := DFunLike.congr_fun hfix (⟨v, hvR⟩ : R)
      exact congrArg (fun z : R => z.val) heq
    have hp' : 0 < finrank F (LinearMap.ker (S.restrict hw - 1)) := by
      have hpos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hneq)
      simpa using hpos
    omega
  have hk (v : Fin n → F) (hv : N v = 0) : (S - 1) v = 0 := by
    apply sub_eq_zero.mpr
    exact congrArg Subtype.val (DFunLike.congr_fun htriv (⟨v, hv⟩ : W))
  have hnil' := nilpotent_detection (hc.sub_right (Commute.one_right _)) hk hnil
  rw [sub_pow_char_of_commute p (Commute.one_right _), one_pow, sub_eq_zero] at hnil'
  have he : S = 1 := (pow_eq_one_iff_of_coprime (hr.coprime_iff_not_dvd.mpr
    (fun h => hrp ((Nat.prime_dvd_prime_iff_eq hr Fact.out).mp h)))).mp ⟨hs, hnil'⟩
  have hle := orderOf_le_of_pow_eq_one (Fact.out : p.Prime).pos (show T ^ p = 1 from he)
  rw [ho] at hle
  exact hle.not_gt (by simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt (Fact.out : p.Prime).pos)

private theorem frobenius_test (hn3 : 3 ≤ n) (hq : p ∣ Nat.card F)
    (hgn : (Nat.card F - 1).gcd n = 1)
    (hpr : ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card F ^ n - 1 ∧
      ∀ i, 0 < i → i < n → ¬ r ∣ Nat.card F ^ i - 1)
    (hm : ∀ x : PSL(n, F), orderOf x = n → Missing p x)
    (E : Type) [Field E] [Finite E] [Algebra F E] (he : finrank F E = n) :
    NormTest (PSL(n, F)) p := by
  classical
  have hprime : p.Prime := Fact.out
  have hn₀ : 0 < n := by omega
  have hz : Subgroup.center SL(n, F) = ⊥ :=
    (Subgroup.center SL(n, F)).eq_bot_of_card_eq (by rw [center_card hn₀, hgn])
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  have hπ : Function.Injective π := (MonoidHom.ker_eq_bot_iff _).mp
    ((QuotientGroup.ker_mk' _).trans hz)
  let _ := Fintype.ofFinite F
  let b := finBasisOfFinrankEq F E he
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let D : (E ≃ₐ[F] E) →* End F E := {
    toFun e := e.toLinearEquiv.toLinearMap
    map_one' := rfl
    map_mul' _ _ := rfl }
  have hf : orderOf f = n := (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E).trans he
  have hG : Nat.card (E ≃ₐ[F] E) = n := by
    rw [IsGalois.card_aut_eq_finrank, he]
  have hdet (g : E ≃ₐ[F] E) : LinearMap.det (D g) = 1 := by
    have hu : (LinearMap.det (D g)) ^ n = 1 := by
      rw [← map_pow, ← map_pow, ← hG, pow_card_eq_one', map_one, map_one]
    have huni : IsUnit (LinearMap.det (D g)) := (Group.isUnit g).map (LinearMap.det.comp D)
    have hpow : LinearMap.det (D g) ^ (Nat.card F - 1) = 1 := by
      rw [← Nat.card_units]
      exact congrArg Units.val (show huni.unit ^ Nat.card Fˣ = 1 from pow_card_eq_one')
    exact (pow_eq_one_iff_of_coprime (show (Nat.card F - 1).Coprime n from hgn)).mp ⟨hpow, hu⟩
  have hiD : Function.Injective D := fun _ _ h => AlgEquiv.ext fun v =>
    congrArg (fun l : End F E => l v) h
  let X := slRep b D hdet
  let x := π (X f)
  have hx : orderOf x = n := by
    unfold x X
    rw [orderOf_injective π hπ, orderOf_injective _ (slRep_inj b D hdet hiD), hf]
  let N := Units.map (Algebra.norm F (S := E))
  let A := N.ker
  let L : A →* End F E := (Algebra.lmul F E).toMonoidHom.comp
    ((Units.coeHom E).comp A.subtype)
  have hdet' (a : A) : LinearMap.det (L a) = 1 :=
    congrArg Units.val (show N a.val = 1 from a.2)
  have hi : Function.Injective L := fun _ _ h =>
    Subtype.ext (Units.ext (Algebra.lmul_injective h))
  let Y := slRep b L hdet'
  let ψ := π.comp Y
  have hiψ : Function.Injective ψ := hπ.comp (slRep_inj b L hdet' hi)
  let U := ψ.range
  have hu : Nat.card U = Nat.card A := by
    rw [show U = Subgroup.map ψ ⊤ from (Subgroup.map_top ψ).symm, card_map_of_injective hiψ,
      Subgroup.card_top]
  have hsize : Nat.card U * (Nat.card F - 1) = Nat.card F ^ n - 1 := by
    have hN := Subgroup.card_ker_mul_card_of_surjective (FiniteField.unitsMap_norm_surjective F E)
    rw [Nat.card_units, Nat.card_units, Module.natCard_eq_pow_finrank (K := F) (V := E), he] at hN
    rw [hu]; exact hN
  obtain ⟨r, hr, hrq, hprim⟩ := hpr
  have hnr : ¬ r ∣ Nat.card F - 1 := by simpa using hprim 1 (by decide) (by omega)
  have hnr' : ¬ r ∣ Nat.card F := by
    intro h
    have hdiv := Nat.dvd_sub (dvd_pow h hn₀.ne') hrq
    rw [show Nat.card F ^ n - (Nat.card F ^ n - 1) = 1 by
      have : 0 < Nat.card F ^ n := pow_pos Nat.card_pos _; omega] at hdiv
    exact hr.not_dvd_one hdiv
  have hrp : r ≠ p := fun h => hnr' (h.symm ▸ hq)
  have hd : r ∣ Nat.card U := (hr.dvd_mul.mp (hsize.symm ▸ hrq)).resolve_right hnr
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨u, hu'⟩ := exists_prime_orderOf_dvd_card' r hd
  let y := u.val
  have hy : orderOf y = r := (orderOf_injective U.subtype U.subtype_injective u).trans hu'
  have hmy : Missing p y := primitive_missing hn3 hz hr hnr' hrp
    (fun i hi h => hprim i hi (by omega)) y hy
  have hconj (u : PSL(n, F)) (hu' : u ∈ U) : x * u * x⁻¹ = u ^ Nat.card F := by
    obtain ⟨w, rfl⟩ := hu'
    have heq : D f * L w = L (w ^ Nat.card F) * D f := by
      apply LinearMap.ext
      intro v
      change f (w.val.val * v) = (w ^ Nat.card F).val.val * f v
      rw [map_mul, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
      simp only [f, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]
    have hmat : X f * Y w = Y (w ^ Nat.card F) * X f := by
      apply Subtype.ext
      simpa only [LinearMap.toMatrix_mul] using! congrArg (LinearMap.toMatrix b b) heq
    apply mul_inv_eq_iff_eq_mul.mpr
    rw [← map_pow]
    change π (X f) * π (Y w) = π (Y (w ^ Nat.card F)) * π (X f)
    rw [← map_mul, ← map_mul, hmat]
  let C := zpowers y
  have hC : Nat.card C = r := (Nat.card_zpowers y).trans hy
  have hCU : C ≤ U := zpowers_le.mpr u.2
  refine norm_free_complement C x y (mem_zpowers _) ?_ ?_ ?_
    (hm x hx) hmy
  · rw [hC]; exact fun h => hrp ((Nat.prime_dvd_prime_iff_eq hprime hr).mp h).symm
  · intro v hv
    rw [hconj _ (hCU hv)]
    exact C.pow_mem hv _
  intro i hi hi' v hv hcomm
  have hcon (j : ℕ) : x ^ j * v * (x ^ j)⁻¹ = v ^ (Nat.card F ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ = x * (x ^ j * v * (x ^ j)⁻¹) * x⁻¹ := by rw [pow_succ']; group
        _ = _ := by rw [ih, hconj _ (U.pow_mem (hCU hv) _), ← pow_mul, pow_succ]
  have heq : v ^ (Nat.card F ^ i - 1) = 1 := by
    apply mul_right_cancel (b := v)
    have hpos : 0 < Nat.card F ^ i := pow_pos Nat.card_pos _
    rw [← pow_succ, Nat.sub_add_cancel hpos, ← hcon i, hcomm.eq, mul_inv_cancel_right, one_mul]
  rw [hx] at hi'
  have hc' : r.Coprime (Nat.card F ^ i - 1) := hr.coprime_iff_not_dvd.mpr (hprim i hi hi')
  have hvr : v ^ r = 1 := by
    have h : (⟨v, hv⟩ : C) ^ Nat.card C = 1 := pow_card_eq_one'
    rw [hC] at h
    exact congrArg Subtype.val h
  exact (pow_eq_one_iff_of_coprime hc').mp ⟨hvr, heq⟩

/-- Over a finite field of characteristic `p`, using a degree-`n` extension, the norm test at `p`
holds for `n ≥ 3` a positive power of `p`. -/
theorem power_dimension {a : ℕ} (hn : n = p ^ (a + 1)) (hn3 : 3 ≤ n) (hq : p ∣ Nat.card F)
    (E : Type) [Field E] [Finite E] [Algebra F E] (he : finrank F E = n) :
    NormTest (PSL(n, F)) p := by
  have hprime : p.Prime := Fact.out
  have hq₁ : 1 < Nat.card F := Finite.one_lt_card
  have hc (i : ℕ) (hi : i ≠ 0) : ¬ p ∣ Nat.card F ^ i - 1 := by
    intro hd
    have hsub := Nat.dvd_sub (dvd_pow hq hi) hd
    rw [show Nat.card F ^ i - (Nat.card F ^ i - 1) = 1 by
      have : 0 < Nat.card F ^ i := pow_pos Nat.card_pos _; omega] at hsub
    exact hprime.not_dvd_one hsub
  have hgn : (Nat.card F - 1).gcd n = 1 := by
    rw [hn]
    exact (Nat.Coprime.pow_right _ (hprime.coprime_iff_not_dvd.mpr
      (by simpa using hc 1 one_ne_zero)).symm).gcd_eq_one
  have hz : Subgroup.center SL(n, F) = ⊥ :=
    (Subgroup.center SL(n, F)).eq_bot_of_card_eq (by rw [center_card (by omega), hgn])
  refine frobenius_test hn3 hq hgn ?_ (missing_dim_order hn hz) E he
  rw [hn]
  exact relative_prime hq₁ (hc _ (pow_ne_zero _ hprime.ne_zero))

/-- For prime `n ≥ 3` different from the characteristic `p`, with finite field size `q` primitive
modulo `n`, a degree-`n` extension gives the norm test at `p`. -/
theorem primitive_dimension (hn3 : 3 ≤ n) (hq : p ∣ Nat.card F)
    (hn : n.Prime) (hnq : ¬ n ∣ Nat.card F) (hnp : n ≠ p)
    (hprim : ∀ i, 0 < i → i < n - 1 → ¬ n ∣ Nat.card F ^ i - 1)
    (E : Type) [Field E] [Finite E] [Algebra F E] (he : finrank F E = n) :
    NormTest (PSL(n, F)) p := by
  have hc : ¬ n ∣ Nat.card F - 1 := by simpa using hprim 1 (by decide) (by omega)
  have hgn := (hn.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one
  have hz : Subgroup.center SL(n, F) = ⊥ :=
    (Subgroup.center SL(n, F)).eq_bot_of_card_eq (by rw [center_card hn.pos, hgn])
  refine frobenius_test hn3 hq hgn ?_ (primitive_missing hn3 hz hn hnq hnp hprim) E he
  have : Fact n.Prime := ⟨hn⟩
  simpa only [Nat.zero_add, pow_one] using relative_prime (a := 0) (p := n)
    (show 1 < Nat.card F from Finite.one_lt_card) (by simpa using hc)

end PrimePower

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder
