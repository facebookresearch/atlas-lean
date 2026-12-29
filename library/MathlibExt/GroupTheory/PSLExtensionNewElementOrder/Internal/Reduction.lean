/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Prime

/-!
# Reduction of the extension theorem to the characteristic

For projective special linear groups over a field of size `p ^ k` with `p` prime, `k > 0` and
dimension at least three, tori and shears give the norm test away from the characteristic. The
argument at the characteristic covers dimension three, powers of the characteristic and the prime
dimensions with a full Frobenius orbit in `Covered`. For a finite group with a nontrivial normal
subgroup and this quotient, `extension_reduction` leaves only the norm test at the characteristic
when it divides the order of the kernel.
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder

section RankThree
open Module

variable {F : Type} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]

private theorem rank_three_scalar {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hd : finrank F V = 3) (S N : End F V) (hS : LinearMap.det S = 1)
    (hc : Commute N S) (hne : N ≠ 0) (hnil : N ^ p = 0)
    {t : ℕ} (ht : (t : F) ≠ 0) (hs : S ^ t = 1)
    (m : ℕ) (hm : m * 3 = Nat.card Fˣ) :
    ∃ c : F, S ^ (m * p) = c • (1 : End F V) := by
  have : Nontrivial V := Module.finrank_pos_iff.mp (hd ▸ (by decide : 0 < 3))
  let W := LinearMap.ker N
  have hW : W ≠ ⊤ := mt LinearMap.ker_eq_top.mp hne
  have hdW := Submodule.finrank_lt hW
  have hW₀ : W ≠ ⊥ := by
    intro h
    have he := nilpotent_detection (D := 1) (Commute.one_right N)
      (fun v hv => show v = 0 from LinearMap.ker_eq_bot.mp h (hv.trans (map_zero N).symm)) hnil
    exact one_ne_zero (by simpa only [one_pow] using he : (1 : End F V) = 0)
  have hd₀ : 0 < finrank F W := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hW₀)
  have hw (v : V) (hv : v ∈ W) : S v ∈ W := by
    change N (S v) = 0
    rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, show N v = 0 from hv, map_zero]
  by_cases h₁ : finrank F W = 1
  · obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h₁ (S.restrict hw)
    have he : Commute N (a • (1 : End F V)) := by
      change N * _ = _ * N
      rw [mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
    have hk (v : V) (hv : N v = 0) : (S - a • (1 : End F V)) v = 0 := by
      apply sub_eq_zero.mpr
      exact congrArg (fun z : W => z.val) (DFunLike.congr_fun ha ⟨v, hv⟩)
    have h := nilpotent_detection (hc.sub_right he) hk hnil
    have : CharP (End F V) p := charP_of_injective_algebraMap' F p
    have hsc : Commute S (a • (1 : End F V)) := by
      change S * _ = _ * S
      rw [mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
    rw [sub_pow_char_of_commute p hsc, sub_eq_zero] at h
    exact ⟨_, by rw [mul_comm m, pow_mul, h, ← pow_mul, smul_pow, one_pow]⟩
  obtain ⟨L, hL, hl⟩ := cyclic_complement S ht hs W hw
  have hdL : finrank F L = 1 := by
    have h := (W.prodEquivOfIsCompl L hL).finrank_eq
    rw [finrank_prod] at h
    omega
  obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdL (S.restrict hl)
  let K := LinearMap.ker (S - a • (1 : End F V))
  have hK (x : V) : x ∈ K ↔ S x = a • x := by
    change S x - a • x = 0 ↔ _
    exact sub_eq_zero
  have hLK : L ≤ K := by
    intro x hx
    apply (hK x).mpr
    exact congrArg (fun z : L => z.val) (DFunLike.congr_fun ha (⟨x, hx⟩ : L))
  have hlt : L < K := by
    apply lt_of_le_of_ne hLK
    intro h
    have hinj (x : V) (hx : x ∈ L) (hz : N x = 0) : x = 0 :=
      Submodule.disjoint_def.mp hL.disjoint x hz hx
    have hNL (x : V) (hx : x ∈ L) : N x ∈ L := by
      rw [h, hK]
      rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp, (hK x).mp (hLK hx), map_smul]
    have hzero (i : ℕ) (x : V) (hx : x ∈ L) (ht : (N ^ i) x = 0) : x = 0 := by
      induction i generalizing x with
      | zero => exact ht
      | succ i ih =>
        rw [pow_succ, mul_apply_eq_comp] at ht
        exact hinj x hx (ih _ (hNL x hx) ht)
    have hbot : L = ⊥ := eq_bot_iff.mpr fun x hx => hzero p x hx (by rw [hnil]; rfl)
    exact hW (by simpa only [hbot, sup_bot_eq] using hL.sup_eq_top)
  have hk (x : V) (hx : x ∈ K) : S x ∈ K := by rw [(hK x).mp hx]; exact K.smul_mem a hx
  have hskr : S.restrict hk = a • (1 : End F K) := by
    ext v
    exact (hK v.val).mp v.2
  by_cases hkt : K = ⊤
  · have he : S = a • (1 : End F V) := LinearMap.ext (fun x => (hK x).mp (by rw [hkt]; trivial))
    rw [he, smul_pow, one_pow]
    exact ⟨_, rfl⟩
  have hdimK : finrank F K = 2 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := Submodule.finrank_lt hkt
    omega
  obtain ⟨J, hJ, hj⟩ := cyclic_complement S ht hs K hk
  let e := K.prodEquivOfIsCompl J hJ
  have hdimJ : finrank F J = 1 := by
    have h := e.finrank_eq
    rw [finrank_prod] at h
    omega
  obtain ⟨b, hb, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdimJ (S.restrict hj)
  have hcon : e.toLinearMap ∘ₗ ((S.restrict hk).prodMap (S.restrict hj)) ∘ₗ
      e.symm.toLinearMap = S := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    simp only [e, Submodule.coe_prodEquivOfIsCompl', map_add]
    rfl
  have hD := LinearMap.det_conj ((S.restrict hk).prodMap (S.restrict hj)) e
  rw [hcon, hS, LinearMap.det_prodMap, hskr, hb, LinearMap.det_smul, LinearMap.det_smul,
    hdimK, hdimJ, map_one, LinearMap.det_id, mul_one, mul_one, pow_one] at hD
  have ha₀ : a ≠ 0 := by intro h; simp [h] at hD
  have hab : b ^ m = a ^ m := by
    apply mul_left_cancel₀ (pow_ne_zero m (pow_ne_zero 2 ha₀))
    rw [← mul_pow, ← mul_pow, ← hD, one_pow, ← pow_succ, ← pow_mul, mul_comm 3, hm,
      Nat.card_units]
    let _ := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one a ha₀]
  have heq : S ^ m = a ^ m • (1 : End F V) := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨u,v⟩, rfl⟩ := e.surjective x
    change (S ^ m) (u.val + v.val) = a ^ m • (u.val + v.val)
    rw [map_add, smul_add, ← restrict_power S K hk, ← restrict_power S J hj, hskr, hb,
      smul_pow, smul_pow, hab, one_pow, show (LinearMap.id : End F J) = 1 from rfl, one_pow]
    rfl
  rw [pow_mul, heq, smul_pow, one_pow]
  exact ⟨_, rfl⟩

private theorem missing_split_three (h₃ : 3 ∣ Nat.card Fˣ) (hpq : ¬ p ∣ Nat.card Fˣ)
    (x : PSL(3, F)) (hx : orderOf x = Nat.card Fˣ) : Missing p x := by
  let q := Nat.card Fˣ
  let π := QuotientGroup.mk' (Subgroup.center SL(3, F))
  let L := linSL 3 F
  intro y hy
  rw [hx] at hy
  obtain ⟨A, h⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center SL(3, F)) (y ^ (orderOf y / (p * q)))
  have ho : orderOf (π A) = p * q := by rw [show π A = _ from h, orderOf_pow_orderOf_div
    (orderOf_pos y).ne' hy]
  let T := L A
  have ht : T ^ (p * (q * q)) = 1 := by
    have hZ : A ^ orderOf (π A) ∈ Subgroup.center SL(3, F) := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (A ^ orderOf (π A)) = 1
      rw [map_pow, pow_orderOf_eq_one]
    rw [← mul_assoc, ← ho, pow_mul, show T = L A from rfl, ← map_pow]
    change (Matrix.toLin' ((A ^ orderOf (π A)).val)) ^ _ = _
    rw [← Matrix.toLin'_pow, Matrix.SpecialLinearGroup.eq_scalar_center_equiv_rootsOfUnity
      ⟨_, hZ⟩, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one,
      map_one, Matrix.toLin'_one]
    rfl
  let N := T ^ (q * q) - 1
  have : CharP (End F (Fin 3 → F)) p := charP_of_injective_algebraMap' F p
  have hnil : N ^ p = 0 := by
    unfold N
    rw [sub_pow_char_of_commute p (Commute.one_right _), ← pow_mul, mul_comm _ p,
      ht, one_pow, sub_self]
  have hp : p.Prime := Fact.out
  have hne : N ≠ 0 := by
    intro he
    have hL : Function.Injective L := fun _ _ h => Subtype.ext (Matrix.toLin'.injective h)
    have he₀ : A ^ (q * q) = 1 := hL (by rw [map_pow, map_one]; exact sub_eq_zero.mp he)
    have hd : orderOf (π A) ∣ q * q := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, he₀, map_one])
    rw [ho] at hd
    exact hp.not_dvd_mul hpq hpq ((dvd_mul_right p q).trans hd)
  have hch : ((q * q : ℕ) : F) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff F p]
    exact hp.not_dvd_mul hpq hpq
  let m := q / 3
  have hm : m * 3 = q := Nat.div_mul_cancel h₃
  have hs : LinearMap.det (T ^ p) = 1 := by
    have hdet : LinearMap.det T = 1 := (LinearMap.det_toLin' A.val).trans A.det_coe
    rw [map_pow, hdet, one_pow]
  obtain ⟨c, hc⟩ := rank_three_scalar (by simp) (T ^ p) N hs
    (((Commute.refl T).pow_pow _ p).sub_left (Commute.one_left _)) hne hnil hch
    (by rwa [← pow_mul]) m hm
  have hπ : (π A) ^ (p * (m * p)) = 1 := by
    rw [← map_pow]
    have he := proj_eq_of_scalar (A := A ^ (p * (m * p))) (B := 1) (one_ne_zero : (1 : F) ≠ 0)
      (d := c) (by rw [one_smul, map_pow, map_one, pow_mul]; exact hc)
    exact he.trans (map_one π)
  have hd := orderOf_dvd_of_pow_eq_one hπ
  rw [ho, ← hm] at hd
  have h3p : 3 ∣ p := Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero (by
    intro h₀; rw [h₀, zero_mul] at hm; exact Nat.card_pos.ne hm))
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
  exact hpq (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3p) ▸ h₃)

end RankThree

namespace Three
open Matrix Matrix.SpecialLinearGroup

variable {F : Type} [Field F]

private abbrev G (F : Type) [Field F] := SL(3, F)

@[simp] private lemma val_mul (a b : G F) : (a * b).val = a.val * b.val := rfl
@[simp] private lemma val_one : (1 : G F).val = 1 := rfl

private noncomputable def up (a b c : F) : G F :=
  ⟨!![1, a, b; 0, 1, c; 0, 0, 1], by simp [Matrix.det_fin_three]⟩
private noncomputable def lo (a b c : F) : G F :=
  ⟨!![1, 0, 0; a, 1, 0; b, c, 1], by simp [Matrix.det_fin_three]⟩

@[simp] private lemma up_val (a b c : F) :
    (up a b c).val = !![1, a, b; 0, 1, c; 0, 0, 1] := rfl

@[simp] private lemma lo_val (a b c : F) :
    (lo a b c).val = !![1, 0, 0; a, 1, 0; b, c, 1] := rfl

private theorem up_mul (a b c d e f : F) : up a b c * up d e f = up
    (a + d) (b + a * f + e) (c + f) := by
  apply Subtype.ext
  rw [val_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem up_id : up (0 : F) 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up]

private def upper (F : Type) [Field F] : Subgroup (G F) where
  carrier := {g | ∃ a b c, g = up a b c}
  one_mem' := ⟨0, 0, 0, up_id.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨d, e, f, rfl⟩
    exact ⟨_, _, _, up_mul a b c d e f⟩
  inv_mem' := by
    rintro _ ⟨a, b, c, rfl⟩
    refine ⟨-a, a*c-b, -c, inv_eq_of_mul_eq_one_right ?_⟩
    rw [up_mul, add_neg_cancel, add_neg_cancel, show b + a * -c + (a*c-b) = 0 by ring, up_id]

private theorem upper_card : Nat.card (upper F) = Nat.card F ^ 3 := by
  let e : (F × F × F) → upper F := fun t => ⟨up t.1 t.2.1 t.2.2, ⟨_, _, _, rfl⟩⟩
  have hi : Function.Injective e := by
    rintro ⟨a,b,c⟩ ⟨d,e',f⟩ h
    have h' : up a b c = up d e' f := congrArg Subtype.val h
    exact Prod.ext (congrArg (fun g : G F => g.val 0 1) h')
      (Prod.ext (congrArg (fun g : G F => g.val 0 2) h') (congrArg (fun g : G F => g.val 1 2) h'))
  have hs : Function.Surjective e := by
    rintro ⟨g, a, b, c, rfl⟩
    exact ⟨(a,b,c), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective e ⟨hi, hs⟩), Nat.card_prod, Nat.card_prod]
  ring

private noncomputable def big (t : Fˣ) : G F :=
  lo (1 - t⁻¹.val) (1 - t⁻¹.val) (1 - t.val) * up (t.val - 1) (1 - t.val) (t⁻¹.val - 1)

private lemma big_eq (t : Fˣ) : (big t).val =
    !![1, t.val - 1, 1 - t.val;
       1 - t⁻¹.val, t.val + t⁻¹.val - 1, 1 - t.val;
       1 - t⁻¹.val, t⁻¹.val - 1, 1] := by
  unfold big
  rw [val_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lo, up, Matrix.mul_apply, Fin.sum_univ_three, Units.val_inv_eq_inv_val] <;>
    field_simp <;> ring

private noncomputable def bigHom : Fˣ →* G F where
  toFun := big
  map_one' := by
    apply Subtype.ext
    rw [big_eq, val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    apply Subtype.ext
    rw [big_eq, val_mul, big_eq, big_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Units.val_inv_eq_inv_val] <;> ring

private noncomputable def pivot10 : Fˣ →* G F where
  toFun t := ⟨!![1, 0, 0; t.val - 1, t.val, 0; 0, 0, t⁻¹.val], by simp [Matrix.det_fin_three]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    apply Subtype.ext
    erw [val_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private noncomputable def pivot20 : Fˣ →* G F where
  toFun t := ⟨!![1, 0, 0; 0, t⁻¹.val, 0; t.val - 1, 0, t.val], by simp [Matrix.det_fin_three]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    apply Subtype.ext
    erw [val_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private noncomputable def pivot21 : Fˣ →* G F where
  toFun t := ⟨!![t⁻¹.val, 0, 0; 0, 1, 0; 0, t.val - 1, t.val], by simp [Matrix.det_fin_three]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    apply Subtype.ext
    erw [val_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private def minor (g : G F) := g.val 1 1 * g.val 2 0 - g.val 1 0 * g.val 2 1

private lemma anti_reduce {p : ℕ} (f : G F → ZMod p)
    (hinv : ∀ a b c g d e h, f (up a b c * g * up d e h) = f g)
    (hanti : ∀ (w : G F) r s t, s ≠ 0 → t ≠ 0 →
      w.val = !![0, 0, r; 0, s, 0; t, 0, 0] → f w = 0)
    (g : G F) (ht : g.val 2 0 ≠ 0) (hm : minor g ≠ 0) : f g = 0 := by
  let h := up 0 (-(g.val 0 0) / g.val 2 0) (-(g.val 1 0) / g.val 2 0) * g *
    up (-(g.val 2 1) / g.val 2 0) (-(g.val 2 2) / g.val 2 0) 0
  have hfg : f h = f g := hinv _ _ _ _ _ _ _
  have hh : h.val = !![0, h.val 0 1, h.val 0 2;
      0, minor g / g.val 2 0, h.val 1 2; g.val 2 0, 0, 0] := by
    unfold h
    rw [val_mul, val_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [minor, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
        field_simp <;> ring
  have hs : h.val 1 1 ≠ 0 := by
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) F => M 1 1) hh
    exact ne_of_eq_of_ne he (div_ne_zero hm ht)
  have h' : h.val = !![0, h.val 0 1, h.val 0 2; 0, h.val 1 1, h.val 1 2; g.val 2 0, 0, 0] := by
    exact hh.trans (by rw [congrArg (fun M : Matrix (Fin 3) (Fin 3) F => M 1 1) hh]; rfl)
  let w := up (-(h.val 0 1) / h.val 1 1) 0 0 * h * up 0 0 (-(h.val 1 2) / h.val 1 1)
  have hfw : f w = f h := hinv _ _ _ _ _ _ _
  rw [← hfg, ← hfw]
  refine hanti w (h.val 0 2 - h.val 0 1 * h.val 1 2 / h.val 1 1) (h.val 1 1) (g.val 2 0) hs ht ?_
  unfold w
  rw [val_mul, val_mul, h']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

private lemma anti_swap (w : G F) (r s t : F) (hs : s ≠ 0) (ht : t ≠ 0)
    (hw : w.val = !![0, 0, r; 0, s, 0; t, 0, 0]) (a b c : F) :
    w * lo a b c = up (r * c / s) (r * b / t) (s * a / t) * w := by
  apply Subtype.ext
  rw [val_mul, val_mul, hw]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp

private lemma pivot_minors (g : G F) (ht : g.val 2 0 ≠ 0) (hm :
    minor g = 0) (t : Fˣ) (hne : t ≠ 1) :
    (g * pivot21 t).val 2 0 ≠ 0 ∧ minor (g * pivot21 t) ≠ 0 := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_three] at hdet
  unfold minor at hm
  have ha : g.val 1 2 * g.val 2 0 - g.val 1 0 * g.val 2 2 ≠ 0 := by
    intro h
    apply ht
    linear_combination -(g.val 2 0) * hdet - (g.val 0 2 * g.val 2 0 - g.val 0 0 * g.val 2 2) * hm
      - (g.val 0 0 * g.val 2 1 - g.val 0 1 * g.val 2 0) * h
  unfold minor
  rw [val_mul]
  rw [show (pivot21 t).val = !![t⁻¹.val, 0, 0; 0, 1, 0; 0, t.val - 1, t.val] from rfl]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  constructor
  · simpa using mul_ne_zero ht (t⁻¹).ne_zero
  · convert mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr (show t.val ≠ 1 from
        fun h => hne (Units.ext h)))) (t⁻¹).ne_zero using 1
    simp
    linear_combination ((t.val)⁻¹) * hm

end Three

section Cosets

variable {Q : Type} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]

private theorem scalar_separation (p : ℕ) [Fact p.Prime] {W : Type} [AddCommGroup W]
    [Module (ZMod p) W] (v : W) (hv : v ≠ 0) : ∃ ℓ : W →+ ZMod p, ℓ v ≠ 0 := by
  let j : ZMod p →ₗ[ZMod p] W := (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p).smulRight v
  have hi : Function.Injective j := smul_left_injective (ZMod p) hv
  obtain ⟨ℓ, hℓ⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have h1 : ℓ ((1 : ZMod p) • v) = 1 := DFunLike.congr_fun hℓ 1
  rw [one_smul] at h1
  exact ⟨ℓ.toAddMonoidHom, ne_of_eq_of_ne h1 one_ne_zero⟩

/-- For a finite group and prime `p`, the norm test follows if vanishing translated sums for
`Missing p` force every bi-invariant coefficient of a `p`-subgroup to vanish. -/
theorem norm_of_cosets (U : Subgroup Q) (hU : IsPGroup p U)
    (ht : ∀ f : Q → ZMod p, (∀ u v : U, ∀ g : Q, f (u.val⁻¹ * g * v.val) = f g) →
      (∀ (x : Q), Missing p x → ∀ a b : Q,
        (∑ i ∈ Finset.range (orderOf x), f (a * x ^ i * b)) = 0) → f = 0) :
    NormTest Q p := by
  classical
  intro V _ _ _ hexp ρ
  by_contra! h
  let D : AddSubgroup (Q → ZMod p) := {
    carrier := {f | ∀ x : Q, Missing p x → ∀ a b : Q,
      (∑ i ∈ Finset.range (orderOf x), f (a * x ^ i * b)) = 0}
    zero_mem' := by intro x _ a b; simp
    add_mem' := by
      intro f g hf hg x hx a b
      simp only [Pi.add_apply, Finset.sum_add_distrib, hf x hx a b, hg x hx a b, zero_add]
    neg_mem' := by
      intro f hf x hx a b
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, hf x hx a b, neg_zero] }
  have hD : ∃ d : D, d ≠ 0 := by
    have hvp (v : Additive V) : p • v = 0 := by
      exact congrArg Additive.ofMul (hexp v.toMul)
    let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule hvp
    obtain ⟨v, hv⟩ := exists_ne (0 : Additive V)
    obtain ⟨ℓ, hj⟩ := scalar_separation p v hv
    let f (g : Q) := ℓ (Additive.ofMul (ρ g v.toMul))
    have hf : f ∈ D := by
      intro x hx a c
      have hh := congrArg (ρ a) (h x hx (ρ c v.toMul))
      rw [map_prod, map_one] at hh
      unfold f
      rw [← map_sum]
      have hzero : (∑ i ∈ Finset.range (orderOf x),
          Additive.ofMul (ρ (a * x ^ i * c) v.toMul)) = 0 := by
        rw [← ofMul_prod]
        simp only [map_mul, MulAut.mul_apply]
        exact congrArg Additive.ofMul hh
      rw [hzero, map_zero]
    refine ⟨⟨f, hf⟩, ?_⟩
    intro hzero
    have h₁ : f 1 = 0 := congrArg (fun d : D => d.val 1) hzero
    exact hj (by simpa [f] using h₁)
  let sm (u : U × U) (d : D) : D := ⟨fun g => d.val (u.1.val⁻¹ * g * u.2.val), by
    intro x hx a b
    simpa only [mul_assoc] using d.2 x hx (u.1.val⁻¹ * a) (b * u.2.val)⟩
  let _ : MulAction (U × U) D := {
    smul := sm
    one_smul := by
      intro d
      apply Subtype.ext
      funext g
      change (sm 1 d).val g = d.val g
      simp [sm]
    mul_smul := by
      intro u v d
      apply Subtype.ext
      funext g
      change (sm (u * v) d).val g = (sm u (sm v d)).val g
      simp [sm, mul_assoc] }
  have hUU : IsPGroup p (U × U) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hU
    exact IsPGroup.iff_card.mpr ⟨k + k, by rw [Nat.card_prod, hk, pow_add]⟩
  have hpD : p ∣ Nat.card D := by
    obtain ⟨d, hd⟩ := hD
    have hpow : (Multiplicative.ofAdd d) ^ p = 1 := by
      change p • d = 0
      apply Subtype.ext
      funext g
      change p • d.val g = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hord := orderOf_eq_prime hpow (fun h₀ => hd (congrArg Multiplicative.toAdd h₀))
    have hdiv := orderOf_dvd_natCard (Multiplicative.ofAdd d)
    rwa [hord, Nat.card_congr (Multiplicative.toAdd : Multiplicative D ≃ D)] at hdiv
  have h0 : (0 : D) ∈ MulAction.fixedPoints (U × U) D := fun _ => rfl
  obtain ⟨f, hfix, hne⟩ := hUU.exists_fixed_point_of_prime_dvd_card_of_fixed_point D hpD h0
  apply hne
  exact Subtype.ext (ht f.val (fun u v g => congrArg (fun z : D => z.val g) (hfix (u, v))) f.2).symm

end Cosets

namespace Three

open Matrix.SpecialLinearGroup
variable {F : Type} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Finite F] in
private lemma split_injective (φ : Fˣ →* G F) (i j : Fin 3) (hij : i ≠ j)
    (h : ∀ t : Fˣ, (φ t).val i j = t.val - 1) :
    Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(3, F))).comp φ) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  refine eq_bot_iff.mpr ?_
  intro t ht
  have hc : φ t ∈ Subgroup.center SL(3, F) := (QuotientGroup.eq_one_iff _).mp ht
  obtain ⟨a, _, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hz : (φ t).val i j = 0 := by rw [← he, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
  rw [h, sub_eq_zero] at hz
  exact Units.ext hz

private theorem defining_split (h₃ : 3 ∣ Nat.card Fˣ) (hpq : ¬ p ∣ Nat.card Fˣ)
    (k : ℕ) (hq : Nat.card F = p ^ k) : NormTest (PSL(3, F)) p := by
  classical
  let π := QuotientGroup.mk' (Subgroup.center SL(3, F))
  let U := (upper F).map π
  have hU : IsPGroup p (upper F) := IsPGroup.iff_card.mpr
    ⟨k * 3, by rw [upper_card, hq, pow_mul]⟩
  apply norm_of_cosets U (hU.map π)
  intro d hd hc
  let f : G F → ZMod p := fun g => d (π g)
  have hU' (a b c : F) : π (up a b c) ∈ U := ⟨_, ⟨a,b,c,rfl⟩, rfl⟩
  have hinv (a b c : F) (g : G F) (r s t : F) : f (up a b c * g * up r s t) = f g := by
    have h := hd (⟨_, hU' a b c⟩ : U)⁻¹ ⟨_, hU' r s t⟩ (π g)
    simpa only [f, map_mul, Subgroup.coe_inv, inv_inv] using! h
  obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hsum (φ : Fˣ →* G F) (hi : Function.Injective (π.comp φ)) (g : G F) :
      (∑ i ∈ Finset.range (orderOf z), f (g * φ (z ^ i))) = 0 := by
    have horder := orderOf_injective _ hi z
    have h := hc _ (missing_split_three h₃ hpq _ (horder.trans hz)) (π g) 1
    rw [horder] at h
    simpa only [f, map_pow, MonoidHom.comp_apply, map_mul, mul_one] using h
  have his : Function.Injective (π.comp bigHom) := by
    apply split_injective bigHom 0 1 (by decide)
    intro t
    change (big t).val 0 1 = _
    rw [big_eq]
    rfl
  have hbig (g : G F) (h₁ : g.val 2 0 ≠ 0) (h₂ : minor g ≠ 0) : f g = 0 := by
    refine anti_reduce f hinv ?_ g h₁ h₂
    intro w r s t hs ht hw
    have he (a : Fˣ) : f (w * bigHom a) = f w := by
      change f (w * (lo _ _ _ * up _ _ _)) = f w
      rw [← mul_assoc, anti_swap w r s t hs ht hw, hinv]
    have h := hsum bigHom his w
    simp only [he, Finset.sum_const, Finset.card_range, hz, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by rw [ZMod.natCast_eq_zero_iff]; exact hpq)
  have hpivot (g : G F) (φ : Fˣ →* G F) (hi : Function.Injective (π.comp φ))
      (hall : ∀ t : Fˣ, t ≠ 1 → f (g * φ t) = 0) : f g = 0 := by
    have h := hsum φ hi g
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (orderOf_pos z))
      (fun i hi hn => hall _ (pow_ne_one_of_lt_orderOf hn (Finset.mem_range.mp hi))),
      pow_zero, map_one, mul_one] at h
    exact h
  have hfirst (g : G F) (h₁ : g.val 2 0 ≠ 0) : f g = 0 := by
    by_cases h₂ : minor g = 0
    · apply hpivot g pivot21 (split_injective pivot21 2 1 (by decide) (fun _ => rfl))
      intro t ht
      exact hbig _ (pivot_minors g h₁ h₂ t ht).1 (pivot_minors g h₁ h₂ t ht).2
    exact hbig g h₁ h₂
  funext y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(3, F)) y
  change f g = 0
  by_cases h₁ : g.val 2 0 = 0
  · by_cases h₂ : g.val 2 1 = 0
    · have h₃' : g.val 2 2 ≠ 0 := by
        intro h
        have he := g.det_coe
        rw [Matrix.det_fin_three] at he
        simp [h₁, h₂, h] at he
      apply hpivot g pivot20 (split_injective pivot20 2 0 (by decide) (fun _ => rfl))
      intro t ht
      apply hfirst
      rw [val_mul, show (pivot20 t).val = !![1, 0, 0; 0, t⁻¹.val, 0; t.val - 1, 0, t.val] from rfl]
      simpa [Matrix.mul_apply, Fin.sum_univ_three, h₁] using
        mul_ne_zero h₃' (sub_ne_zero.mpr (show t.val ≠ 1 from fun h => ht (Units.ext h)))
    apply hpivot g pivot10 (split_injective pivot10 1 0 (by decide) (fun _ => rfl))
    intro t ht
    apply hfirst
    rw [val_mul, show (pivot10 t).val = !![1, 0, 0; t.val - 1, t.val, 0; 0, 0, t⁻¹.val] from rfl]
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h₁] using
      mul_ne_zero h₂ (sub_ne_zero.mpr (show t.val ≠ 1 from fun h => ht (Units.ext h)))
  exact hfirst g h₁

end Three

/-- Dimensions handled by the low-rank and Frobenius arguments. -/
def Covered (n p k : ℕ) : Prop :=
  n = 3 ∨ (∃ a : ℕ, n = p ^ (a + 1)) ∨
    n.Prime ∧ n ≠ p ∧ ∀ i, 0 < i → i < n - 1 → ¬ n ∣ (p ^ k) ^ i - 1

private theorem defining_covered {n p k : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hk : 0 < k)
    (hcov : Covered n p k) :
    NormTest (PSL(n, GaloisField p k)) p := by
  by_cases hsmall : n = 3 ∧ p = 2 ∧ k = 1
  · obtain ⟨rfl, rfl, rfl⟩ := hsmall
    obtain ⟨E, _, _, _, he⟩ := field_extension 2 1 3 (by decide)
    exact binary_three (by rw [GaloisField.card 2 1 (by decide), pow_one]) E he
  by_cases hpower : ∃ a : ℕ, n = p ^ (a + 1)
  · obtain ⟨a, ha⟩ := hpower
    obtain ⟨E, _, _, _, he⟩ := field_extension p k n (by omega)
    exact power_dimension ha hn
      (by rw [GaloisField.card _ _ hk.ne']; exact dvd_pow_self _ hk.ne') E he
  by_cases hprim : n.Prime ∧ n ≠ p ∧
      ∀ i, 0 < i → i < n - 1 → ¬ n ∣ (p ^ k) ^ i - 1
  · obtain ⟨h₁, h₂, h₃⟩ := hprim
    obtain ⟨E, _, _, _, he⟩ := field_extension p k n (by omega)
    refine primitive_dimension hn ?_ h₁ ?_ h₂ ?_ E he
    · rw [GaloisField.card _ _ hk.ne']; exact dvd_pow_self _ hk.ne'
    · rw [GaloisField.card _ _ hk.ne']
      exact fun h => h₂ ((Nat.prime_dvd_prime_iff_eq h₁ Fact.out).mp (h₁.dvd_of_dvd_pow h))
    · rwa [GaloisField.card _ _ hk.ne']
  by_cases hn4 : 4 ≤ n
  case neg =>
    obtain rfl : n = 3 := by omega
    have hnp : 3 ≠ p := by
      intro h
      apply hpower
      exact ⟨0, by simp [← h]⟩
    have hd : 3 ∣ p ^ k - 1 := by
      by_contra he
      apply hprim
      refine ⟨by decide, hnp, fun i hi hi' => ?_⟩
      rw [show i = 1 by omega, pow_one]
      exact he
    have hq : Nat.card (GaloisField p k) = p ^ k := GaloisField.card _ _ hk.ne'
    have hq' : Nat.card (GaloisField p k)ˣ = p ^ k - 1 := by rw [Nat.card_units, hq]
    have hpq : ¬ p ∣ p ^ k - 1 := by
      intro h
      have hsub := Nat.dvd_sub (dvd_pow_self p hk.ne') h
      have hpos : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos _
      rw [show p ^ k - (p ^ k - 1) = 1 by omega] at hsub
      exact (Fact.out : p.Prime).not_dvd_one hsub
    exact Three.defining_split (by rwa [hq']) (by rwa [hq']) k hq
  exact False.elim ((hcov.resolve_left (by omega)).elim hpower hprim)

private theorem cross_test {n p k r : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hk : 0 < k)
    (hr : r.Prime) (hne : r ≠ p) :
    ComplementTest (PSL(n, GaloisField p k)) r := by
  classical
  let F := GaloisField p k
  let q := p ^ k
  have hq : 2 ≤ q := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow hk.ne' _)
  have hF : Nat.card F = q := GaloisField.card p k hk.ne'
  have hn' : 0 < n := by omega
  obtain ⟨E, hE, hEf, hEF, he⟩ := field_extension p k (n - 1) (by omega)
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [he]; omega)
  have hcardE : Nat.card E = q ^ (n - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := F), hF, he]
  have hdim : Module.finrank F E + 1 = n := by rw [he]; omega
  let b := Module.finBasisOfFinrankEq F (E × F)
    (by rw [Module.finrank_prod, Module.finrank_self, hdim])
  have hz : Subgroup.center SL(n, F) ≤ (torusSL b).range :=
    slRep_center b _ block_det (block_scalars hdim)
  obtain ⟨a, ha⟩ := torus_generator (torusSL b) (slRep_inj b _ block_det block_inj) hz
  let x := torusPSL b a
  let d := Nat.card (Subgroup.center SL(n, F))
  have hx : orderOf x * d = q ^ (n - 1) - 1 := by
    rw [Nat.card_units, hcardE] at ha
    exact ha
  have hfree (l : ℕ) (hl : l ≠ 0) : ¬ p ∣ q ^ l - 1 := by
    intro hp
    have h₁ : p ∣ q ^ l := dvd_pow (dvd_pow_self p hk.ne') hl
    have h₂ : 0 < q ^ l := pow_pos (by omega) _
    have h := Nat.dvd_sub h₁ hp
    rw [show q ^ l - (q ^ l - 1) = 1 by omega] at h
    exact (Fact.out : p.Prime).not_dvd_one h
  have hpx : ¬ p ∣ orderOf x := fun h => hfree (n - 1) (by omega)
    (hx ▸ dvd_mul_of_dvd_left h d)
  let U := (radical b).range
  have hU : ¬ r ∣ Nat.card U := by
    intro h
    have hdiv : Nat.card U ∣ Nat.card (Multiplicative E) :=
      Subgroup.card_dvd_of_surjective (radical b).rangeRestrict_surjective
    have hE' : r ∣ Nat.card E := h.trans hdiv
    rw [hcardE] at hE'
    exact hne ((Nat.prime_dvd_prime_iff_eq hr Fact.out).mp
      (hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow hE')))
  have hmx := missing_large hn hk hr hne x hpx hx.ge
  refine ⟨U, x, hU, hmx, ?_, ?_⟩
  · intro i hi hi'
    change ∃ e : Equiv.Perm U, ∀ u : U,
      (u : PSL(n, F)) * torusPSL b a ^ i * (u : PSL(n, F))⁻¹ = (e u : PSL(n, F)) * torusPSL b a ^ i
    rw [← map_pow]
    apply radical_perm
    rw [map_pow]
    exact pow_ne_one_of_lt_orderOf hi.ne' hi'
  · rw [show Subgroup.normalClosure (U : Set (PSL(n, F))) = ⊤ from radical_generates b hn]
    by_cases hrx : r ∣ orderOf x
    case neg => exact ⟨x, trivial, hrx, hmx⟩
    obtain ⟨L, hL, hLf, hLF, hl⟩ := field_extension p k n hn'
    obtain ⟨y, hy⟩ := singer hn' hl
    have hy' : orderOf y * d * (q - 1) = q ^ n - 1 := by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := L), hF, hl] at hy
      exact hy
    have hpy : ¬ p ∣ orderOf y := fun h => hfree n hn'.ne'
      (hy' ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h d) (q - 1))
    have hsize : q ^ (n - 1) - 1 ≤ orderOf y * d := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q - 1)
      rw [hy', Nat.sub_mul, Nat.mul_sub, Nat.mul_one, ← pow_succ, Nat.sub_add_cancel hn']
      have : 0 < q ^ (n - 1) := pow_pos (by omega) _
      omega
    have heqd : d = (q - 1).gcd n := by rw [← hF]; exact center_card hn'
    exact ⟨y, trivial, no_common_prime (by omega : 2 ≤ n) hq hr heqd hx hy' hrx,
      missing_large hn hk hr hne y hpy hsize⟩

/-- For a finite extension of `PSL(n,𝔽_(p^k))` with `n ≥ 3`, `p` prime, `k > 0` and nontrivial
kernel, only the norm test at `p` remains when `p` divides the kernel order. -/
theorem extension_reduction {n p k : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hk : 0 < k)
    (G : Type) [Group G] [Finite G] (H : Subgroup G) [H.Normal] (hH : H ≠ ⊥)
    (he : Nonempty (G ⧸ H ≃* PSL(n, GaloisField p k)))
    (ht₀ : p ∣ Nat.card H → NormTest (PSL(n, GaloisField p k)) p) :
    ∃ g : G, ∀ y : G ⧸ H, orderOf y ≠ orderOf g := by
  obtain ⟨e⟩ := he
  let f := e.toMonoidHom.comp (QuotientGroup.mk' H)
  have hf : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective H)
  have hker : f.ker = H := by
    ext x
    change e (QuotientGroup.mk' H x) = 1 ↔ x ∈ H
    rw [← e.map_one, e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff x
  have ht : ∀ r : ℕ, r.Prime → r ∣ Nat.card (PSL(n, GaloisField p k)) →
      r ∣ Nat.card f.ker → NormTest (PSL(n, GaloisField p k)) r := by
    intro r hr _ hdk
    by_cases h : r = p
    · subst r; exact ht₀ (by rwa [hker] at hdk)
    exact norm_of_complement hr (cross_test hn hk hr h)
  obtain ⟨g, hg⟩ := reduce_kernel G f hf (hker ▸ hH) ht
  exact ⟨g, fun y hy => hg (e y) ((orderOf_injective e.toMonoidHom e.injective y).trans hy)⟩

/-- For a finite extension of `PSL(n,𝔽_(p^k))` with `n ≥ 3`, `p` prime, `k > 0` and nontrivial
kernel, the extension theorem holds for kernels of order prime to `p` or dimensions in `Covered`. -/
theorem extension_covered {n p k : ℕ} [Fact p.Prime] (hn : 3 ≤ n) (hk : 0 < k)
    (G : Type) [Group G] [Finite G] (H : Subgroup G) [H.Normal] (hH : H ≠ ⊥)
    (he : Nonempty (G ⧸ H ≃* PSL(n, GaloisField p k)))
    (hc : ¬ p ∣ Nat.card H ∨ Covered n p k) :
    ∃ g : G, ∀ y : G ⧸ H, orderOf y ≠ orderOf g := by
  apply extension_reduction hn hk G H hH he
  intro hd
  exact defining_covered hn hk (hc.resolve_left (not_not.mpr hd))

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder
