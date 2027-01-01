/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.AuxiliaryPrime
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.JacobiNorm

/-!
# A root of unity that is a norm

Let `p` and `q` be primes, `s ≥ 1`, and let `L` be a field of characteristic zero. Let `ζ ∈ L` have
order `d = p ^ s`, or `d = 2 ^ (s + 1)` when `p = 2`, and let `ξ ∈ L` have order `q`. Let `σ` be an
automorphism of `L` with `σ ^ n = 1`, `n ≥ 1`, that fixes `ζ`, and such that `σ ^ i` fixes `ξ` only
when `n ∣ i`. If `n * d ∣ q - 1`, then `ζ`, or `ζ ^ 2` when `p = 2`, is a norm
`x * σ x * ⋯ * σ ^ (n - 1) x` with `x ∈ L` (`exists_norm_eq_root`).

Take the prime `ℓ` of `exists_auxiliary_prime`, and characters `α` and `β` modulo `ℓ` that send a
generator to `ζ` and to `ξ`. By `norm_of_character_orbits`, `(α q)⁻¹` is a norm. As `q` is not a
`p`-th power modulo `ℓ`, or not a fourth power when `p = 2`, a power of `α q` is `ζ`, or `ζ ^ 2`.
-/

noncomputable section
namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
open Finset MulChar

variable {F L : Type} [Field F] [Field L]

private theorem character_of_generator (g : Fˣ) (hg : ∀ x, x ∈ Submonoid.powers g)
    (ζ : L) (hζ : orderOf ζ ∣ orderOf g) (hz : 0 < orderOf ζ) :
    ∃ χ : MulChar F L, χ g = ζ := by
  choose t ht using fun x => (Submonoid.mem_powers_iff _ _).mp (hg x)
  have hpow {i j : ℕ} (h : g ^ i = g ^ j) : ζ ^ i = ζ ^ j := by
    have he : i % orderOf ζ = j % orderOf ζ := (pow_eq_pow_iff_modEq.mp h).of_dvd hζ
    rw [← pow_mod_orderOf ζ i, ← pow_mod_orderOf ζ j, he]
  have hn : ζ ≠ 0 := by
    intro h
    have he := pow_orderOf_eq_one ζ
    exact zero_ne_one ((show ζ ^ orderOf ζ = 0 by
      exact (congrArg (· ^ orderOf ζ) h).trans (zero_pow hz.ne')).symm.trans he)
  let f : Fˣ →* Lˣ :=
    { toFun := fun x => Units.mk0 (ζ ^ t x) (pow_ne_zero _ hn)
      map_one' := Units.ext (show ζ ^ t 1 = 1 from (hpow ((ht 1).trans (pow_zero g).symm)).trans
        (pow_zero _))
      map_mul' := fun x y => Units.ext (show ζ ^ t (x*y) = ζ ^ t x * ζ ^ t y from
        (hpow (show g ^ t (x*y) = g ^ (t x + t y) by rw [ht, pow_add, ht, ht])).trans
          (pow_add ..)) }
  refine ⟨ofUnitHom f, ?_⟩
  rw [ofUnitHom_coe]
  exact (hpow ((ht g).trans (pow_one g).symm)).trans (pow_one _)

private lemma char_ext {g : Fˣ} (hg : ∀ x, x ∈ Submonoid.powers g) {α β : MulChar F L}
    (h : α g = β g) : α = β := by
  apply MulChar.ext
  intro u
  obtain ⟨a, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg u)
  rw [Units.val_pow_eq_pow_val, map_pow, map_pow, h]

private lemma orbit_equiv {q n e : ℕ} [Fact q.Prime] (a : (ZMod q)ˣ) (ha : orderOf a = n)
    (hc : n * e = q - 1) :
    ∃ b : Fin e → (ZMod q)ˣ, ∃ r : Fin n × Fin e ≃ (ZMod q)ˣ,
      ∀ (i : Fin n) (j : Fin e), r (i,j) = b j * a ^ i.val := by
  classical
  let H := Subgroup.zpowers a
  let π := QuotientGroup.mk' H
  have hcard : Fintype.card ((ZMod q)ˣ ⧸ H) = e := by
    have h := Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := H))
    rw [ZMod.card_units, Fintype.card_prod, ← Nat.card_eq_fintype_card (α := H),
      Nat.card_zpowers, ha, ← hc, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_right (ha ▸ orderOf_pos a) h.symm
  let t : Fin e ≃ ((ZMod q)ˣ ⧸ H) := Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  choose b hb using fun j => QuotientGroup.mk'_surjective H (t j)
  let f (z : Fin n × Fin e) := b z.2 * a ^ z.1.val
  have hf (z : Fin n × Fin e) : π (f z) = t z.2 := by
    have hπ : π a = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers a)
    simp [f, map_mul, map_pow, hπ, show ∀ i, π (b i) = t i from hb]
  have hi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ hh
    obtain rfl : j = j' := t.injective ((hf _).symm.trans ((congrArg π hh).trans (hf _)))
    have h : a ^ i.val = a ^ i'.val := mul_left_cancel hh
    have e' : i = i' := Fin.ext (pow_injOn_Iio_orderOf (x := a)
      (show i.val < orderOf a by rw [ha]; exact i.isLt)
      (show i'.val < orderOf a by rw [ha]; exact i'.isLt) h)
    rw [e']
  exact ⟨b, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,
    by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card_units, hc]⟩),
    fun _ _ => rfl⟩

private lemma action_power {q n : ℕ} [Fact q.Prime] (ξ : L) (hξ : orderOf ξ = q)
    (σ : L ≃+* L) (hn : 0 < n) (hs : σ ^ n = 1)
    (hfaith : ∀ i : ℕ, (σ ^ i) ξ = ξ → n ∣ i) :
    ∃ a : (ZMod q)ˣ, orderOf a = n ∧ ∀ i : ℕ, (σ ^ i) ξ = ξ ^ (a ^ i).val.val := by
  have : Fact (1 < q) := ⟨(Fact.out : q.Prime).one_lt⟩
  have hz : IsPrimitiveRoot ξ q := hξ ▸ IsPrimitiveRoot.orderOf ξ
  obtain ⟨u, hu, hcop, he⟩ := hz.isPrimitiveRoot_iff.mp (hz.map_of_injective σ.injective)
  let a := ZMod.unitOfCoprime u hcop
  have hv : a.val.val = u := ZMod.val_natCast_of_lt hu
  have hmod (x y : (ZMod q)ˣ) : ξ ^ (x*y).val.val = (ξ ^ x.val.val) ^ y.val.val := by
    rw [Units.val_mul, ZMod.val_mul, ← pow_mul]
    exact (show ξ ^ (x.val.val * y.val.val % q) = ξ ^ (x.val.val * y.val.val) by
      simpa only [hξ] using pow_mod_orderOf ξ (x.val.val * y.val.val))
  have hr (i : ℕ) : (σ ^ i) ξ = ξ ^ (a ^ i).val.val := by
    induction i with
    | zero => simp [ZMod.val_one]
    | succ i ih =>
      rw [pow_succ' σ, pow_succ' a, hmod, hv, he]
      change σ ((σ ^ i) ξ) = _
      rw [ih, map_pow]
  refine ⟨a, (orderOf_eq_iff hn).mpr ⟨?_, ?_⟩, hr⟩
  · apply Units.ext
    apply ZMod.val_injective q
    apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [← hr, hs]
    simp [ZMod.val_one]
  · intro j hj hj' heq
    have hd := hfaith j (by rw [hr, heq]; simp [ZMod.val_one])
    exact hj.not_ge (Nat.le_of_dvd hj' hd)

private lemma norm_character [Finite F] [CharZero L] {q n e : ℕ} [Fact q.Prime]
    {g : Fˣ} (hg : ∀ x, x ∈ Submonoid.powers g) (ξ : L) (hξ : orderOf ξ = q)
    (hd : q ∣ orderOf g) (σ : L ≃+* L) (hn : 0 < n) (hs : σ ^ n = 1)
    (hfaith : ∀ i : ℕ, (σ ^ i) ξ = ξ → n ∣ i) (he : 0 < e) (hc : n * e = q - 1)
    (α : MulChar F L) (ha : α ^ e = 1) (hne : α ≠ 1) (hfix : σ (α g) = α g) :
    ∃ x : L, ∏ i ∈ range n, (σ ^ i) x = (α q)⁻¹ := by
  have hq : q.Prime := Fact.out
  obtain ⟨β, hβ⟩ := character_of_generator g hg ξ (hξ.symm ▸ hd) (hξ.symm ▸ hq.pos)
  have hb : orderOf β = q := by
    apply dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      apply char_ext hg
      rw [pow_apply_coe, one_apply_coe, hβ, ← hξ, pow_orderOf_eq_one]
    · rw [← hξ, ← hβ]
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_apply_coe, pow_orderOf_eq_one, one_apply_coe]
  obtain ⟨a, ha', hσ⟩ := action_power ξ hξ σ hn hs hfaith
  obtain ⟨b, r, hr⟩ := orbit_equiv a ha' hc
  have hfix' (i : ℕ) : α.ringHomComp (σ ^ i).toRingHom = α := by
    apply char_ext hg
    change (σ ^ i) (α g) = α g
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' σ]
      exact (congrArg σ ih).trans hfix
  refine norm_of_character_orbits α β σ ha hne hb he hc hfix'
    (fun j => β ^ (b j).val.val) r fun i j => ?_
  apply char_ext hg
  rw [ringHomComp_apply, pow_apply_coe, pow_apply_coe, hβ, hr, Units.val_mul, ZMod.val_mul]
  change (σ ^ i.val) (ξ ^ _) = _
  rw [map_pow, hσ, ← pow_mul, mul_comm]
  simpa only [hξ] using (pow_mod_orderOf ξ ((b j).val.val * (a ^ i.val).val.val)).symm

private theorem adjust_power (p s a : ℕ) (hp : p.Prime) (hs : 0 < s)
    (ha : ¬p ^ (1 + if p = 2 then 1 else 0) ∣ a) (ζ : L)
    (hζ : orderOf ζ = p ^ (s + if p = 2 then 1 else 0)) :
    ∃ b : ℕ, (ζ ^ a) ^ b = ζ ^ (if p = 2 then 2 else 1) := by
  let c := if p = 2 then 2 else 1
  have hex : ∃ t r : ℕ, a * t = c * r ∧ ¬p ∣ r := by
    by_cases hd : p ∣ a
    · by_cases h2 : p = 2
      · obtain ⟨r, hr⟩ := hd
        refine ⟨1, r, by simp [c, h2, hr], ?_⟩
        intro h
        apply ha
        rw [hr, ite_eq_left h2, pow_add, pow_one]
        exact mul_dvd_mul_left _ h
      · exact False.elim (ha (by simpa [h2] using hd))
    · exact ⟨c, a, mul_comm _ _, hd⟩
  obtain ⟨t, r, htr, hr⟩ := hex
  have hcop : r.Coprime (orderOf ζ) := by
    rw [hζ]
    exact (hp.coprime_iff_not_dvd.mpr hr).symm.pow_right _
  have ho : 1 < orderOf ζ := by rw [hζ]; exact one_lt_pow₀ hp.one_lt (by omega)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop ho
  have he : ζ ^ (r * m) = ζ := by rw [← pow_mod_orderOf, hm, pow_one]
  exact ⟨t*m, by rw [← pow_mul, ← mul_assoc, htr, mul_assoc, mul_comm c, pow_mul, he]⟩

-- The root of unity `ζ`, or `ζ ^ 2` when `p = 2`, is a norm for `σ`.
public theorem exists_norm_eq_root [CharZero L] (p s q n : ℕ) (hp : p.Prime) (hs : 0 < s)
    (hq : q.Prime) (hn : 0 < n) (hd : n * p ^ (s + if p = 2 then 1 else 0) ∣ q - 1)
    (ζ ξ : L) (σ : L ≃+* L) (hζ : orderOf ζ = p ^ (s + if p = 2 then 1 else 0))
    (hξ : orderOf ξ = q) (hfix : σ ζ = ζ) (hσ : σ ^ n = 1)
    (hf : ∀ i : ℕ, (σ ^ i) ξ = ξ → n ∣ i) :
    ∃ x : L, (∏ i ∈ range n, (σ ^ i) x) = ζ ^ (if p = 2 then 2 else 1) := by
  classical
  obtain ⟨ℓ, hℓ, hmod, hbad⟩ := exists_auxiliary_prime p s q hp hs hq
  have hdiv := (Nat.modEq_iff_dvd' hℓ.one_le).mp hmod.symm
  set d := p ^ (s + if p = 2 then 1 else 0)
  let : Fact ℓ.Prime := ⟨hℓ⟩
  let : Fact q.Prime := ⟨hq⟩
  let e := (q-1)/n
  have he : n * e = q-1 := Nat.mul_div_cancel' ((dvd_mul_right n d).trans hd)
  have hep : 0 < e := Nat.pos_of_ne_zero (fun h => (Nat.sub_pos_of_lt hq.one_lt).ne'
    (by rw [← he, h, mul_zero]))
  have hde : d ∣ e := Nat.dvd_div_of_mul_dvd hd
  have hqℓ : q ∣ ℓ-1 := (dvd_mul_right q d).trans hdiv
  have hℓd : d ∣ ℓ-1 := (dvd_mul_left d q).trans hdiv
  have hqz : (q : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ.one_lt) hqℓ
    have hpos := hℓ.pos
    exact fun h => by have hle' := Nat.le_of_dvd hq.pos h; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod ℓ)ˣ)
  have hg' : orderOf g = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun u =>
      (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mp (hg u)),
      Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨a, ha⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (Units.mk0 _ hqz))
  have hqa : g.val ^ a = (q : ZMod ℓ) := by rw [← Units.val_pow_eq_pow_val, ha]; rfl
  have hnd : ¬p ^ (1 + if p = 2 then 1 else 0) ∣ a := by
    rintro ⟨v, rfl⟩
    apply hbad
    let m := p ^ (1 + if p = 2 then 1 else 0)
    have hm : m ∣ ℓ - 1 := dvd_trans (pow_dvd_pow p (Nat.add_le_add_right hs _)) hℓd
    have hgo : g.val ^ (ℓ - 1) = 1 := by rw [← hg', ← orderOf_units]; exact pow_orderOf_eq_one _
    rw [← hqa, ← pow_mul, mul_right_comm m v, Nat.mul_div_cancel' hm, pow_mul, hgo, one_pow]
  obtain ⟨b, hb⟩ := adjust_power p s a hp hs hnd ζ hζ
  have hdpos : 0 < d := pow_pos hp.pos _
  obtain ⟨α, hα⟩ := character_of_generator g hg ζ (by rw [hζ, hg']; exact hℓd)
    (by rw [hζ]; exact hdpos)
  have hαe : α ^ e = 1 := by
    apply char_ext hg
    rw [pow_apply_coe, hα, one_apply_coe]
    exact ((IsPrimitiveRoot.orderOf ζ).pow_eq_one_iff_dvd e).mpr (by rw [hζ]; exact hde)
  have hαn : α ≠ 1 := by
    intro h
    rw [h, one_apply_coe] at hα
    have hlt : 1 < d := one_lt_pow₀ hp.one_lt (by omega)
    rw [← hζ, ← hα, orderOf_one] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨x, hx⟩ := norm_character hg ξ hξ (hg'.symm ▸ hqℓ) σ hn hσ hf hep he α hαe hαn
    (by rw [hα, hfix])
  have hv : α q = ζ ^ a := by rw [← hqa, map_pow, hα]
  refine ⟨x⁻¹ ^ b, ?_⟩
  simp only [map_pow, map_inv₀, Finset.prod_pow, Finset.prod_inv_distrib, hx, inv_inv, hv, hb]

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
