/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.LocalIndex
public import MathlibExt.NumberTheory.QuadraticTower.NormIndex

/-!
# Splitting and ramification in quadratic extensions
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped Pointwise

variable {K L : Type} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

abbrev ram (K : Type) [Field K] [Algebra K L] (w : PrimeAt L) :=
  w.asIdeal.ramificationIdx (𝓞 K)

private theorem val_incl (w : PrimeAt L) (x : K) :
    Ev w (algebraMap K L x) = Ev (below K w) x ^ ram K w := by
  have : w.asIdeal.LiesOver (below K w).asIdeal := ⟨rfl⟩
  exact (HeightOneSpectrum.valuation_liesOver L (below K w) w x).symm

theorem val_two (K : Type) [Field K] [NumberField K] [Algebra K L] (w : PrimeAt L) :
    Ev w 2 = Ev (below K w) 2 ^ ram K w := by simpa only [map_ofNat] using val_incl w (2 : K)

theorem incl_loc (w : PrimeAt L) {a : Kˣ} (ha : a ∈ locSq (below K w)) :
    incl K L a ∈ locSq w := by
  obtain ⟨y, hy⟩ := loc_iff.mp ha
  refine loc_iff.mpr ⟨incl K L y, ?_⟩
  rw [← map_pow, ← map_div]
  change Ev w ((algebraMap K L (↑(a / y ^ 2) : K)) - 1) < _
  rw [← map_one (algebraMap K L), ← map_sub, val_incl, val_two K, ← pow_mul, mul_comm _ 2, pow_mul]
  exact pow_lt_pow_left₀ hy zero_le (ram_pos K w).ne'

omit [NumberField K] in
private theorem val_fixed {σ : Gal(L/K)} {w : PrimeAt L}
    (hσ : σ ∈ MulAction.stabilizer Gal(L/K) w.asIdeal) (x : L) : Ev w (σ x) = Ev w x := by
  have h := val_translate σ w x
  rw [show translate σ w = w from HeightOneSpectrum.ext hσ] at h
  exact h

omit [NumberField K] in
private theorem val_inertia {σ : Gal(L/K)} {w : PrimeAt L}
    (hσ : σ ∈ Ideal.inertia Gal(L/K) w.asIdeal) {x : L} (hx : Ev w x ≤ 1) :
    Ev w (σ x - x) < 1 := by
  let a := approxInt w x
  have ha : Ev w ((a : L) - x) < 1 := approxInt_spec w hx
  have he : Ev w (σ (a : L) - a) < 1 := by
    exact (w.valuation_lt_one_iff_mem (K := L) (σ • a - a)).mpr ((Ideal.mem_inertia.mp hσ) a)
  refine close_trans w (y := σ (a : L)) ?_ (close_trans w he ha)
  rw [← map_sub, val_fixed (Ideal.inertia_le_stabilizer _ hσ), Valuation.map_sub_swap]
  exact ha

omit [NumberField K] in
private theorem flip_not_stab {σ : Gal(L/K)} {w : PrimeAt L} {x : Lˣ} (hσ : act σ x = -x)
    (ha : x ^ 2 ∈ principal w) : σ ∉ MulAction.stabilizer Gal(L/K) w.asIdeal := by
  intro hh
  have hs : σ (x : L) = -(x : L) := congrArg _root_.Units.val hσ
  have hv : Ev w ((x : L) - 1) = Ev w ((x : L) + 1) := by
    rw [← val_fixed hh, map_sub, hs, map_one, ← neg_add', Valuation.map_neg]
  have he : Ev w ((x : L) ^ 2 - 1) < Ev w 2 ^ 2 := ha
  rw [← one_pow 2 (M := L), sq_sub_sq, map_mul, hv, ← sq] at he
  have hlt : Ev w ((x : L) + 1) < Ev w 2 := lt_of_not_ge fun h =>
    he.not_ge (pow_le_pow_left₀ zero_le h 2)
  have h2 := (Ev w).map_sub_lt hlt (hv.trans_lt hlt)
  rw [show (x : L) + 1 - (x - 1) = 2 by ring] at h2
  exact lt_irrefl _ h2

private theorem stab_eq_of_loc {σ : Gal(L/K)} {w : PrimeAt L} {z : Lˣ} {a : Kˣ}
    (hz : z ^ 2 = incl K L a) (ha : a ∈ locSq (below K w))
    (hs : σ ∈ MulAction.stabilizer Gal(L/K) w.asIdeal) : act σ z = z := by
  have he : (act σ z : L) ^ 2 = (z : L) ^ 2 := by
    exact congrArg _root_.Units.val (show (act σ z) ^ 2 = z ^ 2 by
      rw [← map_pow, hz, act_incl])
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact _root_.Units.ext he
  exfalso
  obtain ⟨y, hy⟩ := loc_iff.mp ha
  let x := z / incl K L y
  have hx : act σ x = -x := by
    rw [show x = _ from rfl, map_div, act_incl, show act σ z = -z from _root_.Units.ext he, neg_div]
  refine flip_not_stab hx ?_ hs
  rw [show x = z / incl K L y from rfl, div_pow, hz, ← map_pow, ← map_div]
  change Ev w ((algebraMap K L (↑(a / y ^ 2) : K)) - 1) < _
  rw [← map_one (algebraMap K L), ← map_sub, val_incl, val_two K, ← pow_mul, mul_comm _ 2, pow_mul]
  exact pow_lt_pow_left₀ hy zero_le (ram_pos K w).ne'

private theorem inertia_eq_of_even {σ : Gal(L/K)} {w : PrimeAt L} {z : Lˣ} {a : Kˣ}
    (hz : z ^ 2 = incl K L a) (ha : 2 ∣ ord (below K w) a) (hv : ¬ Dyadic (below K w))
    (hs : σ ∈ Ideal.inertia Gal(L/K) w.asIdeal) : act σ z = z := by
  have he : (act σ z : L) ^ 2 = (z : L) ^ 2 := by
    exact congrArg _root_.Units.val (show (act σ z) ^ 2 = z ^ 2 by
      rw [← map_pow, hz, act_incl])
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact _root_.Units.ext he
  obtain ⟨n, hn⟩ := ha
  obtain ⟨y, hy⟩ := exists_ord_eq (below K w) n
  let x := z / incl K L y
  have hx : act σ x = -x := by
    dsimp only [x]
    rw [map_div, act_incl, show act σ z = -z from _root_.Units.ext he, neg_div]
  have hx1 : Ev w (x : L) = 1 := by
    apply (ord_zero_iff w x).mp
    have h₂ := congrArg (ord w) hz
    rw [ord_pow, ord_incl, hn, Nat.cast_ofNat] at h₂
    dsimp only [x]
    rw [ord_div, ord_incl, hy]
    linarith
  have h := val_inertia hs hx1.le
  rw [show σ (x : L) = -(x : L) from congrArg _root_.Units.val hx,
    show -(x : L) - x = -(2 * x) by ring, Valuation.map_neg, map_mul, hx1, val_two K,
    not_dyadic hv, one_pow, mul_one] at h
  exact (lt_irrefl _ h).elim

variable [IsGalois K L] {σ : Gal(L/K)}

namespace Quad

variable (h : Quad σ)
include h

theorem split_of_loc {z : Lˣ} {a : Kˣ} (hz : z ^ 2 = incl K L a) (ha : a ∉ squares ⊤)
    {v : PrimeAt K} (hv : a ∈ locSq v) : #(fibre L v) = 2 := by
  obtain ⟨w, rfl⟩ := exists_fibre L v
  have hs : MulAction.stabilizer Gal(L/K) w.asIdeal = ⊥ := by
    apply eq_bot_iff.mpr
    intro τ ht
    rcases h.cases τ with e | e
    · exact e
    rw [e] at ht
    have he := stab_eq_of_loc hz hv ht
    rw [h.flip hz ha] at he
    exact (neg_ne_self.mpr z.ne_zero (congrArg _root_.Units.val he)).elim
  have hf := fibre_stabilizer (K := K) w
  rwa [hs, Subgroup.card_bot, mul_one, h.degree] at hf

theorem ram_one {z : Lˣ} {a : Kˣ} (hz : z ^ 2 = incl K L a) (ha : a ∉ squares ⊤)
    {w : PrimeAt L} (he : 2 ∣ ord (below K w) a) (hv : ¬ Dyadic (below K w)) : ram K w = 1 := by
  rw [ram, ram_eq_card, Subgroup.card_eq_one]
  apply eq_bot_iff.mpr
  intro τ ht
  rcases h.cases τ with e | e
  · exact e
  rw [e] at ht
  have he' := inertia_eq_of_even hz he hv ht
  rw [h.flip hz ha] at he'
  exact (neg_ne_self.mpr z.ne_zero (congrArg _root_.Units.val he')).elim

omit [IsGalois K L] h in
theorem stab_of_single {w : PrimeAt L} (hv : #(fibre L (below K w)) = 1) :
    σ ∈ MulAction.stabilizer Gal(L/K) w.asIdeal := by
  obtain ⟨w', hw⟩ := card_eq_one.mp hv
  have hw1 : w ∈ fibre L (below K w) := mem_over.mpr rfl
  have hw2 : translate σ w ∈ fibre L (below K w) := mem_over.mpr (below_translate _ _)
  rw [hw, mem_singleton] at hw1 hw2
  exact congrArg HeightOneSpectrum.asIdeal (hw2.trans hw1.symm)

theorem ord_nm_even {w : PrimeAt L} (hv : #(fibre L (below K w)) = 1) (he : ram K w = 1)
    (x : Lˣ) : 2 ∣ ord (below K w) (nm K L x) := by
  have hd := congrArg (ord w) (h.incl_nm x)
  have hs : translate σ w = w := HeightOneSpectrum.ext (stab_of_single hv)
  unfold ram at he
  have ho := ord_translate σ w x
  rw [hs] at ho
  rw [ord_incl, he, Nat.cast_one, one_mul, ord_mul, ho] at hd
  omega

private theorem inertia_of_ram {w : PrimeAt L} (he : ram K w ≠ 1) :
    σ ∈ Ideal.inertia Gal(L/K) w.asIdeal := by
  by_contra hn
  apply he
  rw [ram, ram_eq_card, Subgroup.card_eq_one]
  apply eq_bot_iff.mpr
  intro τ ht
  rcases h.cases τ with e | e
  · exact e
  · exact (hn (e ▸ ht)).elim

private theorem res_degree_one {w : PrimeAt L} (he : ram K w ≠ 1) : w.asIdeal.inertiaDeg
    (𝓞 K) = 1 := by
  let v := below K w
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hf := fibre_product L v
  rw [h.degree, Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(L/K), ← mul_assoc] at hf
  have hd : w.asIdeal.ramificationIdx (𝓞 K) ∣ 2 := dvd_trans (dvd_mul_left _ _)
    (show #(fibre L v) * w.asIdeal.ramificationIdx (𝓞 K) ∣ 2 from ⟨_, hf.symm⟩)
  have h2 := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left he
  rw [h2, mul_right_comm] at hf
  have h1 : #(fibre L v) * w.asIdeal.inertiaDeg (𝓞 K) = 1 := by omega
  exact Nat.eq_one_of_mul_eq_one_left h1

omit h [IsGalois K L] in
private theorem lift_of_res_degree_one {w : PrimeAt L} (hf : w.asIdeal.inertiaDeg (𝓞 K) = 1)
    (x : L) (hx : Ev w x ≤ 1) : ∃ b : 𝓞 K, Ev w (algebraMap K L b - x) < 1 := by
  let v := below K w
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let _ := Ideal.Quotient.field v.asIdeal
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal,
    Algebra.finrank_eq_one_iff_bijective_algebraMap] at hf
  obtain ⟨b, hb⟩ := hf.2 (red w x)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 K) (𝓞 L) c) = red w x at hb
  rw [← red_int, red_eq_iff w (w.valuation_le_one _) hx] at hb
  exact ⟨c, hb⟩

theorem norm_loc_of_ram {w : PrimeAt L} (he : ram K w ≠ 1) (hv : ¬ Dyadic (below K w))
    (x : Lˣ) (hx : nm K L x ∈ localUnits (below K w)) : nm K L x ∈ locSq (below K w) := by
  have hi := h.inertia_of_ram he
  have hst := Ideal.inertia_le_stabilizer _ hi
  have hx1 : Ev w (x : L) = 1 := by
    have hd := congrArg (ord w) (h.incl_nm x)
    have ho := ord_translate σ w x
    rw [show translate σ w = w from HeightOneSpectrum.ext hst] at ho
    rw [ord_incl, local_unit_ord.mp hx, mul_zero, ord_mul, ho] at hd
    exact (ord_zero_iff _ _).mp (by omega)
  obtain ⟨b, hb⟩ := lift_of_res_degree_one (h.res_degree_one he) (x : L) hx1.le
  have hb1 : Ev w (algebraMap K L b) = 1 := by
    have h' := (Ev w).map_add_eq_of_lt_right (hb.trans_eq hx1.symm)
    rw [sub_add_cancel, hx1] at h'
    exact h'
  have hs : Ev w (algebraMap K L b - σ x) < 1 :=
    close_trans w hb (by rw [Valuation.map_sub_swap]; exact val_inertia hi hx1.le)
  have hc := close_mul w hb hs hb1 hx1
  change Ev w (algebraMap K L b * algebraMap K L b - (x : L) * σ x) < 1 at hc
  have hn : algebraMap K L (nm K L x) = (x : L) * σ x := congrArg _root_.Units.val (h.incl_nm x)
  rw [← hn, ← map_mul, ← map_sub, val_incl] at hc
  have hlt : Ev (below K w) ((b : K) * b - nm K L x) < 1 :=
    lt_of_not_ge fun h' => hc.not_ge (one_le_pow₀ h')
  rw [red_sq_iff _ hv (local_unit_iff.mp hx)]
  refine ⟨Ideal.Quotient.mk (below K w).asIdeal b, ?_⟩
  rw [← map_mul]
  exact red_eq _ (local_unit_iff.mp hx).le hlt

end Quad

end NumberField.QuadraticTower.Internal
