/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Action

/-!
# The norm index on groups of S-units in quadratic extensions
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped Pointwise

variable {K L : Type} [Field K] [Field L] [Algebra K L]

abbrev nm (K L : Type*) [Field K] [Field L] [Algebra K L] : Lˣ →* Kˣ :=
  _root_.Units.map (Algebra.norm K)

structure Quad (σ : Gal(L/K)) : Prop where
  ne : σ ≠ 1
  cases : ∀ τ : Gal(L/K), τ = 1 ∨ τ = σ

variable {σ : Gal(L/K)}

private theorem Quad.card (h : Quad σ) : Nat.card Gal(L/K) = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨σ, 1, h.ne, Set.eq_univ_of_forall fun τ => ?_⟩
  simpa using (h.cases τ).symm

theorem Quad.mul_self (h : Quad σ) : σ * σ = 1 := by
  rcases h.cases (σ * σ) with he | he
  · exact he
  · exact (h.ne (mul_left_cancel (he.trans (mul_one σ).symm))).elim

variable [NumberField K] [NumberField L] [IsGalois K L]

theorem quad_of_deg (h : finrank K L = 2) : ∃ σ : Gal(L/K), Quad σ := by
  obtain ⟨x, y, hxy, he⟩ := Nat.card_eq_two_iff.mp ((IsGalois.card_aut_eq_finrank K L).trans h)
  have hall (τ : Gal(L/K)) : τ = x ∨ τ = y := by
    simpa using (show τ ∈ ({x, y} : Set Gal(L/K)) by rw [he]; trivial)
  rcases hall 1 with rfl | rfl
  · exact ⟨y, Ne.symm hxy, hall⟩
  · exact ⟨x, hxy, fun τ => (hall τ).symm⟩

namespace Quad

variable (h : Quad σ)
include h

theorem degree : finrank K L = 2 := (IsGalois.card_aut_eq_finrank K L).symm.trans h.card

theorem incl_nm (x : Lˣ) : incl K L (nm K L x) = x * act σ x := by
  classical
  apply _root_.Units.ext
  change algebraMap K L (Algebra.norm K (x : L)) = (x : L) * σ x
  have hu : (univ : Finset Gal(L/K)) = {1, σ} := by
    ext τ
    simp [h.cases τ]
  rw [Algebra.norm_eq_prod_automorphisms, hu, prod_pair h.ne.symm, AlgEquiv.one_apply]

theorem nm_incl (x : Kˣ) : nm K L (incl K L x) = x ^ 2 := by
  apply incl_inj K L
  rw [h.incl_nm, act_incl, map_pow, sq]

theorem nm_mem {S : Finset (PrimeAt K)} {x : Lˣ} (hx : x ∈ SU (above L S)) : nm K L x ∈ SU S := by
  rw [← incl_mem_SU (L := L), h.incl_nm]
  exact mul_mem hx (act_mem_SU σ hx)

theorem fixed {x : Lˣ} (hx : act σ x = x) : ∃ y : Kˣ, incl K L y = x := by
  apply exists_fixed
  intro τ
  rcases h.cases τ with rfl | rfl
  · rfl
  · exact hx

private theorem hilbert {x : Lˣ} (hx : nm K L x = 1) : ∃ y : Lˣ, y / act σ y = x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic Gal(L/K) := isCyclic_of_prime_card h.card
  have hg (g : Gal(L/K)) : g ∈ Subgroup.zpowers σ := by
    rcases h.cases g with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg (x := (x : L))
    (congrArg _root_.Units.val hx)
  refine ⟨y, _root_.Units.ext ?_⟩
  rw [_root_.Units.val_div_eq_div_val]
  exact hy

private theorem hilbert_SU {S : Finset (PrimeAt K)} (hS : Large S)
    (he : ∀ w : PrimeAt L, below K w ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    {x : Lˣ} (hx : x ∈ SU (above L S)) (hn : nm K L x = 1) :
    ∃ y ∈ SU (above L S), y / act σ y = x := by
  obtain ⟨y, hy⟩ := h.hilbert hn
  have hh : ∀ τ : Gal(L/K), act τ y / y ∈ SU (above L S) := by
    intro τ
    rcases h.cases τ with rfl | rfl
    · rw [act_one, div_self']; exact one_mem _
    · rw [← inv_div, hy]; exact inv_mem hx
  obtain ⟨z, hz⟩ := descend_divisor hS he y hh
  refine ⟨_, hz, ?_⟩
  rw [map_div, act_incl, div_div_div_cancel_right, hy]

private theorem nm_ker {S : Finset (PrimeAt K)} (hS : Large S)
    (he : ∀ w : PrimeAt L, below K w ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (x : Lˣ) (hx : x ∈ SU (above L S)) (hn : nm K L x ∈ squares (SU S)) :
    x ∈ squares (SU (above L S)) ⊔ (SU S).map (incl K L) := by
  obtain ⟨u, hu, hnu⟩ := mem_squares.mp hn
  have hn' : nm K L (x / incl K L u) = 1 := by rw [map_div, h.nm_incl, hnu, div_self']
  obtain ⟨y, hy, hxy⟩ := h.hilbert_SU hS he (div_mem hx ((incl_mem_SU _).mpr hu)) hn'
  have hex : x = y ^ 2 * incl K L (u / nm K L y) := by
    rw [map_div, h.incl_nm, div_eq_iff_eq_mul.mp hxy.symm]
    apply _root_.Units.ext
    simp only [_root_.Units.val_mul, _root_.Units.val_div_eq_div_val,
      _root_.Units.val_pow_eq_pow_val]
    field_simp
  rw [hex]
  exact Subgroup.mul_mem_sup (sq_mem hy) ⟨_, div_mem hu (h.nm_mem hy), rfl⟩

theorem flip {z : Lˣ} {a : Kˣ} (hz : z ^ 2 = incl K L a) (ha : a ∉ squares ⊤) :
    act σ z = -z := by
  have he : (act σ z : L) ^ 2 = (z : L) ^ 2 := by
    exact congrArg _root_.Units.val (show (act σ z) ^ 2 = z ^ 2 by
      rw [← map_pow, hz, act_incl])
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · obtain ⟨b, hb⟩ := h.fixed (_root_.Units.ext he)
    exact (ha ⟨b, trivial, incl_inj K L ((map_pow _ b 2).trans (by rw [hb, hz]))⟩).elim
  · exact _root_.Units.ext he

private theorem res_ker {S : Finset (PrimeAt K)} (a : Kˣ) (ha : a ∈ SU S) (ha' : a ∉ squares ⊤)
    (z : Lˣ) (hz : z ^ 2 = incl K L a) :
    (squares (SU S)).relIndex (SU S ⊓ (squares (SU (above L S))).comap (incl K L)) = 2 := by
  have hzS := su_of_sq (S := above L S) (x := z) (by rw [hz]; exact (incl_mem_SU _).mpr ha)
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr ⟨a, ⟨ha, z, hzS, hz⟩,
    fun h' => ha' (Subgroup.map_mono le_top h'), ?_⟩
  rintro b ⟨hb, y, hy, hby⟩
  change y ^ 2 = incl K L b at hby
  by_cases hn : b ∈ squares ⊤
  · right
    obtain ⟨t, _, ht⟩ := mem_squares.mp hn
    exact ⟨t, su_of_sq (by rw [ht]; exact hb), ht⟩
  left
  have hf : act σ (y * z) = y * z := by
    rw [map_mul, h.flip hby hn, h.flip hz ha', neg_mul_neg]
  obtain ⟨c, hc⟩ := h.fixed hf
  have hcS := (incl_mem_SU (L := L) c).mp (hc.symm ▸ mul_mem hy hzS)
  refine ⟨c, hcS, incl_inj K L ?_⟩
  change incl K L (c ^ 2) = incl K L (b * a)
  rw [map_pow, hc, mul_pow, hby, hz, map_mul]

private theorem fibre_cases (v : PrimeAt K) : #(fibre L v) = 1 ∨ #(fibre L v) = 2 := by
  have hd : #(fibre L v) ∣ 2 := ⟨_, ((fibre_product L v).trans h.degree).symm⟩
  exact (Nat.dvd_prime Nat.prime_two).mp hd

private theorem card_above_add (S : Finset (PrimeAt K)) :
    #(above L S) + #{v ∈ S | #(fibre L v) = 1} = 2 * #S := by
  rw [card_above, card_filter, ← sum_add_distrib]
  calc
    _ = ∑ _v ∈ S, 2 := by
      apply sum_congr rfl
      intro v _
      rcases h.fibre_cases v with hv | hv <;> simp [hv]
    _ = 2 * #S := by simp [mul_comm]

theorem norm_index [IsTotallyReal K] [IsTotallyReal L] {S : Finset (PrimeAt K)} (hS : Large S)
    (he : ∀ w : PrimeAt L, below K w ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (a : Kˣ) (ha : a ∈ SU S) (ha' : a ∉ squares ⊤) (z : Lˣ) (hz : z ^ 2 = incl K L a) :
    2 * ((SU (above L S)).map (nm K L)).relIndex (SU S) = 2 ^ #{v ∈ S | #(fibre L v) = 1} := by
  have hi : (SU S).map (incl K L) ≤ SU (above L S) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (incl_mem_SU _).mpr hx
  have hn : (SU (above L S)).map (nm K L) ≤ SU S := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.nm_mem hx
  have hf := normIndexAux (SU S) (SU (above L S)) _ _ hi hn h.nm_incl
    (h.nm_ker hS he) (h.res_ker a ha ha' z hz)
  rw [sqIndex_SU, sqIndex_SU, ← pow_mul, mul_comm 2, mul_assoc] at hf
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ (finrank ℚ L + #(above L S)) by positivity)
  rw [hf, ← pow_add]
  have h₁ := h.card_above_add S
  have h₂ := finrank_mul_finrank ℚ K L
  rw [h.degree] at h₂
  congr 1
  omega

end Quad

end NumberField.QuadraticTower.Internal
