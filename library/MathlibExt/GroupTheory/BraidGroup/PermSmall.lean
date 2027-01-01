/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.PermStandard
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group

/-!
# Nontrivial actions on as many points as there are strands

## Main statements

* `GHom.orbit_card`: the size of an orbit, for an action that kills the pure braids.
* `GHom.standard_or_exotic`: on at least five strands, a nontrivial action of the braids of exponent
  sum zero on as many points as there are strands is the action on the strands up to a bijection,
  unless there are six strands and `s_0 s_1⁻¹` fixes no point.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

/-- An even involution moves a number of points divisible by four. This is a corollary of
`Equiv.Perm.sign_of_pow_two_eq_one`. -/
theorem four_dvd_support {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {σ : Equiv.Perm Ω}
    (h2 : σ * σ = 1) (hs : Equiv.Perm.sign σ = 1) : 4 ∣ σ.support.card := by
  have h1 : σ ^ 2 = 1 := by rw [pow_two]; exact h2
  obtain ⟨c, hc⟩ := Equiv.Perm.two_dvd_card_support h1
  have h3 := Equiv.Perm.sign_of_pow_two_eq_one h1
  rw [hs, σ.card_fixedPoints, Nat.sub_sub_self σ.sum_cycleType_le, σ.sum_cycleType, hc,
    Nat.mul_div_cancel_left _ two_pos] at h3
  obtain ⟨d, hd⟩ : Even c := by
    by_contra h
    rw [Nat.not_even_iff_odd] at h
    rw [h.neg_one_pow] at h3
    exact absurd h3 (by decide)
  exact ⟨d, by omega⟩

theorem inclTo_inclTo {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) (g : Br k) :
    inclTo hlm (inclTo hkl g) = inclTo (hkl.trans hlm) g := by
  have : (inclTo hlm).comp (inclTo hkl) = inclTo (hkl.trans hlm) := hom_ext fun i hi => by
    rw [MonoidHom.comp_apply, inclTo_s hkl hi, inclTo_s hlm (by omega), inclTo_s _ hi]
  exact DFunLike.congr_fun this g

theorem inclTo_mem_Pu {k m : ℕ} (hkm : k ≤ m) {g : Br k} (hg : g ∈ Pu k) : inclTo hkm g ∈ Pu m := by
  rw [mem_Pu, nu_inclTo]; exact mem_Pu.1 hg

namespace GHom

/- A homomorphism that kills the pure braids only depends on the permutation. -/
theorem congr_nuF {k : ℕ} {A : Type*} [Group A] {h : Br k → A} (hh : GHom k h)
    (hpure : ∀ g ∈ Ga k, g ∈ Pu k → h g = 1) {g g' : Br k} (hg : g ∈ Ga k) (hg' : g' ∈ Ga k)
    (e : nuF k g = nuF k g') : h g = h g' := by
  have h1 := hpure (g'⁻¹ * g) (mul_mem (inv_mem hg') hg)
    (nuF_eq_one.1 (by rw [map_mul, map_inv, e, inv_mul_cancel]))
  rw [hh.mul (inv_mem hg') hg, hh.inv hg', inv_mul_eq_one] at h1
  exact h1.symm

/- A homomorphism that kills the pure braids factors through the alternating group. -/
theorem exists_factor {k : ℕ} (hk : 0 < k) {A : Type*} [Group A] {h : Br k → A} (hh : GHom k h)
    (hpure : ∀ g ∈ Ga k, g ∈ Pu k → h g = 1) :
    ∃ f : alternatingGroup (Fin (k + 1)) →* A, ∀ g (hg : g ∈ Ga k),
      f ⟨nuF k g, nuF_mem_alternating hg⟩ = h g := by
  choose γ hγ hγσ using fun σ : alternatingGroup (Fin (k + 1)) => exists_nuF hk σ.2
  refine ⟨MonoidHom.mk' (fun σ => h (γ σ)) (fun σ τ => ?_), fun g hg => ?_⟩
  · rw [← hh.mul (hγ σ) (hγ τ)]
    exact hh.congr_nuF hpure (hγ _) (mul_mem (hγ σ) (hγ τ)) (by rw [map_mul, hγσ, hγσ, hγσ]; rfl)
  · exact hh.congr_nuF hpure (hγ _) hg (hγσ _)

/- For an action that kills the pure braids: the size of an orbit, and the orders of the
permutations of the braids that fix a point. -/
theorem orbit_card {k : ℕ} (hk : 0 < k) {Ω : Type} {h : Br k → Equiv.Perm Ω}
    (hh : GHom k h) (hpure : ∀ g ∈ Ga k, g ∈ Pu k → h g = 1) (p : Ω) :
    ∃ s, s * Nat.card {q // ∃ g ∈ Ga k, h g p = q} = Nat.card (alternatingGroup (Fin (k + 1))) ∧
      ∀ g ∈ Ga k, h g p = p → orderOf (nuF k g) ∣ s := by
  obtain ⟨f, hf⟩ := hh.exists_factor hk hpure
  let act : MulAction (alternatingGroup (Fin (k + 1))) Ω := MulAction.compHom Ω f
  have hact : ∀ a q, a • q = f a q := fun a q => rfl
  refine ⟨Nat.card (MulAction.stabilizer (alternatingGroup (Fin (k + 1))) p), ?_, ?_⟩
  · rw [← Subgroup.card_mul_index (MulAction.stabilizer (alternatingGroup (Fin (k + 1))) p),
      MulAction.index_stabilizer]
    congr 1
    change Nat.card _ = Nat.card _
    refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨nuF k g, nuF_mem_alternating hg⟩, by
        change f _ p = _
        rw [hf g hg]⟩
    · rintro ⟨a, ha⟩
      obtain ⟨g, hg, hga⟩ := exists_nuF hk a.2
      refine ⟨g, hg, ?_⟩
      rw [← hf g hg, ← ha]
      change f _ p = f a p
      congr 2
      exact Subtype.ext hga
  · intro g hg hp
    have h1 : (⟨nuF k g, nuF_mem_alternating hg⟩ : alternatingGroup (Fin (k + 1))) ∈
        MulAction.stabilizer (alternatingGroup (Fin (k + 1))) p := by
      rw [MulAction.mem_stabilizer_iff]
      change f _ p = p
      rw [hf g hg, hp]
    have h2 := Subgroup.orderOf_dvd_natCard _ h1
    rwa [Subgroup.orderOf_mk] at h2

/- On `k + 1 ≥ 5` strands, an action on at most `2 k + 1` points for which some orbit is not
everything has a fixed point. -/
theorem exists_fixed {k : ℕ} (hk : 4 ≤ k) {Ω : Type} [Finite Ω] {h : Br k → Equiv.Perm Ω}
    (hh : GHom k h) (p : Ω) (h1 : Nat.card Ω ≤ 2 * k + 1)
    (h2 : Nat.card {q // ∃ g ∈ Ga k, h g p = q} ≠ Nat.card Ω) : ∃ q, ∀ g ∈ Ga k, h g q = q := by
  classical
  have := Fintype.ofFinite Ω
  let O : Ω → Prop := fun q => ∃ g ∈ Ga k, h g p = q
  have hO : ∀ g ∈ Ga k, ∀ q, O (h g q) ↔ O q := by
    intro g hg q
    constructor
    · rintro ⟨g', hg', h3⟩
      refine ⟨g⁻¹ * g', mul_mem (inv_mem hg) hg', ?_⟩
      rw [hh.mul (inv_mem hg) hg', hh.inv hg, Equiv.Perm.mul_apply, h3]; simp
    · rintro ⟨g', hg', rfl⟩
      exact ⟨g * g', mul_mem hg hg', by rw [hh.mul hg hg']; rfl⟩
  have hO' : ∀ g ∈ Ga k, ∀ q, ¬ O (h g q) ↔ ¬ O q := fun g hg q => not_congr (hO g hg q)
  have hpO : O p := ⟨1, one_mem _, by rw [hh.one]; rfl⟩
  have hsum : Nat.card {q // O q} + Nat.card {q // ¬ O q} = Nat.card Ω := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le O
    omega
  change Nat.card {q // O q} ≠ Nat.card Ω at h2
  by_cases h3 : Nat.card {q // O q} ≤ k
  · exact ⟨p, fun g hg => hh.fixed_of_card hk O hO h3 g hg p hpO⟩
  · have h4 : 0 < Nat.card {q // ¬ O q} := by omega
    obtain ⟨q, hq⟩ := (Nat.card_pos_iff.1 h4).1
    exact ⟨q, fun g hg => hh.fixed_of_card hk (fun q => ¬ O q) hO' (by omega) g hg q hq⟩

/- The statement of `fixed_succ` for the braids on the first strands of a larger braid group. -/
theorem fixed_up {k m : ℕ} (hkm : k + 1 ≤ m) (hk : 3 ≤ k) {Ω : Type} [Finite Ω]
    {h : Br m → Equiv.Perm Ω} (hh : GHom m h) (hpure : ∀ g ∈ Ga m, g ∈ Pu m → h g = 1)
    (h1 : k + 3 ≤ Nat.card Ω) (h2 : Nat.card Ω ≤ 2 * k + 3)
    (hF : ∃ p, ∀ g ∈ Ga k, h (inclTo ((Nat.le_succ k).trans hkm) g) p = p) :
    ∃ p, ∀ g ∈ Ga (k + 1), h (inclTo hkm g) p = p := by
  refine (hh.comp_inclTo hkm).fixed_succ hk
    (fun g hg hg' => hpure _ (inclTo_mem_Ga hkm hg) (inclTo_mem_Pu hkm hg')) h1 h2 ?_
  obtain ⟨p, hp⟩ := hF
  exact ⟨p, fun g hg => by rw [inclTo_inclTo]; exact hp g hg⟩

/- The square of the difference of two far generators is pure. -/
theorem diff_sq_mem_Pu (k : ℕ) :
    s k 0 * (s k 2)⁻¹ * (s k 0 * (s k 2)⁻¹) ∈ Pu k := by
  have c02 : Commute (s k 0) (s k 2) := s_comm (by omega)
  have e : s k 0 * (s k 2)⁻¹ * (s k 0 * (s k 2)⁻¹) = s k 0 * s k 0 * (s k 2 * s k 2)⁻¹ := by
    calc _ = s k 0 * ((s k 2)⁻¹ * s k 0) * (s k 2)⁻¹ := by group
      _ = s k 0 * (s k 0 * (s k 2)⁻¹) * (s k 2)⁻¹ := by rw [c02.inv_right.eq]
      _ = _ := by group
  rw [e]; exact mul_mem (s_sq_mem k 0) (inv_mem (s_sq_mem k 2))

/- For an action of the braids on five strands, on five points, that kills exactly the pure braids,
the braids on the first four strands fix a point. -/
theorem fixed_four {Ω : Type} [Finite Ω] {h : Br 4 → Equiv.Perm Ω} (hh : GHom 4 h)
    (hpure : ∀ g ∈ Ga 4, g ∈ Pu 4 → h g = 1) (hker : ∀ g ∈ Ga 4, h g = 1 → g ∈ Pu 4)
    (hcard : Nat.card Ω = 5) :
    ∃ p, ∀ g ∈ Ga 3, h (inclTo (Nat.le_succ 3) g) p = p := by
  classical
  have := Fintype.ofFinite Ω
  have hle := Nat.le_succ 3
  have hk := hh.comp_inclTo hle
  have hkp : ∀ g ∈ Ga 3, g ∈ Pu 3 → h (inclTo hle g) = 1 := fun g hg hg' =>
    hpure _ (inclTo_mem_Ga hle hg) (inclTo_mem_Pu hle hg')
  obtain ⟨k, hk0⟩ : ∃ k : Br 3 → Equiv.Perm Ω, k = fun g => h (inclTo hle g) := ⟨_, rfl⟩
  have hkk : ∀ g, k g = h (inclTo hle g) := fun g => by rw [hk0]
  rw [← hk0] at hk
  simp only [← hkk] at hkp ⊢
  have e0 : nuF 3 (s 3 0) = Equiv.swap 0 1 := nuF_swap rfl rfl
  have e1 : nuF 3 (s 3 1) = Equiv.swap 1 2 := nuF_swap rfl rfl
  have e2 : nuF 3 (s 3 2) = Equiv.swap 2 3 := nuF_swap rfl rfl
  -- the involution
  have ga : s 3 0 * (s 3 2)⁻¹ ∈ Ga 3 := s_mul_inv_mem (by omega) (by omega)
  have gb : s 3 1 * (s 3 0 * (s 3 2)⁻¹) * (s 3 1)⁻¹ ∈ Ga 3 := (conj_mem_Ga _).2 ga
  have hX2 : k (s 3 0 * (s 3 2)⁻¹) * k (s 3 0 * (s 3 2)⁻¹) = 1 := by
    rw [← hk.mul ga ga]; exact hkp _ (mul_mem ga ga) (diff_sq_mem_Pu 3)
  have hXs : Equiv.Perm.sign (k (s 3 0 * (s 3 2)⁻¹)) = 1 := by
    rw [hkk]; exact hh.sign_eq_one le_rfl (inclTo_mem_Ga hle ga)
  have hX1 : k (s 3 0 * (s 3 2)⁻¹) ≠ 1 := fun h1 => by
    rw [hkk] at h1
    have h2 := hker _ (inclTo_mem_Ga hle ga) h1
    rw [mem_Pu, nu_inclTo, ← mem_Pu, ← nuF_eq_one, map_mul, map_inv, e0, e2] at h2
    exact absurd h2 (by decide)
  set a := s 3 0 * (s 3 2)⁻¹ with ha
  set b := s 3 1 * a * (s 3 1)⁻¹ with hb
  -- its unique fixed point
  have h4 := four_dvd_support hX2 hXs
  have h5 : (k a).support.card ≠ 0 := fun h0 => hX1 (by
    rw [Finset.card_eq_zero] at h0; exact Equiv.Perm.support_eq_empty_iff.1 h0)
  have h6 : (k a).support.card ≤ 5 := by
    rw [← hcard, Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  have h7 : ((k a).support)ᶜ.card = 1 := by
    rw [Finset.card_compl, ← Nat.card_eq_fintype_card, hcard]; omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h7
  have huniq : ∀ q, k a q = q → q = p := fun q hq => by
    have : q ∈ ((k a).support)ᶜ := by
      rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not]; exact hq
    rw [hp] at this
    exact Finset.mem_singleton.1 this
  have hpfix : k a p = p := by
    have : p ∈ ((k a).support)ᶜ := by rw [hp]; exact Finset.mem_singleton_self p
    rwa [Finset.mem_compl, Equiv.Perm.mem_support, not_not] at this
  -- the other involutions also fix it
  have hab : k a * k b = k b * k a := by
    rw [← hk.mul ga gb, ← hk.mul gb ga]
    refine hk.congr_nuF hkp (mul_mem ga gb) (mul_mem gb ga) ?_
    simp only [hb, ha, map_mul, map_inv, e0, e1, e2]
    decide
  have hbp : k b p = p := huniq _ (by
    rw [← Equiv.Perm.mul_apply, hab, Equiv.Perm.mul_apply, hpfix])
  refine ⟨p, fun g hg => huniq _ ?_⟩
  have gc : g⁻¹ * a * g ∈ Ga 3 := by
    have := (conj_mem_Ga (g⁻¹)).2 ga
    rwa [inv_inv] at this
  have hfin : ∀ σ : Equiv.Perm (Fin 4), σ⁻¹ * nuF 3 a * σ = nuF 3 a ∨
      σ⁻¹ * nuF 3 a * σ = nuF 3 b ∨ σ⁻¹ * nuF 3 a * σ = nuF 3 (a * b) := by
    simp only [hb, ha, map_mul, map_inv, e0, e1, e2]
    decide
  have hc : k (g⁻¹ * a * g) p = p := by
    have h8 := hfin (nuF 3 g)
    rw [← map_inv, ← map_mul, ← map_mul] at h8
    rcases h8 with h8 | h8 | h8
    · rw [hk.congr_nuF hkp gc ga h8, hpfix]
    · rw [hk.congr_nuF hkp gc gb h8, hbp]
    · rw [hk.congr_nuF hkp gc (mul_mem ga gb) h8, hk.mul ga gb, Equiv.Perm.mul_apply, hbp, hpfix]
  rw [hk.mul (mul_mem (inv_mem hg) ga) hg, hk.mul (inv_mem hg) ga, hk.inv hg, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at hc
  exact hc

/- **Nontrivial actions on as many points as there are strands.** On at least five strands, such an
action is the standard one up to a bijection, unless there are six strands and `s_0 s_1⁻¹` fixes no
point. -/
theorem standard_or_exotic {m : ℕ} (hm : 4 ≤ m) {Ω : Type} [Finite Ω] {h : Br m → Equiv.Perm Ω}
    (hh : GHom m h) (hcard : Nat.card Ω = m + 1) (hnt : ¬ ∀ g ∈ Ga m, h g = 1) :
    (∃ f : Fin (m + 1) ≃ Ω, ∀ g ∈ Ga m, ∀ j, h g (f j) = f (nuF m g j)) ∨
      (m = 5 ∧ ∀ p, h (s m 0 * (s m 1)⁻¹) p ≠ p) := by
  obtain ⟨h2, h3⟩ := sq_eq_one_aux m hm Ω (by omega) h hh
  have hpure := hh.trivial_on_pure hm h2
  have hker := (hh.trivial_or_ker hm h2).resolve_left hnt
  obtain ⟨p0⟩ : Nonempty Ω := (Nat.card_pos_iff.1 (show 0 < Nat.card Ω by omega)).1
  have hsub : ∀ {k : ℕ} (hkm : k ≤ m), ∀ g ∈ Ga k, g ∈ Pu k → h (inclTo hkm g) = 1 :=
    fun hkm g hg hg' => hpure _ (inclTo_mem_Ga hkm hg) (inclTo_mem_Pu hkm hg')
  have c5 : Nat.card (alternatingGroup (Fin (4 + 1))) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have fin : ∀ k, (_ : m = k + 1) → (∃ p, ∀ g ∈ Ga k, h (inclTo (by omega) g) p = p) →
      ∃ f : Fin (m + 1) ≃ Ω, ∀ g ∈ Ga m, ∀ j, h g (f j) = f (nuF m g j) := by
    rintro k rfl hF
    exact hh.standard_of_fixed (by omega) hpure hcard hnt hF
  rcases Nat.lt_or_ge m 7 with h7 | h7
  · have h456 : m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases h456 with rfl | rfl | rfl
    · exact Or.inl (fin 3 rfl (hh.fixed_four hpure hker hcard))
    · by_cases hF : ∃ p, ∀ g ∈ Ga 4, h (inclTo (show 4 ≤ 5 by omega) g) p = p
      · exact Or.inl (fin 4 rfl hF)
      · right
        refine ⟨rfl, fun p hp => hF ?_⟩
        have hk := hh.comp_inclTo (show 4 ≤ 5 by omega)
        obtain ⟨s', hs, ho⟩ := hk.orbit_card (by omega) (hsub _) p
        refine hk.exists_fixed le_rfl p (by omega) fun e => ?_
        rw [e, hcard, c5] at hs
        have ga : s 4 0 * (s 4 1)⁻¹ ∈ Ga 4 := s_mul_inv_mem (by omega) (by omega)
        have h8 := ho _ ga (by
          rw [map_mul, map_inv, inclTo_s _ (by omega), inclTo_s _ (by omega)]; exact hp)
        have h9 : orderOf (nuF 4 (s 4 0 * (s 4 1)⁻¹)) = 3 := by
          have e0 : nuF 4 (s 4 0) = Equiv.swap 0 1 := nuF_swap rfl rfl
          have e1 : nuF 4 (s 4 1) = Equiv.swap 1 2 := nuF_swap rfl rfl
          rw [map_mul, map_inv, e0, e1]
          exact orderOf_eq_prime (by decide) (by decide)
        rw [h9] at h8
        omega
    · left
      have hk := hh.comp_inclTo (show 4 ≤ 6 by omega)
      obtain ⟨s', hs, _⟩ := hk.orbit_card (by omega) (hsub _) p0
      have hF := hk.exists_fixed le_rfl p0 (by omega) fun e => by
        rw [e, hcard, c5] at hs; omega
      exact fin 5 rfl (hh.fixed_up (k := 4) (by omega) (by omega) hpure (by omega) (by omega) hF)
  · left
    have hF := (h3 h7).resolve_left hnt
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have h4 := hh.fixed_up (k := k) (by omega) (by omega) hpure (by omega) (by omega) hF
    exact fin (k + 2) rfl
      (hh.fixed_up (k := k + 1) (by omega) (by omega) hpure (by omega) (by omega) h4)

end GHom

end MathlibExt.GroupTheory.BraidGroup
