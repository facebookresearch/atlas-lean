/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.PermGeneral
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Ring

/-!
# Actions with a point fixed by the braids on all strands but the last one

## Main statements

The actions considered here are actions of the braids of exponent sum zero, on at least five
strands, that kill the pure braids.

* `GHom.fixed_succ`: if the braids on all strands but the last one fix a point, then all braids fix
  a common point, provided that the number of points is larger than the number `n` of strands and
  smaller than `2 n`.
* `GHom.standard_of_fixed`: a nontrivial action on as many points as there are strands, for which
  the braids on all strands but the last one fix a point, is the action on the strands up to a
  bijection.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

/-! ### Braids that keep the last strand in place -/

theorem even_expo_of_pure {m : ℕ} {g : Br m} (hg : g ∈ Pu m) : Even (expo m g).toAdd := by
  have h := sign_nuF g
  rw [nuF_eq_one.2 hg, map_one] at h
  by_contra h1
  rw [Int.not_even_iff_odd] at h1
  rw [h1.neg_one_zpow] at h
  exact absurd h (by decide)

/- A braid of exponent sum zero that keeps the last strand in place has the same permutation as a
braid of exponent sum zero on the other strands. -/
theorem exists_lift_last {k : ℕ} (hk : 0 < k) {g : Br (k + 1)} (hg : g ∈ Ga (k + 1))
    (hl : nu (k + 1) g (k + 1) = k + 1) :
    ∃ g' ∈ Ga k, nu (k + 1) (inclTo (Nat.le_succ k) g') = nu (k + 1) g := by
  have hle := Nat.le_succ k
  have hl' : (nu (k + 1) g)⁻¹ (k + 1) = k + 1 := by
    rw [Equiv.Perm.inv_eq_iff_eq, hl]
  have h1 : nu k (del k (k + 1) g) = nu (k + 1) g := by
    ext x
    rcases Nat.lt_trichotomy x (k + 1) with h | rfl | h
    · have h2 := nu_skip_del g (k + 1) le_rfl x
      have h3 : nu k (del k (k + 1) g) x ≤ k := (nu_le _).2 (by omega)
      rw [hl', skip, ite_eq_left h, skip, ite_eq_left (by omega)] at h2
      exact h2.symm
    · rw [hl, nu_out _ (by omega)]
    · rw [nu_out _ (by omega), nu_out _ h]
  have h2 : (inclTo hle (del k (k + 1) g))⁻¹ * g ∈ Pu (k + 1) := by
    rw [mem_Pu, map_mul, map_inv, nu_inclTo, h1, inv_mul_cancel]
  have h3 := even_expo_of_pure h2
  rw [map_mul, map_inv, mem_Ga.1 hg, mul_one, toAdd_inv, even_neg, expo_inclTo] at h3
  obtain ⟨t, ht⟩ := h3
  refine ⟨del k (k + 1) g * (s k 0 * s k 0) ^ (-t), ?_, ?_⟩
  · have h4 : expo k (del k (k + 1) g) = Multiplicative.ofAdd (t + t) := by rw [← ht]; rfl
    rw [mem_Ga, map_mul, map_zpow, expo_s_sq hk, h4, ← ofAdd_zsmul, ← ofAdd_add]
    simp only [smul_eq_mul]
    rw [show t + t + -t * 2 = 0 by ring]; rfl
  · rw [nu_inclTo, map_mul, h1, map_zpow, mem_Pu.1 (s_sq_mem k 0), one_zpow, mul_one]

/- On at least three strands, some braid of exponent sum zero moves the last strand to a given
position. -/
theorem exists_last {k i : ℕ} (hk : 2 ≤ k) (hi : i ≤ k) : ∃ g ∈ Ga k, nu k g k = i := by
  refine ⟨tt k i * (tt k k)⁻¹ * s k 0 ^ (-(expo k (tt k i * (tt k k)⁻¹)).toAdd),
    adjust_mem (expo_s (by omega)) _, ?_⟩
  have h1 : ∀ a : ℤ, (nu k (s k 0) ^ a) k = k := fun a => by
    have h2 : nu k (s k 0) ∈ MulAction.stabilizer (Equiv.Perm ℕ) k := by
      rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, nu_s (by omega),
        swap_ne (by omega) (by omega)]
    exact MulAction.mem_stabilizer_iff.1 (zpow_mem h2 a)
  rw [map_mul, map_mul, map_inv, map_zpow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1,
    nu_tt_inv le_rfl, nu_tt hi]

namespace GHom

/-! ### Fixed points of the braids on the first strands -/

section Fixed

variable {m : ℕ} {Ω : Type} {h : Br m → Equiv.Perm Ω}

/- If an action kills the pure braids and the braids on all strands but the last one fix a point,
then the image of this point under a braid only depends on the position to which the braid moves the
last strand. -/
theorem exists_orbit_map {k : ℕ} (hk : 1 ≤ k) {h : Br (k + 1) → Equiv.Perm Ω} (hh : GHom (k + 1) h)
    (hpure : ∀ g ∈ Ga (k + 1), g ∈ Pu (k + 1) → h g = 1) {p : Ω}
    (hp : ∀ g ∈ Ga k, h (inclTo (Nat.le_succ k) g) p = p) :
    ∃ f : Fin (k + 2) → Ω, ∀ g ∈ Ga (k + 1), ∀ j : Fin (k + 2), (j : ℕ) = nu (k + 1) g (k + 1) →
      h g p = f j := by
  have hle := Nat.le_succ k
  -- braids that keep the last strand fix the point
  have hstab : ∀ g ∈ Ga (k + 1), nu (k + 1) g (k + 1) = k + 1 → h g p = p := by
    intro g hg hl
    obtain ⟨g', hg', h1⟩ := exists_lift_last (by omega) hg hl
    have hi := inclTo_mem_Ga hle hg'
    have h2 : (inclTo hle g')⁻¹ * g ∈ Pu (k + 1) := by
      rw [mem_Pu, map_mul, map_inv, h1, inv_mul_cancel]
    have h3 := hpure _ (mul_mem (inv_mem hi) hg) h2
    rw [hh.mul (inv_mem hi) hg, hh.inv hi, inv_mul_eq_one] at h3
    rw [← h3]; exact hp g' hg'
  choose γ hγ hγ' using fun j : Fin (k + 2) =>
    exists_last (k := k + 1) (i := j) (by omega) (Nat.le_of_lt_succ j.2)
  refine ⟨fun j => h (γ j) p, fun g hg j hj => ?_⟩
  have h1 := hstab _ (mul_mem (inv_mem (hγ j)) hg) (by
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← hj, Equiv.Perm.inv_eq_iff_eq, hγ' j])
  rw [hh.mul (inv_mem (hγ j)) hg, hh.inv (hγ j), Equiv.Perm.mul_apply,
    Equiv.Perm.inv_eq_iff_eq] at h1
  exact h1

end Fixed

/- On at least five strands, an invariant set with fewer points than there are strands consists of
fixed points. -/
theorem fixed_of_card {k : ℕ} (hk : 4 ≤ k) {Ω : Type} [Finite Ω] {h : Br k → Equiv.Perm Ω}
    (hh : GHom k h) (P : Ω → Prop) (hP : ∀ g ∈ Ga k, ∀ p, P (h g p) ↔ P p)
    (hcard : Nat.card {p // P p} ≤ k) : ∀ g ∈ Ga k, ∀ p, P p → h g p = p := by
  obtain ⟨κ, hκ, hκ'⟩ := hh.restrict P hP
  have h1 := hκ.trivial_of_card hk (sq_eq_one_aux k hk _ (by omega) κ hκ).1 hcard
  intro g hg p hp
  have h2 := hκ' g hg ⟨p, hp⟩
  rw [h1 g hg] at h2
  exact h2.symm

/- On `k + 2 ≥ 5` strands, let an action on at least `k + 3` and at most `2 k + 3` points kill the
pure braids. If the braids on all strands but the last one fix a point, then all braids fix a common
point. -/
theorem fixed_succ {k : ℕ} (hk : 3 ≤ k) {Ω : Type} [Finite Ω] {h : Br (k + 1) → Equiv.Perm Ω}
    (hh : GHom (k + 1) h) (hpure : ∀ g ∈ Ga (k + 1), g ∈ Pu (k + 1) → h g = 1)
    (h1 : k + 3 ≤ Nat.card Ω) (h2 : Nat.card Ω ≤ 2 * k + 3)
    (hF : ∃ p, ∀ g ∈ Ga k, h (inclTo (Nat.le_succ k) g) p = p) :
    ∃ p, ∀ g ∈ Ga (k + 1), h g p = p := by
  classical
  have := Fintype.ofFinite Ω
  obtain ⟨p, hp⟩ := hF
  obtain ⟨f, hf⟩ := hh.exists_orbit_map (by omega) hpure hp
  let O : Ω → Prop := fun q => ∃ g ∈ Ga (k + 1), h g p = q
  have hO : ∀ g ∈ Ga (k + 1), ∀ q, O (h g q) ↔ O q := by
    intro g hg q
    constructor
    · rintro ⟨g', hg', h3⟩
      refine ⟨g⁻¹ * g', mul_mem (inv_mem hg) hg', ?_⟩
      rw [hh.mul (inv_mem hg) hg', hh.inv hg, Equiv.Perm.mul_apply, h3]; simp
    · rintro ⟨g', hg', rfl⟩
      exact ⟨g * g', mul_mem hg hg', by rw [hh.mul hg hg']; rfl⟩
  have hO' : ∀ g ∈ Ga (k + 1), ∀ q, ¬ O (h g q) ↔ ¬ O q := fun g hg q => not_congr (hO g hg q)
  have hpO : O p := ⟨1, one_mem _, by rw [hh.one]; rfl⟩
  -- the orbit has at most `k + 2` points
  have hcO : Nat.card {q // O q} ≤ k + 2 := by
    have h3 : Function.Surjective (fun j : {j : Fin (k + 2) // O (f j)} =>
        (⟨f j, j.2⟩ : {q // O q})) := by
      rintro ⟨q, g, hg, rfl⟩
      have h4 : nu (k + 1) g (k + 1) < k + 2 := Nat.lt_succ_of_le ((nu_le g).2 le_rfl)
      have h5 := hf g hg ⟨_, h4⟩ rfl
      exact ⟨⟨⟨_, h4⟩, by rw [← h5]; exact ⟨g, hg, rfl⟩⟩, Subtype.ext h5.symm⟩
    refine (Nat.card_le_card_of_surjective _ h3).trans ?_
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
  have hsum : Nat.card {q // O q} + Nat.card {q // ¬ O q} = Nat.card Ω := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le O
    omega
  by_cases h3 : Nat.card {q // O q} ≤ k + 1
  · exact ⟨p, fun g hg => hh.fixed_of_card (by omega) O hO h3 g hg p hpO⟩
  · have h4 : 0 < Nat.card {q // ¬ O q} := by omega
    obtain ⟨q, hq⟩ := (Nat.card_pos_iff.1 h4).1
    exact ⟨q, fun g hg => hh.fixed_of_card (by omega) (fun q => ¬ O q) hO' (by omega) g hg q hq⟩

/- On at least five strands, a nontrivial action that kills the pure braids, on as many points as
there are strands, for which the braids on all strands but the last one fix a point, is the standard
one up to a bijection. -/
theorem standard_of_fixed {k : ℕ} (hk : 3 ≤ k) {Ω : Type} [Finite Ω] {h : Br (k + 1) → Equiv.Perm Ω}
    (hh : GHom (k + 1) h) (hpure : ∀ g ∈ Ga (k + 1), g ∈ Pu (k + 1) → h g = 1)
    (hcard : Nat.card Ω = k + 2) (hnt : ¬ ∀ g ∈ Ga (k + 1), h g = 1)
    (hF : ∃ p, ∀ g ∈ Ga k, h (inclTo (Nat.le_succ k) g) p = p) :
    ∃ f : Fin (k + 2) ≃ Ω, ∀ g ∈ Ga (k + 1), ∀ j, h g (f j) = f (nuF (k + 1) g j) := by
  classical
  have := Fintype.ofFinite Ω
  obtain ⟨p, hp⟩ := hF
  obtain ⟨f, hf⟩ := hh.exists_orbit_map (by omega) hpure hp
  have hequiv : ∀ g ∈ Ga (k + 1), ∀ j, h g (f j) = f (nuF (k + 1) g j) := by
    intro g hg j
    obtain ⟨γ, hγ, hγ'⟩ := exists_last (k := k + 1) (i := j) (by omega) (Nat.le_of_lt_succ j.2)
    rw [← hf γ hγ j hγ'.symm, ← Equiv.Perm.mul_apply, ← hh.mul hg hγ]
    refine hf _ (mul_mem hg hγ) _ ?_
    rw [nuF_val, map_mul, Equiv.Perm.mul_apply, hγ']
  have hpr : ∃ j, f j = p := by
    have h4 : nu (k + 1) (1 : Br (k + 1)) (k + 1) < k + 2 := Nat.lt_succ_of_le ((nu_le _).2 le_rfl)
    exact ⟨⟨_, h4⟩, by rw [← hf 1 (one_mem _) ⟨_, h4⟩ rfl, hh.one]; rfl⟩
  let O : Ω → Prop := fun q => ∃ j, f j = q
  have hO : ∀ g ∈ Ga (k + 1), ∀ q, O (h g q) ↔ O q := by
    intro g hg q
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨nuF (k + 1) g⁻¹ j, ?_⟩
      rw [← hequiv _ (inv_mem hg), hj, hh.inv hg]; simp
    · rintro ⟨j, rfl⟩
      exact ⟨_, (hequiv g hg j).symm⟩
  have hsurj : Function.Surjective f := by
    by_contra hns
    have hex : ∃ q, ¬ O q := by
      by_contra! h; exact hns h
    obtain ⟨q, hq⟩ := hex
    have h1 : Nat.card {q // O q} ≤ k + 1 := by
      rw [Nat.card_eq_fintype_card] at hcard ⊢
      have := Fintype.card_subtype_lt (p := O) hq
      omega
    have h2 : Nat.card {q // ¬ O q} ≤ k + 1 := by
      rw [Nat.card_eq_fintype_card] at hcard ⊢
      have := Fintype.card_subtype_lt (p := fun q => ¬ O q) (x := p) (not_not.2 hpr)
      omega
    refine hnt fun g hg => ?_
    ext x
    by_cases hx : O x
    · exact hh.fixed_of_card (by omega) O hO h1 g hg x hx
    · exact hh.fixed_of_card (by omega) (fun q => ¬ O q) (fun g hg q => not_congr (hO g hg q)) h2 g
        hg x hx
  have hbij : Function.Bijective f := hsurj.bijective_of_nat_card_le (by
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin])
  exact ⟨Equiv.ofBijective f hbij, hequiv⟩

end GHom

end MathlibExt.GroupTheory.BraidGroup
