/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.PermInvolution
public import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The action of the differences of far generators

## Main statements

* `GHom.fix_support`: on `m + 1 ≥ 5` strands, under a homomorphism to the permutations of at most
  `2 m + 1` points, the braids of exponent sum zero fix each point that is moved by a permutation
  that commutes with their images, if all their homomorphisms to the permutations of at most `m`
  points are trivial.
* `GHom.sq_eq_one_aux`: on at least five strands, a homomorphism from the braids of exponent sum
  zero to the permutations of at most as many points as there are strands sends `s_0 s_2⁻¹` to an
  element of order at most two. If it is nontrivial and there are at least eight strands, then the
  braids on all strands but the last three fix a point.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

namespace GHom

theorem comp_inclTo {k m : ℕ} (hkm : k ≤ m) {A : Type*} [Group A] {h : Br m → A} (hh : GHom m h) :
    GHom k (fun b => h (inclTo hkm b)) :=
  ⟨fun hg hg' => by rw [map_mul, hh.mul (inclTo_mem_Ga hkm hg) (inclTo_mem_Ga hkm hg')]⟩

theorem sign_eq_one {m : ℕ} (hm : 4 ≤ m) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {h : Br m → Equiv.Perm Ω} (hh : GHom m h) {g : Br m} (hg : g ∈ Ga m) :
    Equiv.Perm.sign (h g) = 1 := by
  have hk : GHom m (fun g => Equiv.Perm.sign (h g)) :=
    ⟨fun hg hg' => by rw [hh.mul hg hg', map_mul]⟩
  exact hk.trivial_of_commute hm (fun _ _ _ _ => Commute.all _ _) g hg

/- The restriction to an invariant set of points. -/
theorem restrict {m : ℕ} {Ω : Type} {h : Br m → Equiv.Perm Ω} (hh : GHom m h) (P : Ω → Prop)
    (hP : ∀ g ∈ Ga m, ∀ p, P (h g p) ↔ P p) :
    ∃ k : Br m → Equiv.Perm {p // P p}, GHom m k ∧ ∀ g ∈ Ga m, ∀ p, (k g p : Ω) = h g p := by
  classical
  refine ⟨fun g => if hg : g ∈ Ga m then (h g).subtypePerm (hP g hg) else 1,
    ⟨fun {g g'} hg hg' => ?_⟩,
    fun g hg p => ?_⟩
  · rw [dite_eq_left hg, dite_eq_left hg', dite_eq_left (mul_mem hg hg')]
    ext p
    have e := congrArg (fun σ : Equiv.Perm Ω => σ p) (hh.mul hg hg')
    exact e
  · have e : (if hg : g ∈ Ga m then (h g).subtypePerm (hP g hg) else 1) =
        (h g).subtypePerm (hP g hg) := dite_eq_left hg
    exact congrArg (fun σ : Equiv.Perm {p // P p} => (σ p : Ω)) e

/- **Points moved by a commuting permutation are fixed.** On `m + 1 ≥ 5` strands, let all
homomorphisms from the braids of exponent sum zero to the permutations of at most `m` points be
trivial. Under a homomorphism to the permutations of at most `2 m + 1` points, these braids fix each
point moved by a permutation that commutes with their images. -/
theorem fix_support {m : ℕ} (hm : 4 ≤ m) {Ω : Type} [Finite Ω] {h : Br m → Equiv.Perm Ω}
    (hh : GHom m h)
    (hT : ∀ (Ω' : Type) [Finite Ω'], Nat.card Ω' ≤ m → ∀ k : Br m → Equiv.Perm Ω', GHom m k →
      ∀ g ∈ Ga m, k g = 1)
    {z : Equiv.Perm Ω} (hz : ∀ g ∈ Ga m, Commute (h g) z) (hcard : Nat.card Ω ≤ 2 * m + 1) :
    ∀ g ∈ Ga m, ∀ p, z p ≠ p → h g p = p := by
  classical
  have := Fintype.ofFinite Ω
  -- the action on the cycles
  have hmem : ∀ g ∈ Ga m, h g ∈ Subgroup.centralizer ({z} : Set (Equiv.Perm Ω)) := fun g hg =>
    Subgroup.mem_centralizer_singleton_iff.2 (hz g hg).eq
  let k : Br m → Equiv.Perm z.cycleFactorsFinset := fun g =>
    if hg : g ∈ Ga m then Equiv.Perm.OnCycleFactors.toPermHom z ⟨h g, hmem g hg⟩ else 1
  have hk : GHom m k := ⟨fun {g g'} hg hg' => by
    simp only [k]
    rw [dite_eq_left hg, dite_eq_left hg', dite_eq_left (mul_mem hg hg'), ← map_mul]
    congr 1
    exact Subtype.ext (hh.mul hg hg')⟩
  have hc : Nat.card z.cycleFactorsFinset ≤ m := by
    have h1 : 2 * z.cycleFactorsFinset.card ≤ Fintype.card Ω := by
      have h2 := z.sum_cycleType_le
      have h3 : 2 * z.cycleType.card ≤ z.cycleType.sum := by
        have := Multiset.card_nsmul_le_sum (s := z.cycleType) (a := 2)
          (fun n hn => Equiv.Perm.two_le_of_mem_cycleType hn)
        rwa [smul_eq_mul, mul_comm] at this
      have h4 : z.cycleType.card = z.cycleFactorsFinset.card := by
        rw [Equiv.Perm.cycleType_def, Multiset.card_map]; rfl
      omega
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [Nat.card_eq_fintype_card] at hcard
    omega
  have hk1 := hT _ hc k hk
  -- so the images commute with every cycle
  have hcyc : ∀ g ∈ Ga m, ∀ c ∈ z.cycleFactorsFinset, Commute (h g) c := by
    intro g hg c hc
    have h1 : k g = 1 := hk1 g hg
    simp only [k] at h1
    rw [dite_eq_left hg] at h1
    exact (Equiv.Perm.OnCycleFactors.mem_ker_toPermHom_iff z _).1 (MonoidHom.mem_ker.2 h1) c hc
  -- hence every image moves a point along its cycle
  have hpow : ∀ g ∈ Ga m, ∀ p, z p ≠ p → ∃ i : ℤ, h g p = (z ^ i) p := by
    intro g hg p hp
    have h1 := hcyc g hg _ (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2
      (Equiv.Perm.mem_support.2 hp))
    have h2 : z.cycleOf p (h g p) = h g (z p) := by
      have := congrArg (fun σ : Equiv.Perm Ω => σ p) h1.eq
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.cycleOf_apply_self] at this
      exact this.symm
    by_contra! h3
    have h4 : ¬ z.SameCycle p (h g p) := fun ⟨i, hi⟩ => h3 i hi.symm
    rw [Equiv.Perm.cycleOf_apply_of_not_sameCycle h4] at h2
    exact hp ((h g).injective h2).symm
  have hzp : ∀ g ∈ Ga m, ∀ p, z (h g p) = h g (z p) := fun g hg p => by
    have := congrArg (fun σ : Equiv.Perm Ω => σ p) (hz g hg).eq
    simpa using this.symm
  obtain ⟨k2, hk2, hk2'⟩ := hh.restrict (fun p => z p ≠ p) (fun g hg p => by
    rw [hzp g hg]; exact not_congr (h g).injective.eq_iff)
  have htriv := hk2.trivial_of_commute hm (fun g hg g' hg' => by
    ext p
    obtain ⟨i, hi⟩ := hpow g hg p p.2
    obtain ⟨j, hj⟩ := hpow g' hg' p p.2
    have hzi : ∀ g ∈ Ga m, ∀ (i : ℤ) p, h g ((z ^ i) p) = (z ^ i) (h g p) := fun g hg i p => by
      have := congrArg (fun σ : Equiv.Perm Ω => σ p) ((hz g hg).zpow_right i).eq
      simpa using this
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk2' g hg, hk2' g' hg', hk2' g' hg', hk2' g hg,
      hi, hj, hzi g hg, hzi g' hg', hi, hj, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      ← zpow_add, ← zpow_add, add_comm])
  intro g hg p hp
  have := hk2' g hg ⟨p, hp⟩
  rw [htriv g hg] at this
  exact this.symm

/- Two statements for the actions of the braids of exponent sum zero, on at least five strands, on
at most as many points as there are strands: `s_0 s_2⁻¹` acts by an element of order at most two,
and if the action is nontrivial and there are at least eight strands, then the braids on all strands
but the last three fix a point. -/
theorem sq_eq_one_aux : ∀ (m : ℕ), 4 ≤ m → ∀ (Ω : Type) [Finite Ω], Nat.card Ω ≤ m + 1 →
    ∀ h : Br m → Equiv.Perm Ω, GHom m h →
      h (s m 0 * (s m 2)⁻¹) * h (s m 0 * (s m 2)⁻¹) = 1 ∧
      (∀ (_ : 7 ≤ m), (∀ g ∈ Ga m, h g = 1) ∨
        ∃ p, ∀ g ∈ Ga (m - 3), h (inclTo (Nat.sub_le m 3) g) p = p) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm Ω _ hΩ h hh
    by_cases h7 : m < 7
    · exact ⟨hh.sq_eq_one_of_card_le_seven hm (by omega), fun h => by omega⟩
    classical
    have := Fintype.ofFinite Ω
    have hle : m - 3 ≤ m := Nat.sub_le m 3
    have hM := hh.comp_inclTo hle
    set z := h (s m (m - 2) * (s m (m - 2 + 1))⁻¹) with hz
    have gz : s m (m - 2) * (s m (m - 2 + 1))⁻¹ ∈ Ga m := s_mul_inv_mem (by omega) (by omega)
    have hzc : ∀ g ∈ Ga (m - 3), Commute (h (inclTo hle g)) z := fun g hg =>
      hh.commute (inclTo_mem_Ga hle hg) gz (inclTo_commute hle (fun i hi =>
        have c1 : Commute (s m i) (s m (m - 2)) := s_comm (by omega)
        have c2 : Commute (s m i) (s m (m - 2 + 1)) := s_comm (by omega)
        c1.mul_right c2.inv_right) g)
    have hfix := hM.fix_support (by omega) (fun Ω' _ hΩ' k hk =>
      hk.trivial_of_card (by omega) (ih (m - 3) (by omega) (by omega) Ω' (by omega) k hk).1 hΩ')
      hzc (by omega)
    have hcard : z.support.card ≤ 2 ∨ 3 ≤ z.support.card := by omega
    rcases hcard with hc | hc
    · -- the commuting permutation is trivial
      have hz1 : z = 1 := by
        have hs := hh.sign_eq_one hm gz
        rcases Nat.lt_or_ge z.support.card 2 with h1 | h1
        · exact Equiv.Perm.card_support_le_one.1 (by omega)
        · have h2 := Equiv.Perm.card_support_eq_two.1 (le_antisymm hc h1)
          rw [← hz, h2.sign_eq] at hs
          exact absurd hs (by decide)
      have ht := hh.trivial_of_diff hm (i := m - 2) (by omega) hz1
      refine ⟨?_, fun _ => Or.inl ht⟩
      rw [ht _ (s_mul_inv_mem (by omega) (by omega)), one_mul]
    · -- restrict to the fixed points of the commuting permutation
      have hzp : ∀ g ∈ Ga (m - 3), ∀ p, z (h (inclTo hle g) p) = h (inclTo hle g) (z p) :=
        fun g hg p => by
          have := congrArg (fun σ : Equiv.Perm Ω => σ p) (hzc g hg).eq
          simpa using this.symm
      obtain ⟨k, hk, hk'⟩ := hM.restrict (fun p => z p = p) (fun g hg p => by
        rw [hzp g hg]; exact (h (inclTo hle g)).injective.eq_iff)
      have hcF : Nat.card {p // z p = p} ≤ m - 3 + 1 := by
        have h1 : Fintype.card {p // z p = p} + z.support.card = Fintype.card Ω := by
          rw [Fintype.card_subtype, ← Finset.card_compl_add_card z.support]
          congr 2
          ext p
          simp
        rw [Nat.card_eq_fintype_card] at hΩ ⊢
        omega
      have h2 := (ih (m - 3) (by omega) (by omega) _ hcF k hk).1
      have ga : s (m - 3) 0 * (s (m - 3) 2)⁻¹ ∈ Ga (m - 3) := s_mul_inv_mem (by omega) (by omega)
      have ea : inclTo hle (s (m - 3) 0 * (s (m - 3) 2)⁻¹) = s m 0 * (s m 2)⁻¹ := by
        rw [map_mul, map_inv, inclTo_s hle (by omega), inclTo_s hle (by omega)]
      refine ⟨?_, fun _ => Or.inr ?_⟩
      · ext p
        by_cases hp : z p = p
        · have h3 := congrArg (fun σ : Equiv.Perm {p // z p = p} => (σ ⟨p, hp⟩ : Ω)) h2
          simp only [Equiv.Perm.mul_apply, hk' _ ga, ea] at h3
          exact h3
        · have h3 := hfix _ ga p hp
          rw [ea] at h3
          rw [Equiv.Perm.mul_apply, h3, h3]; rfl
      · obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < z.support.card by omega)
        exact ⟨p, fun g hg => hfix g hg p (Equiv.Perm.mem_support.1 hp)⟩

end GHom

end MathlibExt.GroupTheory.BraidGroup
