/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.Automorphism
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Homomorphisms from the braids of exponent sum zero

## Main definitions

* `nuF m`: the permutation of a braid as a permutation of `Fin (m + 1)`, which is
  `CoxeterMatrix.ArtinGroup.Braid.strand m`.

## Main statements

* `GHom.trivial_of_commute`: on at least five strands, a homomorphism from the braids of exponent
  sum zero whose values commute with each other is trivial.
* `GHom.trivial_on_pure`: on at least five strands, a homomorphism that sends `s_0 s_2⁻¹` to an
  element of order at most two kills the pure braids of exponent sum zero.
* `GHom.trivial_or_ker`: on at least five strands, such a homomorphism is trivial or kills only pure
  braids.
* `GHom.trivial_of_card`: on `m + 1` strands with `m ≥ 4`, such a homomorphism to the permutations
  of at most `m` points is trivial.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

namespace GHom

variable {m : ℕ} {A : Type*} [Group A] {h : Br m → A} (hh : GHom m h)

include hh

/- Conjugation by an arbitrary braid, corrected by a commuting braid of exponent sum one. -/
theorem exists_conj {x τ : Br m} (hx : x ∈ Ga m) (hτ : expo m τ = Multiplicative.ofAdd 1)
    (hτx : Commute τ x) (g : Br m) : ∃ g' ∈ Ga m, g * x * g⁻¹ = g' * x * g'⁻¹ ∧
      h (g * x * g⁻¹) = h g' * h x * (h g')⁻¹ := by
  obtain ⟨g', hg', _, h1⟩ := exists_adjust g hτ (S := ∅) (by simp)
  have h2 := (h1 x hτx).symm
  exact ⟨g', hg', h2, by rw [h2, hh.conj hg' hx]⟩

/- The kernel, on the braids of exponent sum zero. -/
def ker : Subgroup (Br m) where
  carrier := {g | g ∈ Ga m ∧ h g = 1}
  one_mem' := ⟨one_mem _, hh.one⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by rw [hh.mul ha.1 hb.1, ha.2, hb.2, one_mul]⟩
  inv_mem' := fun ha => ⟨inv_mem ha.1, by rw [hh.inv ha.1, ha.2, inv_one]⟩

theorem mem_ker {g : Br m} : g ∈ hh.ker ↔ g ∈ Ga m ∧ h g = 1 := Iff.rfl

end GHom

/- The shift of the generators by conjugation. -/
theorem shift_conj {m : ℕ} : ∀ {i k : ℕ}, i + k < m →
    ((tt m m)⁻¹) ^ i * s m k * (((tt m m)⁻¹) ^ i)⁻¹ = s m (k + i)
  | 0, k, _ => by simp
  | i + 1, k, h => by
    have h1 := shift_conj (i := i) (k := k) (show i + k < m by omega)
    have h2 : s m (k + i) * tt m m = tt m m * s m (k + i + 1) := tt_shift (by omega) le_rfl
    calc _ = (tt m m)⁻¹ * (((tt m m)⁻¹) ^ i * s m k * (((tt m m)⁻¹) ^ i)⁻¹) * tt m m := by
          rw [pow_succ']; group
      _ = _ := by rw [h1, mul_assoc, h2, inv_mul_cancel_left]; rfl

namespace GHom

variable {m : ℕ} {A : Type*} [Group A] {h : Br m → A} (hh : GHom m h)

include hh

/- On at least five strands, a homomorphism that kills `s_i s_{i+1}⁻¹` for one `i` is trivial. -/
theorem trivial_of_diff (hm : 4 ≤ m) {i : ℕ} (hi : i + 1 < m)
    (h1 : h (s m i * (s m (i + 1))⁻¹) = 1) : ∀ g ∈ Ga m, h g = 1 := by
  have gx : s m 0 * (s m 1)⁻¹ ∈ Ga m := s_mul_inv_mem (by omega) (by omega)
  have c03 : Commute (s m 0) (s m 3) := s_comm (by omega)
  have c13 : Commute (s m 1) (s m 3) := s_comm (by omega)
  have hτx : Commute (s m 3) (s m 0 * (s m 1)⁻¹) := c03.symm.mul_right c13.symm.inv_right
  -- all consecutive differences are conjugate
  have hall : ∀ j, j + 1 < m → ∃ g' ∈ Ga m,
      h (s m j * (s m (j + 1))⁻¹) = h g' * h (s m 0 * (s m 1)⁻¹) * (h g')⁻¹ := by
    intro j hj
    obtain ⟨g', hg', _, h2⟩ := hh.exists_conj gx (expo_s (by omega)) hτx (((tt m m)⁻¹) ^ j)
    refine ⟨g', hg', ?_⟩
    rw [← h2]
    congr 1
    have e0 := shift_conj (m := m) (i := j) (k := 0) (by omega)
    have e1 := shift_conj (m := m) (i := j) (k := 1) (by omega)
    rw [Nat.zero_add] at e0
    rw [Nat.add_comm] at e1
    rw [← e0, ← e1]; group
  have h0 : h (s m 0 * (s m 1)⁻¹) = 1 := by
    obtain ⟨g', _, h2⟩ := hall i hi
    rw [h1, eq_comm, mul_inv_eq_one, mul_eq_left] at h2
    exact h2
  have hcons : ∀ j, j + 1 < m → h (s m j * (s m (j + 1))⁻¹) = 1 := fun j hj => by
    obtain ⟨g', _, h2⟩ := hall j hj
    rw [h2, h0, mul_one, mul_inv_cancel]
  have hup : ∀ d j, j + d < m → h (s m j * (s m (j + d))⁻¹) = 1 := by
    intro d
    induction d with
    | zero => intro j _; rw [Nat.add_zero, mul_inv_cancel, hh.one]
    | succ d ih =>
      intro j hj
      have e : s m j * (s m (j + (d + 1)))⁻¹ =
          s m j * (s m (j + d))⁻¹ * (s m (j + d) * (s m (j + d + 1))⁻¹) := by
        rw [show j + (d + 1) = j + d + 1 from rfl]; group
      rw [e, hh.mul (s_mul_inv_mem (by omega) (by omega)) (s_mul_inv_mem (by omega) (by omega)),
        ih j (by omega), hcons _ (by omega), one_mul]
  have hle : Ga m ≤ hh.ker := by
    conv_lhs => rw [Ga_eq_closure hm]
    rw [Subgroup.closure_le]
    rintro _ ⟨a, b, ha, hb, _, rfl⟩
    refine ⟨s_mul_inv_mem ha hb, ?_⟩
    rcases le_total a b with hab | hab
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact hup d a hb
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have e : s m (b + d) * (s m b)⁻¹ = (s m b * (s m (b + d))⁻¹)⁻¹ := by group
      rw [e, hh.inv (s_mul_inv_mem hb ha), hup d b ha, inv_one]
  exact fun g hg => (hle hg).2

/- On at least five strands, a homomorphism whose values commute with each other is trivial, so that
the braids of exponent sum zero have no nontrivial homomorphism to an abelian group. -/
theorem trivial_of_commute (hm : 4 ≤ m)
    (hc : ∀ g ∈ Ga m, ∀ g' ∈ Ga m, Commute (h g) (h g')) : ∀ g ∈ Ga m, h g = 1 := by
  refine hh.trivial_of_diff hm (i := 0) (by omega) ?_
  have c03 : Commute (s m 0) (s m 3) := s_comm (by omega)
  have c13 : Commute (s m 1) (s m 3) := s_comm (by omega)
  have g0 : s m 0 * (s m 3)⁻¹ ∈ Ga m := s_mul_inv_mem (by omega) (by omega)
  have g1 : s m 1 * (s m 3)⁻¹ ∈ Ga m := s_mul_inv_mem (by omega) (by omega)
  obtain ⟨g', hg', _, h2⟩ := hh.exists_conj g0 (expo_s (show 3 < m by omega))
    (c03.symm.mul_right (Commute.refl _).inv_right) (s m 0 * s m 1)
  have e : s m 0 * s m 1 * (s m 0 * (s m 3)⁻¹) * (s m 0 * s m 1)⁻¹ = s m 1 * (s m 3)⁻¹ := by
    have h3 := braid_conj (s_braid (m := m) (k := 0) (by omega))
    have h4 : Commute (s m 0 * s m 1) (s m 3)⁻¹ := (c03.mul_left c13).inv_right
    calc _ = s m 0 * s m 1 * s m 0 * ((s m 3)⁻¹ * (s m 0 * s m 1)⁻¹) := by group
      _ = s m 0 * s m 1 * s m 0 * ((s m 0 * s m 1)⁻¹ * (s m 3)⁻¹) := by rw [h4.symm.inv_right.eq]
      _ = _ := by rw [← mul_assoc]; exact congrArg (· * (s m 3)⁻¹) h3
  rw [e, (hc g' hg' _ g0).eq, mul_inv_cancel_right] at h2
  have e2 : s m 0 * (s m (0 + 1))⁻¹ = s m 0 * (s m 3)⁻¹ * (s m 1 * (s m 3)⁻¹)⁻¹ := by group
  rw [e2, hh.mul g0 (inv_mem g1), hh.inv g1, h2, mul_inv_cancel]

end GHom

/-! ### The pure braids of exponent sum zero -/

namespace GHom

variable {m : ℕ} {A : Type*} [Group A] {h : Br m → A} (hh : GHom m h)

include hh

/- On at least five strands, if the image of `s_0 s_2⁻¹` has order at most two, all pure braids of
exponent sum zero are killed. -/
theorem trivial_on_pure (hm : 4 ≤ m)
    (h2 : h (s m 0 * (s m 2)⁻¹) * h (s m 0 * (s m 2)⁻¹) = 1) :
    ∀ g ∈ Ga m, g ∈ Pu m → h g = 1 := by
  have c02 : Commute (s m 0) (s m 2) := s_comm (by omega)
  have gd : s m 0 * (s m 2)⁻¹ ∈ Ga m := s_mul_inv_mem (by omega) (by omega)
  set x := s m 0 * (s m 2)⁻¹ * (s m 0 * (s m 2)⁻¹) with hx
  have gx : x ∈ Ga m := mul_mem gd gd
  have hx1 : h x = 1 := by rw [hx, hh.mul gd gd, h2]
  have c0d : Commute (s m 0) (s m 0 * (s m 2)⁻¹) := (Commute.refl _).mul_right c02.inv_right
  set N := Subgroup.normalClosure ({x} : Set (Br m)) with hN
  have hNn : N.Normal := Subgroup.normalClosure_normal
  -- the normal closure is in the kernel
  have hNk : N ≤ hh.ker := by
    rw [hN, Subgroup.normalClosure, Subgroup.closure_le]
    intro y hy
    obtain ⟨_, rfl, hy⟩ := Group.mem_conjugatesOfSet_iff.1 hy
    obtain ⟨g, rfl⟩ := isConj_iff.1 hy
    refine ⟨(conj_mem_Ga g).2 gx, ?_⟩
    obtain ⟨g', _, _, h3⟩ := hh.exists_conj gx (expo_s (show 0 < m by omega)) (c0d.mul_right c0d) g
    rw [h3, hx1, mul_one, mul_inv_cancel]
  -- the square of a generator is central modulo the normal closure
  let q := QuotientGroup.mk' N
  have hq : ∀ {y}, q y = 1 ↔ y ∈ N := fun {y} => QuotientGroup.eq_one_iff y
  have hz : q (s m 0 * s m 0) = q (s m 2 * s m 2) := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, hq]
    have e : s m 0 * s m 0 * (s m 2 * s m 2)⁻¹ = x := by
      rw [hx, mul_inv_rev]
      calc _ = s m 0 * (s m 0 * (s m 2)⁻¹) * (s m 2)⁻¹ := by group
        _ = s m 0 * ((s m 2)⁻¹ * s m 0) * (s m 2)⁻¹ := by rw [c02.inv_right.eq]
        _ = _ := by group
    rw [e]; exact Subgroup.subset_normalClosure rfl
  have hz3 : q (s m 3 * s m 3) = q (s m 2 * s m 2) := by
    have e : s m 3 * s m 3 = (s m 2 * s m 3) * (s m 2 * s m 2) * (s m 2 * s m 3)⁻¹ := by
      have h3 := braid_conj (s_braid (m := m) (k := 2) (by omega))
      calc s m 3 * s m 3 = (s m 2 * s m 3 * s m 2 * (s m 2 * s m 3)⁻¹) *
            (s m 2 * s m 3 * s m 2 * (s m 2 * s m 3)⁻¹) := by rw [h3]
        _ = _ := by group
    have c1 : Commute (q (s m 2)) (q (s m 2 * s m 2)) :=
      ((Commute.refl (s m 2)).mul_right (Commute.refl _)).map q
    have c2 : Commute (q (s m 3)) (q (s m 2 * s m 2)) := by
      rw [← hz]
      have c03 : Commute (s m 3) (s m 0) := (s_comm (by omega)).symm
      exact (c03.mul_right c03).map q
    rw [e, map_mul, map_mul, map_inv, map_mul, (c1.mul_left c2).eq, mul_inv_cancel_right]
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = q (s m 2 * s m 2) := ⟨_, rfl⟩
  rw [← hζ] at hz hz3
  have hcs : ∀ k < m, Commute ζ (q (s m k)) := by
    intro k _
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rw [← hz3]
      have : Commute (s m 3) (s m k) := (s_comm (by omega)).symm
      exact (this.mul_left this).map q
    · rw [← hz]
      have : Commute (s m 0) (s m k) := s_comm (by omega)
      exact (this.mul_left this).map q
  have hcen : ∀ g, Commute ζ (q g) := by
    intro g
    induction g using induction_left with
    | one => rw [map_one q]; exact Commute.one_right _
    | mul k hk g ih => rw [map_mul q]; exact (hcs k hk).mul_right ih
    | inv k hk g ih => rw [map_mul q, map_inv q]; exact (hcs k hk).inv_right.mul_right ih
  -- so a pure braid is a power of that square modulo the normal closure
  let P : Subgroup (Br m) := (Subgroup.zpowers ζ).comap q
  have hPn : P.Normal := ⟨fun a ha g => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 ha)
    refine Subgroup.mem_comap.2 (Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩)
    rw [map_mul q, map_mul q, map_inv q, ← hk, ← ((hcen g).zpow_left k).eq, mul_inv_cancel_right]⟩
  have hPu : Pu m ≤ P := by
    refine Pu_subset_of_normal P hPn fun k hk => ?_
    obtain ⟨g, hg⟩ := exists_conj_s hk
    obtain ⟨g2, hg2⟩ := exists_conj_s (show 2 < m by omega)
    have e : s m k * s m k = (g * g2⁻¹) * (s m 2 * s m 2) * (g * g2⁻¹)⁻¹ := by
      rw [← hg, ← hg2]; group
    refine Subgroup.mem_comap.2 (Subgroup.mem_zpowers_iff.2 ⟨1, ?_⟩)
    rw [zpow_one, e, map_mul q (_ * _) (_)⁻¹, map_mul q _ (s m 2 * s m 2), map_inv q, ← hζ,
      ← (hcen (g * g2⁻¹)).eq, mul_inv_cancel_right]
  intro g hg hgP
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 (hPu hgP))
  have h3 : g * ((s m 2 * s m 2) ^ k)⁻¹ ∈ N := by
    rw [← hq, map_mul q, map_inv q, map_zpow q, ← hζ, hk, mul_inv_cancel]
  have h4 := mem_Ga.1 (hNk h3).1
  rw [map_mul, mem_Ga.1 hg, one_mul, map_inv, inv_eq_one, map_zpow, expo_s_sq (by omega),
    ← ofAdd_zsmul] at h4
  have h5 : k * 2 = 0 := Multiplicative.ofAdd.injective h4
  have h6 : k = 0 := by omega
  rw [h6, zpow_zero, inv_one, mul_one] at h3
  exact (hNk h3).2

end GHom

/-! ### The permutations of finitely many positions -/

/- The permutation of a braid, on the finite set of its positions. -/
noncomputable abbrev nuF (m : ℕ) : Br m →* Equiv.Perm (Fin (m + 1)) :=
  CoxeterMatrix.ArtinGroup.Braid.strand m

theorem nuF_val {m : ℕ} (g : Br m) (j : Fin (m + 1)) : (nuF m g j : ℕ) = nu m g j := by
  rw [nu_eq_strand]
  exact (Equiv.Perm.viaEmbedding_apply _ Fin.valEmbedding j).symm

/-- The permutation of a generator, by `CoxeterMatrix.ArtinGroup.Braid.strand_of`. -/
theorem nuF_s {m k : ℕ} (hk : k < m) :
    nuF m (s m k) = Equiv.swap (⟨k, hk⟩ : Fin m).castSucc (⟨k, hk⟩ : Fin m).succ := by
  rw [s_of_lt hk, CoxeterMatrix.ArtinGroup.Braid.strand_of]

/- The permutation of a generator, with the two positions given by their values. -/
theorem nuF_swap {m k : ℕ} {i j : Fin (m + 1)} (hi : (i : ℕ) = k) (hj : (j : ℕ) = k + 1) :
    nuF m (s m k) = Equiv.swap i j := by
  have hk : k < m := by omega
  rw [nuF_s hk]
  congr 1 <;> exact Fin.ext (by simp [hi, hj])

theorem nuF_eq_one {m : ℕ} {g : Br m} : nuF m g = 1 ↔ g ∈ Pu m := by
  rw [mem_Pu, nu_eq_strand, MonoidHom.comp_apply,
    map_eq_one_iff _ (Equiv.Perm.viaEmbeddingHom_injective _)]

theorem nuF_surjective (m : ℕ) : Function.Surjective (nuF m) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← Subgroup.closure_eq_top_of_mclosure_eq_top
    (Equiv.Perm.mclosure_swap_castSucc_succ m), Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨s m i, nuF_s i.2⟩

theorem sign_nuF {m : ℕ} (g : Br m) :
    Equiv.Perm.sign (nuF m g) = (-1 : ℤˣ) ^ (expo m g).toAdd := by
  let f : Multiplicative ℤ →* ℤˣ :=
    { toFun := fun x => (-1 : ℤˣ) ^ x.toAdd
      map_one' := rfl
      map_mul' := fun x y => by rw [toAdd_mul, zpow_add] }
  have : (Equiv.Perm.sign.comp (nuF m)) = f.comp (expo m) := hom_ext fun k hk => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, nuF_s hk, expo_s hk,
      Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne]
    rfl
  exact DFunLike.congr_fun this g

theorem nuF_mem_alternating {m : ℕ} {g : Br m} (hg : g ∈ Ga m) :
    nuF m g ∈ alternatingGroup (Fin (m + 1)) := by
  rw [Equiv.Perm.mem_alternatingGroup, sign_nuF, mem_Ga.1 hg]; rfl

theorem exists_nuF {m : ℕ} (hm : 0 < m) {σ : Equiv.Perm (Fin (m + 1))}
    (hσ : σ ∈ alternatingGroup (Fin (m + 1))) : ∃ g ∈ Ga m, nuF m g = σ := by
  obtain ⟨g, rfl⟩ := nuF_surjective m σ
  rw [Equiv.Perm.mem_alternatingGroup, sign_nuF] at hσ
  have h1 : Even (expo m g).toAdd := by
    by_contra h
    rw [Int.not_even_iff_odd] at h
    rw [h.neg_one_zpow] at hσ
    exact absurd hσ (by decide)
  obtain ⟨k, hk⟩ := h1
  refine ⟨g * (s m 0 * s m 0) ^ (-k), ?_, ?_⟩
  · have h2 : expo m g = Multiplicative.ofAdd (k + k) := by rw [← hk]; rfl
    rw [mem_Ga, map_mul, map_zpow, expo_s_sq hm, h2, ← ofAdd_zsmul, ← ofAdd_add]
    simp only [smul_eq_mul]
    rw [show k + k + -k * 2 = 0 by ring]; rfl
  · rw [map_mul, map_zpow, nuF_eq_one.2 (s_sq_mem m 0), one_zpow, mul_one]

namespace GHom

variable {m : ℕ} {A : Type*} [Group A] {h : Br m → A} (hh : GHom m h)

include hh

/- On at least five strands, if the image of `s_0 s_2⁻¹` has order at most two, the homomorphism is
trivial or its kernel consists of pure braids. -/
theorem trivial_or_ker (hm : 4 ≤ m)
    (h2 : h (s m 0 * (s m 2)⁻¹) * h (s m 0 * (s m 2)⁻¹) = 1) :
    (∀ g ∈ Ga m, h g = 1) ∨ ∀ g ∈ Ga m, h g = 1 → g ∈ Pu m := by
  have hpure := hh.trivial_on_pure hm h2
  have hsimple : IsSimpleGroup (alternatingGroup (Fin (m + 1))) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
  let K : Subgroup (alternatingGroup (Fin (m + 1))) := (hh.ker.map (nuF m)).subgroupOf _
  have hKn : K.Normal := ⟨fun a ha g => by
    obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 ha)
    obtain ⟨y, hy, hyg⟩ := exists_nuF (by omega) g.2
    refine Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2
      ⟨y * x * y⁻¹, ⟨(conj_mem_Ga y).2 hx.1, ?_⟩, ?_⟩)
    · rw [hh.conj hy hx.1, hx.2, mul_one, mul_inv_cancel]
    · rw [map_mul, map_mul, map_inv, hxa, hyg]; rfl⟩
  rcases hsimple.eq_bot_or_eq_top_of_normal K with hK | hK
  · right
    intro g hg h1
    have h3 : (⟨nuF m g, nuF_mem_alternating hg⟩ : alternatingGroup (Fin (m + 1))) ∈ K :=
      Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨g, ⟨hg, h1⟩, rfl⟩)
    rw [hK, Subgroup.mem_bot] at h3
    exact nuF_eq_one.1 (congrArg Subtype.val h3)
  · left
    intro g hg
    have h3 : (⟨nuF m g, nuF_mem_alternating hg⟩ : alternatingGroup (Fin (m + 1))) ∈ K := by
      rw [hK]; trivial
    obtain ⟨x, hx, hxg⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 h3)
    have h4 : x⁻¹ * g ∈ Pu m := nuF_eq_one.1 (by rw [map_mul, map_inv, hxg, inv_mul_cancel])
    have h5 := hpure _ (mul_mem (inv_mem hx.1) hg) h4
    rw [hh.mul (inv_mem hx.1) hg, hh.inv hx.1, hx.2, inv_one, one_mul] at h5
    exact h5

end GHom

/- On at least five strands, if the image of `s_0 s_2⁻¹` has order at most two, a homomorphism to a
symmetric group on fewer points than there are strands is trivial. -/
theorem GHom.trivial_of_card {m : ℕ} {Ω : Type*} [Finite Ω] {h : Br m → Equiv.Perm Ω}
    (hh : GHom m h)
    (hm : 4 ≤ m) (h2 : h (s m 0 * (s m 2)⁻¹) * h (s m 0 * (s m 2)⁻¹) = 1) (hΩ : Nat.card Ω ≤ m) :
    ∀ g ∈ Ga m, h g = 1 := by
  refine (hh.trivial_or_ker hm h2).resolve_right fun hk => ?_
  choose γ hγ hγσ using fun σ : alternatingGroup (Fin (m + 1)) => exists_nuF (by omega) σ.2
  have hinj : Function.Injective fun σ => h (γ σ) := by
    intro σ τ e
    have h3 : h (γ σ * (γ τ)⁻¹) = 1 := by
      have e' : h (γ σ) = h (γ τ) := e
      rw [hh.mul (hγ σ) (inv_mem (hγ τ)), hh.inv (hγ τ), e', mul_inv_cancel]
    have h4 := nuF_eq_one.2 (hk _ (mul_mem (hγ σ) (inv_mem (hγ τ))) h3)
    rw [map_mul, map_inv, hγσ, hγσ, mul_inv_eq_one] at h4
    exact Subtype.ext h4
  have h5 := Nat.card_le_card_of_injective _ hinj
  have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  rw [Nat.card_perm, nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin] at h5
  have h6 : (Nat.card Ω).factorial ≤ m.factorial := Nat.factorial_le hΩ
  have h7 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have h8 := Nat.factorial_pos m
  have h9 : 5 * m.factorial ≤ (m + 1).factorial := by
    rw [h7]; exact Nat.mul_le_mul_right _ (by omega)
  omega

end MathlibExt.GroupTheory.BraidGroup
