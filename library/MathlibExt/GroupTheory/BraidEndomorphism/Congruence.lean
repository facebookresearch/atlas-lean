/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidEndomorphism.IntegralRepresentation
public import MathlibExt.GroupTheory.BraidEndomorphism.FiniteImages
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NoncommRing

/-!
# Congruence quotients and cyclic images

Successive squarings move a pure braid deeper into the congruence filtration.
The resulting finite images separate braids. In each image, generator differences
that are pure must disappear by descent along the derived series.
-/

namespace CoxeterMatrix.ArtinGroup.Braid

open Matrix Subgroup

section Congruence

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

private theorem power_mem {I : Ideal R} (htwo : (2 : R) ∈ I) {A : Matrix ι ι R}
    (hA : ∀ i j, (A - 1) i j ∈ I) (k : ℕ) :
    ∀ i j, (A ^ (2 ^ k : ℕ) - 1 : Matrix ι ι R) i j ∈ I ^ (k + 1) := by
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    rw [pow_succ 2, pow_mul]
    let D := A ^ (2 ^ k : ℕ)
    have hD : ∀ i j, (D - 1) i j ∈ I := by
      have hle : I ^ (k + 1) ≤ I := by
        simpa only [pow_one] using (Ideal.pow_le_pow_right (I := I) (by omega : 1 ≤ k + 1))
      exact fun i j => hle (ih i j)
    have he : D ^ 2 - 1 = (D - 1) * (D - 1) + (2 : R) • (D - 1) := by
      rw [two_smul]; noncomm_ring
    intro i j
    change (D ^ 2 - 1 : Matrix ι ι R) i j ∈ I ^ (k + 1 + 1)
    rw [he, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ' I (k + 1), Matrix.mul_apply]
    exact Ideal.add_mem _ (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (hD i l) (ih l j))
      (Ideal.mul_mem_mul htwo (ih i j))

private theorem congruence {G : Type} [Group G] (N : Subgroup G) (ρ : G →* GeneralLinearGroup ι R)
    (hρ : Function.Injective ρ) (I : Ideal R) (htwo : (2 : R) ∈ I)
    (hfin : ∀ k : ℕ, Finite (R ⧸ I ^ k)) (hsep : (⨅ k : ℕ, I ^ k) = ⊥)
    (hp : ∀ x ∈ N, ∀ i j, ((ρ x).val - 1) i j ∈ I) (p : G) (hne : p ≠ 1) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (f : G →* F),
      IsPGroup 2 (f.comp N.subtype).range ∧ f p ≠ 1 := by
  have h : ∃ k : ℕ, ∃ i j, ((ρ p).val - 1) i j ∉ I ^ k := by
    by_contra! h
    apply hne
    apply hρ
    rw [map_one]
    apply Units.ext
    apply sub_eq_zero.mp
    ext i j
    have e := Ideal.mem_iInf.mpr (fun k => h k i j)
    rwa [hsep, Ideal.mem_bot] at e
  obtain ⟨k, i, j, hij⟩ := h
  let q := Ideal.Quotient.mk (I ^ k)
  let f := (GeneralLinearGroup.map q).comp ρ
  have : Finite (R ⧸ I ^ k) := hfin k
  refine ⟨GeneralLinearGroup ι (R ⧸ I ^ k), inferInstance, inferInstance, f, ?_, ?_⟩
  · rintro ⟨_, x, rfl⟩
    refine ⟨k, Subtype.ext ?_⟩
    change (f x.val) ^ (2 ^ k : ℕ) = 1
    rw [← map_pow, MonoidHom.comp_apply, map_pow]
    apply Units.ext
    change q.mapMatrix ((ρ x.val) ^ (2 ^ k : ℕ)).val = 1
    rw [Units.val_pow_eq_pow_val, ← map_one q.mapMatrix]
    ext a b
    exact Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (Nat.le_succ k)
      (power_mem htwo (hp _ x.property) k a b))
  · intro he
    have hm : q.mapMatrix (ρ p).val = 1 := congrArg Units.val he
    rw [← map_one q.mapMatrix] at hm
    exact hij (Ideal.Quotient.eq.mp (congrFun (congrFun hm i) j))

end Congruence

variable {n : ℕ}
local notation "B" => ArtinGroup (CoxeterMatrix.A n)
local notation "σ" => ArtinGroup.of (CoxeterMatrix.A n)
local notation "P" => (MonoidHom.ker (strand n))

/-- For `n > 0`, every nonidentity braid on `n + 1` strands survives in a finite
group image in which the image of the pure subgroup is a 2-group. -/
public theorem separate (hn : 0 < n) (p : B) (h : p ≠ 1) :
    ∃ (F : Type) (_ : Group F) (_ : Finite F) (f : B →* F),
      IsPGroup 2 (f.comp (P).subtype).range ∧ f p ≠ 1 := by
  obtain ⟨R, _, I, ρ, hρ, ht, hf, hs, hp⟩ := integral_representation hn
  exact congruence P ρ hρ I ht hf hs hp p h

private theorem step {G : Type} [Group G] {a : Fin n → G} (ha : Chain a) (hn : 4 ≤ n)
    (N : Subgroup G) [N.Normal] (h : ∀ i j, a i * (a j)⁻¹ ∈ N) :
    ∀ i j, a i * (a j)⁻¹ ∈ ⁅N, N⁆ := by
  let q := QuotientGroup.mk' ⁅N, N⁆
  have hc := ha.map q
  have hm (i j k : Fin n) : Commute (q (a i) * (q (a j))⁻¹) (q (a j) * (q (a k))⁻¹) := by
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← commutatorElement_eq_one_iff_commute,
      ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator (h i j) (h j k))
  have he := hc.constant (by omega) (eq_of_commuting_differences _ _ (q (a ⟨3, by omega⟩))
    (hc.adj _ _ rfl) (hc.far _ _ (by simp)) (hc.far _ _ (by simp)) (hm _ _ _))
  intro i j
  apply (QuotientGroup.eq_one_iff _).mp
  change q _ = 1
  rw [map_mul, map_inv, he i j, mul_inv_cancel]

private theorem descend {G : Type} [Group G] {a : Fin n → G} (ha : Chain a) (hn : 4 ≤ n)
    (N : Subgroup G) [N.Normal] (h : ∀ i j, a i * (a j)⁻¹ ∈ N) (k : ℕ) :
    ∀ i j, a i * (a j)⁻¹ ∈ (Subgroup.derivedSeries N k).map N.subtype := by
  suffices he : ((Subgroup.derivedSeries N k).map N.subtype).Normal ∧
      ∀ i j, a i * (a j)⁻¹ ∈ (Subgroup.derivedSeries N k).map N.subtype from he.2
  induction k with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.map_top, range_subtype]
    exact ⟨inferInstance, h⟩
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ, map_commutator]
    have := ih.1
    exact ⟨inferInstance, step ha hn _ ih.2⟩

/-- For an endomorphism of a braid group on at least five strands, if all generator
images give the same strand permutation, the endomorphism has cyclic image. -/
public theorem cyclic (hn : 4 ≤ n) (φ : B →* B)
    (h : ∀ i j : Fin n, strand n (φ (σ i)) = strand n (φ (σ j))) : IsCyclic φ.range := by
  have he (i j : Fin n) : φ (σ i) = φ (σ j) := by
    rw [← mul_inv_eq_one]
    by_contra hne
    obtain ⟨F, _, _, f, hp, hf⟩ := separate (by omega) _ hne
    have := hp.isNilpotent
    let r := (f.comp (P).subtype).rangeRestrict
    obtain ⟨k, hk⟩ := Group.IsSolvable.solvable (G := (f.comp (P).subtype).range)
    obtain ⟨x, hx, ex⟩ := descend ((generators n).map φ) hn P
      (fun i j => by rw [MonoidHom.mem_ker, map_mul, map_inv, h i j, mul_inv_cancel]) k i j
    have hm := Subgroup.map_derivedSeries_le_derivedSeries r k (show r x ∈ _ from ⟨x, hx, rfl⟩)
    rw [hk, Subgroup.mem_bot] at hm
    apply hf
    rw [← ex]
    exact congrArg Subtype.val hm
  let i : Fin n := ⟨0, by omega⟩
  apply Subgroup.isCyclic_of_le (H' := zpowers (φ (σ i)))
  have gen : closure (Set.range σ) = ⊤ := PresentedGroup.closure_range_of _
  have hs : ⊤ ≤ (zpowers (φ (σ i))).comap φ := by
    rw [← gen, closure_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_comap, he j i]
    exact mem_zpowers _
  rintro _ ⟨x, rfl⟩
  exact hs (Subgroup.mem_top x)

end CoxeterMatrix.ArtinGroup.Braid
