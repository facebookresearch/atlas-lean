/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Casimir
public import MathlibExt.Algebra.Lie.E8TensorSquare.Unitary

/-!
# Root operators in a representation

In a module on which `e₈` acts through the endomorphisms of `Ad`, the root operators shift weights
and preserve submodules, and the Cartan operators act on weight spaces by scalars.
-/

@[expose] public section

open Module Set
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-- The action of `e₈` on `M` is the adjoint action followed by the representation `ρ`. -/
structure FactorsThroughAd {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M]
    [LieModule ℂ L M] (ρ : Module.End ℂ Ad →ₗ⁅ℂ⁆ Module.End ℂ M) : Prop where
  /-- An element `x` of `e₈` acts on `M` as `ρ` of its adjoint operator. -/
  lie_eq : ∀ (x : L) (m : M), ⁅x, m⁆ = ρ (act x) m

-- Lattice vectors proportional to the standard coordinate vectors.
private def yy (k : Fin 8) : Q := ∑ i, vec2 (al i) k • fw i

private theorem vec2_yy (k j : Fin 8) : vec2 (yy k) j = if j = k then 4 else 0 := by
  revert k j; decide

section
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
variable {ρ : Module.End ℂ Ad →ₗ⁅ℂ⁆ Module.End ℂ M} (hρ : FactorsThroughAd ρ)
include hρ

/-- The generator `e i` acts by the operator `ρ (X (al i))`. -/
theorem FactorsThroughAd.lie_gE (i : Fin 8) (m : M) : ⁅gE i, m⁆ = ρ (X (al i)) m := by
  rw [hρ.lie_eq, act_gE]

/-- The generator `f i` acts by the operator `-ρ (X (-al i))`. -/
theorem FactorsThroughAd.lie_gF (i : Fin 8) (m : M) : ⁅gF i, m⁆ = - ρ (X (-al i)) m := by
  rw [hρ.lie_eq, act_gF, map_neg]; rfl
private theorem FactorsThroughAd.lie_gH (i : Fin 8) (m : M) : ⁅gH i, m⁆ = ρ (K (vec (al i))) m := by
  rw [hρ.lie_eq, act_gH]

/-- The Cartan operator of `u` acts on the vectors of weight `x` by the scalar `pr x u`. -/
theorem FactorsThroughAd.K_smul {x : Q} {m : M} (hm : m ∈ T.wt M x) (u : Fin 8 → ℂ) :
    ρ (K u) m = pr x u • m := by
  -- first for the simple roots, then for lattice vectors, then in general
  have h1 : ∀ i, ρ (K (vec (al i))) m = (ip (al i) x : ℂ) • m := by
    intro i
    have := hm i
    rwa [T_h_smul, hρ.lie_gH, C_mulVec] at this
  have h2 : ∀ z : Q, ρ (K (vec z)) m = (ip z x : ℂ) • m := by
    intro z
    have e1 : vec z = ∑ i, (z i : ℂ) • vec (al i) := by
      funext k
      simp only [Fin.sum_univ_eight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec]
      fin_cases k <;> simp [vec2, al] <;> ring
    have e2 : K (vec z) = ∑ i, (z i : ℂ) • K (vec (al i)) := by
      rw [e1]
      change Klin _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl
    rw [e2, map_sum, LinearMap.sum_apply, ip_eq_sum z x]
    push_cast
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, h1, smul_smul]
  have h3 : ∀ k, ρ (K (ee k)) m = vec x k • m := by
    intro k
    have e1 : ee k = (1 / 2 : ℂ) • vec (yy k) := by
      funext j
      simp only [ee, vec, vec2_yy, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> norm_num
    have e2 : (ip (yy k) x : ℂ) = vec2 x k := by
      have := vec2_dot (yy k) x
      simp only [vec2_yy] at this
      simp at this
      exact_mod_cast this.symm
    rw [e1, E8TensorSquare.K_smul, map_smul, LinearMap.smul_apply, h2, e2, smul_smul, vec]
    congr 1
    ring
  rw [K_eq_sum, map_sum, LinearMap.sum_apply, pr, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, h3, smul_smul, mul_comm]

/-- The operator of a root `a` maps vectors of weight `x` to vectors of weight `x + a`. -/
theorem FactorsThroughAd.X_mem {x : Q} {m : M} (hm : m ∈ T.wt M x) {a : Q} (ha : IsRoot a) :
    ρ (X a) m ∈ T.wt M (x + a) := by
  intro i
  rw [T_h_smul, hρ.lie_gH, C_mulVec]
  have h1 := LinearMap.congr_fun (rho_K_X ρ (vec (al i)) ha) m
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
  rw [sub_eq_iff_eq_add] at h1
  rw [h1, hρ.K_smul hm, map_smul, ← add_smul, pr_vec, pr_vec, ip_add_right, ip_comm x, ip_comm a]
  push_cast
  rw [add_comm]

/-- The operators of the roots preserve the submodules over the enveloping algebra. -/
theorem FactorsThroughAd.X_stable (N : Submodule U M) {a : Q} (ha : IsRoot a) {m : M} (hm : m ∈ N) :
    ρ (X a) m ∈ N := by
  have hE : ∀ i, ∀ m ∈ N, ρ (X (al i)) m ∈ N := fun i m hm => by
    rw [← hρ.lie_gE, ← T_e_smul]; exact N.smul_mem _ hm
  have hF : ∀ i, ∀ m ∈ N, ρ (X (-al i)) m ∈ N := fun i m hm => by
    have : ρ (X (-al i)) m = - ⁅gF i, m⁆ := by rw [hρ.lie_gF, neg_neg]
    rw [this, ← T_f_smul]; exact N.neg_mem (N.smul_mem _ hm)
  have step : ∀ {a b : Q}, IsRoot a → IsRoot b → ip a b = -1 → (∀ m ∈ N, ρ (X a) m ∈ N) →
      (∀ m ∈ N, ρ (X b) m ∈ N) → ∀ m ∈ N, ρ (X (a + b)) m ∈ N := by
    intro a b ha hb hab hA hB m hm
    have e := LinearMap.congr_fun (rho_X_X_add ρ ha hb hab) m
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at e
    have e' : ρ (X (a + b)) m = eps a b • (ρ (X a) (ρ (X b) m) - ρ (X b) (ρ (X a) m)) := by
      rw [e, smul_smul, eps_mul_self, one_smul]
    rw [e']
    exact (N.restrictScalars ℂ).smul_mem _ (N.sub_mem (hA _ (hB m hm)) (hB _ (hA m hm)))
  have key : ∀ n : ℕ, ∀ a : Q, IsRoot a → (∀ j, 0 ≤ a j) → ht a = n →
      (∀ m ∈ N, ρ (X a) m ∈ N) ∧ ∀ m ∈ N, ρ (X (-a)) m ∈ N := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha hpos hn
      obtain ⟨i, rfl | ⟨h1, h2, h3⟩⟩ := pos_root_step ha hpos
      · exact ⟨hE i, hF i⟩
      · have h4 : ht (a - al i) = n - 1 := by
          rw [← hn]; simp [ht, al, Finset.sum_sub_distrib]
        have h5 : 0 ≤ ht (a - al i) := Finset.sum_nonneg fun j _ => h2 j
        obtain ⟨p1, p2⟩ := ih (n - 1) (by omega) (a - al i) h1 h2 (by omega)
        have q1 := step (isRoot_al i) h1 h3 (hE i) p1
        have q2 := step (isRoot_al i).neg h1.neg
          (by rw [ip_neg_left, ip_neg_right, neg_neg, h3]) (hF i) p2
        rw [show al i + (a - al i) = a by abel] at q1
        rw [show -al i + -(a - al i) = -a by abel] at q2
        exact ⟨q1, q2⟩
  rcases root_pos_or_neg ha with h | h
  · exact (key (ht a).toNat a ha h (by
      have : 0 ≤ ht a := Finset.sum_nonneg fun j _ => h j
      omega)).1 m hm
  · have h2 := (key (ht (-a)).toNat (-a) ha.neg h (by
      have : 0 ≤ ht (-a) := Finset.sum_nonneg fun j _ => h j
      omega)).2 m hm
    rwa [neg_neg] at h2

end

end MathlibExt.Algebra.Lie.E8TensorSquare
