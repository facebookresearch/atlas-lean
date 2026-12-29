/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LinearGroupFreePair.Laws
public import MathlibExt.GroupTheory.LinearGroupFreePair.Span
import Mathlib.Tactic

/-!
# Passing laws through invariant subspaces

Take coordinates on an invariant subspace and on its quotient. The
induced matrices depend linearly on the original entries, so both
representations inherit indecomposability of the paired image. When a
word acts trivially on both spaces, its difference from the identity
maps the ambient space into the subspace and kills the subspace.
Consequently any two such matrices commute.
-/

open Matrix Module

namespace MathlibExt.GroupTheory.LinearGroupFreePair

variable {G K : Type} [Group G] [Field K] {n k : ℕ} {ρ : G →* Mat n K}
    {W : Submodule K (Fin n → K)}

private theorem block (h : Paired ρ)
    (P : (Fin n → K) →ₗ[K] (Fin k → K)) (S : (Fin k → K) →ₗ[K] (Fin n → K))
    (hps : ∀ v, P (S v) = v)
    (hm : ∀ g t v, P (ρ g *ᵥ S (P (ρ t *ᵥ S v))) = P (ρ g *ᵥ ρ t *ᵥ S v)) :
    ∃ π : G →* Mat k K, Paired π ∧ ∀ g v, π g *ᵥ v = P (ρ g *ᵥ S v) := by
  let L : Mat n K →ₗ[K] Mat k K :=
    { toFun := fun A ↦ LinearMap.toMatrix' (P ∘ₗ A.toLin' ∘ₗ S)
      map_add' := by
        intro A B
        apply Matrix.mulVec_injective
        ext1 v
        simp [add_mulVec]
      map_smul' := by
        intro a A
        apply Matrix.mulVec_injective
        ext1 v
        simp [smul_mulVec] }
  have hl (A : Mat n K) (v : Fin k → K) : L A *ᵥ v = P (A *ᵥ S v) :=
    by simp [L]
  let π : G →* Mat k K :=
    { toFun := fun g ↦ L (ρ g)
      map_one' := by
        apply Matrix.mulVec_injective
        ext1 v
        rw [hl, map_one, one_mulVec, one_mulVec, hps]
      map_mul' := by
        intro g t
        apply Matrix.mulVec_injective
        ext1 v
        rw [hl, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hl, hl, hm] }
  exact ⟨π, IndecomposableOn.comp h (L.prodMap L), fun g ↦ hl _⟩

private theorem restriction (h : Paired ρ)
    (hw : ∀ g, ∀ v ∈ W, ρ g *ᵥ v ∈ W) :
    ∃ π : G →* Mat (finrank K W) K, Paired π ∧
      ∀ g, π g = 1 → ∀ v ∈ W, ρ g *ᵥ v = v := by
  let e := (finBasis K W).equivFun
  let S := W.subtype ∘ₗ e.symm.toLinearMap
  obtain ⟨P, hp⟩ := S.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (W.subtype_injective.comp e.symm.injective))
  have hps (v) : P (S v) = v := LinearMap.congr_fun hp v
  have hsp (v) (hv : v ∈ W) : S (P v) = v := by
    obtain ⟨z, hz⟩ : ∃ z, S z = v :=
      ⟨e ⟨v, hv⟩, congrArg W.subtype (e.symm_apply_apply ⟨v, hv⟩)⟩
    rw [← hz, hps]
  obtain ⟨π, hh, hπ⟩ := block h P S hps (fun g t v ↦ by
    rw [hsp _ (hw t (S v) (e.symm v).property)])
  refine ⟨π, hh, fun g hg v hv ↦ ?_⟩
  have he := congrArg S (hπ g (P v))
  rw [hg, one_mulVec, hsp _ hv, hsp _ (hw g _ hv)] at he
  exact he.symm

private theorem quotient (h : Paired ρ)
    (hw : ∀ g, ∀ v ∈ W, ρ g *ᵥ v ∈ W) :
    ∃ π : G →* Mat (finrank K ((Fin n → K) ⧸ W)) K, Paired π ∧
      ∀ g, π g = 1 → ∀ v, ρ g *ᵥ v - v ∈ W := by
  let e := (finBasis K ((Fin n → K) ⧸ W)).equivFun
  let P := e.toLinearMap ∘ₗ W.mkQ
  obtain ⟨S, hs⟩ := P.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp W.mkQ_surjective))
  have hps (v) : P (S v) = v := LinearMap.congr_fun hs v
  have he (v w) : P v = P w ↔ v - w ∈ W := by
    change e (W.mkQ v) = e (W.mkQ w) ↔ _
    rw [e.injective.eq_iff, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, W.ker_mkQ]
  have hsp (g : G) (v) : P (ρ g *ᵥ S (P v)) = P (ρ g *ᵥ v) := by
    rw [he, ← Matrix.mulVec_sub]
    exact hw g _ ((he _ _).mp (hps _))
  obtain ⟨π, hh, hπ⟩ := block h P S hps (fun g _ _ ↦ hsp g _)
  refine ⟨π, hh, fun g hg v ↦ (he _ _).mp ?_⟩
  rw [← hsp, ← hπ, hg, one_mulVec]

private theorem commute (A B : Mat n K)
    (ha : ∀ v ∈ W, A *ᵥ v = v) (ha' : ∀ v, A *ᵥ v - v ∈ W)
    (hb : ∀ v ∈ W, B *ᵥ v = v) (hb' : ∀ v, B *ᵥ v - v ∈ W) : Commute A B := by
  apply Matrix.mulVec_injective
  ext1 v
  have h₁ := ha _ (hb' v)
  have h₂ := hb _ (ha' v)
  rw [mulVec_sub, mulVec_mulVec] at h₁ h₂
  exact sub_eq_zero.mp (by linear_combination (norm := abel) h₁ - h₂)


/-- For a representation with indecomposable paired image over an algebraically
closed field, to obtain a commutator law of positive exponent in the image,
it suffices to obtain such a law for every positive-dimensional representation
of the same group over that field with this property and full matrix span. -/
public theorem Paired.kills [IsAlgClosed K] (h : Paired ρ)
    (hlaw : ∀ (k : ℕ) [NeZero k] (π : G →* Mat k K), Paired π →
      Submodule.span K (Set.range π) = ⊤ → ∃ m d, 0 < m ∧ Kills π m d) :
    ∃ m d, 0 < m ∧ Kills ρ m d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨1, 0, Nat.one_pos, fun _ _ ↦ Subsingleton.elim _ _⟩
    have : NeZero n := ⟨hn⟩
    by_cases hi : ∀ W : Submodule K (Fin n → K),
        (∀ g, ∀ v ∈ W, ρ g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤
    · exact hlaw n ρ h (span_top hi)
    push Not at hi
    obtain ⟨W, hw, hb, ht⟩ := hi
    have hs : finrank K W < n := by
      simpa using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
    have hq : finrank K ((Fin n → K) ⧸ W) < n := by
      have hdim := W.finrank_quotient_add_finrank
      have := Submodule.one_le_finrank_iff.mpr hb
      simp only [finrank_pi, Fintype.card_fin] at hdim
      omega
    obtain ⟨A, ha, ha'⟩ := restriction h hw
    obtain ⟨B, hb, hb'⟩ := quotient h hw
    obtain ⟨a, d, hap, had⟩ := ih _ hs ha
    obtain ⟨b, e, hbp, hbe⟩ := ih _ hq hb
    have hA := had.mono (dvd_mul_right a b) (le_max_left d e)
    have hB := hbe.mono (dvd_mul_left b a) (le_max_right d e)
    refine ⟨a * b, max d e + 1, Nat.mul_pos hap hbp, fun g hg ↦ ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := hg
    exact map_commutator_eq_one (commute _ _ (ha' _ (hA _ hx)) (hb' _ (hB _ hx))
      (ha' _ (hA _ hy)) (hb' _ (hB _ hy)))

end MathlibExt.GroupTheory.LinearGroupFreePair
