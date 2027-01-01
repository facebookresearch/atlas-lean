/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Module

/-!
# Depth along a prime filtration

A finitely generated module `M` over a Noetherian ring `A` has a filtration whose quotients are
`A ⧸ P` for finitely many primes `P` containing the annihilator of `M`. At every prime `q`, the
depth of `M_q` is at least the infimum of the depths of `A_q ⧸ P A_q` for those `P ≤ q`, the empty
infimum being `∞`, by the depth lemma for short exact sequences: the other quotients vanish at `q`
(`IsLocalRing.exists_finset_primes_le_depth_localizedModule`). For `M = A ⧸ I` this bounds the depth
of `A_q ⧸ I A_q` (`IsLocalRing.exists_finset_primes_le_depth_quotient`).

Both ingredients are in Mathlib: prime filtrations of finitely generated modules over a Noetherian
ring (`IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime`) and the depth lemma for short
exact sequences (`ModuleCat.depth_min_fst_trd_le_snd_right`). Their combination is formalized here.

## References

* [H. Matsumura, *Commutative Ring Theory* (Theorem 6.4)][matsumura1987commutativeRingTheory]
  (not read; unverified), for prime filtrations.
* [The Stacks project authors, *The Stacks Project* (Tag 00LX, Lemma 10.72.6, first
  inequality)][stacks-project], the reference Mathlib gives for the depth lemma.
-/

@[expose] public section

open CategoryTheory

namespace IsLocalRing

universe u

variable {A : Type u} [CommRing A]

/-- The localization at a prime of a module isomorphic to `A ⧸ I` is the quotient of the local ring
by the extended ideal, so the depths agree. -/
private theorem depth_localizedModule_of_equiv (I q : Ideal A) [q.IsPrime] {N : Type u}
    [AddCommGroup N] [Module A N] (e : N ≃ₗ[A] A ⧸ I) :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q) (LocalizedModule q.primeCompl N)) =
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q)
        (Localization.AtPrime q ⧸ I.map (algebraMap A (Localization.AtPrime q)))) := by
  let f := Submodule.toLocalizedQuotient' (Localization.AtPrime q) q.primeCompl
    (Algebra.linearMap A (Localization.AtPrime q)) I
  have hf : IsLocalizedModule q.primeCompl (f ∘ₗ e.toLinearMap) := inferInstance
  let e₁ := (IsLocalizedModule.linearEquiv q.primeCompl
    (LocalizedModule.mkLinearMap q.primeCompl N) (f ∘ₗ e.toLinearMap)).extendScalarsOfIsLocalization
      q.primeCompl (Localization.AtPrime q)
  exact IsLocalRing.depth_eq_of_linearEquiv
    (e₁.trans (Submodule.quotEquivOfEq _ _ (Ideal.localized'_eq_map _ q.primeCompl I)))

/-- **Depth along a prime filtration.** For a finitely generated module over a Noetherian ring there
are finitely many primes containing its annihilator such that at every prime `q` the depth of the
localized module is at least the infimum of the depths of `A_q ⧸ P A_q` for the primes `P ≤ q`
among them, the empty infimum being `∞`. -/
theorem exists_finset_primes_le_depth_localizedModule [IsNoetherianRing A] (M : Type u)
    [AddCommGroup M] [Module A M] [hM : Module.Finite A M] :
    ∃ S : Finset (Ideal A), (∀ P ∈ S, P.IsPrime ∧ Module.annihilator A M ≤ P) ∧
      ∀ (q : Ideal A) [q.IsPrime] (n : ℕ∞),
        (∀ P ∈ S, P ≤ q → n ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q)
          (Localization.AtPrime q ⧸ P.map (algebraMap A (Localization.AtPrime q))))) →
        n ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q)
          (LocalizedModule q.primeCompl M)) := by
  classical
  induction hM using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A with
  | subsingleton N =>
    refine ⟨∅, by simp, fun q _ n _ ↦ ?_⟩
    rw [IsLocalRing.depth_eq_top_of_subsingleton]
    exact le_top
  | quotient N p e =>
    refine ⟨{p.1}, fun P hP ↦ ?_, fun q _ n h ↦ ?_⟩
    · obtain rfl := Finset.mem_singleton.mp hP
      exact ⟨p.2, by rw [e.annihilator_eq, Ideal.annihilator_quotient]⟩
    · by_cases hpq : p.1 ≤ q
      · rw [depth_localizedModule_of_equiv p.1 q e]
        exact h _ (Finset.mem_singleton_self _) hpq
      · obtain ⟨x, hxp, hxq⟩ := Set.not_subset.mp hpq
        have : Subsingleton (LocalizedModule q.primeCompl N) :=
          LocalizedModule.subsingleton_iff.mpr fun m ↦ ⟨x, hxq, e.injective (by
            obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e m)
            rw [map_smul, map_zero, ← ha, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
              Submodule.Quotient.mk_eq_zero]
            exact Ideal.mul_mem_right a _ hxp)⟩
        rw [IsLocalRing.depth_eq_top_of_subsingleton]
        exact le_top
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    obtain ⟨S₁, hS₁, h₁⟩ := h₁
    obtain ⟨S₃, hS₃, h₃⟩ := h₃
    refine ⟨S₁ ∪ S₃, fun P hP ↦ ?_, fun q _ n h ↦ ?_⟩
    · rcases Finset.mem_union.mp hP with hP | hP
      · exact ⟨(hS₁ P hP).1, (LinearMap.annihilator_le_of_injective f hf).trans (hS₁ P hP).2⟩
      · exact ⟨(hS₃ P hP).1, (LinearMap.annihilator_le_of_surjective g hg).trans (hS₃ P hP).2⟩
    · have hn₁ := h₁ q n fun P hP hPq ↦ h P (Finset.mem_union_left _ hP) hPq
      have hn₃ := h₃ q n fun P hP hPq ↦ h P (Finset.mem_union_right _ hP) hPq
      let T := q.primeCompl
      let L := Localization.AtPrime q
      let φ₁ := LocalizedModule.mkLinearMap T N₁
      let φ₂ := LocalizedModule.mkLinearMap T N₂
      let φ₃ := LocalizedModule.mkLinearMap T N₃
      let F : LocalizedModule T N₁ →ₗ[L] LocalizedModule T N₂ :=
        (IsLocalizedModule.map T φ₁ φ₂ f).extendScalarsOfIsLocalization T L
      let G : LocalizedModule T N₂ →ₗ[L] LocalizedModule T N₃ :=
        (IsLocalizedModule.map T φ₂ φ₃ g).extendScalarsOfIsLocalization T L
      have hex : Function.Exact F G := LocalizedModule.map_exact T f g hfg
      have hF : Function.Injective F := IsLocalizedModule.map_injective T φ₁ φ₂ f hf
      have hG : Function.Surjective G := IsLocalizedModule.map_surjective T φ₂ φ₃ g hg
      let C : ShortComplex (ModuleCat.{u} L) :=
        ModuleCat.shortComplexOfCompEqZero F G hex.linearMap_comp_eq_zero
      have hC : C.ShortExact := ModuleCat.shortComplex_shortExact C hex hF hG
      exact (le_inf hn₁ hn₃).trans (ModuleCat.depth_min_fst_trd_le_snd_right _ C hC)

/-- For an ideal `I` of a Noetherian ring there are finitely many primes containing `I` such that at
every prime `q` the depth of `A_q ⧸ I A_q` is at least the infimum of the depths of `A_q ⧸ P A_q`
for the primes `P ≤ q` among them, the empty infimum being `∞`. -/
theorem exists_finset_primes_le_depth_quotient [IsNoetherianRing A] (I : Ideal A) :
    ∃ S : Finset (Ideal A), (∀ P ∈ S, P.IsPrime ∧ I ≤ P) ∧ ∀ (q : Ideal A) [q.IsPrime] (n : ℕ∞),
      (∀ P ∈ S, P ≤ q → n ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q)
          (Localization.AtPrime q ⧸ P.map (algebraMap A (Localization.AtPrime q))))) →
        n ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q)
          (Localization.AtPrime q ⧸ I.map (algebraMap A (Localization.AtPrime q)))) := by
  obtain ⟨S, hS, h⟩ := exists_finset_primes_le_depth_localizedModule (A := A) (A ⧸ I)
  refine ⟨S, fun P hP ↦ ⟨(hS P hP).1, ?_⟩, fun q _ n hn ↦ ?_⟩
  · have h' := (hS P hP).2
    rwa [Ideal.annihilator_quotient] at h'
  · rw [← depth_localizedModule_of_equiv I q (LinearEquiv.refl A (A ⧸ I))]
    exact h q n hn

end IsLocalRing
