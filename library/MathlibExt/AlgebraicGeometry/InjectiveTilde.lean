/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Topology.Sheaves.Flasque

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# The quasi-coherent sheaf of an injective module is flasque

Let `R` be a Noetherian commutative ring and `J` an injective `R`-module. Every section over an
open subset of the quasi-coherent sheaf on `Spec R` associated with `J` comes from an element of
`J`. In particular this sheaf is flasque.
-/

public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.InjectiveTilde

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

/-- Let `J` be an injective module over a Noetherian commutative ring. If finitely many elements
`g i` of the ring and `m i` of `J` satisfy `g j • m i = g i • m j` for all `i` and `j`, then some
`x` in `J` satisfies `g i ^ (N + 1) • x = g i ^ N • m i` for some `N` and every `i`. -/
theorem exists_pow_smul_eq {R : Type u} [CommRing R] [IsNoetherianRing R] {J : Type u}
    [AddCommGroup J] [Module R J] (hJ : Module.Injective R J) {ι : Type u} [Finite ι]
    (g : ι → R) (m : ι → J) (h : ∀ i j, g j • m i = g i • m j) :
    ∃ (x : J) (N : ℕ), ∀ i, g i ^ (N + 1) • x = g i ^ N • m i := by
  classical
  have := Fintype.ofFinite ι
  -- `M` is the finitely generated module spanned by the `m i`, and `T` its part killed by `𝔤`.
  let 𝔤 : Ideal R := Ideal.span (Set.range g)
  let M : Submodule R J := Submodule.span R (Set.range m)
  have hM : Module.Finite R M := Module.Finite.span_of_finite R (Set.finite_range m)
  let T : Submodule R M := Submodule.torsionBySet R M (𝔤 : Set R)
  obtain ⟨k, hk⟩ := 𝔤.exists_pow_inf_eq_pow_smul T
  have hT : 𝔤 ^ (k + 1) • (⊤ : Submodule R M) ⊓ T = ⊥ := by
    rw [hk (k + 1) (by lia), Nat.add_sub_cancel_left, pow_one, eq_bot_iff, Submodule.smul_le]
    intro r hr n hn
    exact (Submodule.mem_bot R).2 ((Submodule.mem_torsionBySet_iff _ _).1 hn.2 ⟨r, hr⟩)
  -- Tuples of elements of `𝔤 ^ (k + 1)`, and the two linear maps attached to `g` and `m`.
  let P : Submodule R (ι → R) := Submodule.pi Set.univ fun _ ↦ 𝔤 ^ (k + 1)
  let α : P →ₗ[R] R := (∑ i, (LinearMap.proj i).smulRight (g i)) ∘ₗ P.subtype
  let β : P →ₗ[R] J := (∑ i, (LinearMap.proj i).smulRight (m i)) ∘ₗ P.subtype
  have hα (a : P) : α a = ∑ i, a.1 i • g i := by simp [α]
  have hβ (a : P) : β a = ∑ i, a.1 i • m i := by simp [β]
  have hker : LinearMap.ker α ≤ LinearMap.ker β := by
    intro a ha
    rw [LinearMap.mem_ker, hα] at ha
    rw [LinearMap.mem_ker, hβ]
    let m' (i : ι) : M := ⟨m i, Submodule.subset_span ⟨i, rfl⟩⟩
    let y : M := ∑ i, a.1 i • m' i
    have hy₁ : y ∈ 𝔤 ^ (k + 1) • (⊤ : Submodule R M) :=
      Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem_smul ((Submodule.mem_pi.1 a.2) i (Set.mem_univ i)) Submodule.mem_top
    have hy₂ : y ∈ T := by
      have hle : 𝔤 ≤ LinearMap.ker (LinearMap.toSpanSingleton R M y) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        change g j • y = 0
        have h₁ : g j • y = (∑ i, a.1 i • g i) • m' j := by
          rw [Finset.smul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ ↦ Subtype.ext ?_
          change g j • a.1 i • m i = (a.1 i • g i) • m j
          rw [smul_comm, h i j, smul_assoc]
        rw [h₁, ha, zero_smul]
      exact (Submodule.mem_torsionBySet_iff _ _).2 fun r ↦ hle r.2
    have hy₃ : y = 0 := (Submodule.mem_bot R).1 (hT ▸ ⟨hy₁, hy₂⟩)
    have hy₄ := congrArg (M.subtype) hy₃
    simpa [y, m'] using hy₄
  -- Extend the map induced on the image of `α` to the whole ring.
  obtain ⟨φ, hφ⟩ := hJ.out ((LinearMap.ker α).liftQ α le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl))
    ((LinearMap.ker α).liftQ β hker)
  refine ⟨φ 1, k + 1, fun i ↦ ?_⟩
  have hgi : g i ∈ 𝔤 := Ideal.subset_span ⟨i, rfl⟩
  let a : P := ⟨Pi.single i (g i ^ (k + 1)), Submodule.mem_pi.2 fun j _ ↦ by
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
      exact Ideal.pow_mem_pow hgi _
    · rw [Pi.single_eq_of_ne hj]
      exact zero_mem _⟩
  have ha := hφ (Submodule.Quotient.mk a)
  rw [Submodule.liftQ_apply, Submodule.liftQ_apply, hα, hβ,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj ↦ by
      rw [show a.1 j = 0 from Pi.single_eq_of_ne hj _, zero_smul]),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj ↦ by
      rw [show a.1 j = 0 from Pi.single_eq_of_ne hj _, zero_smul]),
    show a.1 i = g i ^ (k + 1) from Pi.single_eq_same _ _, smul_eq_mul, ← pow_succ] at ha
  rw [← ha, ← map_smul, smul_eq_mul, mul_one]

/-- Let `F` be a sheaf of modules on the spectrum of a Noetherian ring, with compatible maps `τ`
from an injective module to its sections, which are localizations over the basic open sets. Then
`τ` is surjective over every open set. -/
private theorem surjective_of_isLocalizedModule {R : Type u} [CommRing R] [IsNoetherianRing R]
    (J : ModuleCat.{u} R) (hJ : Module.Injective R J)
    (F : TopCat.Sheaf (ModuleCat.{u} R) (TopCat.of (PrimeSpectrum R)))
    (τ : ∀ V : Opens (PrimeSpectrum R), J ⟶ F.presheaf.obj (op V))
    (hτ : ∀ {V W : Opens (PrimeSpectrum R)} (h : V ≤ W),
      τ W ≫ F.presheaf.map (homOfLE h).op = τ V)
    (hloc : ∀ f : R, IsLocalizedModule (.powers f) (τ (PrimeSpectrum.basicOpen f)).hom)
    (U : Opens (PrimeSpectrum R)) : Function.Surjective (τ U) := by
  intro s
  have hU : IsCompact (U : Set (PrimeSpectrum R)) := NoetherianSpace.isCompact _
  obtain ⟨κ, hκ, f, hf⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq_of_isCompact U hU
  have hle (i : κ) : PrimeSpectrum.basicOpen (f i) ≤ U := by
    rw [hf]
    exact le_iSup (fun i ↦ PrimeSpectrum.basicOpen (f i)) i
  have hres {V W : Opens (PrimeSpectrum R)} (h : V ≤ W) (x : J) :
      F.presheaf.map (homOfLE h).op (τ W x) = τ V x :=
    congr($(hτ h) x)
  -- On each basic open, a power of `f i` times `s` comes from an element of `J`.
  have h₁ (i : κ) : ∃ (n : ℕ) (m : J), f i ^ n • F.presheaf.map (homOfLE (hle i)).op s =
      τ (PrimeSpectrum.basicOpen (f i)) m := by
    obtain ⟨⟨m, ⟨_, n, rfl⟩⟩, hm⟩ := (hloc (f i)).surj (F.presheaf.map (homOfLE (hle i)).op s)
    exact ⟨n, m, hm⟩
  choose n m hm using h₁
  obtain ⟨K, hK'⟩ := (Set.finite_range n).bddAbove
  have hK (i : κ) : n i ≤ K := hK' ⟨i, rfl⟩
  let m₁ (i : κ) : J := f i ^ (K - n i) • m i
  have hm₁ (i : κ) : f i ^ K • F.presheaf.map (homOfLE (hle i)).op s =
      τ (PrimeSpectrum.basicOpen (f i)) (m₁ i) := by
    rw [map_smul, ← hm, smul_smul, ← pow_add, Nat.sub_add_cancel (hK i)]
  clear_value m₁
  -- These elements agree on overlaps after multiplication by a further power.
  have h₂ (i j : κ) : ∃ l : ℕ, (f i * f j) ^ l • (f j ^ K • m₁ i - f i ^ K • m₁ j) = 0 := by
    have hi : PrimeSpectrum.basicOpen (f i * f j) ≤ PrimeSpectrum.basicOpen (f i) :=
      PrimeSpectrum.basicOpen_mul_le_left _ _
    have hj : PrimeSpectrum.basicOpen (f i * f j) ≤ PrimeSpectrum.basicOpen (f j) :=
      PrimeSpectrum.basicOpen_mul_le_right _ _
    have h₃ : τ (PrimeSpectrum.basicOpen (f i * f j)) (f j ^ K • m₁ i - f i ^ K • m₁ j) = 0 := by
      have ei : F.presheaf.map (homOfLE hi).op (F.presheaf.map (homOfLE (hle i)).op s) =
          F.presheaf.map (homOfLE (hi.trans (hle i))).op s := by
        rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
        rfl
      have ej : F.presheaf.map (homOfLE hj).op (F.presheaf.map (homOfLE (hle j)).op s) =
          F.presheaf.map (homOfLE (hi.trans (hle i))).op s := by
        rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
        rfl
      rw [map_sub, map_smul, map_smul, ← hres hi, ← hres hj, ← hm₁, ← hm₁, map_smul, map_smul,
        ei, ej, smul_comm, sub_self]
    obtain ⟨⟨_, l, rfl⟩, hl⟩ := ((hloc (f i * f j)).eq_zero_iff (.powers (f i * f j))).1 h₃
    exact ⟨l, hl⟩
  choose l hl using h₂
  obtain ⟨L, hL'⟩ := (Set.finite_range fun p : κ × κ ↦ l p.1 p.2).bddAbove
  have hL (i j : κ) : (f i * f j) ^ L • (f j ^ K • m₁ i - f i ^ K • m₁ j) = 0 := by
    have h : l i j ≤ L := hL' ⟨(i, j), rfl⟩
    rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hl, smul_zero]
  obtain ⟨x, N, hx⟩ := exists_pow_smul_eq hJ (fun i ↦ f i ^ (K + L)) (fun i ↦ f i ^ L • m₁ i) (by
    intro i j
    have h := hL i j
    rw [smul_sub, sub_eq_zero, smul_smul, smul_smul] at h
    have e₁ : f j ^ (K + L) * f i ^ L = (f i * f j) ^ L * f j ^ K := by ring
    have e₂ : f i ^ (K + L) * f j ^ L = (f i * f j) ^ L * f i ^ K := by ring
    rw [smul_smul, smul_smul, e₁, e₂, h])
  refine ⟨x, F.eq_of_locally_eq' (fun i ↦ PrimeSpectrum.basicOpen (f i)) U
    (fun i ↦ homOfLE (hle i)) hf.le _ _ fun i ↦ ?_⟩
  have hu := (hloc (f i)).map_units
    ⟨(f i ^ (K + L)) ^ (N + 1), (K + L) * (N + 1), pow_mul _ _ _⟩
  refine ((Module.End.isUnit_iff _).1 hu).1 ?_
  change (f i ^ (K + L)) ^ (N + 1) • F.presheaf.map (homOfLE (hle i)).op (τ U x) =
    (f i ^ (K + L)) ^ (N + 1) • F.presheaf.map (homOfLE (hle i)).op s
  rw [hres (hle i), ← map_smul, hx, map_smul, map_smul, ← hm₁, smul_smul, smul_smul]
  congr 1
  ring

/-- Every section over an open subset of the quasi-coherent sheaf associated with an injective
module over a Noetherian ring comes from an element of the module. -/
theorem toOpen_surjective {R : CommRingCat.{u}} [IsNoetherianRing R] (J : ModuleCat.{u} R)
    (hJ : Module.Injective R J) (U : (Spec R).Opens) :
    Function.Surjective (tilde.toOpen J U) :=
  surjective_of_isLocalizedModule J hJ (modulesSpecToSheaf.obj (tilde J)) (tilde.toOpen J)
    (fun {V W} h ↦ tilde.toOpen_res J W V (homOfLE h))
    (fun f ↦ (inferInstance :
      IsLocalizedModule.Away f (tilde.toOpen J (PrimeSpectrum.basicOpen f)).hom)) U

end MathlibExt.AlgebraicGeometry.InjectiveTilde
