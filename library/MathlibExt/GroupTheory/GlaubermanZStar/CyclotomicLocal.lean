/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.PrincipalCharacters
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind

/-!
# Cyclotomic local coefficients at two

A prime over two gives a local coefficient ring in the ordinary splitting field. There
is no completion: the embedding into the complex numbers is induced by localization.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Ideal NumberField IsLocalRing BurnsidePaqb MonoidAlgebra

/-- **A coefficient prime above two.** For every number field $K$, there is a maximal ideal
of its ring of integers whose contraction to $\mathbb Z$ is $(2)$.

Source: Local coefficient setting of [E. C. Dade, *Character Theory Pertaining to Finite Simple
Groups* (§11)][dade1971blocknotes]. -/
public theorem exists_prime_above_two (K : Type*) [Field K] [NumberField K] :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ P.LiesOver (Ideal.span {(2 : ℤ)}) := by
  have hp : (Ideal.span {(2 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  exact Ideal.exists_maximal_ideal_liesOver_of_isIntegral _

/-- **Residue characteristic above two.** If $P$ is a prime of the integral closure of
$\mathbb Z$ in a field $K$ and contracts to $(2)$, the residue field of the localization at
$P$ has characteristic two.

Source: Local coefficient setting in [E. C. Dade, *Character Theory Pertaining to Finite Simple
Groups* (§11)][dade1971blocknotes]. -/
public theorem residue_char_two {K : Type*} [Field K] (P : Ideal (𝓞 K))
    [P.IsPrime] [P.LiesOver (Ideal.span {(2 : ℤ)})] :
    CharP (ResidueField (Localization.AtPrime P)) 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  let R := Localization.AtPrime P
  have hP : (2 : 𝓞 K) ∈ P := by
    simpa only [map_ofNat] using (P.mem_of_liesOver (Ideal.span {(2 : ℤ)}) 2).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hr := (IsLocalization.AtPrime.to_map_mem_maximal_iff R P 2).mpr hP
  have hz := (residue_eq_zero_iff (algebraMap (𝓞 K) R 2)).mpr hr
  simpa only [map_ofNat, Nat.cast_ofNat] using hz

/-- **Ordinary block kernel over a cyclotomic localization.** Let $G$ be finite, let
$K=\mathbb Q(\zeta_{|G|})$, and fix a prime ideal $P$ of its integers above two. There is
an embedding $f$ of the localization at $P$ into $\mathbb C$. For its principal block,
the intersection of the ordinary representation kernels is the largest normal subgroup of
odd order: it is normal, has odd order, and contains all normal subgroups of odd order.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11; §13, Proposition 13.28)][dade1971blocknotes]. -/
public theorem cyclotomic_principal_kernel (G : Type) [Group G] [Fintype G]
    (P : Ideal (𝓞 (CyclotomicField (Nat.card G) ℚ))) [P.IsPrime]
    [P.LiesOver (Ideal.span {(2 : ℤ)})] :
    ∃ φ : Localization.AtPrime P →+* ℂ, Function.Injective φ ∧ ∃ N : Subgroup G,
      (∀ g, g ∈ N ↔ ∀ i ∈ principalBlock G φ, (Irr.repBundle G i).val.ρ g = 1) ∧
      N.Normal ∧ Odd (Nat.card N) ∧ ∀ H : Subgroup G, H.Normal → Odd (Nat.card H) → H ≤ N := by
  let K := CyclotomicField (Nat.card G) ℚ
  let R := Localization.AtPrime P
  let f := Localization.mapToFractionRing K P.primeCompl R P.primeCompl_le_nonZeroDivisors
  have hf : Function.Injective f := (IsLocalization.lift_injective_iff _).mpr fun a b ↦
    (IsLocalization.injective R P.primeCompl_le_nonZeroDivisors).eq_iff.trans
      (IsFractionRing.injective (𝓞 K) K).eq_iff.symm
  let ψ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let φ := ψ.toRingHom.comp f.toRingHom
  have hφ : Function.Injective φ := ψ.injective.comp hf
  have hchar := residue_char_two P
  exact ⟨φ, hφ, principal_kernel_intersection φ hφ⟩

end MathlibExt.GroupTheory.GlaubermanZStar
