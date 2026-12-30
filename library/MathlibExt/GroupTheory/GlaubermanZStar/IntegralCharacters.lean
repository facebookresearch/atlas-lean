/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.ClassCoefficients
import Mathlib.RingTheory.Localization.AsSubring

/-!
# Separating integral central characters

Class sums act by cyclotomic integers. Combining these scalars with the class coefficients
gives algebra maps to the local coefficient ring, and the ordinary simple actions separate
their joint values.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open BurnsidePaqb MonoidAlgebra NumberField

variable {R : Type*} [CommRing R] {G V : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Classical in
private theorem scalar_action (φ : R →+* ℂ) (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (u : ConjClasses G → R) (hu : ∀ c, φ (u c) = centralScalar ρ c)
    (a : Subalgebra.center R (MonoidAlgebra R G)) :
    ρ.asAlgebraHom (mapRingHom G φ a.val) = algebraMap ℂ (Module.End ℂ V)
      (φ (∑ c, a.val.coeff (classRep c) * u c)) := by
  classical
  rw [center_map_eq_class_expansion, map_sum, map_sum]
  simp only [map_smul, map_mul, hu, Algebra.algebraMap_eq_smul_one, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro c _
  rw [← smul_smul]
  exact congrArg (_ • ·) (LinearMap.ext (centralScalar_spec ρ c))

/-- **An integral central character.** Embed a commutative coefficient ring $R$ in the complex
numbers. If the conjugacy-class scalars of a simple complex representation of a finite
$G$ lie in the image of $R$, there is an $R$-algebra map from the center of $R[G]$ to $R$
whose value on every central element is its scalar action in the representation.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, (4.30); §11, (11.14) and Corollary 11.16)][dade1971blocknotes]. -/
public theorem exists_integral_central_character (φ : R →+* ℂ) (hφ : Function.Injective φ)
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (hc : ∀ c : ConjClasses G,
      ∃ r : R, φ r = centralScalar ρ c) : ∃ f : Subalgebra.center R (MonoidAlgebra R G) →ₐ[R] R,
      ∀ a, ρ.asAlgebraHom (mapRingHom G φ a.val) = algebraMap ℂ (Module.End ℂ V) (φ (f a)) := by
  classical
  have hV : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  choose u hu using hc
  let Z := Subalgebra.center R (MonoidAlgebra R G)
  let T := ρ.asAlgebraHom.toRingHom.comp ((mapRingHom G φ).comp Z.val.toRingHom)
  let J := (algebraMap ℂ (Module.End ℂ V)).comp φ
  have hJ : Function.Injective J := (algebraMap ℂ (Module.End ℂ V)).injective.comp hφ
  let F (a : Z) := ∑ c, a.val.coeff (classRep c) * u c
  have h (a : Z) : T a = J (F a) := scalar_action φ ρ u hu a
  refine ⟨{ toFun := F
            map_zero' := hJ (by rw [← h, map_zero, map_zero])
            map_one' := hJ (by rw [← h, map_one, map_one])
            map_add' := fun a b ↦ hJ (by rw [← h, map_add, map_add, h a, h b])
            map_mul' := fun a b ↦ hJ (by rw [← h, map_mul, map_mul, h a, h b])
            commutes' := fun r ↦ hJ (by
              rw [← h]
              change ρ.asAlgebraHom (mapRingHom G φ (algebraMap R (MonoidAlgebra R G) r)) = _
              have hr := DFunLike.congr_fun (mapRingHom_comp_algebraMap (M := G) φ) r
              change mapRingHom G φ _ = algebraMap ℂ (MonoidAlgebra ℂ G) (φ r) at hr
              rw [hr, ρ.asAlgebraHom.commutes]
              rfl) }, h⟩

/-- **Separating central characters over a cyclotomic localization.** Suppose every element of
$G$ has order dividing $n>0$, and localize the integers of $\mathbb Q(\zeta_n)$ at a prime.
The center of the resulting group algebra admits a family of scalar-valued algebra maps,
indexed by the ordinary irreducible characters, that together distinguish any two elements.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, (4.30); §11, (11.14) and Corollary 11.16)][dade1971blocknotes]. -/
public theorem cyclotomic_separating_characters (G : Type) [Group G] [Finite G] {n : ℕ} [NeZero n]
    (hn : ∀ g : G, orderOf g ∣ n) (p : Ideal (𝓞 (CyclotomicField n ℚ))) [p.IsPrime] :
    let R := Localization.AtPrime p
    ∃ f : Irr G → Subalgebra.center R (MonoidAlgebra R G) →ₐ[R] R,
      Function.Injective (fun a ↦ fun i ↦ f i a) := by
  classical
  let instG : Fintype G := Fintype.ofFinite G
  let K := CyclotomicField n ℚ
  let R := Localization.AtPrime p
  let l := Localization.mapToFractionRing K p.primeCompl R p.primeCompl_le_nonZeroDivisors
  let ψ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let φ := ψ.toRingHom.comp l.toRingHom
  have hl : Function.Injective l := (IsLocalization.lift_injective_iff _).mpr fun a b ↦
    (IsLocalization.injective R p.primeCompl_le_nonZeroDivisors).eq_iff.trans
      (IsFractionRing.injective (𝓞 K) K).eq_iff.symm
  have hφ : Function.Injective φ := ψ.injective.comp hl
  let A := Subalgebra.center R (MonoidAlgebra R G)
  have hex (i : Irr G) : ∃ f : A →ₐ[R] R, ∀ a,
      Representation.asAlgebraHom (Irr.repBundle G i).val.ρ (mapRingHom G φ a.val) =
        algebraMap ℂ _ (φ (f a)) := by
    let V := (Irr.repBundle G i).val
    have hV : CategoryTheory.Simple V := (Irr.repBundle G i).property
    have hρ : Representation.IsIrreducible V.ρ := irreducible_of_simple_fdrep G V
    apply exists_integral_central_character φ hφ V.ρ
    intro c
    obtain ⟨u, hu⟩ := exists_integer_class_scalar ψ.toRingHom hn V.ρ c
    exact ⟨algebraMap (𝓞 K) R u, (congrArg ψ (l.commutes u)).trans hu⟩
  choose f hf using hex
  refine ⟨f, fun a b h ↦ Subtype.ext ?_⟩
  have he : mapRingHom G φ a.val = mapRingHom G φ b.val := by
    apply eq_of_simple_actions
    intro i
    have hab : f i a = f i b := congrFun h i
    rw [hf i a, hf i b, hab]
  ext x
  apply hφ
  exact congrArg (fun v : MonoidAlgebra ℂ G ↦ v.coeff x) he

end MathlibExt.GroupTheory.GlaubermanZStar
