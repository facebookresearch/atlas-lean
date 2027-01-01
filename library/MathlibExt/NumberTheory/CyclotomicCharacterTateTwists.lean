/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import MathlibExt.NumberTheory.NumberField.Cyclotomic.Unramified
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import MathlibExt.FieldTheory.CyclotomicCharacter
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Ideal.Pointwise
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Module.TransferInstance

/-!
# Cyclotomic characters and Tate twists

The finite characters are the reductions of the product character. Their compatibility gives
Tate twists on finite modules and on diagrams of such modules. The scalar and geometric models
are compared using a choice of compatible primitive roots.
-/

open scoped NumberField TensorProduct
open CategoryTheory CategoryTheory.Limits Topology IsDedekindDomain

universe u v w

noncomputable section

namespace Field

/-- **Cyclotomic primes.** These are the primes different from the characteristic of the field. -/
public abbrev CyclotomicPrimes (k : Type u) [Field k] :=
  {p : Nat.Primes // (p : ℕ) ≠ ringChar k}

/-- **Primality of a cyclotomic prime.** Each index of the cyclotomic product is a prime number. -/
public instance cyclotomicPrimeFact {k : Type u} [Field k] (p : CyclotomicPrimes k) :
    Fact (Nat.Prime (p.val : ℕ)) := ⟨p.val.property⟩

/-- **Cyclotomic units as a product.** For a field of characteristic $c$, this is the product
of the groups of $p$-adic units over all primes $p \ne c$. -/
public abbrev CyclotomicUnits (k : Type u) [Field k] :=
  (p : CyclotomicPrimes k) → ℤ_[(p.val : ℕ)]ˣ

/-- **Orders prime to the characteristic.** An order $n$ qualifies if the characteristic is zero
or is coprime to $n$. -/
public def PrimeToChar (k : Type u) [Field k] (n : ℕ) : Prop :=
  ringChar k = 0 ∨ Nat.Coprime n (ringChar k)

/-- **Finite character families.** At each positive order $n$ prime to the characteristic,
a family gives a homomorphism from the absolute Galois group to the units modulo $n$. -/
public abbrev FiniteCharacters (k : Type u) [Field k] :=
  (n : ℕ) → 0 < n → PrimeToChar k n → absoluteGaloisGroup k →* (ZMod n)ˣ

/-- **Congruence with the cyclotomic components.** An integer agrees with a family modulo $n$
if it agrees with each component at the power of its prime in $n$. -/
public def Congruent (k : Type u) [Field k] (n : ℕ) (a : ℤ)
    (α : CyclotomicUnits k) : Prop :=
  ∀ p : CyclotomicPrimes k,
    (a : ZMod ((p.val : ℕ) ^ n.factorization (p.val : ℕ))) =
      PadicInt.toZModPow (n.factorization (p.val : ℕ)) (α p : ℤ_[(p.val : ℕ)])

/-- **Character on roots of unity.** At each positive order prime to the characteristic, every
Galois element acts on roots of unity by any integer exponent congruent to its components,
and at least one such exponent exists. -/
public def CharacterSpec (k : Type u) [Field k]
    (χ : absoluteGaloisGroup k →* CyclotomicUnits k) : Prop :=
  ∀ (n : ℕ), 0 < n → PrimeToChar k n → ∀ σ : absoluteGaloisGroup k,
    (∃ a : ℤ, Congruent k n a (χ σ)) ∧
    ∀ (a : ℤ), Congruent k n a (χ σ) →
      ∀ ζ : (AlgebraicClosure k)ˣ, ζ ^ n = 1 →
        (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ)
          (ζ : AlgebraicClosure k) = (ζ ^ a : (AlgebraicClosure k)ˣ)

private def actionContinuous (G : Type*) [TopologicalSpace G]
    (R : Type*) [Semiring R] (A : Type*) [AddCommMonoid A] [Module R A]
    [Monoid G] [TopologicalSpace A] (ρ : Representation R G A) : Prop :=
  Continuous (fun x : G × A => ρ x.1 x.2)

/-- **Twists on finite modules.** Twisting multiplies the action on each finite discrete
abelian group of admissible order by the indicated power of the finite character. It preserves
continuity, acts identically at zero, and composes by addition of exponents. -/
public def finiteTwists (k : Type u) [Field k] (χn : FiniteCharacters k) : Prop :=
  ∀ (A : Type v) [AddCommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (hc : PrimeToChar k (Nat.card A)),
    ∃ twist : Representation ℤ (absoluteGaloisGroup k) A → ℤ →
        Representation ℤ (absoluteGaloisGroup k) A,
      ∀ (ρ : Representation ℤ (absoluteGaloisGroup k) A) (i : ℤ),
        (∀ σ a, twist ρ i σ a =
          ((χn (Nat.card A) Nat.card_pos hc σ ^ i : (ZMod (Nat.card A))ˣ) :
            ZMod (Nat.card A)).val • ρ σ a) ∧
        (actionContinuous _ ℤ A ρ → actionContinuous _ ℤ A (twist ρ i)) ∧
        twist ρ 0 = ρ ∧ ∀ j : ℤ, twist (twist ρ i) j = twist ρ (i + j)

/-- **Twists on limits of finite modules.** The finite twists induce continuous actions on
filtered discrete colimits and cofiltered limits with the topology induced by the projections,
compatible with all structure maps. -/
public def limitTwists (k : Type u) [Field k] (χn : FiniteCharacters k) : Prop :=
  (∀ (J : Type w) [SmallCategory J] [IsFiltered J]
    (F : J ⥤ ModuleCat.{v} ℤ) (hfin : ∀ j, Finite (F.obj j))
    (hc : ∀ j, PrimeToChar k (Nat.card (F.obj j)))
    (ρ : ∀ j, Representation ℤ (absoluteGaloisGroup k) (F.obj j)),
    letI _finite (j : J) : Finite (F.obj j) := hfin j
    letI _topology (j : J) : TopologicalSpace (F.obj j) := ⊥
    (∀ j, actionContinuous _ ℤ (F.obj j) (ρ j)) →
    (∀ {j j'} (f : j ⟶ j') σ x, F.map f (ρ j σ x) = ρ j' σ (F.map f x)) →
    ∀ (c : Cocone F) (_ : IsColimit c) [TopologicalSpace c.pt] [DiscreteTopology c.pt],
    ∃ (τ : ∀ j, ℤ → Representation ℤ (absoluteGaloisGroup k) (F.obj j))
      (τL : ℤ → Representation ℤ (absoluteGaloisGroup k) c.pt),
      (∀ j i σ a, τ j i σ a =
        ((χn (Nat.card (F.obj j)) Nat.card_pos (hc j) σ ^ i :
          (ZMod (Nat.card (F.obj j)))ˣ) : ZMod (Nat.card (F.obj j))).val • ρ j σ a) ∧
      (∀ i, actionContinuous _ ℤ c.pt (τL i)) ∧
      ∀ j i σ a, τL i σ (c.ι.app j a) = c.ι.app j (τ j i σ a)) ∧
  (∀ (J : Type w) [SmallCategory J] [IsCofiltered J]
    (F : J ⥤ ModuleCat.{v} ℤ) (hfin : ∀ j, Finite (F.obj j))
    (hc : ∀ j, PrimeToChar k (Nat.card (F.obj j)))
    (ρ : ∀ j, Representation ℤ (absoluteGaloisGroup k) (F.obj j)),
    letI _finite (j : J) : Finite (F.obj j) := hfin j
    letI _topology (j : J) : TopologicalSpace (F.obj j) := ⊥
    (∀ j, actionContinuous _ ℤ (F.obj j) (ρ j)) →
    (∀ {j j'} (f : j ⟶ j') σ x, F.map f (ρ j σ x) = ρ j' σ (F.map f x)) →
    ∀ (c : Cone F) (_ : IsLimit c) [TopologicalSpace c.pt],
    IsInducing (fun x : c.pt => fun j => c.π.app j x) →
    ∃ (τ : ∀ j, ℤ → Representation ℤ (absoluteGaloisGroup k) (F.obj j))
      (τL : ℤ → Representation ℤ (absoluteGaloisGroup k) c.pt),
      (∀ j i σ a, τ j i σ a =
        ((χn (Nat.card (F.obj j)) Nat.card_pos (hc j) σ ^ i :
          (ZMod (Nat.card (F.obj j)))ˣ) : ZMod (Nat.card (F.obj j))).val • ρ j σ a) ∧
      (∀ i, actionContinuous _ ℤ c.pt (τL i)) ∧
      ∀ j i σ a, c.π.app j (τL i σ a) = τ j i σ (c.π.app j a))

private abbrev QZ (p : ℕ) [Fact p.Prime] :=
  ℚ_[p] ⧸ LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])

private abbrev Mu (k : Type u) [Field k] (n : ℕ) :=
  Additive (rootsOfUnity n (AlgebraicClosure k))

private def muUnit {k : Type u} [Field k] {n : ℕ} (x : Mu k n) :
    (AlgebraicClosure k)ˣ := (Additive.toMul x).val

/-- **Component of the cyclotomic character.** This is the $p$-adic character of the algebraic
closure composed with the forgetful homomorphism from its automorphisms over the base field. -/
public def ellCharacter (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] :
    absoluteGaloisGroup k →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure k) p).comp
    { toFun := fun σ => (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ).toRingEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

/-- **Scalar Tate twists.** The integral and torsion actions are multiplication by powers of the
character. Reduction identifies the integers with the inverse limit, and division by powers of
the prime identifies the direct limit of finite levels with the torsion quotient. -/
public def scalarModels (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] : Prop :=
  let χ := ellCharacter k p
  letI _quotTopology : TopologicalSpace (QZ p) := ⊥
  ∃ (ρZ : ℤ → Representation ℤ_[p] (absoluteGaloisGroup k) ℤ_[p])
    (ρQZ : ℤ → Representation ℤ_[p] (absoluteGaloisGroup k) (QZ p))
    (f : ∀ m n : ℕ, m ≤ n → ZMod (p ^ m) →+ ZMod (p ^ n))
    (ρD : ℤ → Representation ℤ (absoluteGaloisGroup k)
      (AddCommGroup.DirectLimit (fun m : ℕ => ZMod (p ^ m)) f))
    (eD : AddCommGroup.DirectLimit (fun m : ℕ => ZMod (p ^ m)) f ≃+ QZ p),
    letI _limitTopology : TopologicalSpace
      (AddCommGroup.DirectLimit (fun m : ℕ => ZMod (p ^ m)) f) := ⊥
    (∀ i σ a, ρZ i σ a = (χ σ ^ i : ℤ_[p]ˣ) • a) ∧
    (∀ i σ a, ρQZ i σ a = (χ σ ^ i : ℤ_[p]ˣ) • a) ∧
    (∀ i, actionContinuous _ ℤ_[p] ℤ_[p] (ρZ i) ∧
      actionContinuous _ ℤ_[p] (QZ p) (ρQZ i)) ∧
    (∀ m n h (a : ℤ), f m n h (a : ZMod (p ^ m)) =
      (p : ZMod (p ^ n)) ^ (n - m) * (a : ZMod (p ^ n))) ∧
    (∀ m n h (a : ℤ_[p]), ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m))
      (PadicInt.toZModPow n a) = PadicInt.toZModPow m a) ∧
    (∀ a : (m : ℕ) → ZMod (p ^ m),
      (∀ m n h, ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m)) (a n) = a m) →
      ∃! x : ℤ_[p], ∀ m, PadicInt.toZModPow m x = a m) ∧
    IsInducing (fun x : ℤ_[p] => fun m : ℕ => PadicInt.toZModPow m x) ∧
    (∀ i m σ a, PadicInt.toZModPow m (ρZ i σ a) =
      PadicInt.toZModPow m (χ σ ^ i : ℤ_[p]ˣ) * PadicInt.toZModPow m a) ∧
    (∀ m (a : ℤ), eD (AddCommGroup.DirectLimit.of _ f m (a : ZMod (p ^ m))) =
      Submodule.Quotient.mk ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)) ∧
    (∀ i m σ a, ρD i σ (AddCommGroup.DirectLimit.of _ f m a) =
      AddCommGroup.DirectLimit.of _ f m
        (PadicInt.toZModPow m (χ σ ^ i : ℤ_[p]ˣ) * a)) ∧
    (∀ i, actionContinuous _ ℤ
      (AddCommGroup.DirectLimit (fun m : ℕ => ZMod (p ^ m)) f) (ρD i)) ∧
    Continuous eD ∧ Continuous eD.symm ∧
    ∀ i σ a, eD (ρD i σ a) = ρQZ i σ (eD a)

private abbrev RootSystem (k : Type u) [Field k] (p : ℕ) :=
  {ζ : ℕ → (AlgebraicClosure k)ˣ //
    (∀ m, IsPrimitiveRoot (ζ m : AlgebraicClosure k) (p ^ m)) ∧
      ∀ m, ζ (m + 1) ^ p = ζ m}

/-- **Geometric Tate twists.** Compatible primitive roots identify the power-map limit and
the inclusion-map colimit of roots of unity with the integral and torsion models. These
identifications respect the actions, transition maps, topology, and change of roots, including
on the one-dimensional rationalization. -/
public def geometricModels (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] : Prop :=
  let χ := ellCharacter k p
  letI _rootTopology (m : ℕ) : TopologicalSpace (Mu k (p ^ m)) := ⊥
  letI _quotTopology : TopologicalSpace (QZ p) := ⊥
  Nonempty (RootSystem k p) ∧
  ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module ℤ_[p] T) (_ : TopologicalSpace T)
    (π : ∀ m : ℕ, T →+ Mu k (p ^ m))
    (ρT : Representation ℤ_[p] (absoluteGaloisGroup k) T)
    (ρμ : ∀ m : ℕ, Representation ℤ (absoluteGaloisGroup k) (Mu k (p ^ m)))
    (fμ : ∀ m n : ℕ, m ≤ n → Mu k (p ^ m) →+ Mu k (p ^ n))
    (ρD : Representation ℤ (absoluteGaloisGroup k)
      (AddCommGroup.DirectLimit (fun m : ℕ => Mu k (p ^ m)) fμ))
    (ρQZ : Representation ℤ_[p] (absoluteGaloisGroup k) (QZ p))
    (eFin : RootSystem k p → ∀ m : ℕ, ZMod (p ^ m) ≃+ Mu k (p ^ m))
    (eT : RootSystem k p → ℤ_[p] ≃ₗ[ℤ_[p]] T)
    (eD : RootSystem k p → QZ p ≃+ AddCommGroup.DirectLimit (fun m : ℕ => Mu k (p ^ m)) fμ),
    letI _limitTopology : TopologicalSpace
      (AddCommGroup.DirectLimit (fun m : ℕ => Mu k (p ^ m)) fμ) := ⊥
    (∀ m σ a, (muUnit (ρμ m σ a) : AlgebraicClosure k) =
      (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ)
        (muUnit a : AlgebraicClosure k)) ∧
    (∀ m n h a, (muUnit (fμ m n h a) : (AlgebraicClosure k)ˣ) =
      (muUnit a : (AlgebraicClosure k)ˣ)) ∧
    (∀ m x, (muUnit (π (m + 1) x) : (AlgebraicClosure k)ˣ) ^ p =
      (muUnit (π m x) : (AlgebraicClosure k)ˣ)) ∧
    (∀ a : (m : ℕ) → Mu k (p ^ m),
      (∀ m, (muUnit (a (m + 1)) : (AlgebraicClosure k)ˣ) ^ p =
        (muUnit (a m) : (AlgebraicClosure k)ˣ)) →
      ∃! x : T, ∀ m, π m x = a m) ∧
    IsInducing (fun x : T => fun m => π m x) ∧
    (∀ m σ x, π m (ρT σ x) = ρμ m σ (π m x)) ∧
    (∀ m σ x, ρD σ (AddCommGroup.DirectLimit.of _ fμ m x) =
      AddCommGroup.DirectLimit.of _ fμ m (ρμ m σ x)) ∧
    (∀ σ x, ρQZ σ x = (χ σ : ℤ_[p]ˣ) • x) ∧
    actionContinuous _ ℤ_[p] T ρT ∧ actionContinuous _ ℤ_[p] (QZ p) ρQZ ∧
    (∀ s m (a : ℤ), (muUnit (eFin s m (a : ZMod (p ^ m))) :
      (AlgebraicClosure k)ˣ) = s.val m ^ a) ∧
    (∀ s m σ a, eFin s m (PadicInt.toZModPow m (χ σ : ℤ_[p]ˣ) * a) =
      ρμ m σ (eFin s m a)) ∧
    (∀ s m n h a, (muUnit (eFin s n a) : (AlgebraicClosure k)ˣ) ^ p ^ (n - m) =
      (muUnit (eFin s m
        (ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m)) a)) : (AlgebraicClosure k)ˣ)) ∧
    (∀ s m n h a, fμ m n h (eFin s m a) =
      eFin s n ((p : ZMod (p ^ n)) ^ (n - m) * (a.val : ZMod (p ^ n)))) ∧
    (∀ s m x, π m (eT s x) = eFin s m (PadicInt.toZModPow m x)) ∧
    (∀ s, Continuous (eT s) ∧ Continuous (eT s).symm) ∧
    (∀ s σ x, ρT σ (eT s x) = eT s ((χ σ : ℤ_[p]ˣ) • x)) ∧
    (∀ s m (a : ℤ), eD s (Submodule.Quotient.mk ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)) =
      AddCommGroup.DirectLimit.of _ fμ m (eFin s m (a : ZMod (p ^ m)))) ∧
    (∀ s σ x, ρD σ (eD s x) = eD s (ρQZ σ x)) ∧
    actionContinuous _ ℤ (AddCommGroup.DirectLimit (fun m : ℕ => Mu k (p ^ m)) fμ) ρD ∧
    (∀ s, Continuous (eD s) ∧ Continuous (eD s).symm) ∧
    (∀ s t, ∃ b : ℤ_[p]ˣ,
      (∀ m, t.val m = s.val m ^ (PadicInt.toZModPow m (b : ℤ_[p])).val) ∧
      (∀ m x, eFin t m x = eFin s m (PadicInt.toZModPow m (b : ℤ_[p]) * x)) ∧
      (∀ x, eT t x = eT s (b • x)) ∧ ∀ x, eD t x = eD s (b • x)) ∧
    ∃ (_ : Module ℚ_[p] (T ⊗[ℤ_[p]] ℚ_[p]))
      (_ : TopologicalSpace (T ⊗[ℤ_[p]] ℚ_[p]))
      (ρV : Representation ℚ_[p] (absoluteGaloisGroup k) (T ⊗[ℤ_[p]] ℚ_[p]))
      (eV : RootSystem k p → ℚ_[p] ≃ₗ[ℚ_[p]] (T ⊗[ℤ_[p]] ℚ_[p])),
      (∀ (q : ℚ_[p]) (x : T) (y : ℚ_[p]),
        q • (x ⊗ₜ[ℤ_[p]] y) = x ⊗ₜ[ℤ_[p]] (q * y)) ∧
      FiniteDimensional ℚ_[p] (T ⊗[ℤ_[p]] ℚ_[p]) ∧
      Module.finrank ℚ_[p] (T ⊗[ℤ_[p]] ℚ_[p]) = 1 ∧
      actionContinuous _ ℚ_[p] (T ⊗[ℤ_[p]] ℚ_[p]) ρV ∧
      (∀ σ x q, ρV σ (x ⊗ₜ[ℤ_[p]] q) = ρT σ x ⊗ₜ[ℤ_[p]] q) ∧
      (∀ s q, eV s q = eT s 1 ⊗ₜ[ℤ_[p]] q) ∧
      (∀ s, Continuous (eV s) ∧ Continuous (eV s).symm) ∧
      (∀ s σ q, ρV σ (eV s q) = eV s ((χ σ : ℤ_[p]ˣ) • q)) ∧
      ∀ s t (b : ℤ_[p]ˣ), (∀ x, eT t x = eT s (b • x)) →
        ∀ q, eV t q = eV s (b • q)

/-- **Positive tensor twists.** A primitive root of admissible order identifies the residues
with each positive tensor power of the roots of unity, carrying one to the tensor of the root
and intertwining the character power with the diagonal Galois action. -/
public def positiveTensorTwists (k : Type u) [Field k] (χn : FiniteCharacters k) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (hc : PrimeToChar k n) (i : ℕ), 0 < i →
    ∀ ζ : (AlgebraicClosure k)ˣ, IsPrimitiveRoot (ζ : AlgebraicClosure k) n →
    ∃ (ρμ : Representation ℤ (absoluteGaloisGroup k) (Mu k n))
      (ρT : Representation ℤ (absoluteGaloisGroup k) (TensorPower ℤ i (Mu k n)))
      (e : ZMod n ≃+ TensorPower ℤ i (Mu k n)) (z : Mu k n),
      (muUnit z : (AlgebraicClosure k)ˣ) = ζ ∧
      (∀ σ a, (muUnit (ρμ σ a) : AlgebraicClosure k) =
        (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ)
          (muUnit a : AlgebraicClosure k)) ∧
      (∀ σ a, ρT σ (PiTensorProduct.tprod ℤ a) =
        PiTensorProduct.tprod ℤ (fun j : Fin i => ρμ σ (a j))) ∧
      e 1 = PiTensorProduct.tprod ℤ (fun _ : Fin i => z) ∧
      ∀ σ a, e (((χn n hn hc σ ^ (i : ℤ) : (ZMod n)ˣ) : ZMod n) * a) = ρT σ (e a)

/-- **Rational tensor twists.** On a finite-dimensional normed representation the tensor twist
is identified with the original space with action scaled by the character power. The identification
is bicontinuous, and the dual action admits the stated twist by the character. -/
public def vectorTwists (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Type v) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (ρ : Representation ℚ_[p] (absoluteGaloisGroup k) V),
    actionContinuous _ ℚ_[p] V ρ →
    ∃ (_ : TopologicalSpace (V ⊗[ℤ_[p]] ℤ_[p]))
      (τ : ℤ → Representation ℚ_[p] (absoluteGaloisGroup k) (V ⊗[ℤ_[p]] ℤ_[p]))
      (e : (V ⊗[ℤ_[p]] ℤ_[p]) ≃ₗ[ℚ_[p]] V)
      (dualTwist : Representation ℚ_[p] (absoluteGaloisGroup k) (Module.Dual ℚ_[p] V)),
      (∀ i σ v z, τ i σ (v ⊗ₜ[ℤ_[p]] z) =
        ρ σ v ⊗ₜ[ℤ_[p]] ((ellCharacter k p σ ^ i : ℤ_[p]ˣ) • z)) ∧
      (∀ v z, e (v ⊗ₜ[ℤ_[p]] z) = z • v) ∧
      Continuous e ∧ Continuous e.symm ∧
      (∀ i, actionContinuous _ ℚ_[p] (V ⊗[ℤ_[p]] ℤ_[p]) (τ i)) ∧
      (∀ i σ x, e (τ i σ x) = (ellCharacter k p σ ^ i : ℤ_[p]ˣ) • ρ σ (e x)) ∧
      ∀ σ f v, dualTwist σ f v =
        (ellCharacter k p σ : ℤ_[p]ˣ) • (Representation.dual ρ σ f v)

-- The fixed-field construction only needs a field; its descent statement is for number fields.
private def unramifiedExtension (F : Type u) [Field F] [_numberField : NumberField F]
    (S : Set (NumberField.InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F))) :
    IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.fixedField
    (⨆ (v : HeightOneSpectrum (𝓞 F)) (_ : Sum.inr v ∉ S)
      (P : Ideal (𝓞 (AlgebraicClosure F))) (_ : P.IsMaximal)
      (_ : P.under (𝓞 F) = v.asIdeal),
        P.inertia (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))

/-- **Descent of cyclotomic twists.** If the allowed places contain the infinite places and
those above the chosen prime, the fixed field of the other inertia groups contains the prime-power
roots of unity, is normal, and admits the descended character and continuous scalar actions. -/
public def numberFieldTwists (k : Type u) [Field k] : Prop :=
  ∀ [NumberField k] (p : ℕ) [Fact p.Prime]
    (S : Set (NumberField.InfinitePlace k ⊕ HeightOneSpectrum (𝓞 k))),
    (∀ v : NumberField.InfinitePlace k, Sum.inl v ∈ S) →
    (∀ v : HeightOneSpectrum (𝓞 k), (p : 𝓞 k) ∈ v.asIdeal → Sum.inr v ∈ S) →
    let E := unramifiedExtension k S
    letI _quotTopology : TopologicalSpace (QZ p) := ⊥
    (∀ m : ℕ, ∀ ζ : AlgebraicClosure k, ζ ^ p ^ m = 1 → ζ ∈ E) ∧
    ∃ (_ : Normal k E) (χS : (E ≃ₐ[k] E) →* ℤ_[p]ˣ)
      (ρZS : ℤ → Representation ℤ_[p] (E ≃ₐ[k] E) ℤ_[p])
      (ρQZS : ℤ → Representation ℤ_[p] (E ≃ₐ[k] E) (QZ p)),
      Continuous χS ∧
      (∀ σ : absoluteGaloisGroup k,
        χS (AlgEquiv.restrictNormalHom E
          (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ)) = ellCharacter k p σ) ∧
      (∀ i σ a, ρZS i σ a = (χS σ ^ i : ℤ_[p]ˣ) • a) ∧
      (∀ i σ a, ρQZS i σ a = (χS σ ^ i : ℤ_[p]ˣ) • a) ∧
      ∀ i, actionContinuous _ ℤ_[p] ℤ_[p] (ρZS i) ∧
        actionContinuous _ ℤ_[p] (QZ p) (ρQZS i)

section
open Topology Filter
open scoped Topology

private theorem continuousResidue (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    Continuous (PadicInt.toZModPow (p := p) m) := by
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  filter_upwards [Metric.ball_mem_nhds x (zpow_pos hp' (-m : ℤ))] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact ((y - x).norm_le_pow_iff_mem_span_pow m).mp hy.le

private theorem inducingResidues (p : ℕ) [Fact p.Prime] :
    IsInducing (fun x : ℤ_[p] ↦ fun m ↦ PadicInt.toZModPow m x) :=
  ((continuous_pi fun m ↦ continuousResidue p m).isClosedEmbedding
    (fun _ _ h ↦ PadicInt.ext_of_toZModPow.mp fun m ↦ congrFun h m)).isEmbedding.isInducing

private theorem uniquePadicLift (p : ℕ) [Fact p.Prime] (a : (m : ℕ) → ZMod (p ^ m))
    (h : ∀ m n hh, ZMod.castHom (Nat.pow_dvd_pow p hh) (ZMod (p ^ m)) (a n) = a m) :
    ∃! x : ℤ_[p], ∀ m, PadicInt.toZModPow m x = a m := by
  let f : ℕ → ℤ := fun n ↦ (a n).val
  have hd (n : ℕ) : (p : ℤ) ^ n ∣ f (n + 1) - f n := by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hh := h n (n + 1) n.le_succ
    rw [← ZMod.natCast_zmod_val (a (n + 1)), map_natCast] at hh
    simpa [f] using hh.symm
  let x := PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f p hd)
  have hx (m : ℕ) : PadicInt.toZModPow m x = a m := by
    rw [show PadicInt.toZModPow m x = (f m : ZMod (p ^ m)) from
      PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p hd m]
    simp [f]
  exact ⟨x, hx, fun y hy ↦ PadicInt.ext_of_toZModPow.mp fun m ↦ (hy m).trans (hx m).symm⟩

end

section

private def twistProduct (k : Type*) [Field k] : absoluteGaloisGroup k →* CyclotomicUnits k :=
  MonoidHom.pi fun p ↦ ellCharacter k p.val

private theorem continuousTwistProduct (k : Type*) [Field k] : Continuous (twistProduct k) :=
  continuous_pi fun p ↦ continuous_ellAdicCyclotomicCharacter k p.val

private theorem primeToChar_ne_zero (k : Type*) [Field k] {n : ℕ} (hn : 0 < n)
    (hc : PrimeToChar k n) : (n : k) ≠ 0 := by
  rw [Ne, ringChar.spec]
  rcases hc with hz | hcop
  · simpa [hz] using hn.ne'
  · exact fun hd ↦ CharP.ringChar_ne_one ((hcop.symm).eq_one_of_dvd hd)

private def primeOfFactor (k : Type*) [Field k] {n : ℕ} (hn : 0 < n) (hc : PrimeToChar k n)
    (p : n.primeFactors) : CyclotomicPrimes k :=
  ⟨⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩, fun heq ↦
    primeToChar_ne_zero k hn hc ((ringChar.spec k n).mpr
      (heq ▸ Nat.dvd_of_mem_primeFactors p.property))⟩

private def finiteValue (k : Type*) [Field k] {n : ℕ} (hn : 0 < n) :
    absoluteGaloisGroup k →* ZMod n :=
  (ZMod.equivPi n hn.ne').symm.toMonoidHom.comp (MonoidHom.pi fun p ↦
    letI _primeFact : Fact (Nat.Prime p.val) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    (PadicInt.toZModPow (n.factorization p.val)).toMonoidHom.comp
      (Units.coeHom _ |>.comp (ellCharacter k p.val)))

private def finiteCharacter (k : Type*) [Field k] : FiniteCharacters k :=
  fun _ hn _ ↦ (finiteValue k hn).toHomUnits

private theorem residue_iff {k : Type*} [Field k] {n : ℕ} (hn : 0 < n) (hc : PrimeToChar k n)
    {σ : absoluteGaloisGroup k} {a : ℤ} : Congruent k n a (twistProduct k σ) ↔
      (a : ZMod n) = (finiteCharacter k n hn hc σ : ZMod n) := by
  let e := ZMod.equivPi n hn.ne'
  have he : e ((finiteCharacter k n hn hc σ : (ZMod n)ˣ) : ZMod n) =
      fun p : n.primeFactors ↦ PadicInt.toZModPow (n.factorization p.val)
        (twistProduct k σ (primeOfFactor k hn hc p) : ℤ_[((primeOfFactor k hn hc p).val : ℕ)]) :=
    e.apply_symm_apply _
  constructor
  · intro ha
    apply e.injective
    rw [map_intCast, he]
    exact funext fun p ↦ ha (primeOfFactor k hn hc p)
  · intro h p
    by_cases hp : (p.val : ℕ) ∈ n.primeFactors
    · have hev := congrFun ((congrArg e h).trans he) ⟨_, hp⟩
      rw [map_intCast] at hev
      exact hev
    · have hz : n.factorization (p.val : ℕ) = 0 := by
        simpa [← Nat.support_factorization] using hp
      have hs : Subsingleton (ZMod ((p.val : ℕ) ^ n.factorization (p.val : ℕ))) := by
        rw [hz, pow_zero]
        infer_instance
      exact Subsingleton.elim _ _

private theorem charSpecProd (k : Type*) [Field k] : CharacterSpec k (twistProduct k) := by
  intro n hn hc σ
  let _hnz : NeZero n := ⟨hn.ne'⟩
  refine ⟨⟨((finiteCharacter k n hn hc σ).val.val : ℕ), (residue_iff (σ := σ) hn hc).mpr ?_⟩, ?_⟩
  · simp
  · intro a ha ζ hζ
    have hη : (ζ : AlgebraicClosure k) ^ n = 1 := congrArg Units.val hζ
    simpa only [Units.val_zpow_eq_zpow_val] using
      cyclotomicCharacterProd_spec k σ (primeToChar_ne_zero k hn hc) hη a fun q ↦
        ha ⟨⟨q.val, q.property.1⟩, fun heq ↦
          q.property.2 ((ringChar.spec _ _).mpr (heq ▸ dvd_refl _))⟩

private theorem charSpecUnique (k : Type*) [Field k]
    (ψ : absoluteGaloisGroup k →* CyclotomicUnits k)
    (hψ : CharacterSpec k ψ) : ψ = twistProduct k := by
  apply MonoidHom.ext
  intro σ
  funext p
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  let q := (p.val : ℕ)
  have hq : q.Prime := p.val.property
  have hqk : (q : k) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime k hq p.property.symm
  have hn : 0 < q ^ m := pow_pos hq.pos m
  have hc : PrimeToChar k (q ^ m) := by
    by_cases hz : ringChar k = 0
    · exact Or.inl hz
    · apply Or.inr
      exact (hq.coprime_iff_not_dvd.mpr (fun hd ↦
        p.property ((Nat.dvd_prime ((CharP.char_is_prime_or_zero k _).resolve_right hz)).mp hd
          |>.resolve_left hq.ne_one))).pow_left m
  obtain ⟨⟨a, ha⟩, hact⟩ := hψ _ hn hc σ
  obtain ⟨⟨b, hb⟩, hbact⟩ := charSpecProd k _ hn hc σ
  let _hnz : NeZero ((q ^ m : ℕ) : k) := ⟨by simpa using pow_ne_zero m hqk⟩
  let _qnz : NeZero (q ^ m) := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure k) (q ^ m)
  let z := (hζ.isUnit hn.ne').unit
  have hz : IsPrimitiveRoot z (q ^ m) := hζ.isUnit_unit hn.ne'
  have heq : z ^ a = z ^ b := Units.ext ((hact a ha z hz.pow_eq_one).symm.trans
    (hbact b hb z hz.pow_eq_one))
  have hmod : (a : ZMod (q ^ m)) = (b : ZMod (q ^ m)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      ((hz.zpow_eq_one_iff_dvd _).mp (by rw [zpow_sub, heq, mul_inv_cancel]))
  have hv : (q ^ m).factorization q = m := by simp [hq.factorization_pow]
  have ha' := ha p
  have hb' := hb p
  change (a : ZMod (q ^ (q ^ m).factorization q)) = PadicInt.toZModPow _ _ at ha'
  change (b : ZMod (q ^ (q ^ m).factorization q)) = PadicInt.toZModPow _ _ at hb'
  rw [hv] at ha' hb'
  exact ha'.symm.trans (hmod.trans hb')

private theorem finiteCharacter_continuous (k : Type*) [Field k] (n : ℕ) (hn : 0 < n)
    (hc : PrimeToChar k n) : Continuous (finiteCharacter k n hn hc) := by
  apply Continuous.of_coeHom_comp
  apply Continuous.comp (g := (ZMod.equivPi n hn.ne').symm) continuous_of_discreteTopology
  apply continuous_pi
  intro p
  let _primeFact : Fact (Nat.Prime p.val) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact (continuousResidue p.val (n.factorization p.val)).comp
    (Units.continuous_val.comp (continuous_ellAdicCyclotomicCharacter k p.val))

end

section

private def scalarTwist {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : Representation ℤ G A) (χ : G →* (ZMod (Nat.card A))ˣ) (i : ℤ) : Representation ℤ G A := by
  letI modCard : Module (ZMod (Nat.card A)) A := AddCommGroup.zmodModule fun x ↦
    card_nsmul_eq_zero' (x := x)
  exact {
    toFun := fun g ↦ ((χ g ^ i : (ZMod (Nat.card A))ˣ) : ZMod (Nat.card A)) • ρ g
    map_one' := by simp
    map_mul' := fun g h ↦ by
      ext a
      simp only [map_mul, mul_zpow, Units.val_mul, LinearMap.smul_apply, mul_apply_eq_comp,
        ZMod.map_smul, smul_smul]
      rw [mul_comm] }

private theorem scalarTwist_apply {G A : Type*} [Group G] [AddCommGroup A] [Finite A]
    (ρ : Representation ℤ G A) (χ : G →* (ZMod (Nat.card A))ˣ) (i : ℤ) (g : G) (a : A) :
    scalarTwist ρ χ i g a = ((χ g ^ i : (ZMod (Nat.card A))ˣ) : ZMod (Nat.card A)).val • ρ g a := by
  let _modCard : Module (ZMod (Nat.card A)) A := AddCommGroup.zmodModule fun x ↦
    card_nsmul_eq_zero' (x := x)
  change ((χ g ^ i).val : ZMod (Nat.card A)) • ρ g a = _
  rw [← Nat.cast_smul_eq_nsmul (ZMod (Nat.card A)), ZMod.natCast_zmod_val]

private theorem finiteTwistsOfContinuous {k : Type*} [Field k] (χn : FiniteCharacters k)
    (hχ : ∀ n hn hc, Continuous (χn n hn hc)) : finiteTwists k χn := by
  intro A _ _ _ _ hc
  let χ := χn (Nat.card A) Nat.card_pos hc
  refine ⟨fun ρ i ↦ scalarTwist ρ χ i, fun ρ i ↦ ⟨scalarTwist_apply ρ χ i, ?_, ?_, ?_⟩⟩
  · intro hρ
    change Continuous (fun x : absoluteGaloisGroup k × A ↦ scalarTwist ρ χ i x.1 x.2)
    simp only [scalarTwist_apply]
    have hf : Continuous (fun g : absoluteGaloisGroup k ↦ ((χ g ^ i).val).val) :=
      (@continuous_of_discreteTopology _ _ _ _ _ (fun t : (ZMod (Nat.card A))ˣ ↦
        (t ^ i).val.val)).comp (hχ _ _ hc)
    exact (hf.comp continuous_fst).smul hρ
  · ext g a
    let _modCard : Module (ZMod (Nat.card A)) A := AddCommGroup.zmodModule fun x ↦
      card_nsmul_eq_zero' (x := x)
    rw [scalarTwist_apply, zpow_zero, Units.val_one, ← Nat.cast_smul_eq_nsmul (ZMod (Nat.card A)),
      ZMod.natCast_zmod_val, one_smul]
  · intro j
    ext g a
    simp only [scalarTwist_apply, ← mul_nsmul', zpow_add, Units.val_mul, ZMod.val_mul,
      mod_natCard_nsmul]
    rw [mul_comm]

end

section
open scoped TensorProduct
open Topology

private def transportRep {R G A B : Type*} [CommRing R] [Group G]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (e : A ≃ₗ[R] B) (ρ : Representation R G B) : Representation R G A where
  toFun g := e.symm.toLinearMap ∘ₗ ρ g ∘ₗ e.toLinearMap
  map_one' := by
    ext a
    simp
  map_mul' g h := by
    ext a
    simp

private def scalarCharQ (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] :
    absoluteGaloisGroup k →* ℚ_[p]ˣ :=
  (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).comp (ellCharacter k p)

private theorem vectorTwistsProof (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] :
    vectorTwists k p := by
  intro V _ _ _ _ _ ρ hρ
  let e := TensorProduct.AlgebraTensorModule.rid ℤ_[p] ℚ_[p] V
  let _top : TopologicalSpace (V ⊗[ℤ_[p]] ℤ_[p]) := TopologicalSpace.induced e inferInstance
  let χ := scalarCharQ k p
  let τ := fun i ↦ transportRep e (ρ.twistByCharacter χ i)
  have he : Continuous e := continuous_induced_dom
  have hei : Continuous e.symm := continuous_induced_rng.mpr
    (continuous_id.congr fun v : V ↦ (e.apply_symm_apply v).symm)
  have ha (i : ℤ) (g : absoluteGaloisGroup k) (x : V ⊗[ℤ_[p]] ℤ_[p]) :
      e (τ i g x) = (ellCharacter k p g ^ i : ℤ_[p]ˣ) • ρ g (e x) := by
    change e (e.symm _) = _
    rw [e.apply_symm_apply, LinearMap.comp_apply, Representation.twistByCharacter_apply]
    change ((Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom (ellCharacter k p g) ^ i).val) • _ = _
    rw [← map_zpow]
    exact IsScalarTower.algebraMap_smul ℚ_[p] _ _
  refine ⟨_top, τ, e, ρ.dual.twistByCharacter χ 1, ?_, fun _ _ ↦ rfl, he, hei, ?_, ha, ?_⟩
  · intro i g v z
    apply e.injective
    rw [ha]
    change _ = ((ellCharacter k p g ^ i).val * z) • ρ g v
    change _ • ρ g (z • v) = _
    rw [← IsScalarTower.algebraMap_smul ℚ_[p] z v, map_smul, IsScalarTower.algebraMap_smul,
      mul_smul]
    rfl
  · intro i
    apply continuous_induced_rng.mpr
    change Continuous (fun x : absoluteGaloisGroup k × (V ⊗[ℤ_[p]] ℤ_[p]) ↦ e (τ i x.1 x.2))
    simp only [ha]
    have hg : Continuous (fun g ↦ (ellCharacter k p g ^ i).val) :=
      Units.continuous_val.comp ((continuous_ellAdicCyclotomicCharacter k p).zpow i)
    have hact := hρ.comp (continuous_fst.prodMk (he.comp continuous_snd))
    change Continuous (fun x : absoluteGaloisGroup k × (V ⊗[ℤ_[p]] ℤ_[p]) ↦
      (ellCharacter k p x.1 ^ i).val • ρ x.1 (e x.2))
    have hcoe : Continuous (algebraMap ℤ_[p] ℚ_[p]) := continuous_subtype_val
    exact (((hcoe.comp hg).comp continuous_fst).smul hact).congr fun x ↦
      IsScalarTower.algebraMap_smul ℚ_[p] _ _
  · intro g f v
    rw [Representation.twistByCharacter_apply, zpow_one, LinearMap.smul_apply]
    exact IsScalarTower.algebraMap_smul ℚ_[p] _ _

end

section

variable (p : ℕ) [hp : Fact p.Prime]

private abbrev qzMk (x : ℚ_[p]) : QZ p := Submodule.Quotient.mk x

variable {p} in
private theorem qzMk_zero {x : ℚ_[p]} : qzMk p x = 0 ↔ ‖x‖ ≤ 1 := by
  change Submodule.Quotient.mk x = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private def fractionAdd (m : ℕ) : ℤ →+ QZ p where
  toFun a := qzMk p ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)
  map_zero' := by simp [qzMk]
  map_add' a b := by simp [qzMk, add_div, Submodule.Quotient.mk_add]

private def torsionLevel (m : ℕ) : ZMod (p ^ m) →+ QZ p :=
  ZMod.lift (p ^ m) ⟨fractionAdd p m, by
    change qzMk p _ = 0
    rw [qzMk_zero]
    simp [hp.out.ne_zero]⟩

private theorem torsionLevel_int (m : ℕ) (a : ℤ) : torsionLevel p m (a : ZMod (p ^ m)) =
    qzMk p ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m) := ZMod.lift_coe _ _ _

private theorem torsionLevel_injective (m : ℕ) : Function.Injective (torsionLevel p m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [torsionLevel_int, qzMk_zero, norm_div, div_le_one (norm_pos_iff.mpr
    (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero))), Padic.norm_p_pow,
    Padic.norm_int_le_pow_iff_dvd] at hx
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hx)

private def transition (m n : ℕ) (h : m ≤ n) : ZMod (p ^ m) →+ ZMod (p ^ n) :=
  ZMod.lift (p ^ m) ⟨{
    toFun := fun a : ℤ ↦ (p : ZMod (p ^ n)) ^ (n - m) * (a : ZMod (p ^ n))
    map_zero' := by simp
    map_add' := fun _ _ ↦ by simp [mul_add] }, by
    change (p : ZMod (p ^ n)) ^ (n - m) * (((p ^ m : ℕ) : ℤ) : ZMod (p ^ n)) = 0
    rw [Int.cast_natCast, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel h, ← Nat.cast_pow,
      ZMod.natCast_self]⟩

omit hp in
private theorem transition_int (m n : ℕ) (h : m ≤ n) (a : ℤ) :
    transition p m n h (a : ZMod (p ^ m)) = (p : ZMod (p ^ n)) ^ (n - m) * a :=
  ZMod.lift_coe _ _ _

private theorem transition_level {m n : ℕ} (h : m ≤ n) (a : ZMod (p ^ m)) :
    torsionLevel p n (transition p m n h a) = torsionLevel p m a := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  rw [transition_int, ← Int.cast_natCast (R := ZMod (p ^ n)) p, ← Int.cast_pow, ← Int.cast_mul,
    torsionLevel_int, torsionLevel_int]
  congr 1
  push_cast
  rw [div_eq_div_iff (NeZero.ne _) (NeZero.ne _)]
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h, mul_comm]

private theorem fractionResidue (m : ℕ) (z : ℤ_[p]) :
    qzMk p ((z : ℚ_[p]) / (p : ℚ_[p]) ^ m) = torsionLevel p m (PadicInt.toZModPow m z) := by
  change _ = torsionLevel p m ((z.appr m : ℕ) : ZMod (p ^ m))
  have hlevel := torsionLevel_int p m (z.appr m : ℤ)
  simp only [Int.cast_natCast] at hlevel
  rw [hlevel, ← sub_eq_zero]
  change Submodule.Quotient.mk _ - Submodule.Quotient.mk _ = 0
  rw [← Submodule.Quotient.mk_sub, ← sub_div]
  apply qzMk_zero.mpr
  rw [norm_div, div_le_one (norm_pos_iff.mpr (NeZero.ne _)), Padic.norm_p_pow]
  exact ((z - z.appr m).norm_le_pow_iff_mem_span_pow m).mpr (z.appr_spec m)

private theorem torsionLevel_surjective (x : QZ p) : ∃ m a, torsionLevel p m a = x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p (by positivity : 0 < (‖v‖ + 1)⁻¹)
  let d := (p : ℚ_[p]) ^ m
  have hd : ‖v * d‖ ≤ 1 := by
    rw [norm_mul, show ‖d‖ = (p : ℝ) ^ (-m : ℤ) from Padic.norm_p_pow _]
    rw [← one_div, lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)] at hm
    nlinarith [zpow_pos (by exact_mod_cast hp.out.pos : (0 : ℝ) < p) (-m : ℤ)]
  let z : ℤ_[p] := ⟨v * d, hd⟩
  exact ⟨m, _, (fractionResidue p m z).symm.trans (congrArg (qzMk p) (mul_div_cancel_right₀ v
    (show d ≠ 0 from NeZero.ne _)))⟩

private def scalarLimitEquiv : AddCommGroup.DirectLimit (fun m : ℕ ↦ ZMod (p ^ m))
    (transition p) ≃+ QZ p := by
  let e := AddCommGroup.DirectLimit.lift _ (transition p) (QZ p) (torsionLevel p)
    (fun _ _ h a ↦ transition_level p h a)
  apply AddEquiv.ofBijective e
  refine ⟨AddCommGroup.DirectLimit.lift_injective _ _ _ (torsionLevel_injective p), ?_⟩
  intro x
  obtain ⟨m, a, rfl⟩ := torsionLevel_surjective p x
  exact ⟨AddCommGroup.DirectLimit.of _ (transition p) m a, AddCommGroup.DirectLimit.lift_of ..⟩

private theorem scalarLimitEquiv_of (m : ℕ) (a : ZMod (p ^ m)) :
    scalarLimitEquiv p (AddCommGroup.DirectLimit.of _ _ m a) = torsionLevel p m a :=
  AddCommGroup.DirectLimit.lift_of _ _ (fun _ _ h x ↦ transition_level p h x) m a

private theorem smul_torsionLevel (m : ℕ) (z : ℤ_[p]) (a : ZMod (p ^ m)) :
    z • torsionLevel p m a = torsionLevel p m (PadicInt.toZModPow m z * a) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  rw [torsionLevel_int, ← map_intCast (PadicInt.toZModPow m) a, ← map_mul, ← fractionResidue]
  change qzMk p ((z : ℚ_[p]) * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ m)) = _
  rw [PadicInt.coe_mul, PadicInt.coe_intCast, mul_div_assoc]

private def scalarRep {G : Type*} [Group G] (χ : G →* ℤ_[p]ˣ) (i : ℤ)
    (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] : Representation ℤ_[p] G M :=
  (Representation.trivial ℤ_[p] G M).twistByCharacter χ i

private theorem continuousScalarReps {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →* ℤ_[p]ˣ) (hc : Continuous χ) (i : ℤ) :
    let _top : TopologicalSpace (QZ p) := ⊥
    actionContinuous G ℤ_[p] ℤ_[p] (scalarRep p χ i ℤ_[p]) ∧
      actionContinuous G ℤ_[p] (QZ p) (scalarRep p χ i (QZ p)) := by
  let _top : TopologicalSpace (QZ p) := ⊥
  let _discrete : @DiscreteTopology (QZ p) _top := ⟨rfl⟩
  have hci : Continuous (fun g ↦ (χ g ^ i).val) := Units.continuous_val.comp (hc.zpow i)
  refine ⟨(hci.comp continuous_fst).mul continuous_snd, ?_⟩
  apply continuous_prod_of_discrete_right.mpr
  intro x
  obtain ⟨m, a, rfl⟩ := torsionLevel_surjective p x
  change Continuous (fun g ↦ (χ g ^ i).val • torsionLevel p m a)
  simp only [smul_torsionLevel]
  exact (continuous_of_discreteTopology (f := fun r : ZMod (p ^ m) ↦ torsionLevel p m (r * a))).comp
    ((continuousResidue p m).comp hci)

private def restrictRep {G R M : Type*} [Group G] [Ring R] [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) : Representation ℤ G M where
  toFun g := (ρ g).restrictScalars ℤ
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp

private theorem continuousPullAction {G A B : Type*} [TopologicalSpace G] [TopologicalSpace A]
    [TopologicalSpace B] (e : A → B) (f : B → A) (r : G → B → B) (he : Continuous e)
    (hf : Continuous f) (hr : Continuous (fun x : G × B ↦ r x.1 x.2)) :
    Continuous (fun x : G × A ↦ f (r x.1 (e x.2))) :=
  hf.comp (hr.comp (continuous_fst.prodMk (he.comp continuous_snd)))

private theorem scalarModelsProof (k : Type*) [Field k] : scalarModels k p := by
  let χ := ellCharacter k p
  let _tq : TopologicalSpace (QZ p) := ⊥
  let D := AddCommGroup.DirectLimit (fun m : ℕ ↦ ZMod (p ^ m)) (transition p)
  let _td : TopologicalSpace D := ⊥
  let _dD : @DiscreteTopology D _td := ⟨rfl⟩
  let _dQ : @DiscreteTopology (QZ p) _tq := ⟨rfl⟩
  let e := scalarLimitEquiv p
  let τQ := fun i ↦ scalarRep p χ i (QZ p)
  let τD := fun i ↦ transportRep e.toIntLinearEquiv (restrictRep (τQ i))
  have he (i : ℤ) (g : absoluteGaloisGroup k) (x : D) : e (τD i g x) = τQ i g (e x) :=
    e.apply_symm_apply _
  have hc := continuousScalarReps p χ (continuous_ellAdicCyclotomicCharacter k p)
  refine ⟨fun i ↦ scalarRep p χ i ℤ_[p], τQ, transition p, τD, e, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, hc, transition_int p, fun m n h a ↦ ?_, uniquePadicLift p,
    inducingResidues p, fun _ m _ _ ↦ map_mul (PadicInt.toZModPow m) _ _, fun m a ↦ ?_, ?_, ?_,
    continuous_of_discreteTopology, continuous_of_discreteTopology, he⟩
  · exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) a
  · exact (scalarLimitEquiv_of p m _).trans (torsionLevel_int p m a)
  · intro i m σ a
    apply e.injective
    rw [he]
    change (χ σ ^ i).val • scalarLimitEquiv p _ = scalarLimitEquiv p _
    rw [scalarLimitEquiv_of, scalarLimitEquiv_of, smul_torsionLevel]
  · intro i
    have hg := (hc i).2
    have hec : Continuous (e : D → QZ p) := continuous_of_discreteTopology
    have hsi : Continuous (e.symm : QZ p → D) := continuous_of_discreteTopology
    change Continuous (fun x : absoluteGaloisGroup k × D ↦ τD i x.1 x.2)
    exact continuousPullAction (G := absoluteGaloisGroup k) (A := D) (B := QZ p) e e.symm
      (fun g a ↦ τQ i g a) hec hsi hg

end

section
open scoped TensorProduct

private def rootsEquiv {k : Type*} [Field k] {n : ℕ} [NeZero n]
    {ζ : (AlgebraicClosure k)ˣ} (hζ : IsPrimitiveRoot ζ n) : ZMod n ≃+ Mu k n :=
  hζ.zmodEquivZPowers.trans ((MulEquiv.subgroupCongr hζ.zpowers_eq).toAdditive)

private theorem rootsEquiv_int {k : Type*} [Field k] {n : ℕ} [NeZero n]
    {ζ : (AlgebraicClosure k)ˣ} (hζ : IsPrimitiveRoot ζ n) (a : ℤ) :
    muUnit (rootsEquiv hζ (a : ZMod n)) = ζ ^ a := by
  change ((hζ.zmodEquivZPowers (a : ZMod n)).toMul : (AlgebraicClosure k)ˣ) = _
  simp

private def tensorResidueEquiv (n i : ℕ) (hi : 0 < i) :
    {e : ZMod n ≃+ TensorPower ℤ i (ZMod n) // e 1 = PiTensorProduct.tprod ℤ (fun _ ↦ 1)} := by
  let t := PiTensorProduct.tprod ℤ (s := fun _ : Fin i ↦ ZMod n)
  let f : ℤ →+ TensorPower ℤ i (ZMod n) := (zmultiplesHom _ (t fun _ ↦ 1))
  have hf : f n = 0 := by
    let j : Fin i := ⟨0, hi⟩
    change (n : ℤ) • t _ = 0
    have hmap := t.map_update_smul (fun _ ↦ 1) j (n : ℤ) 1
    simpa [zsmul_eq_mul, Function.update_eq_self] using hmap.symm
  let u := ZMod.lift n ⟨f, hf⟩
  let v : TensorPower ℤ i (ZMod n) →ₗ[ℤ] ZMod n :=
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℤ (Fin i) (ZMod n))
  have hu (a : ℤ) : u (a : ZMod n) = a • t (fun _ ↦ 1) := ZMod.lift_coe ..
  have hv (x : Fin i → ZMod n) : v (t x) = ∏ j, x j := by
    simp [v, t, MultilinearMap.mkPiAlgebra_apply]
  refine ⟨{ toFun := u, invFun := v, left_inv := ?_, right_inv := ?_, map_add' := u.map_add }, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [hu, map_zsmul, hv]
    simp [zsmul_eq_mul]
  · have hinv : u.toIntLinearMap.comp v = LinearMap.id := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro x
      change u (v (t x)) = t x
      rw [hv]
      choose a ha using fun j ↦ ZMod.intCast_surjective (x j)
      have hcast : (∏ j, x j) = ((∏ j, a j : ℤ) : ZMod n) := by simp [ha]
      rw [hcast, hu]
      have hs := t.map_smul_univ a (fun _ ↦ 1)
      simpa [zsmul_eq_mul, ha] using hs.symm
    exact fun x ↦ DFunLike.congr_fun hinv x
  · change u (1 : ZMod n) = t (fun _ ↦ (1 : ZMod n))
    simpa only [Int.cast_one, one_zsmul] using hu 1

private def muAction (k : Type*) [Field k] (n : ℕ) :
    Representation ℤ (absoluteGaloisGroup k) (Mu k n) where
  toFun g :=
    let σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k := g
    (σ.toRingEquiv.toMulEquiv.restrictRootsOfUnity n).toAdditive.toIntLinearEquiv.toLinearMap
  map_one' := by
    ext
    rfl
  map_mul' _ _ := by
    ext
    rfl

private theorem positiveTensorProof (k : Type*) [Field k] :
    positiveTensorTwists k (finiteCharacter k) := by
  intro n hn hc i hi ζ hζ
  let _hnz : NeZero n := ⟨hn.ne'⟩
  let hroot : IsPrimitiveRoot ζ n := IsPrimitiveRoot.coe_units_iff.mp hζ
  let u := rootsEquiv hroot
  let z := u 1
  let t := PiTensorProduct.tprod ℤ (s := fun _ : Fin i ↦ Mu k n)
  let e := (tensorResidueEquiv n i hi).val.trans
    (PiTensorProduct.congr (fun _ : Fin i ↦ u.toIntLinearEquiv)).toAddEquiv
  let r := muAction k n
  let τ : Representation ℤ (absoluteGaloisGroup k) (TensorPower ℤ i (Mu k n)) :=
    PiTensorProduct.mapMonoidHom.comp (MonoidHom.pi fun _ ↦ r)
  have he1 : e 1 = t (fun _ ↦ z) := by
    change PiTensorProduct.congr _ ((tensorResidueEquiv n i hi).val 1) = _
    rw [(tensorResidueEquiv n i hi).property, PiTensorProduct.congr_tprod]
    rfl
  have hz : muUnit z = ζ := by simpa [z, u] using rootsEquiv_int hroot (1 : ℤ)
  have ht (σ : absoluteGaloisGroup k) (x : Fin i → Mu k n) : τ σ (t x) = t (fun j ↦ r σ (x j)) :=
    PiTensorProduct.map_tprod _ _
  refine ⟨r, τ, e, z, hz, fun _ _ ↦ rfl, ht, he1, ?_⟩
  intro σ a
  let c := (finiteCharacter k n hn hc σ).val
  have hσ : r σ z = (c.val : ℤ) • z := by
    apply rootsOfUnity.coe_injective
    change (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ)
      (muUnit z : AlgebraicClosure k) = ↑((muUnit z) ^ (c.val : ℤ))
    apply (charSpecProd k n hn hc σ).2
    · exact (residue_iff (σ := σ) hn hc).mpr (by simp [c])
    · rw [hz]
      exact hroot.pow_eq_one
  have hτ : τ σ (e 1) = ((c.val : ℤ) ^ i) • e 1 := by
    rw [he1, ht]
    simp_rw [hσ]
    simpa using t.map_smul_univ (fun _ ↦ (c.val : ℤ)) (fun _ ↦ z)
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective a
  have heint (d : ℤ) : e (d : ZMod n) = d • e 1 := by
    rw [← map_zsmul, zsmul_eq_mul, mul_one]
  change e ((↑(finiteCharacter k n hn hc σ ^ (i : ℤ)) : ZMod n) * (b : ZMod n)) = _
  rw [zpow_natCast, Units.val_pow_eq_pow_val]
  change e (c ^ i * (b : ZMod n)) = _
  have hcast : (↑((c.val : ℤ) ^ i * b) : ZMod n) = c ^ i * b := by simp
  rw [← hcast, heint, heint, map_zsmul, hτ, smul_smul, mul_comm]

end

section
open CategoryTheory CategoryTheory.Limits Topology

private theorem congruent_of_dvd (k : Type*) [Field k] {n d : ℕ} (hn : n ≠ 0) (hd : d ≠ 0)
    (h : d ∣ n) {a : ℤ} {α : CyclotomicUnits k} (ha : Congruent k n a α) : Congruent k d a α := by
  intro p
  have hle := (Nat.factorization_le_iff_dvd hd hn).mpr h (p.val : ℕ)
  let r := ZMod.castHom (Nat.pow_dvd_pow (p.val : ℕ) hle)
    (ZMod ((p.val : ℕ) ^ d.factorization p.val))
  have he := DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := (p.val : ℕ)) _ _ hle)
    (α p : ℤ_[(p.val : ℕ)])
  exact (map_intCast r a).symm.trans ((congrArg r (ha p)).trans he)

private theorem reduceFinite {k : Type*} [Field k] {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (h : d ∣ n) (hc : PrimeToChar k n) (hdc : PrimeToChar k d) (g : absoluteGaloisGroup k) :
    Units.map (ZMod.castHom h (ZMod d)).toMonoidHom (finiteCharacter k n hn hc g) =
      finiteCharacter k d hd hdc g := by
  obtain ⟨⟨a, ha⟩, _⟩ := charSpecProd k n hn hc g
  apply Units.ext
  change ZMod.castHom h (ZMod d) _ = _
  rw [← (residue_iff (σ := g) hn hc).mp ha, map_intCast]
  exact (residue_iff (σ := g) hd hdc).mp (congruent_of_dvd k hn.ne' hd.ne' h ha)

private theorem primeToChar_mul {k : Type*} [Field k] {m n : ℕ} (hm : PrimeToChar k m)
    (hn : PrimeToChar k n) : PrimeToChar k (m * n) := by
  rcases hm with h | h
  · exact Or.inl h
  rcases hn with h' | h'
  · exact Or.inl h'
  exact Or.inr (h.mul_left h')

private theorem finiteScalarNat {k : Type*} [Field k] {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    (hcA : PrimeToChar k (Nat.card A)) (hcB : PrimeToChar k (Nat.card B))
    (f : A →+ B) (i : ℤ) (g : absoluteGaloisGroup k) (x : A) :
    f ((finiteCharacter k _ Nat.card_pos hcA g ^ i).val.val • x) =
      (finiteCharacter k _ Nat.card_pos hcB g ^ i).val.val • f x := by
  let m := Nat.card A
  let n := Nat.card B
  let z := finiteCharacter k (m * n) (Nat.mul_pos Nat.card_pos Nat.card_pos)
    (primeToChar_mul hcA hcB) g ^ i
  have compat {d : ℕ} (hd : 0 < d) (hdc : PrimeToChar k d) (h : d ∣ m * n) :
      (z.val.val : ZMod d) = (finiteCharacter k d hd hdc g ^ i).val := by
    let r := ZMod.castHom h (ZMod d)
    have eqv := congrArg (fun u : (ZMod d)ˣ ↦ (u ^ i).val)
      (reduceFinite (Nat.mul_pos Nat.card_pos Nat.card_pos) hd h (primeToChar_mul hcA hcB) hdc g)
    change _ = _
    rw [← eqv, ← map_zpow]
    change _ = r z.val
    rw [← map_natCast r z.val.val, ZMod.natCast_zmod_val]
  rw [← compat _ hcA (dvd_mul_right m n),
    ← compat _ hcB (dvd_mul_left n m), ZMod.val_natCast, ZMod.val_natCast,
    mod_natCard_nsmul, mod_natCard_nsmul, map_nsmul]

section
variable {J G : Type*} [SmallCategory J] [Group G] {F : J ⥤ ModuleCat ℤ}
    (r : ∀ j, Representation ℤ G (F.obj j))
    (hr : ∀ {j j'} (f : j ⟶ j') g x, F.map f (r j g x) = r j' g (F.map f x))

private def actNat (g : G) : F ⟶ F where
  app j := ModuleCat.ofHom (r j g)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x ↦ (hr f g x).symm)

private def colimAct (c : Cocone F) (h : IsColimit c) : Representation ℤ G c.pt where
  toFun g := (h.map c (actNat r hr g)).hom
  map_one' := by
    change (h.map c (actNat r hr 1)).hom = ModuleCat.Hom.hom (𝟙 c.pt)
    apply congrArg ModuleCat.Hom.hom
    apply h.hom_ext
    intro j
    rw [h.ι_map, Category.comp_id]
    change ModuleCat.ofHom (r j 1) ≫ _ = _
    rw [map_one]
    exact Category.id_comp _
  map_mul' g s := by
    change (h.map c (actNat r hr (g * s))).hom = ((h.map c (actNat r hr s)) ≫ _).hom
    apply congrArg ModuleCat.Hom.hom
    apply h.hom_ext
    intro j
    rw [h.ι_map, ← Category.assoc, h.ι_map, Category.assoc, h.ι_map]
    change ModuleCat.ofHom (r j (g * s)) ≫ _ = _
    rw [map_mul]
    exact Category.assoc _ _ _

private theorem colimAct_apply (c : Cocone F) (h : IsColimit c) (g : G) (j : J) (x : F.obj j) :
    colimAct r hr c h g (c.ι.app j x) = c.ι.app j (r j g x) :=
  ConcreteCategory.congr_hom (h.ι_map c (actNat r hr g) j) x

private def limAct (c : Cone F) (h : IsLimit c) : Representation ℤ G c.pt where
  toFun g := (h.map c (actNat r hr g)).hom
  map_one' := by
    change (h.map c (actNat r hr 1)).hom = ModuleCat.Hom.hom (𝟙 c.pt)
    apply congrArg ModuleCat.Hom.hom
    apply h.hom_ext
    intro j
    rw [h.map_π, Category.id_comp]
    change _ ≫ ModuleCat.ofHom (r j 1) = _
    rw [map_one]
    exact Category.comp_id _
  map_mul' g s := by
    change (h.map c (actNat r hr (g * s))).hom = ((h.map c (actNat r hr s)) ≫ _).hom
    apply congrArg ModuleCat.Hom.hom
    apply h.hom_ext
    intro j
    rw [h.map_π, Category.assoc, h.map_π, ← Category.assoc, h.map_π]
    change _ ≫ ModuleCat.ofHom (r j (g * s)) = _
    rw [map_mul]
    exact (Category.assoc _ _ _).symm

private theorem limAct_apply (c : Cone F) (h : IsLimit c) (g : G) (j : J) (a : c.pt) :
    c.π.app j (limAct r hr c h g a) = r j g (c.π.app j a) :=
  ConcreteCategory.congr_hom (h.map_π c (actNat r hr g) j) a

private theorem colimActContinuous [TopologicalSpace G] [∀ j, TopologicalSpace (F.obj j)]
    [∀ j, DiscreteTopology (F.obj j)] (hcont : ∀ j, actionContinuous G ℤ (F.obj j) (r j))
    (c : Cocone F) (h : IsColimit c) [TopologicalSpace c.pt] [DiscreteTopology c.pt] :
    actionContinuous G ℤ c.pt (colimAct r hr c h) := by
  let τ := colimAct r hr c h
  let N : Submodule ℤ c.pt := {
    carrier := {x | Continuous (fun g ↦ τ g x)}
    zero_mem' := by simpa using (continuous_const : Continuous (fun _ : G ↦ (0 : c.pt)))
    add_mem' := fun {x y} hx hy ↦ (hx.add hy).congr fun g ↦ (map_add (τ g) x y).symm
    smul_mem' := fun a x hx ↦
      ((continuous_of_discreteTopology (f := fun y : c.pt ↦ c.pt.isModule.smul a y)).comp hx).congr
        fun g ↦ ((τ g).map_smul a x).symm }
  have hj (j : J) (a : F.obj j) : c.ι.app j a ∈ N := by
    change Continuous (fun g ↦ colimAct r hr c h g (c.ι.app j a))
    simp only [colimAct_apply]
    have hcj := (continuous_prod_of_discrete_right.mp (hcont j)) a
    exact continuous_of_discreteTopology.comp hcj
  let _mq : Module ℤ (c.pt ⧸ N) := Submodule.Quotient.module N
  let q : c.pt ⟶ ModuleCat.of ℤ (c.pt ⧸ N) := ModuleCat.ofHom N.mkQ
  have hq : q = 0 := h.hom_ext fun j ↦ by
    rw [Limits.comp_zero]
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero N).mpr (hj j x))
  apply continuous_prod_of_discrete_right.mpr
  intro x
  exact (Submodule.Quotient.mk_eq_zero N).mp (ConcreteCategory.congr_hom hq x)

private theorem limActContinuous [TopologicalSpace G] [∀ j, TopologicalSpace (F.obj j)]
    (hcont : ∀ j, actionContinuous G ℤ (F.obj j) (r j))
    (c : Cone F) (h : IsLimit c) [TopologicalSpace c.pt]
    (hi : IsInducing (fun x : c.pt ↦ fun j ↦ c.π.app j x)) :
    actionContinuous G ℤ c.pt (limAct r hr c h) := by
  apply hi.continuous_iff.mpr
  apply continuous_pi
  intro j
  have hπ : Continuous (fun x : c.pt ↦ c.π.app j x) := (continuous_apply j).comp hi.continuous
  change Continuous (fun x : G × c.pt ↦ c.π.app j (limAct r hr c h x.1 x.2))
  simp only [limAct_apply]
  exact (hcont j).comp (continuous_fst.prodMk (hπ.comp continuous_snd))

end

private theorem finiteStage {k A : Type*} [Field k] [AddCommGroup A] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [M : Module ℤ A] (hc : PrimeToChar k (Nat.card A))
    (ρ : Representation ℤ (absoluteGaloisGroup k) A) (hρ : actionContinuous _ ℤ A ρ) :
    ∃ τ : ℤ → Representation ℤ (absoluteGaloisGroup k) A,
      (∀ i g a, τ i g a = (finiteCharacter k _ Nat.card_pos hc g ^ i).val.val • ρ g a) ∧
      ∀ i, actionContinuous _ ℤ A (τ i) := by
  cases Subsingleton.elim (AddCommGroup.toIntModule A) M
  obtain ⟨t, ht⟩ := finiteTwistsOfContinuous _ (finiteCharacter_continuous k) A hc
  exact ⟨t ρ, fun i ↦ (ht ρ i).1, fun i ↦ (ht ρ i).2.1 hρ⟩

private theorem stageFamily {k J : Type*} [Field k] [SmallCategory J] (F : J ⥤ ModuleCat ℤ)
    [∀ j, Finite (F.obj j)] [∀ j, TopologicalSpace (F.obj j)] [∀ j, DiscreteTopology (F.obj j)]
    (hc : ∀ j, PrimeToChar k (Nat.card (F.obj j)))
    (ρ : ∀ j, Representation ℤ (absoluteGaloisGroup k) (F.obj j))
    (hcont : ∀ j, actionContinuous _ ℤ (F.obj j) (ρ j))
    (hnat : ∀ {j j'} (f : j ⟶ j') g a, F.map f (ρ j g a) = ρ j' g (F.map f a)) :
    ∃ τ : ∀ j, ℤ → Representation ℤ (absoluteGaloisGroup k) (F.obj j),
      (∀ j i g a, τ j i g a = (finiteCharacter k _ Nat.card_pos (hc j) g ^ i).val.val • ρ j g a) ∧
      (∀ j i, actionContinuous _ ℤ (F.obj j) (τ j i)) ∧
      ∀ i {j j'} (f : j ⟶ j') g a, F.map f (τ j i g a) = τ j' i g (F.map f a) := by
  choose τ ht hτ using fun j ↦ finiteStage (hc j) (ρ j) (hcont j)
  refine ⟨τ, ht, hτ, ?_⟩
  intro i j j' f g a
  rw [ht, ht, ← hnat f g a]
  exact finiteScalarNat (hc j) (hc j') (F.map f).hom.toAddMonoidHom i g _

private theorem limitTwistsProof (k : Type*) [Field k] : limitTwists k (finiteCharacter k) := by
  constructor
  · intro J _ _ F hfin hc ρ
    let _hf (j : J) : Finite (F.obj j) := hfin j
    let _ht (j : J) : TopologicalSpace (F.obj j) := ⊥
    let _hd (j : J) : DiscreteTopology (F.obj j) := ⟨rfl⟩
    intro hcont hnat c h _ _
    obtain ⟨τ, hτ, htc, htn⟩ := stageFamily F hc ρ hcont hnat
    exact ⟨τ, fun i ↦ colimAct (fun j ↦ τ j i) (htn i) c h, hτ,
      fun i ↦ colimActContinuous _ (htn i) (fun j ↦ htc j i) c h,
      fun j i g a ↦ colimAct_apply _ (htn i) c h g j a⟩
  · intro J _ _ F hfin hc ρ
    let _hf (j : J) : Finite (F.obj j) := hfin j
    let _ht (j : J) : TopologicalSpace (F.obj j) := ⊥
    let _hd (j : J) : DiscreteTopology (F.obj j) := ⟨rfl⟩
    intro hcont hnat c h _ hi
    obtain ⟨τ, hτ, htc, htn⟩ := stageFamily F hc ρ hcont hnat
    exact ⟨τ, fun i ↦ limAct (fun j ↦ τ j i) (htn i) c h, hτ,
      fun i ↦ limActContinuous _ (htn i) (fun j ↦ htc j i) c h hi,
      fun j i g a ↦ limAct_apply _ (htn i) c h g j a⟩

end

section
open scoped NumberField Pointwise BigOperators
open IsDedekindDomain IntermediateField

private theorem inertia_fixes_root {R : Type*} [CommRing R] [IsDomain R] {G : Type*} [Group G]
    [MulSemiringAction G R] (P : Ideal R) {n : ℕ} (hn : (n : R) ∉ P) (g : G)
    (hg : g ∈ P.inertia G) (z : Rˣ) (hz : z ^ n = 1) : g • (z : R) = z := by
  let φ := Units.map (MulSemiringAction.toRingAut G R g).toMonoidHom
  let t : Rˣ := φ z / z
  have ht : t ^ n = 1 := by simp [t, div_pow, ← map_pow, hz]
  have hq : Ideal.Quotient.mk P (t : R) = 1 := by
    have hres : Ideal.Quotient.mk P (g • (z : R)) = Ideal.Quotient.mk P z :=
      Ideal.Quotient.eq.mpr ((Ideal.mem_inertia.mp hg) _)
    change Ideal.Quotient.mk P ((g • (z : R)) * (↑z⁻¹ : R)) = _
    rw [map_mul, hres, ← map_mul, Units.mul_inv, map_one]
  have ht1 : (t : R) = 1 := by
    by_contra hne
    have hpow : (t : R) ^ n = 1 := congrArg Units.val ht
    have hgeom : ∑ a ∈ Finset.range n, (t : R) ^ a = 0 := by
      have hm := geom_sum_mul (t : R) n
      rw [hpow, sub_self, mul_eq_zero] at hm
      exact hm.resolve_right (sub_ne_zero.mpr hne)
    have heq := congrArg (Ideal.Quotient.mk P) hgeom
    apply hn
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [map_sum, hq] using heq
  have hu : t = 1 := Units.ext ht1
  exact congrArg Units.val (div_eq_one.mp hu)

private theorem root_integer_fixed {k : Type*} [Field k]
    {P : Ideal (𝓞 (AlgebraicClosure k))} {n : ℕ} (hn : n ≠ 0)
    (hnP : (n : 𝓞 (AlgebraicClosure k)) ∉ P) (g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)
    (hg : g ∈ P.inertia (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
    {ζ : AlgebraicClosure k} (hζ : ζ ^ n = 1) : g ζ = ζ := by
  have hi : IsIntegral ℤ ζ := IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (hζ ▸ isIntegral_one)
  let x : 𝓞 (AlgebraicClosure k) := ⟨ζ, hi⟩
  have hx : x ^ n = 1 := Subtype.ext hζ
  have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn
  have hunit : hu.unit ^ n = 1 := Units.ext (by simpa using hx)
  have he := inertia_fixes_root P hnP g hg hu.unit hunit
  rw [hu.unit_spec] at he
  exact congrArg (fun y : 𝓞 (AlgebraicClosure k) ↦ (y : AlgebraicClosure k)) he

private theorem unramified_contains_roots {k : Type*} [Field k] [NumberField k]
    (p : ℕ) [hp : Fact p.Prime] (S : Set (NumberField.InfinitePlace k ⊕ HeightOneSpectrum (𝓞 k)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 k), (p : 𝓞 k) ∈ v.asIdeal → Sum.inr v ∈ S)
    (m : ℕ) (ζ : AlgebraicClosure k) (hζ : ζ ^ p ^ m = 1) : ζ ∈ unramifiedExtension k S := by
  let G := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k
  let A := 𝓞 (AlgebraicClosure k)
  let H := ⨆ (v : HeightOneSpectrum (𝓞 k)) (_ : Sum.inr v ∉ S) (P : Ideal A) (_ : P.IsMaximal)
    (_ : P.under (𝓞 k) = v.asIdeal), P.inertia G
  have hH : H ≤ MulAction.stabilizer G ζ := by
    refine iSup_le fun v ↦ iSup_le fun hv ↦ iSup_le fun P ↦ iSup_le fun hP ↦ iSup_le fun hPv ↦ ?_
    have hnP : ((p ^ m : ℕ) : A) ∉ P := by
      intro hpm
      rw [Nat.cast_pow] at hpm
      have hpP : (p : A) ∈ P := hP.isPrime.mem_of_pow_mem _ hpm
      apply hv (hS v ?_)
      rw [← hPv, Ideal.mem_under, map_natCast]
      exact hpP
    exact fun g hg ↦ root_integer_fixed (pow_ne_zero m hp.out.ne_zero) hnP g hg hζ
  exact fun g ↦ hH g.property

private theorem unramifiedNormal (k : Type*) [Field k] [NumberField k]
    (S : Set (NumberField.InfinitePlace k ⊕ HeightOneSpectrum (𝓞 k))) :
    Normal k (unramifiedExtension k S) := by
  let G := AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k
  let A := 𝓞 (AlgebraicClosure k)
  let H := ⨆ (v : HeightOneSpectrum (𝓞 k)) (_ : Sum.inr v ∉ S) (P : Ideal A) (_ : P.IsMaximal)
    (_ : P.under (𝓞 k) = v.asIdeal), P.inertia G
  have hH : H.Normal := by
    constructor
    intro x hx g
    suffices H.map (MulAut.conj g) ≤ H from this ⟨x, hx, rfl⟩
    dsimp only [H]
    simp only [Subgroup.map_iSup, iSup_le_iff]
    intro v hv P hP hPv
    rw [← Ideal.inertia_smul]
    have hmax : (g • P).IsMaximal := by
      rw [Ideal.pointwise_smul_eq_comap]
      infer_instance
    have hunder : (g • P).under (𝓞 k) = v.asIdeal := by
      rw [← hPv]
      ext a
      rw [Ideal.mem_under, Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have hfix : g⁻¹ • algebraMap (𝓞 k) A a = algebraMap (𝓞 k) A a :=
        Subtype.ext ((show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from g⁻¹).commutes (a : k))
      rw [hfix]
    exact le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le (g • P)
      (le_iSup_of_le hmax (le_iSup_of_le hunder le_rfl))))
  change Normal k (IntermediateField.fixedField H)
  infer_instance

private theorem numberFieldTwistsProof (k : Type*) [Field k] : numberFieldTwists k := by
  intro _ p _ S _ hS
  let E := unramifiedExtension k S
  let _tq : TopologicalSpace (QZ p) := ⊥
  let _hn : Normal k E := unramifiedNormal k S
  have hroots := unramified_contains_roots p S hS
  let _enough (m : ℕ) : HasEnoughRootsOfUnity E (p ^ m) := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure k) (p ^ m)
    let t : E := ⟨ζ, hroots m ζ hζ.pow_eq_one⟩
    exact ⟨⟨t, (IsPrimitiveRoot.coe_submonoidClass_iff).mp hζ⟩, rootsOfUnity.isCyclic _ _⟩
  let χ := (cyclotomicCharacter E p).comp (MulSemiringAction.toRingAut (E ≃ₐ[k] E) E)
  have hc : Continuous χ := cyclotomicCharacter.continuous p k E
  refine ⟨hroots, _hn, χ, fun i ↦ scalarRep p χ i ℤ_[p], fun i ↦ scalarRep p χ i (QZ p),
    hc, ?_, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, continuousScalarReps p χ hc⟩
  intro σ
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure k) (p ^ m)
  let t : E := ⟨ζ, hroots m ζ hζ.pow_eq_one⟩
  let g : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k := σ
  let r := g.restrictNormalHom E
  have ht : t ^ p ^ m = 1 := Subtype.ext hζ.pow_eq_one
  have h1 := cyclotomicCharacter.spec p ((MulSemiringAction.toRingAut (E ≃ₐ[k] E) E) r) t ht
  have h2 := cyclotomicCharacter.spec p g.toRingEquiv ζ hζ.pow_eq_one
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact (congrArg (fun x : E ↦ (x : AlgebraicClosure k)) h1).symm.trans
    ((g.restrictNormal_commutes E t).trans h2)

end

section
open CategoryTheory Opposite Topology
open scoped TensorProduct

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime]

private abbrev PrimitiveLevel (k : Type*) [Field k] (p m : ℕ) :=
  {z : rootsOfUnity (p ^ m) (AlgebraicClosure k) // IsPrimitiveRoot z.val (p ^ m)}

private def powerDown {m n : ℕ} (h : m ≤ n) (z : PrimitiveLevel k p n) : PrimitiveLevel k p m := by
  have he : p ^ n = p ^ (n - m) * p ^ m := by rw [← pow_add, Nat.sub_add_cancel h]
  have hz := z.property.pow (pow_pos hp.out.pos _) he
  exact ⟨⟨_, hz.pow_eq_one⟩, hz⟩

private def towerFunctor (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] : ℕᵒᵖ ⥤ Type _ where
  obj j := PrimitiveLevel k p j.unop
  map f := ↾(powerDown (leOfHom f.unop))
  map_id j := by
    ext z
    simp [powerDown]
  map_comp {i j l} f g := by
    ext z
    change _ ^ p ^ (i.unop - l.unop) = (_ ^ p ^ (i.unop - j.unop)) ^ p ^ (j.unop - l.unop)
    rw [← pow_mul, ← pow_add, Nat.sub_add_sub_cancel (leOfHom f.unop) (leOfHom g.unop)]

private theorem hasRootSystem (hchar : (p : k) ≠ 0) : Nonempty (RootSystem k p) := by
  let _hp0 : NeZero (p : k) := ⟨hchar⟩
  let _finite (j : ℕᵒᵖ) : Finite ((towerFunctor k p).obj j) :=
    inferInstanceAs (Finite (PrimitiveLevel k p j.unop))
  let _ne (j : ℕᵒᵖ) : Nonempty ((towerFunctor k p).obj j) := by
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure k) (p ^ j.unop)
    let hu := hz.isUnit_unit (NeZero.ne _)
    exact ⟨⟨⟨_, hu.pow_eq_one⟩, hu⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system (towerFunctor k p)
  refine ⟨⟨fun m ↦ (s (op m)).val.val,
    fun m ↦ IsPrimitiveRoot.coe_units_iff.mpr (s (op m)).property, ?_⟩⟩
  intro m
  have h := congrArg (fun x : PrimitiveLevel k p m ↦ x.val.val) (hs (homOfLE (Nat.le_succ m)).op)
  change (s (op (m + 1))).val.val ^ p ^ ((m + 1) - m) = (s (op m)).val.val at h
  simpa using h

omit hp in
private theorem rootSystem_power (s : RootSystem k p) {m n : ℕ} (h : m ≤ n) :
    s.val n ^ (p ^ (n - m)) = s.val m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Nat.succ_sub hn, pow_succ', pow_mul, s.property.2 n, ih]

private def rootLevelEquiv (s : RootSystem k p) (m : ℕ) : ZMod (p ^ m) ≃+ Mu k (p ^ m) :=
  rootsEquiv (IsPrimitiveRoot.coe_units_iff.mp (s.property.1 m))

private theorem rootLevel_int (s : RootSystem k p) (m : ℕ) (a : ℤ) :
    muUnit (rootLevelEquiv s m (a : ZMod (p ^ m))) = s.val m ^ a := rootsEquiv_int _ _

private theorem rootLevel_down (s : RootSystem k p) {m n : ℕ} (h : m ≤ n) (a : ZMod (p ^ n)) :
    muUnit (rootLevelEquiv s n a) ^ p ^ (n - m) = muUnit (rootLevelEquiv s m
      (ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m)) a)) := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast (ZMod.castHom (Nat.pow_dvd_pow p h) (ZMod (p ^ m))), rootLevel_int,
    rootLevel_int, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, rootSystem_power s h]

private theorem muUnit_injective {n : ℕ} : Function.Injective (muUnit (k := k) (n := n)) :=
  fun _ _ h ↦ Subtype.ext h

private theorem rootLevel_val (s : RootSystem k p) (m : ℕ) (a : ZMod (p ^ m)) :
    muUnit (rootLevelEquiv s m a) = s.val m ^ a.val := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, zpow_natCast] using
    rootLevel_int s m (a.val : ℤ)

private theorem liftRootFamily (s : RootSystem k p) (a : (m : ℕ) → Mu k (p ^ m))
    (hc : ∀ m, muUnit (a (m + 1)) ^ p = muUnit (a m)) :
    ∃! z : ℤ_[p], ∀ m, rootLevelEquiv s m (PadicInt.toZModPow m z) = a m := by
  have hall {m n : ℕ} (h : m ≤ n) : muUnit (a n) ^ p ^ (n - m) = muUnit (a m) := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [Nat.succ_sub hn, pow_succ' p (n - m), pow_mul, hc, ih]
  let b := fun m ↦ (rootLevelEquiv s m).symm (a m)
  have hb (m : ℕ) : rootLevelEquiv s m (b m) = a m := (rootLevelEquiv s m).apply_symm_apply _
  obtain ⟨z, hz, hu⟩ := uniquePadicLift p b (fun m n h ↦ by
    apply (rootLevelEquiv s m).injective
    apply muUnit_injective
    rw [← rootLevel_down s h, hb, hb, hall h])
  exact ⟨z, fun m ↦ (congrArg (rootLevelEquiv s m) (hz m)).trans (hb m),
    fun y hy ↦ hu y fun m ↦ (rootLevelEquiv s m).injective ((hy m).trans (hb m).symm)⟩

private theorem basisScalar (s t : RootSystem k p) : ∃ b : ℤ_[p], ∀ m x,
    rootLevelEquiv t m x = rootLevelEquiv s m (PadicInt.toZModPow m b * x) := by
  let a := fun m ↦ rootLevelEquiv t m 1
  obtain ⟨b, hb, _⟩ := liftRootFamily s a (fun m ↦ by
    have h := rootLevel_down t (Nat.le_succ m) (1 : ZMod (p ^ (m + 1)))
    rw [map_one (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)))] at h
    simpa [a] using h)
  refine ⟨b, fun m x ↦ ?_⟩
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
  calc
    rootLevelEquiv t m (j : ZMod (p ^ m)) = j • a m := by rw [← map_zsmul, zsmul_eq_mul, mul_one]
    _ = j • rootLevelEquiv s m (PadicInt.toZModPow m b) := congrArg (j • ·) (hb m).symm
    _ = _ := by rw [← map_zsmul, zsmul_eq_mul, mul_comm]

private theorem basisUnit (s t : RootSystem k p) : ∃ b : ℤ_[p]ˣ, ∀ m x,
    rootLevelEquiv t m x = rootLevelEquiv s m (PadicInt.toZModPow m b.val * x) := by
  obtain ⟨b, hb⟩ := basisScalar s t
  obtain ⟨c, hc⟩ := basisScalar t s
  have hbc : b * c = 1 := PadicInt.ext_of_toZModPow.mp fun m ↦ by
    rw [map_mul, map_one]
    apply (rootLevelEquiv s m).injective
    rw [← hb, ← mul_one (PadicInt.toZModPow m c), ← hc]
  exact ⟨⟨b, c, hbc, (mul_comm c b).trans hbc⟩, hb⟩

private def rootIncl (k : Type*) [Field k] (p m n : ℕ) (h : m ≤ n) :
    Mu k (p ^ m) →+ Mu k (p ^ n) :=
  (Subgroup.inclusion (rootsOfUnity_le_of_dvd (Nat.pow_dvd_pow p h))).toAdditive

private theorem rootLevel_up (s : RootSystem k p) (m n : ℕ) (h : m ≤ n) (a : ZMod (p ^ m)) :
    rootIncl k p m n h (rootLevelEquiv s m a) = rootLevelEquiv s n (transition p m n h a) := by
  apply muUnit_injective
  change muUnit (rootLevelEquiv s m a) = _
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
  rw [transition_int, ← Int.cast_natCast (R := ZMod (p ^ n)) p, ← Int.cast_pow, ← Int.cast_mul,
    rootLevel_int, rootLevel_int, zpow_mul, ← Int.natCast_pow, zpow_natCast, rootSystem_power s h]

private theorem rootLevel_galois (s : RootSystem k p) (hchar : (p : k) ≠ 0) (m : ℕ)
    (g : absoluteGaloisGroup k) (a : ZMod (p ^ m)) :
    rootLevelEquiv s m (PadicInt.toZModPow m (ellCharacter k p g).val * a) =
      muAction k (p ^ m) g (rootLevelEquiv s m a) := by
  apply rootsOfUnity.coe_injective
  change (muUnit (rootLevelEquiv s m _) : AlgebraicClosure k) =
    (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from g)
      (muUnit (rootLevelEquiv s m a) : AlgebraicClosure k)
  rw [rootLevel_val, rootLevel_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact (ellAdicCyclotomicCharacter_spec_pow_val k p hchar g (s.property.1 m).pow_eq_one a).symm

end

section
open scoped TensorProduct

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]

private abbrev IntegralLine (p : ℕ) [Fact p.Prime] := ULift.{u} ℤ_[p]
private abbrev RationalLine (p : ℕ) [Fact p.Prime] := IntegralLine.{u} p ⊗[ℤ_[p]] ℚ_[p]

private def basisIntegral (b : ℤ_[p]ˣ) : ℤ_[p] ≃ₗ[ℤ_[p]] IntegralLine.{u} p :=
  (LinearEquiv.smulOfUnit b).trans ULift.moduleEquiv.symm

private def rationalCoord (p : ℕ) [Fact p.Prime] : RationalLine.{u} p ≃ₗ[ℤ_[p]] ℚ_[p] :=
  (TensorProduct.congr ULift.moduleEquiv (LinearEquiv.refl ℤ_[p] ℚ_[p])).trans
    (TensorProduct.lid ℤ_[p] ℚ_[p])

private theorem rationalCoord_tmul (x : IntegralLine.{u} p) (q : ℚ_[p]) :
    rationalCoord p (x ⊗ₜ[ℤ_[p]] q) = (x.down : ℚ_[p]) * q := by
  rw [rationalCoord, LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul]
  rfl

private theorem rationalModel (b : RootSystem k p → ℤ_[p]ˣ) :
    ∃ (_ : Module ℚ_[p] (RationalLine.{u} p)) (_ : TopologicalSpace (RationalLine.{u} p))
      (ρV : Representation ℚ_[p] (absoluteGaloisGroup k) (RationalLine.{u} p))
      (eV : RootSystem k p → ℚ_[p] ≃ₗ[ℚ_[p]] (RationalLine.{u} p)),
      (∀ (q : ℚ_[p]) (x : IntegralLine.{u} p) (y : ℚ_[p]),
        q • (x ⊗ₜ[ℤ_[p]] y) = x ⊗ₜ[ℤ_[p]] (q * y)) ∧
      FiniteDimensional ℚ_[p] (RationalLine.{u} p) ∧ Module.finrank ℚ_[p] (RationalLine.{u} p) = 1 ∧
      actionContinuous _ ℚ_[p] (RationalLine.{u} p) ρV ∧
      (∀ σ x q, ρV σ (x ⊗ₜ[ℤ_[p]] q) = ((ellCharacter k p σ).val • x) ⊗ₜ[ℤ_[p]] q) ∧
      (∀ s q, eV s q = (basisIntegral.{u} (b s) 1) ⊗ₜ[ℤ_[p]] q) ∧
      (∀ s, Continuous (eV s) ∧ Continuous (eV s).symm) ∧
      (∀ s σ q, ρV σ (eV s q) = eV s ((ellCharacter k p σ : ℤ_[p]ˣ) • q)) ∧
      ∀ s t (c : ℤ_[p]ˣ), (∀ x, basisIntegral.{u} (b t) x = basisIntegral (b s) (c • x)) →
        ∀ q, eV t q = eV s (c • q) := by
  let coord := rationalCoord.{u} p
  let _mod := coord.toAddEquiv.module ℚ_[p]
  let e := coord.toAddEquiv.linearEquiv ℚ_[p]
  let _top := TopologicalSpace.induced e inferInstance
  let χ := scalarCharQ k p
  let τ := (Representation.trivial ℚ_[p] (absoluteGaloisGroup k) ℚ_[p]).twistByCharacter χ 1
  let r := transportRep e τ
  let uQ := fun s ↦ Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom (b s)
  let ev := fun s ↦ (LinearEquiv.smulOfUnit (uQ s)).trans e.symm
  have he : Continuous e := continuous_induced_dom
  have hei : Continuous e.symm := continuous_induced_rng.mpr
    (continuous_id.congr fun q : ℚ_[p] ↦ (e.apply_symm_apply q).symm)
  have ht (x : IntegralLine.{u} p) (q : ℚ_[p]) : e (x ⊗ₜ[ℤ_[p]] q) = (x.down : ℚ_[p]) * q :=
    rationalCoord_tmul x q
  have her (g : absoluteGaloisGroup k) (x : RationalLine.{u} p) :
      e (r g x) = (((ellCharacter k p g).val : ℤ_[p]) : ℚ_[p]) * e x := by
    change e (e.symm _) = _
    rw [e.apply_symm_apply]
    simp [τ, Representation.twistByCharacter_apply, χ, scalarCharQ]
  have hev (s : RootSystem k p) (q : ℚ_[p]) : e (ev s q) = (((b s).val : ℤ_[p]) : ℚ_[p]) * q :=
    e.apply_symm_apply _
  refine ⟨_mod, _top, r, ev, ?_, Module.Finite.equiv e.symm,
    e.finrank_eq.trans (Module.finrank_self _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q x y
    apply e.injective
    rw [map_smul, ht, ht, smul_eq_mul]
    ring
  · have hc : Continuous (fun g ↦ (((ellCharacter k p g).val : ℤ_[p]) : ℚ_[p])) :=
      (show Continuous (algebraMap ℤ_[p] ℚ_[p]) from continuous_subtype_val).comp
        (Units.continuous_val.comp (continuous_ellAdicCyclotomicCharacter k p))
    apply continuous_induced_rng.mpr
    exact ((hc.comp continuous_fst).mul (he.comp continuous_snd)).congr fun x ↦ (her x.1 x.2).symm
  · intro g x q
    apply e.injective
    rw [her, ht, ht]
    change _ = (((ellCharacter k p g).val * x.down : ℤ_[p]) : ℚ_[p]) * q
    rw [PadicInt.coe_mul, mul_assoc]
  · intro s q
    apply e.injective
    rw [hev, ht]
    change _ = (((b s).val * 1 : ℤ_[p]) : ℚ_[p]) * q
    rw [mul_one]
  · intro s
    exact ⟨hei.comp (continuous_const.mul continuous_id), (continuous_const.mul he)⟩
  · intro s g q
    apply e.injective
    rw [her, hev, hev]
    change _ = _ * (_ * q)
    ring
  · intro s t c hc q
    apply e.injective
    rw [hev, hev]
    have h := congrArg ULift.down (hc 1)
    change (b t).val * 1 = (b s).val * (c.val * 1) at h
    simp only [mul_one] at h
    change _ = _ * ((c.val : ℚ_[p]) * q)
    rw [h, PadicInt.coe_mul, mul_assoc]

end

section
open Topology

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime]

private abbrev GeometricTorsion (k : Type*) [Field k] (p : ℕ) :=
  AddCommGroup.DirectLimit (fun m ↦ Mu k (p ^ m)) (rootIncl k p)

private def torsionCoord (s : RootSystem k p) : QZ p ≃+ GeometricTorsion k p :=
  (scalarLimitEquiv p).symm.trans (AddCommGroup.DirectLimit.congr (rootLevelEquiv s)
    fun m n h ↦ AddMonoidHom.ext fun a ↦ (rootLevel_up s m n h a).symm)

private theorem torsionCoord_level (s : RootSystem k p) (m : ℕ) (a : ZMod (p ^ m)) :
    torsionCoord s (torsionLevel p m a) =
      AddCommGroup.DirectLimit.of _ _ m (rootLevelEquiv s m a) := by
  rw [← scalarLimitEquiv_of, torsionCoord, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  apply AddCommGroup.DirectLimit.congr_apply_of

private def rootProjection (s : RootSystem k p) (m : ℕ) : IntegralLine.{u} p →+ Mu k (p ^ m) :=
  (rootLevelEquiv s m).toAddMonoidHom.comp ((PadicInt.toZModPow m).toAddMonoidHom.comp
    (ULift.moduleEquiv (R := ℤ_[p])).toAddEquiv.toAddMonoidHom)

private theorem projection_system (s : RootSystem k p) (m : ℕ) (x : IntegralLine.{u} p) :
    muUnit (rootProjection s (m + 1) x) ^ p = muUnit (rootProjection s m x) := by
  have h := rootLevel_down s (Nat.le_succ m) (PadicInt.toZModPow (m + 1) x.down)
  rw [← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow m (m + 1) (Nat.le_succ m)] at h
  simpa [rootProjection] using h

private theorem projection_lift (s : RootSystem k p) (a : (m : ℕ) → Mu k (p ^ m))
    (hc : ∀ m, muUnit (a (m + 1)) ^ p = muUnit (a m)) :
    ∃! x : IntegralLine.{u} p, ∀ m, rootProjection s m x = a m := by
  obtain ⟨z, hz, hu⟩ := liftRootFamily s a hc
  exact ⟨ULift.up z, hz, fun y hy ↦ ULift.ext (hu y.down hy)⟩

private theorem projection_inducing (s : RootSystem k p) :
    let _top (m : ℕ) : TopologicalSpace (Mu k (p ^ m)) := ⊥
    IsInducing (fun x : IntegralLine.{u} p ↦ fun m ↦ rootProjection s m x) := by
  let _top (m : ℕ) : TopologicalSpace (Mu k (p ^ m)) := ⊥
  let _discrete (m : ℕ) : DiscreteTopology (Mu k (p ^ m)) := ⟨rfl⟩
  let _compact : CompactSpace (IntegralLine.{u} p) := Homeomorph.ulift.symm.compactSpace
  apply IsEmbedding.isInducing
  apply IsClosedEmbedding.isEmbedding
  apply Continuous.isClosedEmbedding
  · exact continuous_pi fun m ↦ (continuous_of_discreteTopology (f := rootLevelEquiv s m)).comp
      ((continuousResidue p m).comp continuous_uliftDown)
  · intro x y h
    exact ULift.ext (PadicInt.ext_of_toZModPow.mp fun m ↦
      (rootLevelEquiv s m).injective (congrFun h m))

private def unshifted {G M : Type*} [Group G] [AddCommGroup M] [Module ℤ_[p] M]
    (χ : G →* ℤ_[p]ˣ) : Representation ℤ_[p] G M where
  toFun g := (χ g).val • LinearMap.id
  map_one' := by
    ext a
    simp
  map_mul' g h := by
    ext a
    change (χ (g * h)).val • a = (χ g).val • (χ h).val • a
    rw [map_mul, Units.val_mul, mul_smul]

private theorem unshifted_eq {G M : Type*} [Group G] [AddCommGroup M] [Module ℤ_[p] M]
    (χ : G →* ℤ_[p]ˣ) : unshifted (M := M) χ = scalarRep p χ 1 M := by
  ext g a
  change _ = (χ g ^ 1).val • a
  rw [zpow_one]
  rfl

private theorem geometricProof (hchar : (p : k) ≠ 0) : geometricModels k p := by
  let s₀ := (hasRootSystem hchar).some
  choose b hb using basisUnit s₀
  let T := IntegralLine.{u} p
  let D := GeometricTorsion k p
  let χ := ellCharacter k p
  let e := torsionCoord s₀
  let _tm (m : ℕ) : TopologicalSpace (Mu k (p ^ m)) := ⊥
  let _tq : TopologicalSpace (QZ p) := ⊥
  let _td : TopologicalSpace D := ⊥
  let _dq : @DiscreteTopology (QZ p) _tq := ⟨rfl⟩
  let _dd : @DiscreteTopology D _td := ⟨rfl⟩
  let rT : Representation ℤ_[p] (absoluteGaloisGroup k) T := unshifted χ
  let rQ : Representation ℤ_[p] (absoluteGaloisGroup k) (QZ p) := unshifted χ
  let rD := transportRep e.symm.toIntLinearEquiv (restrictRep rQ)
  let eT := fun s ↦ basisIntegral.{u} (b s)
  let eD := fun s ↦ (LinearEquiv.smulOfUnit (M := QZ p) (b s)).toAddEquiv.trans e
  have hr (g : absoluteGaloisGroup k) (a : QZ p) : rD g (e a) = e ((χ g).val • a) := by
    change e ((χ g).val • e.symm (e a)) = _
    rw [e.symm_apply_apply]
  have hc : Continuous (fun g ↦ (χ g).val) :=
    Units.continuous_val.comp (continuous_ellAdicCyclotomicCharacter k p)
  have hcQ : actionContinuous _ ℤ_[p] (QZ p) rQ := by
    dsimp only [rQ]
    rw [unshifted_eq]
    exact (continuousScalarReps p χ (continuous_ellAdicCyclotomicCharacter k p) 1).2
  refine ⟨⟨s₀⟩, T, inferInstance, inferInstance, inferInstance, rootProjection s₀, rT,
    fun m ↦ muAction k (p ^ m), rootIncl k p, rD, rQ, rootLevelEquiv, eT, eD,
    fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, projection_system s₀, projection_lift s₀,
    projection_inducing s₀, ?_, ?_, fun _ _ ↦ rfl, ?_, hcQ, rootLevel_int,
    fun s ↦ rootLevel_galois s hchar, fun s _ _ h ↦ rootLevel_down s h, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ ↦ ⟨continuous_of_discreteTopology, continuous_of_discreteTopology⟩, ?_, rationalModel b⟩
  · intro m g x
    change rootLevelEquiv s₀ m (PadicInt.toZModPow m ((χ g).val * x.down)) = _
    rw [map_mul]
    exact rootLevel_galois s₀ hchar m g _
  · intro m g x
    obtain ⟨a, rfl⟩ := (rootLevelEquiv s₀ m).surjective x
    rw [← torsionCoord_level, hr, smul_torsionLevel, torsionCoord_level, rootLevel_galois s₀ hchar]
  · exact continuous_uliftUp.comp
      ((hc.comp continuous_fst).mul (continuous_uliftDown.comp continuous_snd))
  · intro s m n h a
    rw [rootLevel_up, ← ZMod.natCast_zmod_val a, ← Int.cast_natCast, transition_int]
    simp
  · intro s m x
    change rootLevelEquiv s₀ m (PadicInt.toZModPow m ((b s).val * x)) = _
    rw [map_mul]
    exact (hb s m _).symm
  · intro s
    exact ⟨continuous_uliftUp.comp (continuous_const.mul continuous_id),
      continuous_const.mul continuous_uliftDown⟩
  · intro s g x
    apply ULift.ext
    exact mul_left_comm _ _ _
  · intro s m a
    change e ((b s).val • qzMk p _) = _
    rw [← torsionLevel_int, smul_torsionLevel, torsionCoord_level, ← hb]
  · intro s g x
    change rD g (e ((b s).val • x)) = e ((b s).val • (χ g).val • x)
    rw [hr, smul_comm]
  · exact continuousPullAction e.symm e (fun g a ↦ rQ g a) continuous_of_discreteTopology
      continuous_of_discreteTopology hcQ
  · intro s t
    let c := (b s)⁻¹ * b t
    have hbc : (b s).val * c.val = (b t).val := congrArg Units.val (mul_inv_cancel_left (b s) (b t))
    have hfin (m : ℕ) (x : ZMod (p ^ m)) : rootLevelEquiv t m x =
        rootLevelEquiv s m (PadicInt.toZModPow m c.val * x) := by
      rw [hb t, hb s, ← mul_assoc, ← map_mul, hbc]
    refine ⟨c, fun m ↦ ?_, hfin, fun x ↦ ULift.ext ?_, fun x ↦ ?_⟩
    · have h := congrArg muUnit (hfin m 1)
      rw [mul_one, rootLevel_val s] at h
      have h1 := rootLevel_int t m (1 : ℤ)
      simp only [Int.cast_one, zpow_one] at h1
      exact h1.symm.trans h
    · change (b t).val * x = (b s).val * (c.val * x)
      rw [← mul_assoc, hbc]
    · change e ((b t).val • x) = e ((b s).val • (c.val • x))
      rw [smul_smul, hbc]

end

/-- **Cyclotomic character and Tate twists.** For a field `k`, the absolute Galois group
has a unique continuous character into the product of the prime-to-characteristic
p-adic unit groups, determined by its action on all roots of unity. Its components
are Mathlib's cyclotomic characters restricted to the absolute Galois group.
For a finite discrete abelian Galois module of order prime to the characteristic,
the `i`-th twist keeps its underlying group and multiplies the original action of
`σ` by $\chi(\sigma)^i$. The construction extends to filtered discrete colimits and
cofiltered limits.

The scalar integral and torsion models have the specified reduction and multiplication
transition maps. The geometric integral model uses power maps and the geometric torsion
model uses inclusions. Compatible primitive roots give equivariant finite-level and
limit identifications; changing the compatible roots changes the identifications by a
p-adic unit. Positive finite twists identify with tensor powers of roots of unity.
Rational twists are tensor twists, the twisted dual uses `Representation.dual`, and the
rational geometric Tate module is one-dimensional with cyclotomic action. Over a number
field, the character and scalar twists descend to the maximal extension unramified
outside a set containing the infinite places and the places above the chosen prime.

Conventions: the algebraic closure presents the absolute Galois group, which is unchanged
by restricting to the separable closure. `PrimeToChar` allows every positive order in
characteristic zero. `QZ` is the quotient by the image of the p-adic integers
(`PadicInt.subring`). `unramifiedExtension` is the fixed field of the subgroup generated
by all inertia groups outside the prescribed set of places. All geometric identifications
are chosen, including the rational one; no canonical scalar-to-geometric identification
is asserted.

Sources: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, second edition,
electronic edition version 2.3 (2020), Definition (7.3.6), the subsequent remarks on p. 398,
and Proposition (8.3.4); J. Bellaïche, *An introduction to the conjecture of Bloch and Kato*
(2009), §§2.1.2–2.1.3. -/
public theorem exists_cyclotomicCharacter_tateTwists (k : Type u) [Field k] :
  ∃ (χ : absoluteGaloisGroup k →* CyclotomicUnits k) (χn : FiniteCharacters k),
    Continuous χ ∧ CharacterSpec k χ ∧
    (∀ ψ : absoluteGaloisGroup k →* CyclotomicUnits k, CharacterSpec k ψ → ψ = χ) ∧
    (∀ n hn hc, Continuous (χn n hn hc)) ∧
    (∀ n hn hc σ a, Congruent k n a (χ σ) ↔ (a : ZMod n) = (χn n hn hc σ : ZMod n)) ∧
    finiteTwists.{u, v} k χn ∧ limitTwists.{u, v, w} k χn ∧
    positiveTensorTwists k χn ∧
    (∀ p : CyclotomicPrimes k,
      (∀ m : ℕ, HasEnoughRootsOfUnity (AlgebraicClosure k) ((p.val : ℕ) ^ m)) ∧
      (∀ σ, χ σ p = ellCharacter k (p.val : ℕ) σ) ∧
      Continuous (ellCharacter k (p.val : ℕ)) ∧
      (∀ (σ : absoluteGaloisGroup k) (m : ℕ) (ζ : AlgebraicClosure k),
        ζ ^ (p.val : ℕ) ^ m = 1 →
        (show AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k from σ) ζ =
          ζ ^ (PadicInt.toZModPow m (ellCharacter k (p.val : ℕ) σ : ℤ_[(p.val : ℕ)])).val) ∧
      scalarModels k (p.val : ℕ) ∧ geometricModels k (p.val : ℕ) ∧
      vectorTwists.{u, v} k (p.val : ℕ)) ∧
    numberFieldTwists k := by
  refine ⟨_, _, continuousTwistProduct k, charSpecProd k, charSpecUnique k,
    finiteCharacter_continuous k, fun _ hn hc _ _ ↦ residue_iff hn hc,
    finiteTwistsOfContinuous _ (finiteCharacter_continuous k), limitTwistsProof k,
    positiveTensorProof k, ?_, numberFieldTwistsProof k⟩
  intro p
  have hpk := CharP.cast_ne_zero_of_ne_of_prime k p.val.property p.property.symm
  let _hnz : NeZero ((p.val : ℕ) : k) := ⟨hpk⟩
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ rfl, continuous_ellAdicCyclotomicCharacter k p.val,
    fun σ _ _ hζ ↦ ellAdicCyclotomicCharacter_spec k p.val hpk σ hζ,
    scalarModelsProof p.val k, geometricProof hpk, vectorTwistsProof k p.val⟩

end Field
