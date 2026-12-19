/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BrauerNesbitt

-- Equal characteristic polynomials on a spanning set force equal multiplicities.
example {K A : Type*} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A] {r : ℕ}
    (S : Fin r → Type*) [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)] [∀ i, Module K (S i)]
    [∀ i, IsScalarTower K A (S i)] [∀ i, FiniteDimensional K (S i)] [∀ i, IsSimpleModule A (S i)]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) (e f : Fin r → ℕ)
    (h : ∀ a : A, (DistribSMul.toLinearMap K (∀ i, Fin (e i) → S i) a).charpoly =
      (DistribSMul.toLinearMap K (∀ i, Fin (f i) → S i) a).charpoly) :
    e = f :=
  Module.End.multiplicity_eq_of_charpoly_eq S hS (X := Set.univ) Submodule.span_univ e f
    fun a _ => h a

-- Isomorphic modules give the same characteristic polynomial.
example {K A X Y : Type*} [Field K] [Ring A] [Algebra K A] [AddCommGroup X] [Module A X]
    [Module K X] [IsScalarTower K A X] [FiniteDimensional K X] [AddCommGroup Y] [Module A Y]
    [Module K Y] [IsScalarTower K A Y] [FiniteDimensional K Y] (e : X ≃ₗ[A] Y) (a : A) :
    (DistribSMul.toLinearMap K X a).charpoly = (DistribSMul.toLinearMap K Y a).charpoly :=
  Module.End.charpoly_eq_of_linearEquiv e a

-- Equal characteristic polynomials give the same composition factors, factor by factor.
example {K A M N : Type*} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A] [AddCommGroup M]
    [Module A M] [Module K M] [IsScalarTower K A M] [FiniteDimensional K M] [AddCommGroup N]
    [Module A N] [Module K N] [IsScalarTower K A N] [FiniteDimensional K N]
    (h : ∀ a : A, (DistribSMul.toLinearMap K M a).charpoly =
      (DistribSMul.toLinearMap K N a).charpoly)
    (s : CompositionSeries (Submodule A M)) (hs₀ : s.head = ⊥) (hs : s.last = ⊤)
    (t : CompositionSeries (Submodule A N)) (ht₀ : t.head = ⊥) (ht : t.last = ⊤) :
    ∃ σ : Fin s.length ≃ Fin t.length, ∀ i, Nonempty
      ((↥(s i.succ) ⧸ Submodule.comap (Submodule.subtype (s i.succ)) (s i.castSucc)) ≃ₗ[A]
        (↥(t (σ i).succ) ⧸
          Submodule.comap (Submodule.subtype (t (σ i).succ)) (t (σ i).castSucc))) :=
  Module.End.exists_equiv_compositionSeries_of_charpoly_eq (X := Set.univ)
    Submodule.span_univ (fun a _ => h a) s hs₀ hs t ht₀ ht
