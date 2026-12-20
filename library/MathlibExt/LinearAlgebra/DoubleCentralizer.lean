/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Charpoly.Basic
import MathlibExt.LinearAlgebra.InvariantFactorDecomposition

/-!
# Double centralizer of a single operator

Use a cyclic decomposition with moduli in divisibility order. The last modulus annihilates
every summand. For any target vector, a module endomorphism can therefore project to the last
coordinate and send its generator to that vector. Commuting with all these maps forces one
polynomial to act on the entire space.
-/

/-- The product of the cyclic modules presented by the entries of `f`. -/
private abbrev InvariantFactorModel {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R) :=
  (i : Fin k) → R ⧸ Ideal.span {f i}

/-- If the moduli form a divisibility chain (`f i ∣ f j` whenever `i ≤ j`), a function
commuting with every linear endomorphism of the invariant-factor model is multiplication by a
single scalar. -/
private theorem InvariantFactorModel.exists_smul_of_commute {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → R) (hf : ∀ i j, i ≤ j → f i ∣ f j)
    (S : InvariantFactorModel f → InvariantFactorModel f)
    (hS : ∀ (F : Module.End R (InvariantFactorModel f)) x, S (F x) = F (S x)) :
    ∃ p : R, ∀ x, S x = p • x := by
  cases k with
  | zero => exact ⟨0, fun x => funext fun i => i.elim0⟩
  | succ n =>
    let j := Fin.last n
    let u : InvariantFactorModel f := fun _ => 1
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (S u j)
    refine ⟨p, fun x => ?_⟩
    have hann : f j • x = 0 := by
      funext i
      change f j • x i = 0
      have hz : Ideal.Quotient.mk (Ideal.span {f i}) (f j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hf i j (Fin.le_last i)))
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, hz, zero_mul]
    let L := Submodule.liftQSpanSingleton (f j) ((LinearMap.id : R →ₗ[R] R).smulRight x) hann
    let F : Module.End R (InvariantFactorModel f) := L.comp (LinearMap.proj j)
    have hFu : F u = x := by
      change (1 : R) • x = x
      exact one_smul R x
    calc
      S x = S (F u) := congrArg S hFu.symm
      _ = F (S u) := hS F u
      _ = p • x := by
        change L (S u j) = p • x
        rw [← hp]
        rfl

namespace Module.End

open Polynomial Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **The double centralizer of a single finite-dimensional operator over a field.**
Let $T$ be an endomorphism of a finite-dimensional vector space over an arbitrary field $K$.
The endomorphisms commuting with every endomorphism that commutes with $T$ form precisely the
subalgebra $K[T]$ of polynomials in $T$. Both centralizers are taken in the full endomorphism
algebra, not just among its invertible elements. No cyclicity or splitting assumption is needed.

Source: X.-D. Hou, *On the centralizer of the centralizer of a matrix*, Linear Algebra Appl.
256 (1997), 251–261,
[abstract, p. 251](https://www.sciencedirect.com/science/article/pii/S0024379596000353).
The abstract recalls this identity over an arbitrary field before considering invertible
centralizers. The basis-free formulation including the zero space is derived here. -/
public theorem centralizer_centralizer_singleton_eq_adjoin (T : End K V) :
    Subalgebra.centralizer K (Subalgebra.centralizer K {T} : Set (End K V)) =
      Algebra.adjoin K {T} := by
  classical
  apply le_antisymm _ (Algebra.adjoin_le_centralizer_centralizer K {T})
  intro S hS
  obtain ⟨r, k, f, _, _, hdvd, ⟨u⟩⟩ :=
    MathlibExt.LinearAlgebra.InvariantFactors.exists_invariantFactorDecomposition
      (R := K[X]) (AEval' T)
  -- The characteristic polynomial annihilates the module, hence no free coordinate occurs.
  have kill (x : AEval' T) : T.charpoly • x = 0 := by
    apply (AEval'.of T).symm.injective
    rw [AEval.of_symm_smul, T.aeval_self_charpoly, zero_smul, map_zero]
  have : IsEmpty (Fin r) := ⟨fun i => by
    obtain ⟨v, hv⟩ := u.surjective ((fun _ => 1), 0)
    have hh := congrArg (fun y => (u y).1 i) (kill v)
    exact T.charpoly_monic.ne_zero (by simpa [map_smul, hv] using hh)⟩
  let e : AEval' T ≃ₗ[K[X]] InvariantFactorModel f := u.trans LinearEquiv.uniqueProd
  let E := (AEval'.of T).trans (e.restrictScalars K)
  have action (p : K[X]) (v : V) : E (aeval T p v) = p • E v := by
    change e (AEval'.of T (aeval T p v)) = p • e (AEval'.of T v)
    rw [show AEval'.of T (aeval T p v) = p • AEval'.of T v from rfl, e.map_smul]
  have actX (v : V) : E (T v) = (X : K[X]) • E v := by simpa using action X v
  let s := E.conj S
  have hs (F : End K[X] (InvariantFactorModel f)) (x : InvariantFactorModel f) :
      s (F x) = F (s x) := by
    let L := E.symm.conj (F.restrictScalars K)
    have hL (v : V) : E (L v) = F (E v) := E.apply_symm_apply _
    have hmem : L ∈ Subalgebra.centralizer K {T} := by
      rw [Subalgebra.mem_centralizer_iff, Set.forall_mem_singleton]
      apply LinearMap.ext; intro v; apply E.injective
      change E (T (L v)) = E (L (T v))
      rw [actX, hL, hL, actX, F.map_smul]
    have eqn : L * S = S * L := hS L hmem
    obtain ⟨v, rfl⟩ := E.surjective x
    have eqS (v : V) : s (E v) = E (S v) := by simp [s]
    rw [← hL, eqS, eqS, ← hL]
    exact congrArg E (LinearMap.congr_fun eqn.symm v)
  obtain ⟨p, hp⟩ := InvariantFactorModel.exists_smul_of_commute f hdvd s hs
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨p, LinearMap.ext fun v => E.injective ?_⟩
  change E (aeval T p v) = E (S v)
  rw [action, ← hp (E v)]
  simp [s]

end Module.End
