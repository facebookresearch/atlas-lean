/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Charpoly.Basic
import MathlibExt.LinearAlgebra.InvariantFactorDecomposition

/-!
# Dimension of the rectangular Sylvester kernel from polynomial invariant factors

The equation `A ∘ₗ X = X ∘ₗ B` says that `X` is a homomorphism of the polynomial modules on
which the variable acts by `B` and `A`. A homomorphism from `K[X]/(g)` to `K[X]/(f)` is
determined by an element killed by `g`. For `f ≠ 0`, multiplication by `g` on `K[X]/(f)` has equal
kernel and cokernel dimensions; the cokernel is `K[X]/(f,g)`. No field extension is involved.
-/

namespace Ideal.Quotient

variable {R : Type*} [CommRing R]

private theorem smul_one_eq_mk (I : Ideal R) (t : R) :
    t • (1 : R ⧸ I) = mk I t := by
  rw [Algebra.smul_def, mul_one, algebraMap_eq]

/-- Evaluation at `1` on linear maps out of a principal quotient. Its inverse sends `x` to
`[t] ↦ t • x`. Both maps are linear over any commuting scalar action. -/
private def homSpanSingletonEquivKerSMul (K : Type*) [Semiring K] (M : Type*) [AddCommGroup M]
    [Module R M] [Module K M] [SMulCommClass R K M] (g : R) :
    ((R ⧸ Ideal.span {g}) →ₗ[R] M) ≃ₗ[K] LinearMap.ker (DistribSMul.toLinearMap K M g) where
  toFun F := ⟨F 1, by
    change g • F 1 = 0
    rw [← F.map_smul, smul_one_eq_mk, eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g),
      map_zero]⟩
  invFun x := Submodule.liftQSpanSingleton g (LinearMap.toSpanSingleton R M (x : M)) x.property
  left_inv F := by
    apply LinearMap.ext
    intro q
    obtain ⟨t, rfl⟩ := mk_surjective q
    change t • F 1 = F (mk _ t)
    rw [← F.map_smul, smul_one_eq_mk]
  right_inv x := by
    apply Subtype.ext
    change (1 : R) • (x : M) = x
    exact one_smul R _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Ideal.Quotient

namespace Polynomial

variable {K : Type*} [CommRing K]

/-- Linear maps between polynomial quotients, identified by evaluation at `1` with the
kernel of left multiplication by the residue class of the source generator. -/
private noncomputable def quotientHomEquivKerLmul (f g : K[X]) :
    ((K[X] ⧸ Ideal.span {g}) →ₗ[K[X]] (K[X] ⧸ Ideal.span {f})) ≃ₗ[K]
      LinearMap.ker (Algebra.lmul K (K[X] ⧸ Ideal.span {f}) (Ideal.Quotient.mk _ g)) :=
  Ideal.Quotient.homSpanSingletonEquivKerSMul K (K[X] ⧸ Ideal.span {f}) g

end Polynomial

open Module

namespace Polynomial

/-- For `f ≠ 0`, multiplication by `g` on `K[X]/(f)` has nullity `natDegree (gcd f g)`. -/
private theorem finrank_ker_lmul_quotient_span {K : Type*} [Field K] [DecidableEq K]
    (f g : K[X]) (hf : f ≠ 0) :
    let I := Ideal.span ({f} : Set K[X])
    let Qf := K[X] ⧸ I
    let mulG : Qf →ₗ[K] Qf := Algebra.lmul K Qf (Ideal.Quotient.mk I g)
    finrank K (LinearMap.ker mulG) = (EuclideanDomain.gcd f g).natDegree := by
  intro I Qf mulG
  let : Module.Finite K Qf := (AdjoinRoot.powerBasis hf).finite
  let J := Ideal.span ({g} : Set K[X])
  let S : Ideal Qf := J.map (Ideal.Quotient.mk I)
  have hr : LinearMap.range mulG = S.restrictScalars K := by
    ext x
    change (∃ y : Qf, Ideal.Quotient.mk I g * y = x) ↔
      x ∈ (Ideal.span {g}).map (Ideal.Quotient.mk I)
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  have hIJ : I ⊔ J = Ideal.span {EuclideanDomain.gcd f g} := by
    rw [EuclideanDomain.span_gcd, Ideal.span_insert]
  calc
    finrank K (LinearMap.ker mulG) = finrank K (Qf ⧸ S) := by
      have h := LinearMap.finrank_range_add_finrank_ker mulG
      rw [hr, add_comm] at h
      exact Nat.add_right_cancel (h.trans (S.restrictScalars K).finrank_quotient_add_finrank.symm)
    _ = finrank K (K[X] ⧸ (I ⊔ J)) :=
      (DoubleQuot.quotQuotEquivQuotSupₐ K I J).toLinearEquiv.finrank_eq
    _ = finrank K (K[X] ⧸ Ideal.span {EuclideanDomain.gcd f g}) :=
      (Ideal.quotientEquivAlgOfEq K hIJ).toLinearEquiv.finrank_eq
    _ = _ := finrank_quotient_span_eq_natDegree

end Polynomial

namespace LinearMap

/-- A map out of a finite product and into any product is determined by its component maps.
The equivalence is linear for any second scalar action commuting with `R` on the targets. -/
private noncomputable def piHomBlocks (K R : Type*) [Semiring K] [Semiring R]
    {J I : Type*} [Finite J] (M : J → Type*) (N : I → Type*)
    [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] [∀ i, Module K (N i)]
    [∀ i, SMulCommClass R K (N i)] :
    ((∀ j, M j) →ₗ[R] ∀ i, N i) ≃ₗ[K] (∀ j i, M j →ₗ[R] N i) := by
  classical
  letI := Fintype.ofFinite J
  exact (LinearMap.lsum R M K).symm.trans
    (LinearEquiv.piCongrRight fun _ => (LinearEquiv.linearMapPi K).symm)

/-- For two finite index types and finite-dimensional component Hom spaces, the dimension is the sum
of the component dimensions. -/
private theorem finrank_piHomBlocks (K R : Type*) [Field K] [Semiring R]
    {J I : Type*} [Fintype J] [Fintype I] (M : J → Type*) (N : I → Type*)
    [∀ j, AddCommMonoid (M j)] [∀ j, Module R (M j)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, Module K (N i)]
    [∀ i, SMulCommClass R K (N i)] [∀ j i, FiniteDimensional K (M j →ₗ[R] N i)] :
    Module.finrank K ((∀ j, M j) →ₗ[R] ∀ i, N i) =
      ∑ j, ∑ i, Module.finrank K (M j →ₗ[R] N i) := by
  rw [(piHomBlocks K R M N).finrank_eq]
  simp only [Module.finrank_pi_fintype]

end LinearMap

namespace Polynomial

open scoped Polynomial

local notation "Q(" p ")" => Polynomial _ ⧸ Ideal.span {p}

/-- For nonzero defining polynomials, the space of polynomial-linear maps is finite over `K`. -/
private theorem finiteDimensional_quotientHom {K : Type*} [Field K] {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) : FiniteDimensional K (Q(p) →ₗ[K[X]] Q(q)) := by
  have : FiniteDimensional K (Q(p)) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hp)
  have : FiniteDimensional K (Q(q)) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hq)
  infer_instance

/-- The dimension of polynomial-linear maps between products of cyclic quotients, over `K`. -/
private theorem finrank_piQuotientHom {K : Type*} [Field K] {m n : ℕ}
    (f : Fin m → K[X]) (g : Fin n → K[X]) (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0) :
    Module.finrank K ((∀ j, Q(g j)) →ₗ[K[X]] ∀ i, Q(f i)) =
      ∑ j, ∑ i, Module.finrank K (Q(g j) →ₗ[K[X]] Q(f i)) := by
  have (j : Fin n) (i : Fin m) : FiniteDimensional K (Q(g j) →ₗ[K[X]] Q(f i)) :=
    finiteDimensional_quotientHom (hg j) (hf i)
  exact LinearMap.finrank_piHomBlocks K K[X] (fun j => Q(g j)) (fun i => Q(f i))

end Polynomial

open Polynomial

namespace MathlibExt.LinearAlgebra.InvariantFactors

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The polynomial module of a finite-dimensional endomorphism is a product of cyclic quotients
by its nonzero nonunit invariant factors, in divisibility order. -/
private theorem exists_invariantFactors_aeval' (A : Module.End K V) :
    ∃ (k : ℕ) (f : Fin k → K[X]),
      (∀ i, f i ≠ 0) ∧ (∀ i, ¬ IsUnit (f i)) ∧ (∀ i j, i ≤ j → f i ∣ f j) ∧
        Nonempty (Module.AEval' A ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span ({f i} : Set K[X])) := by
  classical
  obtain ⟨r, k, f, hne, hnu, hdvd, ⟨e⟩⟩ :=
    exists_invariantFactorDecomposition (R := K[X]) (Module.AEval' A)
  have hkill (x : Module.AEval' A) : A.charpoly • x = 0 := by
    apply (Module.AEval'.of A).symm.injective
    rw [Module.AEval.of_symm_smul, A.aeval_self_charpoly, zero_smul, map_zero]
  have : IsEmpty (Fin r) := ⟨fun i => by
    obtain ⟨x, hx⟩ := e.surjective (fun _ => 1, 0)
    have h := congrArg (fun y => (e y).1 i) (hkill x)
    exact A.charpoly_monic.ne_zero (by simpa [map_smul, hx] using h)⟩
  exact ⟨k, f, hne, hnu, hdvd, ⟨e.trans LinearEquiv.uniqueProd⟩⟩

/-- **A finite-dimensional operator has a monic invariant-factor presentation over its field.**
Let $A$ be an endomorphism of a finite-dimensional vector space over a field $K$. With the
variable acting by $A$, the space is a finite product of cyclic $K[X]$-modules $K[X]/(f_i)$,
where the $f_i$ are monic nonzero nonunits and $f_i$ divides $f_j$ for $i\le j$. The list may
be empty.

Source: K. Matthews, *MP274 Lecture Notes* (1991), “The Rational Canonical Form,”
[§5.3.2, Theorem 5.8, p. 116, and
Definition 5.2, p. 117](http://www.numbertheory.org/courses/MP274/rational.pdf#page=12),
for the cyclic decomposition with monic nonconstant annihilators in divisibility order. The
quotient-module formulation including the empty list is derived here. -/
public theorem exists_monic_invariantFactors_aeval' (A : Module.End K V) :
    ∃ (k : ℕ) (f : Fin k → K[X]),
      (∀ i, (f i).Monic) ∧ (∀ i, f i ≠ 0) ∧ (∀ i, ¬ IsUnit (f i)) ∧
        (∀ i j, i ≤ j → f i ∣ f j) ∧
        Nonempty (Module.AEval' A ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span ({f i} : Set K[X])) := by
  classical
  obtain ⟨k, a, hne, hnu, hdvd, ⟨e⟩⟩ := exists_invariantFactors_aeval' A
  refine ⟨k, fun i => normalize (a i), fun i => monic_normalize (hne i),
    fun i => (monic_normalize (hne i)).ne_zero, ?_, ?_, ⟨?_⟩⟩
  · exact fun i hu => hnu i ((associated_normalize (a i)).isUnit_iff.mpr hu)
  · exact fun i j hij => normalize_dvd_iff.mpr (dvd_normalize_iff.mpr (hdvd i j hij))
  · exact e.trans (LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _
      (Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize (a i))))

end MathlibExt.LinearAlgebra.InvariantFactors

open Module LinearMap Polynomial

namespace Module.End

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private noncomputable def kernelEquivPolyHom (A : End K V) (B : End K W) :
    ker (LinearMap.compRight K A - LinearMap.lcomp K V B) ≃ₗ[K] (AEval' B →ₗ[K[X]] AEval' A) := by
  let E := ker (LinearMap.compRight K A - LinearMap.lcomp K V B)
  let e := AEval'.of A
  let h := AEval'.of B
  have mem (F : W →ₗ[K] V) : F ∈ E ↔ A.comp F = F.comp B := sub_eq_zero
  let fw (F : E) : AEval' B →ₗ[K[X]] AEval' A :=
    LinearMap.ofAEval B (e.toLinearMap.comp F.val) (by
      intro v
      change e (F.val (B v)) = X • e (F.val v)
      rw [AEval'.X_smul_of]; exact congrArg e (LinearMap.congr_fun ((mem _).mp F.property).symm v))
  let bw (G : AEval' B →ₗ[K[X]] AEval' A) : W →ₗ[K] V :=
    (e.symm.toLinearMap.comp (G.restrictScalars K)).comp h.toLinearMap
  have bwmem (G) : bw G ∈ E := by
    apply (mem _).mpr; apply LinearMap.ext; intro x
    change A (e.symm (G (h x))) = e.symm (G (h (B x)))
    rw [← AEval'.X_smul_of B, map_smul, AEval'.of_symm_X_smul]
  exact
    { toFun := fw
      invFun G := ⟨bw G, bwmem G⟩
      left_inv := fun F => Subtype.ext (LinearMap.ext fun _ => rfl)
      right_inv := fun G => LinearMap.ext fun _ => rfl
      map_add' _ _ := LinearMap.ext fun _ => rfl
      map_smul' _ _ := LinearMap.ext fun _ => rfl }

/-- **Dimension of the Sylvester kernel over a field from degrees of polynomial gcds.**
Let $A$ and $B$ be endomorphisms over the same field $K$. Suppose the polynomial modules of $A$
and $B$ have finite cyclic presentations with respective nonzero moduli $f_i$ and $g_j$. The
space of maps $F$ from the space of $B$ to the space of $A$ satisfying $AF=FB$ has dimension
$\sum_j\sum_i\deg\gcd(f_i,g_j)$. In particular this holds for their monic invariant factors.
The dimensions need not be equal and neither characteristic polynomial is required to split.

Source: K. Matthews, *MP274 Lecture Notes* (1991), “Various Applications of Rational Canonical
Forms,” [§7.1, Theorem 7.1, p. 131](http://www.numbertheory.org/courses/MP274/applic.pdf#page=1),
for the two-space gcd-degree formula in terms of invariant factors. Matthews attributes this
theorem to Cecioni (1908) and Frobenius (1910). Matthews's proof sketch (pp. 132-133) computes
the dimension block by block from the two cyclic decompositions and does not use the divisibility
ordering. The quotient-module form, with nonzero moduli that need not be monic, is derived here. -/
public theorem finrank_sylvesterKer_eq_sum_natDegree_gcd [DecidableEq K] (A : End K V)
    (B : End K W) {m n : ℕ} (f : Fin m → K[X]) (g : Fin n → K[X])
    (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (eA : AEval' A ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span ({f i} : Set K[X]))
    (eB : AEval' B ≃ₗ[K[X]] ∀ j, K[X] ⧸ Ideal.span ({g j} : Set K[X])) :
    finrank K (ker (LinearMap.compRight K A - LinearMap.lcomp K V B)) =
      ∑ j, ∑ i, (EuclideanDomain.gcd (f i) (g j)).natDegree := by
  let e := (kernelEquivPolyHom A B).trans ((eB.arrowCongr eA).restrictScalars K)
  rw [e.finrank_eq, Polynomial.finrank_piQuotientHom f g hf hg]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact (Polynomial.quotientHomEquivKerLmul (f i) (g j)).finrank_eq.trans
    (Polynomial.finrank_ker_lmul_quotient_span (f i) (g j) (hf i))

end Module.End
