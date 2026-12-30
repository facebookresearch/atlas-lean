/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Flat.TorsionFree
import MathlibExt.Algebra.Homology.QuotSMulTopComplex

/-! # Periodic resolutions from a matrix factorization -/

open Polynomial Submodule
open scoped Pointwise

namespace MatrixFactorization

variable {S P Q : Type*} [CommRing S] [AddCommGroup P] [AddCommGroup Q]
  [Module S P] [Module S Q]

private lemma mem_multiple (W : S) (x : P) :
    x ∈ W • (⊤ : Submodule S P) ↔ ∃ y, W • y = x := by
  rw [mem_smul_pointwise_iff_exists]
  simp

private lemma finite_projective_reduction (W : S) (P : Type*) [AddCommGroup P] [Module S P]
    [Module.Projective S P] [Module.Finite S P] :
    Module.Projective (S ⧸ Ideal.span {W}) (QuotSMulTop W P) ∧
      Module.Finite (S ⧸ Ideal.span {W}) (QuotSMulTop W P) := by
  have surj : Function.Surjective (algebraMap S (S ⧸ Ideal.span {W})) :=
    Ideal.Quotient.mk_surjective
  exact ⟨Module.Projective.of_equiv ((QuotSMulTop.equivQuotTensor W P).extendScalarsOfSurjective
    surj).symm, Module.Finite.of_restrictScalars_finite S _ _⟩

/-- **Periodic resolution and coresolution of a matrix-factorization cokernel.**
Let $S$ be a commutative algebra flat over the polynomial ring $k[X]$ over a field, with
$X$ acting by $W$. Suppose $P,Q$ are finite projective $S$-modules and the $S$-linear maps
$f:P\to Q$, $g:Q\to P$ compose in both orders to multiplication by $W$. Write $R=S/(W)$,
$B=P/WP$, $C=Q/WQ$ and $M=P/g(Q)$. Then $B,C$ are finite projective over $R$, and $W$ kills
$M$, which admits an $R$-module structure compatible with its $S$-action.

There is an exact sequence $0\to M\xrightarrow{\iota}C\xrightarrow{v}B\xrightarrow{\pi}M\to0$.
On classes, $\iota[x]=[f(x)]$, $\pi[x]=[x]$, $u[x]=[f(x)]$ and $v[y]=[g(y)]$, with
$u=\iota\circ\pi$. Exactness of both pairs $(u,v)$ and $(v,u)$ encodes every repeated position.
The right coresolution starts with the injection $\iota$ and continues with $v,u,v,u,\ldots$.
The left resolution has $B$ in each even degree and $C$ in each odd degree. Its differential is
$v$ out of odd degrees and $u$ out of positive even degrees, with augmentation $\pi$ in degree zero.

The result here does not require $S$ to be regular, Noetherian or of finite Krull dimension,
or require separate hypotheses that $W$ is nonzero and not a unit.

Source: D. O. Orlov, *Triangulated categories of singularities and D-branes in Landau–Ginzburg
models*, Proc. Steklov Inst. Math. 246 (2004), 227–248, arXiv:math/0302304v2, Section 3.2,
exact sequence and right periodic resolution in the proof of Lemma 3.6 (not read; unverified). -/
public theorem periodic_resolution (k : Type*) [Field k] [Algebra k[X] S] [Module.Flat k[X] S]
    [Module.Projective S P] [Module.Projective S Q] [Module.Finite S P] [Module.Finite S Q]
    (W : S) (hw : algebraMap k[X] S X = W) (f : P →ₗ[S] Q) (g : Q →ₗ[S] P)
    (gf : ∀ x, g (f x) = W • x) (fg : ∀ y, f (g y) = W • y) :
    let R := S ⧸ Ideal.span {W}
    let B := QuotSMulTop W P
    let C := QuotSMulTop W Q
    let M := P ⧸ g.range
    let b := (W • (⊤ : Submodule S P)).mkQ
    let c := (W • (⊤ : Submodule S Q)).mkQ
    Module.Projective R B ∧ Module.Finite R B ∧ Module.Projective R C ∧ Module.Finite R C ∧
    (∀ x : M, W • x = 0) ∧
    ∃ (_ : Module R M), IsScalarTower S R M ∧
    ∃ (ι : M →ₗ[R] C) (π : B →ₗ[R] M) (u : B →ₗ[R] C) (v : C →ₗ[R] B),
      (∀ x, ι (g.range.mkQ x) = c (f x)) ∧ (∀ x, π (b x) = g.range.mkQ x) ∧
      (∀ x, u (b x) = c (f x)) ∧ (∀ y, v (c y) = b (g y)) ∧
      Function.Injective ι ∧ Function.Exact ι v ∧ Function.Exact v π ∧
      Function.Surjective π ∧ ι.comp π = u ∧ Function.Exact u v ∧ Function.Exact v u := by
  intro R B C M b c
  -- Flatness first transports regularity of X to S, then to both projectives.
  have hW : IsRegular W := by
    apply (Commute.isRegular_iff (fun y => Commute.all W y)).mpr
    rw [← hw]
    exact (IsSMulRegular.of_flat (S := S)
      (IsSMulRegular.of_ne_zero (M := k[X]) (X_ne_zero (R := k)))).isLeftRegular
  have hP : IsSMulRegular P W := Module.Flat.isSMulRegular_of_isRegular hW
  have hQ : IsSMulRegular Q W := Module.Flat.isSMulRegular_of_isRegular hW
  have hmul (x : P) : W • x ∈ g.range := ⟨f x, gf x⟩
  have hM : Module.IsTorsionBy S M W := (Module.isTorsionBy_quotient_iff g.range W).mpr hmul
  have hI : Module.IsTorsionBySet S M (Ideal.span {W} : Ideal S) :=
    (Module.isTorsionBySet_span_singleton_iff W).mpr hM
  let : Module R M := hI.module
  have : IsScalarTower S R M := hI.isScalarTower
  have surj : Function.Surjective (algebraMap S R) := Ideal.Quotient.mk_surjective
  let ι : M →ₗ[R] C := LinearMap.extendScalarsOfSurjective surj
    (g.range.mapQ (W • ⊤) f (by
      rintro _ ⟨y, rfl⟩
      exact (mem_multiple W _).mpr ⟨y, (fg y).symm⟩))
  let π : B →ₗ[R] M := LinearMap.extendScalarsOfSurjective surj
    ((W • (⊤ : Submodule S P)).mapQ g.range LinearMap.id (by
      intro x hx
      obtain ⟨a, rfl⟩ := (mem_multiple W x).mp hx
      exact hmul a))
  let u : B →ₗ[R] C := QuotSMulTop.mapLinear W f
  let v : C →ₗ[R] B := QuotSMulTop.mapLinear W g
  have hi (x : P) : ι (g.range.mkQ x) = c (f x) := rfl
  have hp (x : P) : π (b x) = g.range.mkQ x := rfl
  have hu (x : P) : u (b x) = c (f x) := QuotSMulTop.mapLinear_apply_mk W f x
  have hv (y : Q) : v (c y) = b (g y) := QuotSMulTop.mapLinear_apply_mk W g y
  have hb : Function.Surjective b := mkQ_surjective _
  have hc : Function.Surjective c := mkQ_surjective _
  have inj : Function.Injective ι := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    obtain ⟨x, rfl⟩ := g.range.mkQ_surjective z
    rw [hi] at hz
    obtain ⟨y, hy⟩ := (mem_multiple W (f x)).mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨y, hP (by change W • g y = W • x; rw [← gf x, ← hy, map_smul])⟩
  have onto : Function.Surjective π := by
    intro z
    obtain ⟨x, rfl⟩ := g.range.mkQ_surjective z
    exact ⟨b x, hp x⟩
  have iv : Function.Exact ι v := by
    apply LinearMap.exact_of_comp_of_mem_range
    · apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := g.range.mkQ_surjective z
      rw [LinearMap.comp_apply, hi, hv, gf, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((mem_multiple W _).mpr ⟨x, rfl⟩)
    · intro z hz
      obtain ⟨y, rfl⟩ := hc z
      rw [hv] at hz
      obtain ⟨x, hx⟩ := (mem_multiple W _).mp ((Submodule.Quotient.mk_eq_zero _).mp hz)
      have h : f x = y := hQ (by change W • f x = W • y; rw [← fg y, ← hx, map_smul])
      exact ⟨g.range.mkQ x, by rw [hi, h]⟩
  have vp : Function.Exact v π := by
    apply LinearMap.exact_of_comp_of_mem_range
    · apply LinearMap.ext
      intro z
      obtain ⟨y, rfl⟩ := hc z
      rw [LinearMap.comp_apply, hv, hp, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self g y)
    · intro z hz
      obtain ⟨x, rfl⟩ := hb z
      rw [hp, mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨y, rfl⟩ := hz
      exact ⟨c y, hv y⟩
  have splice : ι.comp π = u := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := hb z
    rw [LinearMap.comp_apply, hp, hi, hu]
  obtain ⟨pb, fb⟩ := finite_projective_reduction W P
  obtain ⟨pc, fc⟩ := finite_projective_reduction W Q
  refine ⟨pb, fb, pc, fc, fun x => @hM x, ‹Module R M›, ‹IsScalarTower S R M›,
    ι, π, u, v, hi, hp, hu, hv, inj, iv, vp, onto, splice, ?_, ?_⟩
  · rw [← splice]
    exact onto.comp_exact_iff_exact.mpr iv
  · rw [← splice]
    exact inj.comp_exact_iff_exact.mpr vp

end MatrixFactorization
