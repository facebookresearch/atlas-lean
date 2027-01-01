/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Central.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.SimpleRing.Basic
public import MathlibExt.LinearAlgebra.CliffordAlgebra.GradeProjection

/-! # Volume element and center of a nondegenerate Clifford algebra -/

open CliffordAlgebra

namespace WantedExt.LinearAlgebra.CliffordAlgebra.VolumeElementCenterWanted

universe u v w

/-- **Volume element and center of a nondegenerate Clifford algebra.**
Let `K` be a field with `2` invertible (that is, of characteristic not `2`), and let `Q` be a
quadratic form on a `K`-vector space `V` whose bilinear form
`B(x, y) = (Q(x + y) - Q(x) - Q(y)) / 2` is nondegenerate. Let `e₁, …, eₙ` be a basis of `V`,
with `n ≥ 1`, whose vectors are pairwise orthogonal for `Q`, and let `ω = e₁ ⋯ eₙ` be their
product in the Clifford algebra `Cl(V, Q)`, in which `v² = Q(v)`. Write
`s = (-1)^(n(n-1)/2) Q(e₁) ⋯ Q(eₙ)` (natural-number division; `n(n-1)` is even). Then:

1. `ω` is an `n`-vector: its degree-`n` grade projection (`CliffordAlgebra.gradeProjection`)
   is `ω` itself. Moreover `ω² = s`, the scalar `s` is nonzero, `s` equals `(-1)^(n(n-1)/2)`
   times the Gram determinant `det B(eᵢ, eⱼ)`, and for every basis `f₁, …, fₙ` of `V` the signed
   Gram determinant `(-1)^(n(n-1)/2) det B(fᵢ, fⱼ)` is `c² s` for some nonzero `c ∈ K`: the class
   of `s` modulo nonzero squares is the signed discriminant of `Q`, whatever orthogonal basis
   gives `ω`.
   Over `ℝ`, if `f₁, …, f_{p+q}` (`p + q ≥ 1`) is a pairwise orthogonal basis with `Q(fᵢ) = 1`
   for the first `p` vectors and `Q(fᵢ) = -1` for the last `q`, the product `f₁ ⋯ f_{p+q}`
   squares to `(-1)^((p-q)(p-q-1)/2)`, the exponent computed in `ℤ`.
2. `ω v = (-1)^(n-1) v ω` for every vector `v`; `ω` commutes with every element of the even
   subalgebra `Cl⁺`; if `n` is odd, `ω` lies in the center of `Cl(V, Q)`; if `n` is even,
   `ω x = -x ω` for every `x` in the odd part `Cl⁻`.
3. If `n` is even, `Cl(V, Q)` is a central simple `K`-algebra whose center is `K · 1`, and the
   center of `Cl⁺` is `K ⊕ K ω`: as a subspace of `Cl(V, Q)` it is spanned by the linearly
   independent elements `1` and `ω`, and it is isomorphic to `K[t]/(t² - s)` by a `K`-algebra
   isomorphism sending the class of `t` to `ω`.
   If `n` is odd, the center of `Cl(V, Q)` is `K ⊕ K ω` in the same sense (spanned by the
   linearly independent `1` and `ω`, and isomorphic to `K[t]/(t² - s)` with `t ↦ ω`), while
   `Cl⁺` is a central simple `K`-algebra whose center is `K · 1`. Moreover, for every `r ∈ K`
   with `r² = s`, the elements `ε± = (1 ± r⁻¹ ω) / 2` are central idempotents with
   `ε₊ + ε₋ = 1` and `ε₊ ε₋ = 0`, and there is a `K`-algebra isomorphism
   `Cl(V, Q) ≃ Cl⁺ × Cl⁺` sending `ε₊` to `(1, 0)` and `ε₋` to `(0, 1)`.

Source: T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in
Mathematics 67, American Mathematical Society, 2005 (Ch. 5),
https://doi.org/10.1090/gsm/067.

Source: [H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (Ch. I)][lawson1989spingeometry].

Source: I. R. Porteous, *Clifford Algebras and the Classical Groups*, Cambridge University
Press, 1995 (Ch. 15), https://doi.org/10.1017/CBO9780511470912. -/
public theorem_wanted volumeElement_sq_and_center
    {K : Type u} {V : Type v} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V)
    (hQ : LinearMap.BilinForm.Nondegenerate (QuadraticMap.associated (R := K) Q))
    {n : ℕ} (hn : 1 ≤ n) (e : Module.Basis (Fin n) K V)
    (he : Pairwise fun i j => Q.IsOrtho (e i) (e j)) :
    let ω : CliffordAlgebra Q := (List.ofFn fun i => ι Q (e i)).prod
    let s : K := (-1) ^ (n * (n - 1) / 2) * ∏ i, Q (e i)
    -- 1. The grade and square of the volume element, and the signed discriminant.
    (gradeProjection Q n ω = ω ∧ ω ^ 2 = algebraMap K (CliffordAlgebra Q) s ∧ s ≠ 0 ∧
      s = (-1) ^ (n * (n - 1) / 2) * Q.discr e ∧
      (∀ f : Module.Basis (Fin n) K V, ∃ c : K, c ≠ 0 ∧
        (-1) ^ (n * (n - 1) / 2) * Q.discr f = c ^ 2 * s) ∧
      ∀ (W : Type w) [AddCommGroup W] [Module ℝ W] (Q' : QuadraticForm ℝ W) (p q : ℕ),
        1 ≤ p + q → ∀ f : Module.Basis (Fin (p + q)) ℝ W,
        (Pairwise fun i j => Q'.IsOrtho (f i) (f j)) →
        (∀ i, Q' (f i) = if (i : ℕ) < p then 1 else -1) →
        (List.ofFn fun i => ι Q' (f i)).prod ^ 2 =
          algebraMap ℝ (CliffordAlgebra Q')
            ((-1 : ℝ) ^ (((p : ℤ) - q) * ((p : ℤ) - q - 1) / 2))) ∧
    -- 2. Commutation with vectors, with the even part and with the odd part.
    ((∀ v : V, ω * ι Q v = (-1 : K) ^ (n - 1) • (ι Q v * ω)) ∧
      (∀ x ∈ even Q, ω * x = x * ω) ∧
      (Odd n → ω ∈ Subalgebra.center K (CliffordAlgebra Q)) ∧
      (Even n → ∀ x ∈ evenOdd Q 1, ω * x = -(x * ω))) ∧
    -- 3. Simplicity and centers.
    (Even n →
      Algebra.IsCentral K (CliffordAlgebra Q) ∧ IsSimpleRing (CliffordAlgebra Q) ∧
      Subalgebra.center K (CliffordAlgebra Q) = ⊥ ∧
      Subalgebra.toSubmodule ((Subalgebra.center K (even Q)).map (even Q).val) =
        Submodule.span K {1, ω} ∧
      LinearIndependent K ![(1 : CliffordAlgebra Q), ω] ∧
      ∃ φ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C s) ≃ₐ[K]
          Subalgebra.center K (even Q),
        ((φ (AdjoinRoot.root _) : even Q) : CliffordAlgebra Q) = ω) ∧
    (Odd n →
      Subalgebra.toSubmodule (Subalgebra.center K (CliffordAlgebra Q)) =
        Submodule.span K {1, ω} ∧
      LinearIndependent K ![(1 : CliffordAlgebra Q), ω] ∧
      (∃ φ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C s) ≃ₐ[K]
          Subalgebra.center K (CliffordAlgebra Q),
        (φ (AdjoinRoot.root _) : CliffordAlgebra Q) = ω) ∧
      Algebra.IsCentral K (even Q) ∧ IsSimpleRing (even Q) ∧
      Subalgebra.center K (even Q) = ⊥ ∧
      ∀ r : K, r ^ 2 = s →
        let εp : CliffordAlgebra Q := (2 : K)⁻¹ • (1 + r⁻¹ • ω)
        let εm : CliffordAlgebra Q := (2 : K)⁻¹ • (1 - r⁻¹ • ω)
        εp ∈ Subalgebra.center K (CliffordAlgebra Q) ∧
        εm ∈ Subalgebra.center K (CliffordAlgebra Q) ∧
        IsIdempotentElem εp ∧ IsIdempotentElem εm ∧ εp + εm = 1 ∧ εp * εm = 0 ∧
        ∃ φ : CliffordAlgebra Q ≃ₐ[K] even Q × even Q, φ εp = (1, 0) ∧ φ εm = (0, 1))

end WantedExt.LinearAlgebra.CliffordAlgebra.VolumeElementCenterWanted
