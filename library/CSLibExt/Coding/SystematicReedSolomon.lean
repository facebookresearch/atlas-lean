/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Systematic encoding of Reed–Solomon codes by interpolation

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.7, pp. 103–104. The exercise asks for an explicit
systematic finite-field Reed–Solomon encoder and its parameters. Here interpolation at the
first $k$ nodes gives such an encoder over any field with $n$ distinct nodes.
-/

@[expose] public section

namespace Cslib.CodingTheory.ReedSolomon

variable {F : Type*} [Field F] {n k : ℕ}

/-- **Systematic Reed–Solomon encoder.** For a message $m\in F^k$, interpolate its entries at the
first $k$ evaluation points, then evaluate the resulting polynomial at all $n$ points. -/
private noncomputable abbrev systematicEncode (α : Fin n → F) (hkn : k ≤ n) :
    (Fin k → F) →ₗ[F] (Fin n → F) :=
  (encodeLin α).comp (Lagrange.interpolate Finset.univ (α ∘ Fin.castLE hkn))

/-- **Systematic Reed–Solomon parameters.** Given $n$ distinct points of a field and
$1\le k\le n$, the interpolating encoder copies the message into its first $k$ positions.
Its image is the Reed–Solomon code on those points, of dimension $k$ and minimum distance
$n-k+1$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.7, pp. 103–104, for finite fields; the statement
here also holds over arbitrary fields with distinct evaluation points. -/
theorem systematicEncode_spec [DecidableEq F] {α : Fin n → F} (hα : Function.Injective α)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    let E := (encodeLin α).comp (Lagrange.interpolate Finset.univ (α ∘ Fin.castLE hkn))
    (∀ (m : Fin k → F) (i : Fin k), E m (Fin.castLE hkn i) = m i) ∧
      E.range = code α k ∧ Module.finrank F E.range = k ∧
      LinearCode.minDist E.range = (n - k + 1 : ℕ) := by
  dsimp only
  let v := α ∘ Fin.castLE hkn
  have hv : Set.InjOn v (Finset.univ : Finset (Fin k)) := (hα.comp (Fin.castLE_injective hkn)).injOn
  have hrange : (systematicEncode α hkn).range = code α k := by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      apply encode_mem_code
      simpa using Lagrange.degree_interpolate_lt m hv
    · intro w hw
      obtain ⟨p, hp, rfl⟩ := mem_code.mp hw
      refine ⟨fun i ↦ p.eval (v i), congrArg (encode α) ?_⟩
      exact (Lagrange.eq_interpolate hv (by simpa using hp)).symm
  refine ⟨fun m i ↦ ?_, hrange, hrange ▸ finrank_code hα hkn, hrange ▸ minDist_code hα hk hkn⟩
  exact Lagrange.eval_interpolate_at_node m hv (Finset.mem_univ i)

end Cslib.CodingTheory.ReedSolomon
