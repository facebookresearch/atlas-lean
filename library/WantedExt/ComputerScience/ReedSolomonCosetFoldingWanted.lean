/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.ReedSolomon
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

namespace Cslib.CodingTheory.ReedSolomon

/-- The points `g * ω ^ i` for `i < a * N`. When `g ≠ 0` and `ω` is a primitive `(a * N)`-th
root of unity, they enumerate the multiplicative coset `g⟨ω⟩` of size `a * N`. -/
def cosetPoints {F : Type*} [Field F] (a N : ℕ) (g ω : F) (i : Fin (a * N)) : F :=
  g * ω ^ i.val

/-- The points `(g * ω ^ i) ^ a` for `i < N`. When `g ≠ 0` and `ω` is a primitive `(a * N)`-th
root of unity, they enumerate the powered coset `(g⟨ω⟩)ᵃ`, with one point for each fiber. -/
def poweredCosetPoints {F : Type*} [Field F] (a N : ℕ) (g ω : F) (i : Fin N) : F :=
  (g * ω ^ i.val) ^ a

/-- The residue components of the interpolating polynomial: component `r` has coefficient
`m` equal to the original coefficient at `a * m + r`. -/
noncomputable def cosetComponents {F : Type*} [Field F] (a N : ℕ) (g ω : F)
    (f : Fin (a * N) → F) (r : Fin a) : Polynomial F :=
  Polynomial.contract a
    (Lagrange.interpolate Finset.univ (cosetPoints a N g ω) f /ₘ Polynomial.X ^ r.val)

/-- Fold a word by evaluating its component polynomials on the powered coset and combining
component `r` with the challenge coefficient `z ^ r`. -/
noncomputable def cosetFold {F : Type*} [Field F] (a N : ℕ) (g ω : F)
    (f : Fin (a * N) → F) (z : F) : Fin N → F :=
  fun i ↦ ∑ r : Fin a, z ^ r.val * (cosetComponents a N g ω f r).eval
    (poweredCosetPoints a N g ω i)

/-- **Reed–Solomon folding over multiplicative cosets.** Over a finite field, let `a` and `N`
be positive, `g` nonzero, and `ω` a primitive `(a * N)`-th root. The coset `D = g⟨ω⟩` has
`a * N` points and its powered coset `Dᵃ` has `N` points. Each fiber above `y ^ a` consists
of the `a` distinct points `y * ω ^ (j * N)`.

Every word on `D` has unique component polynomials of degree `< N` satisfying
`f(x) = ∑ r, x ^ r * fᵣ(x ^ a)`. Their values are the inverse DFT on each fiber, and this
identity recovers the original word. The degree bound specifies the unique polynomial
representatives of the component words. Folding combines them as `∑ r, z ^ r * fᵣ`.
For `k ≤ N`, the Reed–Solomon codes have dimensions `a * k` and `k`, respectively;
every codeword in the former has components of degree `< k` and folds into the latter
for every challenge `z`.

Source: E. Ben-Sasson, I. Bentov, Y. Horesh and M. Riabzev,
"Fast Reed–Solomon Interactive Oracle Proofs of Proximity", ICALP 2018. -/
theorem_wanted coset_folding {F : Type*} [Field F] [Finite F] (a N : ℕ)
    (ha : 0 < a) (hN : 0 < N) (g ω : F) (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (a * N)) :
    let α := cosetPoints a N g ω
    let β := poweredCosetPoints a N g ω
    Function.Injective α ∧
    (Set.range α).ncard = a * N ∧
    Function.Injective β ∧
    Set.range β = (fun x : F ↦ x ^ a) '' Set.range α ∧
    (Set.range β).ncard = N ∧
    (∀ y ∈ Set.range α,
      Function.Injective (fun j : Fin a ↦ y * ω ^ (j.val * N)) ∧
      {x : F | x ∈ Set.range α ∧ x ^ a = y ^ a} =
        Set.range (fun j : Fin a ↦ y * ω ^ (j.val * N))) ∧
    (∀ k : ℕ, k ≤ N →
      Module.finrank F (code α (a * k)) = a * k ∧
      Module.finrank F (code β k) = k) ∧
    ∀ f : Fin (a * N) → F,
      let c := cosetComponents a N g ω f
      (∀ r, (c r).degree < N) ∧
      (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (c r).eval (α i ^ a)) ∧
      (∀ (i : Fin N) (r : Fin a),
        (c r).eval (β i) = (a : F)⁻¹ * ∑ j : Fin a,
          (α (finProdFinEquiv (j, i)) ^ r.val)⁻¹ * f (finProdFinEquiv (j, i))) ∧
      (∀ q : Fin a → Polynomial F,
        (∀ r, (q r).degree < N) →
        (∀ i, f i = ∑ r : Fin a, α i ^ r.val * (q r).eval (α i ^ a)) → q = c) ∧
      (∀ k : ℕ, k ≤ N → f ∈ code α (a * k) →
        (∀ r, (c r).degree < k) ∧
        ∀ z : F, cosetFold a N g ω f z ∈ code β k)

end Cslib.CodingTheory.ReedSolomon

end
