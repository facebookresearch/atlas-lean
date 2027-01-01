/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Algebraic.StraightLineProgram
public import MathlibExt.Combinatorics.Coding.SubspaceRootPolynomial

/-!
# Additive FFT in the novel polynomial basis (statement)

A polynomial written in the novel polynomial basis of an $\mathbb{F}_2$-linear subspace $U$ of a
finite field of characteristic $2$ can be evaluated on all of $U$, and on any affine shift of $U$,
with $O(2^{\ell} \ell)$ field additions and multiplications, where $\ell$ is the dimension of $U$.
-/

public section

namespace WantedExt.ComputerScience.AdditiveFFTWanted

open Polynomial Cslib.Complexity.Algebraic MathlibExt.Combinatorics.Coding

/-- **Additive FFT in the novel polynomial basis.** Let $F = \mathbb{F}_{2^k}$ be a field with
$2^k$ elements, of characteristic $2$ (a `ZMod 2`-algebra), and let $U \subseteq F$ be an
$\mathbb{F}_2$-linear subspace of dimension $\ell$ with basis $\beta_0, \dots, \beta_{\ell-1}$
(linearly independent over `ZMod 2`, with span $U$). Let
$W_i(X) = \prod_{u \in \mathrm{span}(\beta_0, \dots, \beta_{i-1})} (X - u)$ be the subspace
vanishing polynomials (`subspaceRootPolynomial`), and define the novel basis
$X_j(X) = \prod_{i : j_i = 1} W_i(X) / W_i(\beta_i)$ for $j < 2^{\ell}$ with binary digits $j_i$.
Then any polynomial $\sum_{j < 2^{\ell}} a_j X_j(X)$ can be evaluated on all of $U$, and on any
affine shift $c + U$, with $O(2^{\ell} \ell)$ field additions and multiplications: there is a
constant $M$ such that for every $k$, field $F$, basis and shift $c$ some straight-line program
(`StraightLineProgram`) with at most $M \cdot 2^{\ell} \ell$ steps outputs, for every coefficient
vector $a$, the value of $\sum_j a_j X_j$ at $c + u$ for each $u \in U$.

The page's remark that the $W_i$ are $\mathbb{F}_2$-linearized states a property, not a
hypothesis; main proves it as `subspaceRootPolynomial_linearized`. Counting operations as the
steps of a straight-line program over $F$ whose inputs are the coefficients $a_j$ and whose
outputs are indexed by the points of $U$, with field constants free, so that the program may
depend on the basis and on the shift, and reading $O(2^{\ell} \ell)$ with one constant $M$ for
every $k$, field, dimension, basis and shift, is introduced here.

Source: as stated on the repository page `additive-fft.md` in the folder
`foldable-codes-and-binary-tower-commitments/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`, which credits Sian-Jheng
Lin, Wei-Ho Chung, Yunghsiang S. Han, *Novel Polynomial Basis and Its Application to Reed-Solomon
Erasure Codes*, FOCS (2014) (not read; unverified) and Benjamin E. Diamond, Jim Posen, *Succinct
Arguments over Towers of Binary Fields*, EUROCRYPT (2025), IACR ePrint 2023/1784 (not read;
unverified). -/
theorem_wanted additive_fft_novel_basis :
    ∃ M : ℕ, ∀ (k : ℕ) (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F],
      Fintype.card F = 2 ^ k → ∀ (ℓ : ℕ) (β : Fin ℓ → F), LinearIndependent (ZMod 2) β →
      ∀ c : F,
      let U : Submodule (ZMod 2) F := Submodule.span (ZMod 2) (Set.range β)
      let W : Fin ℓ → F[X] := fun i =>
        subspaceRootPolynomial (Submodule.span (ZMod 2) (β '' {t | t < i}))
      let X : ℕ → F[X] := fun j =>
        ∏ i : Fin ℓ, if j.testBit i then C ((W i).eval (β i))⁻¹ * W i else 1
      ∃ P : StraightLineProgram F (Fin (2 ^ ℓ)) U 0,
        P.length ≤ M * (2 ^ ℓ * ℓ) ∧
        ∀ a : Fin (2 ^ ℓ) → F, (P.run a Fin.elim0).ret =
          fun u : U => (∑ j : Fin (2 ^ ℓ), C (a j) * X j).eval (c + u)

end WantedExt.ComputerScience.AdditiveFFTWanted
