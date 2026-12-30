/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.GenericReedSolomon
import Mathlib.Order.Interval.Set.Fin

/-! # Generic and randomly punctured Reed–Solomon codes -/

@[expose] public section

namespace Cslib.CodingTheory.ReedSolomon

/-- A Reed–Solomon evaluation model for a finite field $F$ and natural numbers $n,k$ specifies
a Vandermonde generator for the $k$-dimensional generic code over the rational function field
in $n$ variables and tests predicates on that code. When $F$ admits $n$ distinct points, the
model also gives the joint law of a uniform ordered injection and its evaluation code. -/
structure EvaluationModels (F : Type) [Field F] [Fintype F] (n k : ℕ) where
  /-- The symbolic Vandermonde matrix. -/
  generator : Matrix (Fin k) (Fin n) (EvaluationField F n)
  /-- Generic validity of predicates on codes over the rational function field. -/
  property : (LinearCode (EvaluationField F n) (Fin n) → Prop) → Prop
  /-- The joint law of the ordered evaluation points and their code. -/
  sample : Nonempty (Fin n ↪ F) → PMF ((Fin n ↪ F) × LinearCode F (Fin n))
  /-- Row $j$ evaluates the monomial $X^j$ at the symbolic points. -/
  rows : ∀ j i, generator j i = symbolicPoint F n i ^ j.val
  /-- The rows generate the generic evaluation code. -/
  span : Submodule.span (EvaluationField F n) (Set.range fun j => generator j) = genericCode F n k
  /-- The generic code has dimension $k$ over the evaluation field. -/
  dimension : Module.finrank (EvaluationField F n) (genericCode F n k) = k
  /-- A property holds generically exactly when it holds for the symbolic code. -/
  test : ∀ P, property P ↔ P (genericCode F n k)
  /-- Each ordered injection is drawn uniformly and paired with its evaluation code. -/
  joint : ∀ h, sample h = (@PMF.uniformFintype (Fin n ↪ F) _ h).map
    (fun e : Fin n ↪ F => (e, code e k))

/-- **Generic and randomly punctured Reed–Solomon codes.** Let $F$ be a finite field and
let $n,k$ be natural numbers with $k \le n$. In the rational function field
$K = F(\alpha_0,\ldots,\alpha_{n-1})$ on independent variables,
the rows $(\alpha_i^j)_{i < n}$ for $0 \le j < k$ span the $k$-dimensional code of evaluations
of polynomials in $K[X]$ of degree less than $k$. A predicate on linear codes in $K^n$
holds generically exactly when it holds for this code. When $F$ contains $n$ distinct elements,
the random model draws an ordered $n$-tuple of distinct points uniformly and pairs it with
the code obtained by evaluating polynomials in $F[X]$ of degree less than $k$ at that tuple.

Source: J. Brakensiek, S. Gopi and V. Makam, *Generic Reed-Solomon codes achieve list-decoding
capacity*, STOC (2023), SIAM Journal on Computing (2024), arXiv:2206.05256v4 (2024),
Definition 1.4 (not read; unverified). -/
noncomputable def evaluationModels (F : Type) [Field F] [Fintype F] (n k : ℕ) (hk : k ≤ n) :
    EvaluationModels F n k where
  generator := Matrix.of fun j i => symbolicPoint F n i ^ j.val
  property P := P (genericCode F n k)
  sample h := (@PMF.uniformFintype (Fin n ↪ F) _ h).map fun e : Fin n ↪ F => (e, code e k)
  rows _ _ := rfl
  span := by
    classical
    rw [genericCode, code, Polynomial.degreeLT_eq_span_X_pow, Submodule.map_span,
      Finset.coe_image, Finset.coe_range, ← Fin.range_val, ← Set.range_comp, ← Set.range_comp]
    congr 2
    funext j i
    exact (Polynomial.eval_X_pow _).symm
  dimension := finrank_code (algebraicIndependent_symbolicPoint F n).injective hk
  test _ := Iff.rfl
  joint _ := rfl

/-- For a finite field $F$ admitting $n$ distinct points and a Reed–Solomon evaluation model
with parameters $n,k$, the point marginal is uniform on ordered injections and the code
marginal is `randomPuncturing`. This follows from `PMF.map_comp` and `PMF.map_id`. -/
theorem EvaluationModels.sample_marginals {F : Type} [Field F] [Fintype F] {n k : ℕ}
    (m : EvaluationModels F n k) [h : Nonempty (Fin n ↪ F)] :
    (m.sample h).map Prod.fst = PMF.uniformFintype (Fin n ↪ F) ∧
      (m.sample h).map Prod.snd = randomPuncturing F n k := by
  rw [m.joint, PMF.map_comp, PMF.map_comp]
  exact ⟨PMF.map_id _, rfl⟩

end Cslib.CodingTheory.ReedSolomon
