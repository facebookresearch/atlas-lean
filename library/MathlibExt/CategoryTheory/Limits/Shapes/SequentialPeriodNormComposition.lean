/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativePeriodNormMaps

/-!
# Actual geometric norms under iterated period refinement

Splitting the geometric norm into its actual blocks proves
\[
N_{d,k\ell}(x)=N_{dk,\ell}(x)N_{d,k}(x)
\]
in every ring. The native endomorphism convention turns this into the original
categorical order of two successive period norms. Additive coefficient functors
preserve that actual composite without limit or exactness hypotheses.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uA uC vC uE vE

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

/-- **The actual geometric norm of a product of block counts.**
For any ring \(A\), \(x\in A\), and \(d,k,\ell\in\mathbb N\),
\[
N_{d,k\ell}(x)=N_{dk,\ell}(x)N_{d,k}(x).
\]
The weighted constant-word block sum proves the equality without commutativity.

Source: derived here. -/
theorem ringNorm_comp {A : Type uA} [Ring A] (x : A) (d k l : ℕ) :
    ringNorm x d (k * l) = ringNorm x (d * k) l * ringNorm x d k := by
  have h := repeated_weighted_sum (x ^ d) (fun _ : ℕ => (1 : A)) k (by intro n; rfl) l
  simpa only [ringNorm, smul_eq_mul, mul_one, ← pow_mul, Nat.mul_assoc] using h

/-- **The actual native norm of iterated period refinement.**
For preadditive \(C\), \(t:M\to M\), and \(d,k,\ell\),
\[
N_{d,k\ell}(t)=N_{d,k}(t)N_{dk,\ell}(t).
\]
The order is actual categorical postcomposition, derived from the native
endomorphism-ring multiplication convention.

Source: derived here. -/
theorem normMap_comp {C : Type uC} [Category.{vC} C] [Preadditive C]
    {M : C} (t : M ⟶ M) (d k l : ℕ) :
    normMap t d (k * l) = normMap t d k ≫ normMap t (d * k) l := by
  have h := congrArg (fun x : End M => x.asHom) (ringNorm_comp (End.of t) d k l)
  simpa only [normMap, End.mul_asHom] using h

/-- **Additive coefficient functors preserve the actual iterated norm.**
For preadditive \(C,E\), additive \(F:C\to E\), and \(t:M\to M\),
\[
F(N_{d,k\ell}(t))=N_{d,k}(F(t))N_{dk,\ell}(F(t)).
\]
Only the original finite sums, powers and functor composition law are used.

Source: derived here. -/
theorem map_iteratedNorm {C : Type uC} [Category.{vC} C] [Preadditive C]
    {E : Type uE} [Category.{vE} E] [Preadditive E]
    (F : C ⥤ E) [F.Additive] {M : C} (t : M ⟶ M) (d k l : ℕ) :
    F.map (normMap t d (k * l)) =
      normMap (F.map t) d k ≫ normMap (F.map t) (d * k) l := by
  rw [map_normMap, normMap_comp]

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
