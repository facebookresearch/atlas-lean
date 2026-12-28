/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.BlockInterpolation
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Polynomial lifting of idempotents

Construct a polynomial which fixes zero and one and takes only those values on a finite
spectrum in a local ring. Applied to a lift of a modular idempotent, the polynomial does
not change its reduction.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Polynomial IsLocalRing

/-- **Interpolation preserving zero and one.** Given a finite subset $S$ of a commutative
local ring $R$, some polynomial $q\in R[X]$ fixes $0$ and $1$ and satisfies $q(z)^2=q(z)$
for every $z\in S$. The construction selects the residue class of $1$ among the evaluation
maps; the conclusion does not prescribe which value occurs at each $z\notin\{0,1\}$.

Source: Polynomial form of the congruence criterion in [E. C. Dade, *Character Theory
Pertaining to Finite Simple Groups* (§11, (11.14) and Corollary 11.16)][dade1971blocknotes]. -/
public theorem exists_rounding_polynomial {R : Type*} [CommRing R] [IsLocalRing R] (S : Finset R) :
    ∃ q : R[X], q.eval 0 = 0 ∧ q.eval 1 = 1 ∧ ∀ z ∈ S, IsIdempotentElem (q.eval z) := by
  classical
  let T := insert 0 (insert 1 S)
  let v : T → R := Subtype.val
  let A := (aeval (R := R) v).range
  let f (i : T) := (Pi.evalAlgHom R (fun _ : T ↦ R) i).comp A.val
  let i₀ : T := ⟨0, by simp [T]⟩
  let i₁ : T := ⟨1, by simp [T]⟩
  obtain ⟨e, he, h⟩ := exists_residue_class_idempotent f i₁ (fun a b hab ↦
    Subtype.ext (funext (congrFun hab)))
  obtain ⟨q, hq⟩ := e.property
  have hev (i : T) : q.eval i.val = f i e := by
    change q.eval i.val = e.val i
    rw [← hq]
    change q.eval i.val = aeval v q i
    rw [aeval_fn_apply, aeval_def, Algebra.algebraMap_self, eval₂_id]
  refine ⟨q, (hev i₀).trans ((h i₀).2 ?_), (hev i₁).trans ((h i₁).1 (fun _ ↦ rfl)), ?_⟩
  · intro hh
    let u : A := ⟨v, X, aeval_X v⟩
    have hbad := hh u
    change residue R 0 = residue R 1 at hbad
    exact zero_ne_one (by simpa only [map_zero, map_one] using hbad)
  · intro z hz
    let i : T := ⟨z, by simp [T, hz]⟩
    rw [show q.eval z = f i e from hev i]
    exact he.map (f i)

private theorem eval_at_idempotent {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {a : A} (ha : IsIdempotentElem a) (q : R[X]) :
    aeval a q = algebraMap R A (q.eval 0) * (1 - a) + algebraMap R A (q.eval 1) * a := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, add_mul, hp, hq]; abel
  | monomial n r =>
    cases n with
    | zero => simp [mul_sub]
    | succ n => simp [ha.pow_succ_eq]

/-- **Lifting idempotents in a split algebra over a local ring.** Suppose a finite family of
$R$-algebra maps $A\to R$ separates elements, where $R$ is commutative local. For an
$R$-algebra map $\pi:A\to B$, if $\pi(a)$ is idempotent, some idempotent of $A$ has image
$\pi(a)$. The lift is a polynomial in $a$, with coefficients in $R$.

Source: Interpolation argument for the block criterion in [E. C. Dade, *Character Theory
Pertaining to Finite Simple Groups* (§11, (11.14) and Corollary 11.16)][dade1971blocknotes]. -/
public theorem exists_idempotent_lift_of_split {R A B ι : Type*} [CommRing R] [IsLocalRing R]
    [CommRing A] [Ring B] [Algebra R A] [Algebra R B] [Finite ι] (f : ι → A →ₐ[R] R)
    (hsep : Function.Injective (fun v : A ↦ fun i ↦ f i v)) (π : A →ₐ[R] B) (a : A)
    (ha : IsIdempotentElem (π a)) : ∃ e : A, IsIdempotentElem e ∧ π e = π a := by
  classical
  let instι : Fintype ι := Fintype.ofFinite ι
  let S := Finset.univ.image (fun i ↦ f i a)
  obtain ⟨q, hzero, hone, hq⟩ := exists_rounding_polynomial S
  refine ⟨aeval a q, hsep (funext fun i ↦ ?_), ?_⟩
  · change f i (aeval a q * aeval a q) = f i (aeval a q)
    rw [map_mul, ← aeval_algHom_apply, aeval_def, Algebra.algebraMap_self, eval₂_id]
    exact (hq _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).eq
  · rw [← aeval_algHom_apply, eval_at_idempotent ha, hzero, hone, map_zero, map_one, zero_mul,
      one_mul, zero_add]

end MathlibExt.GroupTheory.GlaubermanZStar
