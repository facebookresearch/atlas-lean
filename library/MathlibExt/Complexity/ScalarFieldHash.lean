/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Complexity.AffineHash
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Scalar affine hash families over finite fields -/

@[expose] public section

namespace MathlibExt.Complexity.AffineHash

/-- **Two observations determine an affine hash seed.** Over a field $F$, fix distinct inputs
$x$ and $z$. Sending a seed $(a,b)$ to the two values $(ax+b,az+b)$ gives a bijection from
$F^2$ to itself. The slope is unrestricted, including zero when both outputs coincide.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definition 8.10 and Theorem 8.11, p. 153,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book draws two uniform elements of the field of order $2^n$ and uses the affine map
$x\mapsto ax+b$ to obtain pairwise-uniform outputs. The observation equivalence for arbitrary
fields, including infinite fields, is proved here. -/
def scalarPairEquiv {F : Type*} [Field F] (x z : F) (h : x ≠ z) : F × F ≃ F × F where
  toFun s := (s.1 * x + s.2, s.1 * z + s.2)
  invFun y := let a := (y.1 - y.2) / (x - z); (a, y.1 - a*x)
  left_inv := by
    rintro ⟨a,b⟩
    dsimp
    have ha : (a*x+b-(a*z+b))/(x-z) = a := by
      apply (div_eq_iff (sub_ne_zero.mpr h)).mpr; ring
    rw [ha]; simp
  right_inv := by
    rintro ⟨y,t⟩
    dsimp
    apply Prod.ext
    · ring
    · have hz := sub_ne_zero.mpr h
      field_simp; ring

/-- **Pairwise independence with two field elements of randomness.** Let $F$ be a finite
field of size $q$, with decidable equality. Pick $(a,b)$ uniformly among the $q^2$ ordered
pairs of field elements and evaluate $h(x)=ax+b$. At any two distinct inputs every specified
ordered pair of outputs has probability $1/q^2$, even if those outputs are equal.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definition 8.10 and Theorem 8.11, p. 153,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book draws two uniform elements of the field of order $2^n$ and uses the affine map
$x\mapsto ax+b$ to obtain pairwise-uniform outputs. Pairwise independence with exact
probability $1/q^2$ for an arbitrary finite field of order $q$, not only $2^n$, is proved
here. -/
theorem isPairwiseIndependent_scalar {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    IsPairwiseIndependent (fun (s : F × F) x => s.1 * x + s.2) := by
  intro x z hx y t
  let e := scalarPairEquiv x z hx
  have hf : (Finset.univ.filter fun s : F × F =>
      (s.1*x+s.2,s.1*z+s.2) = (y,t)) = {e.symm (y,t)} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact e.eq_symm_apply.symm
  unfold jointProbability jointCount
  rw [hf, Finset.card_singleton]
  simp only [Nat.cast_one, one_div]

/-- **The seed count of a pairwise-independent family is a multiple of the output-pair count.**
Let $K$ and $Y$ be finite nonempty sets, with decidable equality on $Y$. A uniformly sampled
seed in $K$ selects a function $X\to Y$; assume the two outputs at any distinct inputs are
uniform on $Y^2$. If $X$ contains two distinct points then $|Y|^2$ divides $|K|$ and is at
most $|K|$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, Definition 8.10 and Theorem 8.11, p. 153,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The book draws two uniform elements of the field of order $2^n$ and uses the affine map
$x\mapsto ax+b$ to obtain pairwise-uniform outputs. Divisibility of the seed count for
arbitrary uniform finite families is proved here; the text does not assert this optimality
criterion. -/
theorem seed_count_multiple {K X Y : Type*} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (f : K → X → Y) (hi : IsPairwiseIndependent f) {x z : X} (hx : x ≠ z) :
    Fintype.card Y ^ 2 ∣ Fintype.card K ∧ Fintype.card Y ^ 2 ≤ Fintype.card K := by
  classical
  let y : Y := Classical.choice inferInstance
  have h := hi hx y y
  change (jointCount f x z y y : ℚ) / Fintype.card K = (Fintype.card (Y × Y) : ℚ)⁻¹ at h
  have hk : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hyy : (Fintype.card (Y × Y) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp at h
  have hnat : jointCount f x z y y * Fintype.card (Y × Y) = Fintype.card K := by
    exact_mod_cast h
  have hd : Fintype.card Y ^ 2 ∣ Fintype.card K := by
    refine ⟨jointCount f x z y y, ?_⟩
    simpa [Fintype.card_prod, sq, Nat.mul_comm] using hnat.symm
  exact ⟨hd, Nat.le_of_dvd Fintype.card_pos hd⟩

end MathlibExt.Complexity.AffineHash
