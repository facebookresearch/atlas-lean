/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

/-!
# Peeling rational roots over a finite field

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, Algorithm D.7.1 and Lemma D.7.8, pp. 540–541.
-/

namespace MathlibExt.Combinatorics.Coding

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Rational-root layer.** For a polynomial $f$ over a finite field of size $q$ with
decidable equality, take the normalized greatest common divisor of $f$ and $X^q-X$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Algorithm D.7.1, p. 540. -/
@[expose] public noncomputable def rationalRootLayer (f : F[X]) : F[X] :=
  gcd f (X ^ Fintype.card F - X)

private lemma layer_monic (f : F[X]) : (rationalRootLayer f).Monic := by
  have h := ne_zero_of_dvd_ne_zero (X_pow_sub_X_ne_zero (R := F) Fintype.one_lt_card)
    (gcd_dvd_right f (X ^ Fintype.card F - X))
  simpa only [rationalRootLayer, normalize_gcd] using monic_normalize h

private lemma layer_root (f : F[X]) (x : F) : (rationalRootLayer f).IsRoot x ↔ f.IsRoot x := by
  simp only [rationalRootLayer, ← dvd_iff_isRoot, dvd_gcd_iff]
  exact and_iff_left (dvd_iff_isRoot.mpr (by simp [IsRoot.def, FiniteField.pow_card]))

/-- **One copy of each rational root.** For a nonzero polynomial $f$ over a finite field $F$
of size $q$ with decidable equality, the normalized greatest common divisor of $f$ and $X^q-X$
is monic and splits over $F$. It is the product of $X-a$ over the distinct roots $a\in F$ of
$f$, each occurring once.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Algorithms D.7.1–D.7.2, p. 540, and Lemma D.7.8,
p. 541 (the factor passed to the inner routine). -/
public theorem rationalRootLayer_spec {f : F[X]} (hf : f ≠ 0) :
    let g := rationalRootLayer f
    g.Monic ∧ g.Splits ∧ g.roots = f.roots.dedup ∧
      g = ∏ a ∈ f.roots.toFinset, (X - C a) := by
  intro g
  have hQ := X_pow_sub_X_ne_zero (R := F) (Fintype.one_lt_card (α := F))
  have hd : g ∣ (X ^ Fintype.card F - X) := gcd_dvd_right ..
  have hsplit : (X ^ Fintype.card F - X : F[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      natDegree_X_pow_sub_X Fintype.one_lt_card]
    exact Finset.card_univ
  have hg := hsplit.of_dvd hQ hd
  have hle := roots.le_of_dvd hQ hd
  rw [FiniteField.roots_X_pow_card_sub_X] at hle
  have he : g.roots = f.roots.dedup := by
    apply (Multiset.Nodup.ext (Multiset.nodup_of_le hle Finset.univ.nodup)
      (Multiset.nodup_dedup _)).mpr
    intro a
    rw [Multiset.mem_dedup, mem_roots (layer_monic f).ne_zero, mem_roots hf, layer_root]
  refine ⟨layer_monic f, hg, he, ?_⟩
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, ← he]
  exact hg.eq_prod_roots_of_monic (layer_monic f)

/-- **Bounded rational-root extraction.** For a polynomial over a finite field of size $q$
with decidable equality, fix a natural bound on the number of layers. At each step take the
normalized greatest common divisor with $X^q-X$. Stop at one; otherwise collect the field
roots of this layer and divide the current polynomial by it. Stop also on exhausting the
bound, returning all collected roots with multiplicity.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Algorithms D.7.1–D.7.2, p. 540 (outer recursion,
using exhaustive field evaluation for the inner routine). -/
@[expose] public noncomputable def peelRationalRoots : ℕ → F[X] → Multiset F
  | 0, _ => 0
  | n + 1, f =>
    let g := rationalRootLayer f
    if g = 1 then 0 else
      (Finset.univ.filter fun a ↦ g.eval a = 0).val + peelRationalRoots n (f /ₘ g)

/-- **Multiplicity-preserving extraction.** Let $f$ be a nonzero polynomial over a finite
field of size $q$ with decidable equality. At each layer enumerate the roots of the normalized
greatest common divisor with $X^q-X$ and divide that layer out, stopping at one. Given a
budget of at least $\deg f$ layers, each $a$ in the base field occurs in the output exactly
as often as its multiplicity in $f$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, §D.7, Lemma D.7.8, p. 541 (correctness and outer
iteration bound). -/
public theorem peelRationalRoots_eq_roots {f : F[X]} (hf : f ≠ 0) {fuel : ℕ}
    (hdeg : f.natDegree ≤ fuel) : peelRationalRoots fuel f = f.roots := by
  induction fuel generalizing f with
  | zero =>
    exact (Multiset.card_eq_zero.mp (Nat.le_zero.mp ((card_roots' f).trans hdeg))).symm
  | succ n ih =>
    let g := rationalRootLayer f
    have hg : g.Monic := layer_monic f
    by_cases hone : g = 1
    · rw [peelRationalRoots, ite_eq_left hone]
      symm
      refine (roots_eq_zero_iff_not_isRoot hf).mpr fun a ha ↦ ?_
      have hu : g.IsRoot a := (layer_root f a).mpr ha
      simp [hone, IsRoot.def] at hu
    · have hpos : 0 < g.natDegree := Nat.pos_of_ne_zero (fun hz ↦ hone (hg.natDegree_eq_zero.mp hz))
      have hdiv : g ∣ f := gcd_dvd_left ..
      have hmul : g * (f /ₘ g) = f := by
        simpa only [(modByMonic_eq_zero_iff_dvd hg).mpr hdiv, zero_add] using modByMonic_add_div f g
      have hq : f /ₘ g ≠ 0 := fun hz ↦ hf (by rw [← hmul, hz, mul_zero])
      have hlt : (f /ₘ g).natDegree ≤ n := by rw [natDegree_divByMonic f hg]; omega
      have hset : (Finset.univ.filter fun a ↦ g.eval a = 0) = f.roots.toFinset := by
        ext a
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
          mem_roots hf, IsRoot.def, g] using layer_root f a
      rw [peelRationalRoots, ite_eq_right hone, ih hq hlt, hset, Multiset.toFinset_val,
        ← (rationalRootLayer_spec hf).2.2.1]
      exact (roots_mul (mul_ne_zero hg.ne_zero hq)).symm.trans (congrArg Polynomial.roots hmul)

end MathlibExt.Combinatorics.Coding
