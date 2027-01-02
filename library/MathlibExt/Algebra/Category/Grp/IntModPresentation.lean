/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-!
# Multiplication and reduction on the integers

The cokernel description does not require a nonzero modulus; the injectivity of multiplication
in the short exact sequence does.

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.1,
  pp. 195–196 (the cyclic free resolution). Page numbers refer to that edition.
-/

public noncomputable section

open CategoryTheory Limits

namespace AddCommGrpCat

/-- **The multiplication and reduction sequence on the integers.** For $m\ge0$ this is the
sequence of abelian groups $\mathbb Z\xrightarrow{m}\mathbb Z\to\mathbb Z/m$, whose second
map is reduction modulo $m$. At $m=0$ its last group is $\mathbb Z$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 195–196, for the positive-modulus cyclic presentation. The version
including zero modulus is derived here. -/
abbrev intModPresentation (m : ℕ) : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (ofHom (nsmulAddMonoidHom (α := ℤ) m)) (ofHom (Int.castAddHom (ZMod m))) (by
    apply int_hom_ext; change ((m • (1 : ℤ) : ℤ) : ZMod m) = 0; simp)

lemma intModPresentation_exact (m : ℕ) : (intModPresentation m).Exact :=
  ShortComplex.ab_exact_iff_range_eq_ker.mpr
    ((Int.range_nsmulAddMonoidHom m).trans (ZMod.ker_intCastAddHom m).symm)

instance intModPresentation_epi (m : ℕ) : Epi (intModPresentation m).g :=
  (epi_iff_surjective _).mpr ZMod.intCast_surjective

/-- **Short exactness of the positive-modulus integer presentation.** For a positive integer
$m$, multiplication by $m$ on $\mathbb Z$ followed by reduction to $\mathbb Z/m$ gives a
short exact sequence of abelian groups.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 195–196, for the free resolution of the finite cyclic group. -/
lemma intModPresentation_shortExact (m : ℕ) (hm : 0 < m) : (intModPresentation m).ShortExact where
  exact := intModPresentation_exact m
  mono_f := (mono_iff_injective _).mpr (fun x y h => by
    change m • (x : ℤ) = m • (y : ℤ) at h
    simpa only [nsmul_eq_mul, mul_right_inj' (Int.natCast_ne_zero.mpr hm.ne')] using h)

/-- **Reduction modulo a nonnegative integer is a cokernel.** Let $m\ge0$ and let an additive
endomorphism of $\mathbb Z$ take $1$ to $m$. Its composite with reduction
$\mathbb Z\to\mathbb Z/m$ is zero, and the reduction is its cokernel in abelian groups,
including when $m=0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.1, pp. 195–196, for the positive-modulus cyclic free resolution. The
universal property in this formulation, including zero modulus, is derived here. -/
def intModIsCokernel (m : ℕ) (a : of ℤ ⟶ of ℤ) (ha : a (1 : ℤ) = m) :
    IsColimit (CokernelCofork.ofπ (f := a) (intModPresentation m).g (by
      apply int_hom_ext
      change ((a (1 : ℤ) : ℤ) : ZMod m) = 0
      rw [ha]; simp)) := by
  have e : a = (intModPresentation m).f := by
    apply int_hom_ext
    change a (1 : ℤ) = m • (1 : ℤ)
    simpa only [nsmul_eq_mul, mul_one] using ha
  subst a
  exact (intModPresentation_exact m).gIsCokernel

end AddCommGrpCat
