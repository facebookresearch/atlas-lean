/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.PointMultiplicity
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Multiplicity under restriction to an affine line

Restricting a polynomial `P` in `n` variables over a field to the affine line `a + T b` gives a
polynomial `Q(T) = P(a + T b)` in one variable. At every `t`, the order of vanishing of `Q` at `t`
is at least the order of vanishing of `P` at `a + t b`.

## Main results

* `MvPolynomial.orderAt_le_orderAt_aeval_line`: the order of vanishing of `P` at `a + t • b` is at
  most that of `Q` at `t`, where `Q` is `P` with `C (a i) + C (b i) * X ()` substituted for each
  variable `X i`.

## References

* [A. Bishnoi, *Some contributions to incidence geometry and the polynomial method*
  (Proposition 9.5.4(2) and Corollary 9.5.5, p. 125)][bishnoi2016incidence] (not read; unverified)
* [Z. Dvir, S. Kopparty, S. Saraf and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers* (Proposition 6 and Corollary 7 with their proofs,
  p. 8)][dvirEtAl2009multiplicitiesv1] (not read; unverified)
-/

public section

namespace MvPolynomial

/-- **Multiplicity under restriction to an affine line.** Let $F$ be a field, let $n \ge 1$ be an
integer and let $P \in F[X_1, \ldots, X_n]$. For $a, b \in F^n$ let $Q(T) = P(a + Tb)$, the
polynomial in one variable $T$ obtained by substituting $a_i + T b_i$ for each $X_i$. Then at
every $t \in F$,

$$\operatorname{mult}(Q, t) \ge \operatorname{mult}(P, a + tb).$$

The multiplicity of a polynomial at a point is its order of vanishing there: the least total
degree of a monomial with nonzero coefficient in the polynomial translated to that point, and
$\infty$ for the zero polynomial. This includes $b = 0$ and restrictions that vanish identically.

Taking $Q$ in the polynomial ring in one variable indexed by `Unit`, so that both multiplicities
are the same order of vanishing, is introduced here. The page assumes $n \ge 1$; the proof does
not use it: for $n = 0$, $P$ and its restriction $Q$ are the same constant, and the bound holds
with equality.

Source: as stated on the repository page *Multiplicity under restriction to an affine line*
(`multiplicity-on-an-affine-line.md` under
`graph/roadmap/Algebra/polynomials/mixed-partial-derivatives-of-polynomials`), which credits
[A. Bishnoi, *Some contributions to incidence geometry and the polynomial method*
(Proposition 9.5.4(2) and Corollary 9.5.5, p. 125, specialized to a field)][bishnoi2016incidence]
(not read; unverified) and [Z. Dvir, S. Kopparty, S. Saraf and M. Sudan, *Extensions to the Method
of Multiplicities, with Applications to Kakeya Sets and Mergers* (Proposition 6 and Corollary 7
with their proofs, p. 8)][dvirEtAl2009multiplicitiesv1] (not read; unverified). -/
theorem orderAt_le_orderAt_aeval_line {F : Type*} [Field F] {n : ℕ} (_hn : 1 ≤ n)
    (P : MvPolynomial (Fin n) F) (a b : Fin n → F) (t : F) :
    P.orderAt (a + t • b) ≤
      (aeval (fun i => C (a i) + C (b i) * X ()) P : MvPolynomial Unit F).orderAt fun _ => t := by
  -- Translating `Q` to `t` substitutes `b i * U` for `X i` in the translate of `P` to `a + t b`.
  have hcomp : (aeval fun i : Unit => (X i + C t : MvPolynomial Unit F)).comp
        (aeval fun i => (C (a i) + C (b i) * X () : MvPolynomial Unit F)) =
      (aeval fun i => (C (b i) * X () : MvPolynomial Unit F)).comp
        (aeval fun i => (X i + C ((a + t • b) i) : MvPolynomial (Fin n) F)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, aeval_X, map_add, map_mul, aeval_C, algebraMap_eq, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  -- As power series, that substitution is `MvPowerSeries.subst` by the forms `b i * U`.
  have hcoe : ∀ G : MvPolynomial (Fin n) F,
      ((aeval (fun i => (C (b i) * X () : MvPolynomial Unit F)) G : MvPolynomial Unit F) :
        MvPowerSeries Unit F) =
        MvPowerSeries.subst (fun i => ((C (b i) * X () : MvPolynomial Unit F) :
          MvPowerSeries Unit F)) (G : MvPowerSeries (Fin n) F) := by
    intro G
    rw [MvPowerSeries.subst_coe]
    induction G using MvPolynomial.induction_on with
    | C c => simp [MvPowerSeries.c_eq_algebraMap]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  have hsubst : MvPowerSeries.HasSubst fun i => ((C (b i) * X () : MvPolynomial Unit F) :
      MvPowerSeries Unit F) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp
  -- Each form `b i * U` has order at least one.
  have hord : ∀ i, (1 : ℕ∞) ≤ (((C (b i) * X () : MvPolynomial Unit F) :
      MvPowerSeries Unit F)).order := fun i =>
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by simp)
  change ((aeval fun i => (X i + C ((a + t • b) i) : MvPolynomial (Fin n) F)) P :
      MvPowerSeries (Fin n) F).order ≤
    ((aeval fun i : Unit => (X i + C t : MvPolynomial Unit F))
      ((aeval fun i => (C (a i) + C (b i) * X () : MvPolynomial Unit F)) P) :
      MvPowerSeries Unit F).order
  rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply, hcoe]
  calc ((aeval fun i => (X i + C ((a + t • b) i) : MvPolynomial (Fin n) F)) P :
        MvPowerSeries (Fin n) F).order
      = 1 * ((aeval fun i => (X i + C ((a + t • b) i) : MvPolynomial (Fin n) F)) P :
        MvPowerSeries (Fin n) F).order := (one_mul _).symm
    _ ≤ (⨅ i, (((C (b i) * X () : MvPolynomial Unit F) : MvPowerSeries Unit F)).order) *
        ((aeval fun i => (X i + C ((a + t • b) i) : MvPolynomial (Fin n) F)) P :
        MvPowerSeries (Fin n) F).order := by
      gcongr
      exact le_iInf hord
    _ ≤ _ := MvPowerSeries.le_order_subst hsubst _

end MvPolynomial
