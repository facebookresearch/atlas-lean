# An implicit formal series as a principal diagonal

Let $K$ be a field. For a bivariate formal power series $H\in K[[X,Y]]$, its principal diagonal is the series in $T$ whose coefficient of $T^n$ is the coefficient of $X^nY^n$ in $H$, for each $n\ge 0$.

Take $Q\in K[[X,Y]]$ and $f\in K[[X]]$ with $f(0)=0$, $Q(X,f(X))=0$ and $Q_Y(0,0)\ne 0$. Here $Q_Y$ denotes the formal partial derivative of $Q$ in its second variable. Then

$$
f(T)=\operatorname{Diag}\!\left(\frac{Y^2\,Q_Y(XY,Y)}{Q(XY,Y)}\right)(T).
$$

In the numerator, differentiate first and then replace $X$ by $XY$. The quotient is expanded as a formal series: cancel the factor $Y$ common to numerator and denominator and invert the remaining denominator, whose constant term is $Q_Y(0,0)$.

## Depends on

- [Adic evaluation of a power series](../../power-series-quotients-and-subrings/power-series-coordinates-on-a-tower-with-prescri/adic-eval.md), for substitution of the zero-constant-term series into the complete formal series rings.
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), taking just one derivative, in $Y$.
- Hu, Definition 2, p. 4, for the principal diagonal (here in two variables).

## Proof depends on

- Hu, Proposition 1 (pp. 2–3) and Corollary 1 (p. 3): formal Taylor expansion around $Y=f(X)$ yields $Q=(Y-f(X))R$. The proof of Proposition 3 on p. 4 identifies $R(0,0)$ as nonzero; a multivariate formal series is a unit when its constant coefficient is a unit.
- [Formal geometric series with zero constant coefficient](../../majorants-convergence-and-coefficient-bounds/formal-geometric-series.md), applied in the variable $X$ with coefficient ring $K[[Y]]$ to $f(XY)/Y$. In Hu’s expansion on p. 5, only the term containing the first power of $f(XY)$ can contribute to the principal diagonal.
- Hu, proof of Proposition 3, pp. 4–5: after formal logarithmic differentiation and substitution, the other term is $Y^2(R_Y/R)(XY,Y)$, which has no terms with equal exponents of $X$ and $Y$.

## Expansion

Follow the factorization and diagonal extraction in Proposition 3, keeping the partial derivative separate from the substitution.

## Related results

- [Elementary diagonal representation at a separated algebraic branch](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/diagonals-amoebas-and-minimal-points/formal-diagonals/multivariate-elementary-diagonal-formula.md), for the complex algebraic setting with a polynomial equation.
- [A division-free coefficient formula for a substituted implicit series](https://github.com/facebookresearch/atlas-lean/blob/35046a4d34b65aad8a3ae2888b40f270a8973336/graph/roadmap/RingTheory/formal-power-series/lagrange-inversion-theorem/finite-coefficient-formulas-for-implicit-formal/coefficient-extraction-without-division.md), for Sokal’s coefficient sum rather than this diagonal representation.

## Sources

- Yining Hu, [*Implicit Function Theorem for Formal Power Series*](https://doi.org/10.5281/zenodo.10581419), *Integers* **18A** (2018), A9. [Journal article](https://math.colgate.edu/~integers/sjs9/sjs9.pdf): Definition 2 and Proposition 3, p. 4; proof, pp. 4–5. The polynomial-equation case is due to Furstenberg, as recalled in Hu’s Proposition 2, p. 4.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the formal-series unit criterion: [MvPowerSeries.isUnit_iff_constantCoeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Inverse.lean#L135).
