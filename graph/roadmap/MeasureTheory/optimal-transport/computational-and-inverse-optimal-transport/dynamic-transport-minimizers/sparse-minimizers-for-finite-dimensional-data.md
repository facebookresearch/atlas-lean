# Sparse minimizers for finite-dimensional data

For the proper objective $G=R_{a,b}+F\circ A$ with $a,b>0$, finite-dimensional $H$, the slice-continuity assumption on the linear observation $A$ and convex lower semicontinuous bounded-below fidelity $F$ of the extreme-point representation, there is a minimizer of the form

$$
(\widehat\rho,\widehat m)=\sum_{j=1}^r c_j(\rho_{\gamma_j},m_{\gamma_j}),\qquad
r\le\dim H,\quad c_j>0,\quad \sum_{j=1}^r c_j=R_{a,b}(\widehat\rho,\widehat m).
$$

Each pair is the normalized atom of an absolutely continuous path in $\overline\Omega$ with square-integrable derivative. Its density is $w_{\gamma_j}\,dt\otimes\delta_{\gamma_j(t)}$ and its momentum is this measure multiplied by $\dot\gamma_j(t)$. The zero pair allows $r=0$. This is existence of a sparse minimizer, not a statement about every minimizer.

## Depends on

- [The homogeneous transport regularizer](the-homogeneous-transport-regularizer.md)
- [Extreme-point representation of a minimizer](extreme-point-representation-of-a-minimizer.md): the objective and observation hypotheses.
- [Extreme points of the transport ball](extreme-points-of-the-transport-ball.md): the path normalization.

## Proof depends on

- [Extreme-point representation of a minimizer](extreme-point-representation-of-a-minimizer.md)
- [Extreme points of the transport ball](extreme-points-of-the-transport-ball.md)

## Expansion

Separate the passage from normalized extreme points to trajectory coefficients. For the general spacetime operator in the related inverse-flow formulation, check the continuity required in (40) or supply a different representer argument before identifying the two settings.

## Sources

- K. Bredies, M. Carioni, S. Fanzon and F. Romero, [*On the extremal points of the ball of the Benamou–Brenier energy*](https://www.silviofanzon.com/assets/pdf/journal/2021-Bre-Car-Fan-Rom.pdf), Bull. London Math. Soc. 53 (2021), §4, (40)–(43) and Remark 8, p. 1447; Theorem 10, (44), p. 1448, and the conclusion following (47), p. 1449.
