# Pointwise weak-star extraction for measure curves

Let $K\subset\mathcal M(\overline\Omega)$ be sequentially weak-star compact. For curves $\rho_t^n\in K$ on $[0,1]$, suppose there is a continuous symmetric function $\omega$ on $[0,1]^2$, zero on the diagonal, with

$$
\limsup_n\|\rho_t^n-\rho_s^n\|_{C^1(\overline\Omega)^*}\le\omega(t,s)
$$

for all $s,t$. A single subsequence converges weak-star at every $t$ to a measure curve continuous in the $C^1(\overline\Omega)^*$ norm.

Here $C^1(\overline\Omega)$ uses restrictions of ambient $C^1$ functions with norm $\|\phi\|_{C^1}=\sup_{\overline\Omega}|\phi|+\sup_{\overline\Omega}|\nabla\phi|$, with Euclidean gradient length. The dual norm takes the supremum of the absolute pairing over the unit ball for this norm.

## Depends on

- [Transport energy with a source](transport-energy-with-a-source.md)
- [Weak-star topology on the continuous dual](../../../../Topology/topological-modules/weak-star-topology.md)

## Proof depends on

None.

## Expansion

Extract on a countable dense set of times, then extend convergence and identify each pointwise limit using the common modulus.

## Sources

- K. Bredies and S. Fanzon, [*An optimal transport approach for solving dynamic inverse problems in spaces of measures*](https://www.numdam.org/item/10.1051/m2an/2020056.pdf), ESAIM: M2AN 54 (2020), Appendix A.2, Proposition A.4, p. 2375.
