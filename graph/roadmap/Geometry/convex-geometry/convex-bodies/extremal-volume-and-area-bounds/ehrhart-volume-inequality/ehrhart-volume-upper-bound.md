# Ehrhart volume upper bound for centered convex bodies, as a statement

This is the statement that the following holds. Let $n>0$ and let $K$ be a convex compact subset of $\mathbb R^n$ with nonempty interior. If its barycenter, the Lebesgue set average of the identity on $K$, is zero and $\operatorname{int}(K)\cap\mathbb Z^n=\{0\}$, that is, if $K$ is a [lattice-centered body](is-lattice-centered-body.md), then its normalized volume $V(K)$, the real Lebesgue volume with the unit cube of volume one, satisfies

$$V(K)\le \frac{(n+1)^n}{n!}.$$

Only interior lattice points are excluded; boundary lattice points are not. The statement is for general convex bodies with these properties, not just lattice polytopes.

Ehrhart posed the bound as a conjecture in 1964, as Nill and Paffenholz record in *On the equality case in Ehrhart's volume conjecture* (Adv. Geom. 14 (2014)). Their Conjecture 1.1 states it, with equality exactly for the convex bodies unimodularly equivalent to $(n+1)\Delta_n$, where $\Delta_n=\operatorname{conv}\{0,e_1,\dots,e_n\}$. Among the cases then proved, they record dimension $2$ and simplices, by Ehrhart, and the convex bodies with barycenter $0$ contained in the dual polytope of a lattice polytope (their Theorem 1.4, which generalizes a corollary of Berman and Berndtsson).

## Depends on

- [Lattice-centered body](is-lattice-centered-body.md)

## Proof depends on

- [Laurent monomial basis for lattice Bergman spaces](laurent-monomial-basis-for-lattice-bergman-spaces.md)
- [Lower bound for the mean truncated vanishing order](lower-bound-for-mean-truncated-vanishing-order.md)

## Expansion

Chapter 8 of the cited preprint turns the unique-interior-lattice-point hypothesis into a one-dimensional weighted holomorphic space at level one. Its transport potential, Laurent basis, and Taylor coefficient count give a lower bound on the asymptotic mean of the truncated vanishing orders. The remaining steps are the kernel and measure convergence in Lemma 2.2, the construction of the limiting family and transfer of the lower bound to its initial slope in §3, and the convexity and upper-slope argument in §4.

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 8 (an unrefereed preprint) (not read; unverified).
- B. Nill and A. Paffenholz, [*On the equality case in Ehrhart's volume conjecture*](https://doi.org/10.1515/advgeom-2014-0001), *Adv. Geom.* 14 (2014), 579–586, §1: Conjecture 1.1 and Theorem 1.4 (read in the authors' copy, [arXiv:1205.1270v2](https://arxiv.org/abs/1205.1270v2)).
