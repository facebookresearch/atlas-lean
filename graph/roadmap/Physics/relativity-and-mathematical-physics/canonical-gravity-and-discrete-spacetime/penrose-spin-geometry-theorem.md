# Penrose's spin-geometry theorem

**Theorem (Penrose 1971; Moussouris 1983).** In $SU(2)$ spin networks, the probability that moving one unit of spin from a large subnetwork $U_i$ to another $U_j$ raises the spin of $U_j$ tends, as the spins grow, to $\frac12(1 + \cos\theta_{ij})$, and the limiting angles $\theta_{ij}$ are the angles between unit vectors in Euclidean three-space.

Setting. Spin networks are closed trivalent graphs whose edges carry nonnegative integers (twice a spin, the number of unit strands), evaluated in Penrose's binor calculus, the [Temperley–Lieb calculus](temperley-lieb-and-jones-wenzl-idempotents.md) at $A = -1$, in which a closed loop counts $-2$ and an edge labelled $a$ carries the Jones–Wenzl symmetrizer $f_a$; trivalent vertices are admissible as on [the theta network](../spin-networks-and-loop-variables/theta-network-evaluation.md). A **unit** $U$ of a network is a subnetwork joined to the rest along a single edge, whose label $N_U$ is its total spin number. For two units $U_i$ and $U_j$ of a network, Penrose's **exchange experiment** detaches one strand from the edge of $U_i$ and joins it to the edge of $U_j$; the label of $U_j$ then becomes $N_{U_j} + 1$ or $N_{U_j} - 1$, and the probabilities $P^{\pm}_{ij}$ of the two outcomes are ratios of the evaluations of the corresponding closed networks, normalized so that $P^+_{ij} + P^-_{ij} = 1$.

**Statement.** Let $U_1, \dots, U_k$ be units of a sequence of spin networks whose labels $N_{U_1}, \dots, N_{U_k}$ tend to infinity, under the hypotheses of Moussouris's formulation. Then for each $i \neq j$ the probability $P^+_{ij}$ converges to $\frac12(1 + \cos\theta_{ij})$ for some $\theta_{ij} \in [0, \pi]$, and there are unit vectors $v_1, \dots, v_k \in \mathbb{R}^3$ with

$$
\cos\theta_{ij} = v_i \cdot v_j \qquad (1 \le i < j \le k) .
$$

In particular, for any three units the angles $\theta_{ij}, \theta_{jl}, \theta_{il}$ are the sides of a (possibly degenerate) spherical triangle on the unit sphere $S^2$, and the spherical law of cosines relates them to its angles; for four or more units the Gram matrix $(\cos\theta_{ij})$ is positive semidefinite of rank at most $3$.

## Depends on

- [Temperley–Lieb algebra and Jones–Wenzl idempotents](temperley-lieb-and-jones-wenzl-idempotents.md)
- [Evaluation of the theta spin network](../spin-networks-and-loop-variables/theta-network-evaluation.md)

## Proof depends on

- [Temperley–Lieb algebra and Jones–Wenzl idempotents](temperley-lieb-and-jones-wenzl-idempotents.md)
- [Evaluation of the theta spin network](../spin-networks-and-loop-variables/theta-network-evaluation.md)

## Expansion

This node is to be broken down. A good expansion first fixes the precise hypotheses from Moussouris's thesis: which families of networks and units are allowed, how the labels grow relative to one another, and the exact normalization of the exchange probabilities. It then adds pages for: the binor evaluation of planar and nonplanar closed networks, with its sign conventions; the evaluation of the networks produced by an exchange, through the Jones–Wenzl recursion, $6j$-symbols and the [theta evaluation](../spin-networks-and-loop-variables/theta-network-evaluation.md); the large-spin asymptotics of the resulting ratios, giving $\frac12(1 + \cos\theta)$; and the consistency theorem that the limiting angles are realized by unit vectors in $\mathbb{R}^3$. The theorem is a statement about a combinatorial model; Penrose proposed spin networks as a route to a discrete origin of spatial directions, which is not an established physical theory.

## Sources

- R. Penrose, "Angular momentum: an approach to combinatorial space-time", in T. Bastin (ed.), *Quantum Theory and Beyond*, Cambridge University Press, 1971.
- J. P. Moussouris, *Quantum Models of Space-Time Based on Recoupling Theory*, D.Phil. thesis, University of Oxford, 1983.
- S. A. Major, "A spin network primer", *American Journal of Physics* 67 (1999), 972–980. https://doi.org/10.1119/1.19175
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §32.6 (spin networks).
