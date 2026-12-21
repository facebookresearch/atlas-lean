# Penrose's spin-geometry theorem

**Theorem (Penrose, §32.6 (not read; unverified)).** Penrose states that in $SU(2)$ spin networks, the probability that transferring one spin unit between large subnetworks $U_i, U_j$ raises the spin of $U_j$ tends to $\frac12(1 + \cos\theta_{ij})$ for angles $\theta_{ij}$ between unit vectors in $\mathbb{R}^3$.

Setting. Spin networks are closed trivalent graphs whose edges carry nonnegative integers (twice a spin, the number of unit strands), evaluated in Penrose's binor calculus, the [Temperley–Lieb calculus](temperley-lieb-and-jones-wenzl-idempotents.md) at $A = -1$, in which a closed loop counts $-2$ and an edge labelled $a$ carries the Jones–Wenzl symmetrizer $f_a$; trivalent vertices are admissible as on [the theta network](../spin-networks-and-loop-variables/theta-network-evaluation.md). A **unit** $U$ of a network is a subnetwork joined to the rest along a single edge, whose label $N_U$ is its total spin number. For two units $U_i$ and $U_j$ of a network, Penrose's **exchange experiment** detaches one strand from the edge of $U_i$ and joins it to the edge of $U_j$; the label of $U_j$ then becomes $N_{U_j} + 1$ or $N_{U_j} - 1$, and the probabilities $P^{\pm}_{ij}$ of the two outcomes are ratios of the evaluations of the corresponding closed networks, normalized so that $P^+_{ij} + P^-_{ij} = 1$.

**Statement.** Penrose (§32.6 (not read; unverified)) states that for units $U_1, \dots, U_k$ of a sequence of large spin networks whose labels $N_{U_1}, \dots, N_{U_k}$ tend to infinity under suitable asymptotic hypotheses, for each $i \neq j$ the probability $P^+_{ij}$ converges to $\frac12(1 + \cos\theta_{ij})$ for some $\theta_{ij} \in [0, \pi]$, and there are unit vectors $v_1, \dots, v_k \in \mathbb{R}^3$ with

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

This node is to be broken down. A good expansion first fixes the precise asymptotic hypotheses on allowed families of networks, relative growth of labels, and exchange-probability normalization from a settled primary source, then adds pages for binor evaluation, $6j$-symbols and [theta evaluation](../spin-networks-and-loop-variables/theta-network-evaluation.md), large-spin asymptotics, and realizability of limiting angles in $\mathbb{R}^3$. The theorem concerns a combinatorial model; Penrose (§32.6 (not read; unverified)) proposed spin networks as a discrete route to spatial directions, which is not an established physical theory.

## Sources

- S. A. Major, "A spin network primer", *American Journal of Physics* 67 (1999), 972–980 ([arXiv:gr-qc/9905020v2](https://arxiv.org/abs/gr-qc/9905020v2)), §1 and §§2–4 (§§2–4 cover the binor calculus and spin-network definitions; §1 mentions the recovery of three-dimensional angles).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §32.6 (not read; unverified).
