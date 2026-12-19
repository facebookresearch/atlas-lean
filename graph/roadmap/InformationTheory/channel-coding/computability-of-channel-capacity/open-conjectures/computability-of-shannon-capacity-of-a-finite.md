# Turing computability of the Shannon capacity of a graph

Is the Shannon capacity $\Theta(G)$ a computable function of the finite graph $G$: is there an algorithm that, given $G$ and $m\in\mathbb{N}$, outputs a rational number within $2^{-m}$ of $\Theta(G)$? Lower approximations are computable from independence numbers of strong powers; computable upper approximations converging to $\Theta(G)$ are the open part.

For a finite simple graph $G$, the strong power $G^{\boxtimes k}$ has vertex set $V(G)^k$, with distinct words $x\ne y$ adjacent when, for every coordinate $i$, either $x_i=y_i$ or $x_iy_i\in E(G)$. Let $\alpha$ be the independence number. The Shannon capacity is

$$
\Theta(G)=\lim_{k\to\infty}\alpha\bigl(G^{\boxtimes k}\bigr)^{1/k}=\sup_{k\ge1}\alpha\bigl(G^{\boxtimes k}\bigr)^{1/k},
$$

where the limit exists and equals the supremum by Fekete's lemma, because $\alpha$ is supermultiplicative under strong products. Each $\alpha(G^{\boxtimes k})$ is computable by exhaustive search, so $\Theta$ is lower semicomputable: the set of pairs $(G,t)$ with $t\in\mathbb{Q}$ and $\Theta(G)>t$ is recursively enumerable.

The question asks whether there is an algorithm that, on input a finite graph $G$ (given by its adjacency matrix) and $m\in\mathbb{N}$, halts with $r\in\mathbb{Q}$ and $|\Theta(G)-r|\le2^{-m}$. Equivalently, it asks whether the set of pairs $(G,t)$ with $t\in\mathbb{Q}$ and $\Theta(G)<t$ is recursively enumerable. A related question asks whether $\Theta(G)\le t$ is decidable for rational $t$.

## What would settle it

An algorithm producing upper bounds on $\Theta(G)$ that converge to $\Theta(G)$ for every $G$, for instance a hierarchy of computable bounds proved to be tight in the limit, settles the question positively. A proof that no such algorithm exists, for example by encoding an undecidable problem into Shannon capacities, settles it negatively.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Lovász's theta function gives a polynomial-time computable upper bound $\Theta(G)\le\vartheta(G)$, tight for the pentagon and for perfect graphs but not in general. Alon and Lubetzky show that the sequence $\alpha(G^{\boxtimes k})$ can behave irregularly, so no fixed prefix of it approximates $\Theta(G)$ well. Boche and Deppe prove that the zero-error capacity, viewed as a function of the channel's transition probabilities, is not Banach–Mazur computable, and state that the Borel–Turing computability of the Shannon capacity of graphs is completely open.

## Depends on

- [Shannon capacity](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/has-shannon-capacity.md)
- [Strong powers](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/strong-power.md)

## Proof depends on

None.

## Background

- [Lovász's bound on the Shannon capacity](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/le-lovasz-theta-of-tendsto.md)
- [The capacity of finite-state channels is not Banach–Mazur computable, already with one bit of input, output and memory](../capacity-of-binary-finite-state-channels-not-computable.md)

## Sources

- Claude E. Shannon, "The Zero Error Capacity of a Noisy Channel", *IRE Transactions on Information Theory* 2(3) (1956), https://doi.org/10.1109/TIT.1956.1056798.
- László Lovász, "On the Shannon Capacity of a Graph", *IEEE Transactions on Information Theory* 25(1) (1979), https://doi.org/10.1109/TIT.1979.1055985.
- Noga Alon and Eyal Lubetzky, "The Shannon Capacity of a Graph and the Independence Numbers of Its Powers", *IEEE Transactions on Information Theory* 52(5) (2006), https://doi.org/10.1109/TIT.2006.872856.
- Holger Boche and Christian Deppe, "Computability of the Zero-Error Capacity of Noisy Channels", arXiv:2010.06873v2 (2021), https://arxiv.org/abs/2010.06873v2 (abstract: the Borel–Turing computability of the Shannon capacity of graphs is open).
