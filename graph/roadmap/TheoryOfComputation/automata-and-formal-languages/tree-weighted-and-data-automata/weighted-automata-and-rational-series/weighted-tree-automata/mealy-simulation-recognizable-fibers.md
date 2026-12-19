# Recognizable fibers and finiteness of the Mealy monoid

Let $\mathcal M=(Q,\Delta,\tau,\nu)$ be a Mealy machine, and let $\Sigma_{\mathcal M}$, $\mathcal F_\infty$, and $r_{\mathcal M}$ be given by the [weighted tree automaton associated with a Mealy machine](mealy-machine-weighted-tree-automaton.md), with $r_{\mathcal M}$ interpreted through [initial algebra semantics](weighted-tree-automata-over-strong-bimonoids.md). Let $T_{\Sigma_{\mathcal M}}$ be the set of $\Sigma_{\mathcal M}$-trees. For $f\in\mathcal F_\infty$, put

$$
r_{\mathcal M}^{-1}(f)
=\{\xi\in T_{\Sigma_{\mathcal M}}\mid r_{\mathcal M}(\xi)=f\}.
$$

The following statements are equivalent:

1. $\operatorname{im}(r_{\mathcal M})$ is finite and, for each $f\in\mathcal F_\infty$, the $\Sigma_{\mathcal M}$-tree language $r_{\mathcal M}^{-1}(f)$ is [recognizable](weighted-tree-automata-over-strong-bimonoids.md).
2. $\langle\mathcal M\rangle_{\{\circ\}}$ is finite.

## Depends on

- [Weighted tree automaton associated with a Mealy machine](mealy-machine-weighted-tree-automaton.md)
- [Weighted tree automata over strong bimonoids](weighted-tree-automata-over-strong-bimonoids.md)

## Proof depends on

- [Weighted tree automaton associated with a Mealy machine](mealy-machine-weighted-tree-automaton.md)
- [Image of the Mealy-machine simulation](mealy-simulation-image-and-monoid.md)
- [The Mealy-machine simulation is an algebra homomorphism](mealy-simulation-algebra-homomorphism.md)

## Expansion

- Prove that the empty $\Sigma_{\mathcal M}$-tree language is recognizable (stated without proof in Fülöp, Kószó and Vogler, 2021, arXiv:1912.02660v3, Section 8.2, proof of Lemma 8.4).
- Prove that for a surjective $\Sigma_{\mathcal M}$-algebra homomorphism $h:T_{\Sigma_{\mathcal M}}\to C$ to a finite $\Sigma_{\mathcal M}$-algebra $C$, the tree language $h^{-1}(c)$ is recognizable for every $c\in C$ (used without proof in Fülöp, Kószó and Vogler, 2021, arXiv:1912.02660v3, Section 8.2, proof of Lemma 8.4, citing Gécseg and Steinby, *Tree Automata*, 1984, Corollary 2.7.2).

## Sources

- Z. Fülöp, D. Kószó, H. Vogler, "Crisp-determinization of weighted tree automata over strong bimonoids", *Discrete Mathematics & Theoretical Computer Science* 23(1), article 5943, 2021, doi:[10.46298/dmtcs.5943](https://doi.org/10.46298/dmtcs.5943). Published version arXiv:1912.02660v3, Section 8.2, Lemma 8.4 and its proof.
- Fülöp, Kószó and Vogler, arXiv:1912.02660v3 (2021), read; published as the work cited above.
