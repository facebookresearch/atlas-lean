# Uniform finite presentations encoding complements of recursively enumerable sets in torsion orders

For a [group](../../../group-basics/group.md) $G$, let $\mathrm{TorOrd}(G)$ denote the set of [orders](../../../orders-and-spectra/element-orders/order-of-an-element.md) of its non-trivial torsion elements. For each $n \in \mathbb{N}$, let $W_n$ be the domain of the $n$-th partial recursive function $\varphi_n$, given by $\varphi_n(k)=T_n(s_1^{\,k+1})$, where $T_n$ is the $n$-th Turing machine with alphabet $\{s_0,s_1\}$ and $s_1^{\,k+1}$ is the tape carrying $k+1$ successive copies of $s_1$.

There is a uniform procedure that, on input any $n \in \mathbb{N}$, constructs a finite presentation $Q_n$ such that $\mathrm{TorOrd}(\overline{Q_n})$ is one-one equivalent to $\mathbb{N} \setminus W_n$, where $\overline{Q_n}$ is the [group presented by $Q_n$](../../finite-generation-and-presentation/generators-and-relations/presented-group.md).

For any $n' \in \mathbb{N}$ such that $W_{n'}$ is [non-recursive](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), fix $Q_{n'}$ given by this procedure; then $\mathrm{TorOrd}(\overline{Q_{n'}})$ is not [recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md).

## Depends on

- [Group](../../../group-basics/group.md)
- [Presented group](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Order of an element of a group](../../../orders-and-spectra/element-orders/order-of-an-element.md)

## Proof depends on

- [Post's theorem for multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md)

## Expansion

- Define one-one equivalence of subsets of $\mathbb{N}$ (used without definition in Chiodo, 2011, §6, Lemma 6.11, citing H. Rogers Jr., *Theory of recursive functions and effective computability*, MIT Press, 1987, §7.1).
- Prove that $\mathrm{TorOrd}(K_1 *_H K_2)=\mathrm{TorOrd}(K_1)\cup\mathrm{TorOrd}(K_2)$ for every [amalgamated product](../../../free-groups/free-products/amalgamated-free-product.md) $K_1 *_H K_2$ and $\mathrm{TorOrd}(K *_H)=\mathrm{TorOrd}(K)$ for every [HNN extension](../../../free-groups/free-products/hnn-extension.md) $K *_H$ (used without proof in Chiodo, 2011, §6, Theorem 6.2, citing Rotman, Theorem 11.69).
- Prove that every countable group $G$ with recursively enumerable generator and relator sets can be uniformly embedded in a two-generator recursively presented group $E$ with $\mathrm{TorOrd}(G)=\mathrm{TorOrd}(E)$ (used without proof in Chiodo, 2011, §6, Lemma 6.9, citing J. Rotman, *An introduction to the theory of groups*, Springer, 1995, Corollary 11.72).
- Prove that every finitely generated recursively presented group $G$ can be uniformly embedded in a finitely presented group $H$ with $\mathrm{TorOrd}(G)=\mathrm{TorOrd}(H)$ (used without proof in Chiodo, 2011, §6, Theorem 6.10, citing J. Rotman, *An introduction to the theory of groups*, Springer, 1995, Theorem 12.18).
- Prove that, for every $n \in \mathbb{N}$, the presentation $P_n=\langle x_0,x_1,\ldots \mid x_i^{p_i}=e\ (i\ge 0),\ x_j=e\ (j\in W_n)\rangle$, where $p_i$ is the $i$-th prime and $e$ is the identity, has recursively enumerable generator and relator sets and satisfies $\mathrm{TorOrd}(\overline{P_n})=\{p_j\mid j\notin W_n\}$ (Chiodo, 2011, §6, proof of Lemma 6.11).
- Prove that the successive uniform embeddings of $\overline{P_n}$ into a two-generator recursively presented group and then into a finitely presented group produce $Q_n$ with $\mathrm{TorOrd}(\overline{Q_n})=\mathrm{TorOrd}(\overline{P_n})$ (Chiodo, 2011, §6, proof of Lemma 6.11).
- Prove that $p_j\in\mathrm{TorOrd}(\overline{Q_n})$ if and only if $j\notin W_n$ (Chiodo, 2011, §6, proof of Lemma 6.11).

## Sources

- M. Chiodo, "Finding non-trivial elements and splittings in groups", Journal of Algebra 331 (2011), no. 1, 271–284, https://doi.org/10.1016/j.jalgebra.2010.12.013; arXiv:1002.2786v3 (Lemma 6.11 and its proof).
