# Modified Kleene sets diagonalize every recursive set

Let $\mathsf{Km}_0$ and $\mathsf{Km}_1$ be the [modified Kleene inseparable sets](kleene-modified-inseparable-sets.md), with pairing bijection $\langle \cdot, \cdot \rangle$. Let $\mathcal{W} \subseteq \mathbb{N}$ be a recursive set (i.e., [decidable by a multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)), given by a total-decider index $i$ (a code of a total computable $\{0, 1\}$-valued function deciding membership in $\mathcal{W}$), and let $\Theta : \mathbb{N} \to \{0, 1\}$ be its total computable characteristic function satisfying $\Theta(x) = 1$ if and only if $x \in \mathcal{W}$. An index $c \in \mathbb{N}$ of $\Theta$ in the standard numbering of partial recursive functions can be found effectively from $i$, and for every $n \in \mathbb{N}$,

$$\langle n, c \rangle \in \mathsf{Km}_0 \setminus \mathcal{W} \qquad \text{or} \qquad \langle n, c \rangle \in \mathsf{Km}_1 \cap \mathcal{W}.$$

The statement applies to every recursive set $\mathcal{W} \subseteq \mathbb{N}$, including the degenerate cases $\mathcal{W} = \varnothing$ and $\mathcal{W} = \mathbb{N}$.

## Depends on

- [Modified Kleene inseparable sets](kleene-modified-inseparable-sets.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Parametrized s-m-n theorem](../../../../../../TheoryOfComputation/computability/exists-computable-code.md)

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 7, Lemma 42 and its proof, p. 556.
