# Visible facts and common materializations for enriched ALCF abstractions

Let $\mathcal T$ be an [$\mathcal{ALCF}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) that [admits trivial models](tboxes-admitting-trivial-models.md). Let $\Sigma \subseteq \mathsf{sig}(\mathcal T)$ contain every role name of $\mathcal T$. Write $\mathcal T'$ for the $\Sigma$-abstraction of $\mathcal T$, $\mathcal U = \mathcal T^{\exists}$ for its auxiliary TBox and $\mathcal E = \mathcal T' \cup \mathcal U$ for its [enriched $\Sigma$-abstraction](enriched-abstractions.md).

Let $\mathcal D$ be a nonempty set of ABox assertions under the standard name assumption, allowing infinite sets as well as finite ABoxes. Its assertions may use any concept or role names, including the auxiliary names. Put $X = \mathsf{Ind}(\mathcal D)$, the set of individual names occurring in $\mathcal D$, and let $\mathcal D|_\Sigma$ consist of its assertions over $\Sigma$, possibly none. For an interpretation $\mathcal I$ whose domain contains $X$, let $F_\Sigma(\mathcal I)$ be the set of all assertions $A(a)$ and $r(a,b)$ true in $\mathcal I$ with concept name $A$ or role name $r$ in $\Sigma$ and individuals $a,b$ in $X$.

1. The sets $F_\Sigma(\mathcal I)$ realized by models $\mathcal I$ of $\mathcal E$ and $\mathcal D$ are exactly those realized by models of $\mathcal T$ whose domains contain $X$ and which satisfy every assertion of $\mathcal D|_\Sigma$.
2. Suppose in addition that $\mathcal T$ is $\Sigma$-extensional and $\mathcal D$ is consistent with $\mathcal E$. Some model $\mathcal M$ of $\mathcal E$ and $\mathcal D$ is a [materialization](materializable-tboxes.md) for both $\mathcal E$ and $\mathcal U$ on $\mathcal D$. That is, for every positive existential query $q(\vec x)$ and every tuple $\vec a$ from $X$ of the same length as $\vec x$, including the empty tuple for a Boolean query,

    $$
    \mathcal M \models q(\vec a) \quad\Longleftrightarrow\quad
    \mathcal E, \mathcal D \models q(\vec a) \quad\Longleftrightarrow\quad
    \mathcal U, \mathcal D \models q(\vec a).
    $$

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [TBoxes that admit trivial models](tboxes-admitting-trivial-models.md)
- [Σ-extensional TBoxes](sigma-extensional-tboxes.md)
- [Abstractions and enriched abstractions of TBoxes](enriched-abstractions.md)
- [Positive existential and conjunctive queries over concept and role names](positive-existential-and-conjunctive-queries.md)
- [Certain answers to a query over a TBox and an ABox](certain-answers-over-a-tbox-and-an-abox.md)
- [Materializations and materializable TBoxes](materializable-tboxes.md)

## Proof depends on

- [Compactness theorem for first-order logic](../../../../model-theory/compactness-theorem-for-first-order-logic.md)

## Expansion

The remaining prerequisites are preservation of positive existential queries under homomorphisms of interpretations and the first-order translation of $\mathcal{ALCF}$ with standard names.

## Sources

The result is derived here. For definitions and conventions only, the linked pages credit [C. Lutz and F. Wolter, *The data complexity of description logic ontologies*, Logical Methods in Computer Science 13(4), Paper 7, 2017 (Section 2, pp. 5–7; Section 3, pp. 10–11 and 15; Section 6, pp. 31 and 33) (not read; unverified)][lutzwolter2017dlcomplexity].

[lutzwolter2017dlcomplexity]: https://arxiv.org/abs/1611.02453v3
