# Modified Kleene inseparable sets

Fix the standard numbering $(\varphi_x)_{x \in \mathbb{N}}$ of the partial recursive functions underlying the [standard enumeration of the recursively enumerable sets](../../../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md), writing $x \cdot y$ for Kleene application $\varphi_x(y)$, and fix the [computable pairing bijection](../../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md) $\langle \cdot, \cdot \rangle : \mathbb{N} \times \mathbb{N} \to \mathbb{N}$. For each $i \in \{0, 1\}$, define the *modified Kleene set*

$$\mathsf{Km}_i := \{ \langle n, x \rangle \in \mathbb{N} \mid x \cdot \langle n, x \rangle \simeq i \},$$

where $x \cdot y \simeq i$ means that $\varphi_x(y)$ converges and equals $i$.

## Depends on

- [Standard enumeration of the recursively enumerable sets](../../../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)
- [The pairing function is computable](../../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 7, p. 556.
