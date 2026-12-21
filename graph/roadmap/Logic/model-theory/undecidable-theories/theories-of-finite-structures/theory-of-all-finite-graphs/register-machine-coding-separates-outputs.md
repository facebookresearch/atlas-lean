# Relational coding sentences separate output-0 and output-1 inputs

Let $M$ be a [3-register machine with input and output registers](three-register-machine-relational-coding.md), let $L$ be Nies's finite relational language with equality, and for each $k \in \mathbb{N}$ let $\varphi_k$ be the $\Sigma_2$-sentence of $L$ coding $M$ on input $k$ as defined on [relational coding of 3-register machine computations](three-register-machine-relational-coding.md). Let $\text{F-}L\text{-Structures}$ be the class of all finite nonempty $L$-structures, and let $L\text{-Valid}$ be the set of $L$-sentences holding in all nonempty $L$-structures. Under a Gödel numbering of $L$-sentences computable in both directions:

1. the map $k \mapsto \ulcorner \varphi_k \urcorner$ from $\mathbb{N}$ to sentence codes is computable;
2. if $M(k) = 0$, then $\varphi_k \in L\text{-Valid}$;
3. if $M(k) = 1$, then $\varphi_k$ fails in some finite nonempty $L$-structure, so $\varphi_k \notin \mathrm{Th}(\text{F-}L\text{-Structures})$.

Here a coding computable in both directions means that the code of each formula is computable from its syntax, the set of sentence codes is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and the syntactic operations forming $\gamma_k$ and $\varphi_k$ are computable on codes.

## Remarks

The source's claims beyond the statement above. Nies proves items 2 and 3 in Section 2 (pp. 12–15): when $M(k) = 0$, every $L$-structure satisfying $\gamma_k$ satisfies $\text{0-Stop}$ (pp. 12–14), and when $M(k) = 1$ the finite structure coding the halting computation satisfies $\gamma_k$ and refutes $\text{0-Stop}$ (p. 13). For item 2 Nies states (p. 14) that every $L$-structure satisfying $\gamma_k$ codes the actual computation of $M$ on input $k$ on its standard part; the page departs from that wording, which overstates what $\gamma_k$ forces after a halt: stepwise correctness (clause 5 of the coding) places no condition on the step after a configuration in the halting state, so a later standard time point can carry an arbitrary configuration. As noted on [relational coding of 3-register machine computations](three-register-machine-relational-coding.md), item 2 uses the $\Sigma_1$ state-chain conjunct in $\gamma_k$ so that stepwise correctness cannot hold vacuously when $f_{\mathrm{State}}$ is empty. Nies leaves the Gödel numbering and the computability of $k \mapsto \ulcorner \varphi_k \urcorner$ implicit when invoking recursion-theoretic fact (2) (p. 13); the page states them explicitly.

## Depends on

- [Relational coding of 3-register machine computations](three-register-machine-relational-coding.md)
- [Hereditarily undecidable theories of classes of structures](../interpretability-and-hereditary-undecidability.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf> (carrying the journal pagination): Section 2, proof of Theorem 2.1, pp. 12–15.
