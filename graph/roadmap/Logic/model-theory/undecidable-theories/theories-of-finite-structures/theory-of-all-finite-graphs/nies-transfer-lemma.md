# Transfer of hereditary undecidability along Σₖ-elementary definability

Let $L_0$ and $L_1$ be finite relational languages with $L_0$ containing equality (and $L_1$ with or without equality), let $\mathbf{C}$ be a class of nonempty $L_0$-structures and $\mathbf{D}$ a class of nonempty $L_1$-structures, and let $r \geq 2$ and $k \geq 1$. Assume Gödel numberings of $L_0$-sentences and $L_1$-sentences computable in both directions (making syntactic formula translation computable on codes). In Nies's sense of [hereditarily undecidable](../../hereditarily-undecidable.md) fragments ([hereditarily undecidable theories](../interpretability-and-hereditary-undecidability.md)):

1. if $\mathbf{C}$ is [$\Sigma_k$-elementarily definable](sigma-k-elementary-definability.md) (without parameters) in $\mathbf{D}$ and $\Sigma_r\text{-}\mathrm{Th}(\mathbf{C})$ is hereditarily undecidable, then $\Sigma_{r+k-1}\text{-}\mathrm{Th}(\mathbf{D})$ is hereditarily undecidable;
2. if $\mathbf{C}$ is [$\Sigma_k$-elementarily definable with parameters](sigma-k-elementary-definability.md) in $\mathbf{D}$ and $\Pi_{r+1}\text{-}\mathrm{Th}(\mathbf{C})$ is hereditarily undecidable, then $\Pi_{r+k}\text{-}\mathrm{Th}(\mathbf{D})$ is hereditarily undecidable.

## Remarks

The source's claims beyond the statement above. This is Nies's Transfer Lemma 3.1 (pp. 16–17). Given a $\Sigma_k$-scheme $s$ with correctness formula $\alpha(\bar{\mathbf{p}})$, the proof translates each prenex $L_0$-sentence $\varphi$ into $\tilde{\varphi}(\bar{\mathbf{p}})$ by relativizing quantifiers to $\varphi_U$ and replacing positive and negated atoms by $\varphi_R, \varphi_{\neg R}$ (if the innermost quantifier is existential) or by $\neg\varphi_{\neg R}, \neg\varphi_R$ (if universal), and sets $F(\varphi) = (\forall \bar{\mathbf{p}})[\alpha(\bar{\mathbf{p}}) \to \tilde{\varphi}(\bar{\mathbf{p}})]$ (or $\alpha \to \tilde{\varphi}$ without parameters), obtaining equation (4) (p. 17): $\varphi \in L_0\text{-Valid} \Rightarrow F(\varphi) \in L_1\text{-Valid}$ and $\varphi \notin \mathrm{Th}(\mathbf{C}) \Rightarrow F(\varphi) \notin \mathrm{Th}(\mathbf{D})$. On pp. 17–18, Nies adds Transfer Lemma without Equality 3.2 for $L_0$ without equality. The source leaves the Gödel numberings implicit; the page states them explicitly.

## Depends on

- [Σₖ-schemes and Σₖ-elementary definability](sigma-k-elementary-definability.md)
- [Hereditarily undecidable theories of classes of structures](../interpretability-and-hereditary-undecidability.md)
- [Hereditarily Undecidable](../../hereditarily-undecidable.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Map](../../map.md)
- [Hereditary iff inseparable](../../hereditary-iff-inseparable.md)

## Sources

- A. Nies, "Undecidable fragments of elementary theories", *Algebra Universalis* 35(1):8–33, 1996, doi:10.1007/BF01190967; read in the author's open-access copy at <https://www.cs.auckland.ac.nz/~nies/papers/Fragments.pdf> (carrying the journal pagination): Section 1, pp. 10–11; Section 3, Transfer Lemma 3.1 and its proof, pp. 16–17 (including equation (4)).
