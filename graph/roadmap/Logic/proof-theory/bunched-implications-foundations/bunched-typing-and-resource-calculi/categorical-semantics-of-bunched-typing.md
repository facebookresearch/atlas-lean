# Categorical semantics of bunched typing

The equational theory of the simply typed bunched $\lambda$-calculus with $\beta\eta$-equalities is sound and complete with respect to *doubly closed categories*—cartesian closed categories equipped with an additional symmetric monoidal closed structure.

Let $\mathcal{C}$ be a doubly closed category with cartesian closed structure $(\times, 1, \Rightarrow)$ and symmetric monoidal closed structure $(\otimes, I, -\mkern-6mu\ast)$. Each type $A$ denotes an object $\llbracket A \rrbracket \in \mathcal{C}$, each bunch $\Gamma$ denotes an object $\llbracket \Gamma \rrbracket$ interpreting `;` by $\times$, `,` by $\otimes$, $\emptyset_a$ by $1$, and $\emptyset_m$ by $I$, and each typing derivation $\Gamma \vdash t : A$ denotes a morphism $\llbracket t \rrbracket : \llbracket \Gamma \rrbracket \to \llbracket A \rrbracket$. Then:

1. **Soundness**: if $\Gamma \vdash t =_{\beta\eta} u : A$ is provable in the bunched $\lambda$-calculus, then $\llbracket t \rrbracket = \llbracket u \rrbracket$ in every doubly closed category $\mathcal{C}$.
2. **Completeness**: if $\llbracket t \rrbracket = \llbracket u \rrbracket$ in every doubly closed category $\mathcal{C}$, then $\Gamma \vdash t =_{\beta\eta} u : A$.

Completeness is witnessed by constructing the syntactic classifying doubly closed category whose objects are bunched types and whose morphisms are $\beta\eta$-equivalence classes of well-typed terms.

## Depends on

- [Bunched lambda-calculus and typing](bunched-lambda-calculus-and-typing.md)
- [Categorical semantics of BI](../categorical-semantics-of-bi.md)

## Proof depends on

- [Bunched lambda-calculus and typing](bunched-lambda-calculus-and-typing.md)
- [Categorical semantics of BI](../categorical-semantics-of-bi.md)

## Sources

- D. J. Pym, *The Semantics and Proof Theory of the Logic of Bunched Implications*, Applied Logic Series Vol. 26, Kluwer Academic Publishers, 2002, [DOI 10.1007/978-94-017-0091-7](https://doi.org/10.1007/978-94-017-0091-7), Chapters 3 and 5.
