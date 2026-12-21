# Grammar universality is equivalent to joint embedding for the Horn encoding

Let $G=(N,\Sigma,P,S)$ be a context-free grammar with no empty right-hand sides and with the production $A\to A$ for each $A\in N$. Let $\tau_1(G),\Phi_1(G)$ be its grammar signature and sentence, and let $\tau_2(\Sigma),\Phi_2(\Sigma)$ be the auxiliary signature and sentence for its terminal alphabet. Identify the shared symbols $I,T$ and $R_a$ for $a\in\Sigma$, and keep all other symbols distinct. Set $\tau_G=\tau_1(G)\cup\tau_2(\Sigma)$ and regard $\Phi_G=\Phi_1(G)\land\Phi_2(\Sigma)$ as a sentence over $\tau_G$.

The map $G\mapsto(\tau_G,\Phi_G)$ is computable from finite lists of the grammar symbols and productions. For every such grammar $G$,

$$
\text{The finite models of }\Phi_G\text{ over }\tau_G\text{ have the joint embedding property}
\quad\Longleftrightarrow\quad L(G)=\Sigma^+,
$$

where $\Sigma^+$ consists only of words of positive length.

## Depends on

- [Grammar rewriting as Horn path entailment](grammar-rewriting-as-horn-path-entailment.md)
- [Terminal-walk obstructions for the auxiliary Horn sentence](terminal-walk-horn-obstructions.md)
- [Joint embedding property](joint-embedding-property.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Horn entailment criterion for joint embedding](horn-joint-embedding-entailment-criterion.md)

## Sources

- Manuel Bodirsky, Jakub Rydval, and André Schrottenloher, "Universal Horn Sentences and the Joint Embedding Property", <https://arxiv.org/html/2104.11123v6>, Section 4, Theorem 3, Claim 3 and the final paragraph establishing the effective reduction.
