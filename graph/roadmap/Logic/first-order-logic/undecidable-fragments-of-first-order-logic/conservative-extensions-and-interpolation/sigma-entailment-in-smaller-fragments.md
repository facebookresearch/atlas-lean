# Σ-entailment passes to smaller fragments and signatures

Let $F$ and $F_0$ be fragments of first-order logic such that every $F_0$-sentence is an $F$-sentence, let $\Sigma_0 \subseteq \Sigma$ be signatures, and let $\varphi_1$ and $\varphi_2$ be $F_0$-sentences. The [notions](conservative-extensions-and-sigma-entailment.md) below are taken for the fragment named.

1. If $\varphi_1$ $\Sigma$-entails $\varphi_2$ for $F$, then $\varphi_1$ $\Sigma_0$-entails $\varphi_2$ for $F_0$. The same holds with $\Sigma$-inseparability, and with strong $\Sigma$-entailment, in place of $\Sigma$-entailment.
2. If $\varphi_1 \wedge \varphi_2$ is an $F_0$-sentence and a conservative extension of $\varphi_1$ for $F$, then it is a conservative extension of $\varphi_1$ for $F_0$.
3. If $\varphi_1$ strongly $\Sigma$-entails $\varphi_2$ for $F$, then $\varphi_1$ $\Sigma$-entails $\varphi_2$ for $F$.

So a sentence of $F_0$ over $\mathrm{sig}(\varphi_1)$ that follows from $\varphi_1 \wedge \varphi_2$ but not from $\varphi_1$ refutes conservativity for every fragment that contains $F_0$.

## Depends on

- [Conservative extensions and Σ-entailment in fragments of first-order logic](conservative-extensions-and-sigma-entailment.md)

## Proof depends on

None. Each part is an instance of the quantifier over witness sentences or over signatures in the definitions.

## Expansion

Compare the statement with the remarks on the choice of the fragment and on strong Σ-entailment in the paper cited below.

## Sources

- Jean Christoph Jung, Carsten Lutz, Mauricio Martel, Thomas Schneider and Frank Wolter, *Conservative extensions in guarded and two-variable fragments*, in 44th International Colloquium on Automata, Languages, and Programming (ICALP 2017), LIPIcs 80, 108:1–108:14, 2017, doi:[10.4230/LIPIcs.ICALP.2017.108](https://doi.org/10.4230/LIPIcs.ICALP.2017.108). In the numbering of the long version arXiv:1705.10115v1: Definition 1 and the definition of strong $\Sigma$-entailment, Section 2, p. 4, for the notions.
- The statement in this form is derived here.
