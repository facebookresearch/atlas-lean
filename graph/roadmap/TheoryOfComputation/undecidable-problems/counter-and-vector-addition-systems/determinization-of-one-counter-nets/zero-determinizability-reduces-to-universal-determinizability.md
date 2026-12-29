# 0-determinizability reduces to ∀-determinizability of one-counter nets

Putting a fresh first letter in front of a one-counter net, which from a positive counter may instead lead to a state that accepts everything, turns the question of 0-determinizability into one of ∀-determinizability.

**Lemma (Almagor and Yeshurun).** Let $\mathcal{A} = (\Sigma, Q, s_0, \delta, F)$ be a [one-counter net](determinization-notions-for-one-counter-nets.md), let $\#\notin\Sigma$ be a new letter and let $q_0, q_{\mathrm{all}}\notin Q$ be new states. Let $\mathcal{B}$ be the one-counter net over $\Sigma\cup\{\#\}$ with states $Q\cup\{q_0, q_{\mathrm{all}}\}$, initial state $q_0$, accepting states $F\cup\{q_{\mathrm{all}}\}$, and as transitions those of $\mathcal{A}$ together with $(q_0, \#, 0, s_0)$, $(q_0, \#, -1, q_{\mathrm{all}})$ and $(q_{\mathrm{all}}, \sigma, 0, q_{\mathrm{all}})$ for every $\sigma\in\Sigma\cup\{\#\}$. Then $\mathcal{A}$ is $0$-determinizable if and only if $\mathcal{B}$ is $\forall$-determinizable. Since $\mathcal{B}$ is computable from $\mathcal{A}$ under the input encoding of one-counter nets, this is a [many-one reduction](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) of $0$-determinizability to $\forall$-determinizability.

## Depends on

- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Sources

- S. Almagor and A. Yeshurun, *Determinization of one-counter nets*, in *33rd International Conference on Concurrency Theory (CONCUR 2022)*, LIPIcs 243, paper 18, 2022, doi:10.4230/LIPIcs.CONCUR.2022.18; read in its refereed version and in arXiv:2112.13716v1 (both CC BY 4.0): Theorem 8 with its proof and Figure 2 (Section 4.2, p. 7), with the numbering and page numbers of the arXiv version.
