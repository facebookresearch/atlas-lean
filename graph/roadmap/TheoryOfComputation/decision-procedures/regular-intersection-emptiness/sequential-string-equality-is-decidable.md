# Regular intersection emptiness of sequential string equality is decidable

The regular intersection emptiness problem of sequential string equality modulo padding is decidable, over an alphabet of any size.

For a deterministic automaton $A = (Q, \Sigma \cup \{\epsilon, \diamond\}, \delta, q_0, F)$ accepting the regular set of instances, and for states $q, q'$ and a final state $q_f$, let $S_{q_0, q}$ be the words over $\Sigma \cup \{\epsilon\}$ that lead from $q_0$ to $q$ and from which $\diamond$ can be read, and let $T_{q', q_f}$ be those that lead from $q'$ to $q_f$ and can be reached by reading $\diamond$. Each is regular, and so is its image under the erasing homomorphism $h$. The automaton accepts a positive instance exactly when there are states $q, q', q_f$ with $\delta(q, \diamond) = q'$ and a word $v \in h(S_{q_0, q}) \cap h(T_{q', q_f})$; regular languages are closed under intersection and their emptiness is decidable, so the finitely many combinations of states can be tested.

Decidability for an alphabet of any size gives it for a unary alphabet as well.

## Depends on

- [Sequential string equality modulo padding](sequential-string-equality-modulo-padding.md)
- [The regular intersection emptiness problem](the-regular-intersection-emptiness-problem.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Homomorphic images of regular languages over finite alphabets are regular](../../automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-and-constructions/closure-properties-of-regular-languages/hom-image.md)
- [Emptiness of DFAs is decidable](../decision-procedures-for-finite-automata/tm2-decidable-language-eq-zero.md)

## Sources

- Petra Wolf, "From decidability to undecidability by considering regular sets of instances", *Theoretical Computer Science* 899, 2022, pp. 25–38, doi:[10.1016/j.tcs.2021.11.006](https://doi.org/10.1016/j.tcs.2021.11.006); read in arXiv:1906.08027v2 ([arXiv](https://arxiv.org/abs/1906.08027v2)), whose numbering is used (separate counters for definitions, theorems and corollaries): Theorem 6 and its proof, and the remark after it on the unary case.
