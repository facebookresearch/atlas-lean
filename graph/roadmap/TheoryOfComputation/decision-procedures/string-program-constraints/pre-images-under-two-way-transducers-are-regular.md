# Pre-images of regular languages under two-way transducers are regular

For a two-way finite transducer and a finite automaton over the same alphabet, the inputs that the transducer can transform into a word accepted by the automaton form a regular language, and a finite automaton for it can be computed from the two.

Let $\Sigma$ be a finite alphabet, $T$ a [two-way finite transducer](two-way-finite-transducers.md) over $\Sigma$ with transduction $\mathcal{T}(T) \subseteq \Sigma^* \times \Sigma^*$, and $A = (Q', q_0', F', \delta')$ a nondeterministic one-way finite automaton over $\Sigma$, with $\delta' \subseteq Q' \times \Sigma \times Q'$, whose language $L(A)$ is the set of words that label a path of transitions from $q_0'$ to a state of $F'$. The *pre-image* of $L(A)$ under $T$ is

$$
\mathrm{Pre}_{\mathcal{T}(T)}(L(A)) = \{w \in \Sigma^* : (w, w') \in \mathcal{T}(T) \text{ for some } w' \in L(A)\},
$$

the set of inputs on which some accepting run of $T$ has an output accepted by $A$. It is a regular language, and a nondeterministic one-way finite automaton recognising it can be computed from $T$ and $A$.

## Depends on

- [Two-way finite transducers](two-way-finite-transducers.md)

## Proof depends on

- [Two-way automata with end-markers convert to one-way automata](../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/two-way-automata-with-end-markers-to-one-way-automata.md)

## Remarks

The source's claims beyond the statement above. "That the pre-image of an 2FT $T$ under a regular language defined by an FA $A$ is effectively regular is folklore." and "From Proposition 4.2, an equivalent FA can be built from $A'$ in exponential time." (proof of Proposition 4.6, where $A'$ is the two-way automaton built there from $T$ and $A$.)

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 3 (the definition of $\mathrm{Pre}_{R_f}(L)$ before the condition RegInvRel), Definition 4.3, and the proof of Proposition 4.6 (the two-way finite transducer case, with Proposition 4.2).
