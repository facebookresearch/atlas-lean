# Termination of queue machines is undecidable

A *queue machine* $M = (Q, A, \$, q_1, \delta_0, \delta_1, \delta_2)$ consists of a finite set $Q$ of states, a finite alphabet $A$ with a chosen letter $\$$, a starting state $q_1$ and partial functions $\delta_0 \colon Q \rightharpoonup Q \times A$, $\delta_1 \colon Q \times A \rightharpoonup Q \times A$ and $\delta_2 \colon Q \times A \times A \rightharpoonup Q \times A$ such that for all $q \in Q$ and $a, b \in A$ exactly one of $\delta_0(q)$, $\delta_1(q, a)$, $\delta_2(q, a, b)$ is defined. On configurations $(q, w) \in Q \times A^*$ it steps $(q, w) \to (q', wc)$ if $\delta_0(q) = (q', c)$; $(q, aw) \to (q', wc)$ if $\delta_0(q)$ is undefined and $\delta_1(q, a) = (q', c)$; and $(q, abw) \to (q', wc)$ if $\delta_0(q)$ and $\delta_1(q, a)$ are undefined and $\delta_2(q, a, b) = (q', c)$. It *terminates* if it reaches a configuration with no successor. It is undecidable whether a given queue machine terminates from the configuration $(q_1, \$)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Prove that termination from the initial configuration is undecidable for classical queue machines, which in each step remove exactly one letter and append a word (used without proof in Klin and Nachyła, 2014, arXiv:1408.1458v1, proof of Theorem 19, citing Kozen, *Automata and computability*, 1997).
- Prove that every classical queue machine can be simulated by a queue machine as above that terminates from $(q_1, \$)$ exactly when the classical machine terminates from its initial configuration (stated without proof in Klin and Nachyła, 2014, arXiv:1408.1458v1, proof of Theorem 19).

## Sources

- B. Klin and B. Nachyła, "Distributive laws and decidable properties of SOS specifications", EXPRESS/SOS 2014, *EPTCS* 160, 79–93, [doi:10.4204/EPTCS.160.8](https://doi.org/10.4204/EPTCS.160.8); read in arXiv:1408.1458v1, <https://arxiv.org/abs/1408.1458v1>: Section 4, Definition 18 and Theorem 19 with its proof.
- arXiv:1408.1458v1 (2014), read; published as B. Klin and B. Nachyła, *Distributive laws and decidable properties of SOS specifications*, EXPRESS/SOS 2014, EPTCS 160 (2014), 79–93. The step locators follow the arXiv version.
