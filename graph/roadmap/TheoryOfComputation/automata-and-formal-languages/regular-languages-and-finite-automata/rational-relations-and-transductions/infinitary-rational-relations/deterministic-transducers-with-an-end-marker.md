# Deterministic binary transducer with an end marker

Let $\Sigma_1$ and $\Sigma_2$ be finite alphabets and $\#$ a letter in neither of them. A **deterministic
binary transducer with end marker** over $\Sigma_1, \Sigma_2$ consists of a finite set $Q = Q_1 \sqcup Q_2$ of
states, an initial state $q_0 \in Q$, a set $F \subseteq Q$ of accepting states, and a partial function

$$
\delta \colon \bigl(Q_1 \times (\Sigma_1 \cup \{\#, \varepsilon\})\bigr) \cup \bigl(Q_2 \times (\Sigma_2 \cup \{\#, \varepsilon\})\bigr) \to Q
$$

such that if $\delta(q, \varepsilon)$ is defined, then $\delta(q, a)$ is undefined for every letter $a$. A state in $Q_j$
reads only the $j$-th component.

A run is a finite sequence of transitions, each starting in the state where the previous one ends. Its label
is the pair of words formed by the letters that the run takes from each component. The transducer $\mathcal{A}$ **accepts**
$(u, v) \in \Sigma_1^* \times \Sigma_2^*$ if there is a run from $q_0$ to a state of $F$ with label $(u\#, v\#)$. The
relation it defines is the set $R(\mathcal{A}) \subseteq \Sigma_1^* \times \Sigma_2^*$ of the pairs it accepts.

## Expansion

A good expansion first checks the definition against the source below: the partition of the states, the
condition on $\varepsilon$-transitions and the use of the end marker. It then states that $R(\mathcal{A})$ is a rational
relation.

## Depends on

- [Rational relations and transducers](../part-01/rational-relations-and-transducers.md)

## Sources

- C. Löding and C. Spinrath, "Decision Problems for Subclasses of Rational Relations over Finite and Infinite
  Words", *Discrete Mathematics & Theoretical Computer Science* 21(3), 2019, Article 4,
  doi:[10.23638/DMTCS-21-3-4](https://doi.org/10.23638/DMTCS-21-3-4), Section 2, in the numbering of
  arXiv:1803.06140v5 (not read; unverified).
