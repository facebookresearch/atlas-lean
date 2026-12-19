# Tinelli–Zarba shiny theories and finite-domain combination

A smooth, stably-finite single-sorted theory $T_2$ with a computable minimal-model cardinality function $\mathrm{mincard}_{T_2}$ is shiny, and combines with any signature-disjoint theory $T_1$ by enforcing a domain-cardinality lower bound on $T_1$-models.

A single-sorted $\Sigma$-theory $T$ is *stably finite* (Tinelli–Zarba 2005, Definition 2) if every quantifier-free $\Sigma$-formula that is $T$-satisfiable has a finite $T$-interpretation satisfying it. For a stably finite theory $T$ and a $T$-satisfiable finite set of literals $\Gamma$, define $\mathrm{mincard}_T(\Gamma) := \min \{|A| : \mathcal{A} \models T,\ \mathcal{A} \models \Gamma\} \in \mathbb{N}_{\ge 1}$.

**Definition and Theorem (Tinelli–Zarba).** A single-sorted $\Sigma_2$-theory $T_2$ is *shiny* (Tinelli–Zarba 2005, Definition 6) if it is smooth, stably finite, and $\mathrm{mincard}_{T_2}$ is computable on $T_2$-satisfiable finite sets of literals. Let $T_1$ be any signature-disjoint $\Sigma_1$-theory (possibly non-stably-infinite) and let $T_2$ be a shiny $\Sigma_2$-theory. For purified finite conjunctions of literals $\Gamma_1$ and $\Gamma_2$ sharing variables $V$ (Tinelli–Zarba 2005, Section 5, Propositions 16–17 and Theorem 18):

$$
\Gamma_1 \cup \Gamma_2 \text{ is } (T_1 \cup T_2)\text{-satisfiable} \iff \exists \text{ arrangement } \delta_V\ \Bigl(\Gamma_2 \cup \delta_V \text{ is } T_2\text{-SAT} \;\wedge\; \Gamma_1 \cup \delta_V \text{ has a } T_1\text{-model of size } \ge \mathrm{mincard}_{T_2}(\Gamma_2 \cup \delta_V)\Bigr).
$$

## Depends on

- [Smooth and strongly finitely witnessable many-sorted theories](smooth-and-finitely-witnessable-theories.md)
- [Failure of Nelson–Oppen combination without stable infiniteness](nelson-oppen-failure-without-stable-infiniteness.md)

## Proof depends on

- [Smooth and strongly finitely witnessable many-sorted theories](smooth-and-finitely-witnessable-theories.md)
- [Arrangements of shared variables in theory combination](../../satisfiability-modulo-theories/arrangements-of-shared-variables-in-theory.md)

## Sources

- C. Tinelli and C. G. Zarba, "Combining nonstably infinite theories", *Journal of Automated Reasoning* 34(3):209–238, 2005, [doi:10.1007/s10817-005-5204-9](https://doi.org/10.1007/s10817-005-5204-9), author's copy [https://homepage.cs.uiowa.edu/~tinelli/papers/TinZar-JAR-05.pdf](https://homepage.cs.uiowa.edu/~tinelli/papers/TinZar-JAR-05.pdf) (Definition 2: stably finite theories; Definition 6: shiny theories; Section 5, Propositions 16–17 and Theorem 18: cardinality-constrained combination).
