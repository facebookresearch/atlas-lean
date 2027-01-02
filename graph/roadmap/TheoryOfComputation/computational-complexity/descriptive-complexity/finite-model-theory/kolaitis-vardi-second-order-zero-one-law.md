# Kolaitis–Vardi zero-one law for Bernays–Schönfinkel Σ¹₁

Existential second-order sentences whose first-order part lies in the Bernays–Schönfinkel class have asymptotic probability 0 or 1 under the uniform distribution on finite structures, and deciding whether the limit is 1 is NEXPTIME-complete for bounded vocabularies and in 2NEXPTIME in general.

**Theorem (Kolaitis and Vardi, 1987 and 1990).** Let $\sigma$ be a finite relational vocabulary of relation symbols of positive arity, with uniform labelled finite structures as in the first-order zero-one law. Consider existential second-order sentences $\Phi = \exists S_1 \cdots \exists S_l \, \psi$ in which $\psi$ is a first-order sentence of the prefix class $\exists^* \forall^*$ (Bernays–Schönfinkel class) over $\sigma \cup \{S_1, \dots, S_l\}$, the $S_j$ also of positive arity. For every such $\Phi$, the fraction $\mu_n(\Phi)$ of $\sigma$-structures with universe $\{1, \dots, n\}$ that satisfy $\Phi$ converges to $0$ or $1$ (Kolaitis and Vardi, 1987). Moreover, deciding whether $\lim_{n \to \infty} \mu_n(\Phi) = 1$ is $\mathrm{NEXPTIME}$-complete for bounded vocabularies (where the input vocabulary $\sigma$ and quantified second-order symbols have bounded size and arity), and is decidable in $\mathrm{2NEXPTIME}$ when the vocabulary is unrestricted as part of the input (Kolaitis and Vardi, 1990).

## Expansion

Kolaitis and Vardi show that $\mu(\Phi) = 1$ if and only if $\Phi$ holds in the countable random $\sigma$-structure $\mathfrak R$, and reduce truth of $\Phi$ in $\mathfrak R$ to a finite canonical-witness test. With $m$ leading existential first-order variables and $k$ universal variables, $\Phi$ holds in $\mathfrak R$ if and only if there are a finite base structure with elements $c_1, \dots, c_m$, chosen as witnesses for the leading variables, and *canonical* interpretations of the second-order relations $S_1, \dots, S_l$ on it such that the quantifier-free part of $\psi$ is true for every choice of the universal variables in the base structure. The base structure has to be *$k$-rich*, that is, it realizes every ordered quantifier-free $\sigma$-type of $k$ elements over $c_1, \dots, c_m$. Canonical interpretations always exist, for example the empty relations, so the condition on the quantifier-free part is what has to be tested; for $\exists S\, \forall x\, (S(x) \wedge \neg S(x))$ no interpretation passes the test. *Canonical* means that membership of any tuple in each $S_j$ depends solely on its ordered quantifier-free $\sigma$-type over the elements $c_1, \dots, c_m$ (so the interpretation transfers uniformly via the extension axioms to all of $\mathfrak R$, whereas an arbitrary non-canonical interpretation on a small substructure would not extend: e.g. $\forall x\,\forall y\, R(x, y)$ holds on a one-element reflexive substructure yet fails in $\mathfrak R$). Guessing the finite $k$-rich base structure together with the canonical truth table of $S_1, \dots, S_l$ over ordered atomic types yields the $\mathrm{NEXPTIME}$ upper bound for bounded vocabularies and the $\mathrm{2NEXPTIME}$ upper bound for unrestricted vocabularies (with matching $\mathrm{NEXPTIME}$-hardness for bounded vocabularies proved by tiling reductions in Kolaitis and Vardi, 1990).

Key unstated prerequisites needed before this node is ready for formalization:

- The countable random $\sigma$-structure $\mathfrak R$ and its finite extension axioms
- Canonical second-order interpretations determined by ordered atomic base-types over leading existential witnesses and $k$-rich structures
- Nondeterministic exponential-time witness guessing and tiling lower bounds for bounded vocabularies

## Depends on

- [Zero-one law for first-order logic](../../../../Logic/model-theory/zero-one-law-for-first-order-logic/zero-one-law.md)

## Proof depends on

- [Zero-one law for first-order logic](../../../../Logic/model-theory/zero-one-law-for-first-order-logic/zero-one-law.md)

## Sources

- Ph. G. Kolaitis and M. Y. Vardi, "The decision problem for the probabilities of higher-order properties", in *Proceedings of the 19th Annual ACM Symposium on Theory of Computing* (1987), 425–435, [doi:10.1145/28395.28441](https://doi.org/10.1145/28395.28441) (the 0–1 law for the Bernays–Schönfinkel fragment).
- Ph. G. Kolaitis and M. Y. Vardi, "0–1 laws and decision problems for fragments of second-order logic", Information and Computation 87(1–2) (1990), 302–338, [doi:10.1016/0890-5401(90)90065-P](https://doi.org/10.1016/0890-5401%2890%2990065-P) (canonical structures and the complexity of deciding the limit).
