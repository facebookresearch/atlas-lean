# Derivability using the associative law is truth in all semigroups

Let $k, m \in \mathbb{N}$, let $T_k$ be as on [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md), and let $p_0, \dots, p_m, q_0, \dots, q_m, r, s \in T_k$. Then $r \approx s$ is derivable from $p_0 \approx q_0, \dots, p_m \approx q_m$ using the associative law if and only if the following holds: for every semigroup $(S, ;)$ and every assignment $h$ of elements of $S$ to the variables $v_0, \dots, v_k$ such that $h(p_i) = h(q_i)$ for every $i \le m$, also $h(r) = h(s)$.

Here a semigroup is a set with an associative binary operation, as on [Semigroup presentations and the word problem](../../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md), and $h(u) \in S$ is the value of a term $u \in T_k$ under $h$, with the symbol $;$ read as the operation of $S$.

## Remarks

The source's claims beyond the statement above. Maddux states the equivalence as that of his conditions (W0), derivability using the associative law, and (W1), truth of $r \approx s$ under every assignment into a semigroup that satisfies the given equations, and he describes the word problem for semigroups as the task of finding an algorithm that decides (W0) for given terms (Maddux, p. 312). The page writes $T_k$ for his $T_n$.

## Depends on

- [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md)
- [Semigroup presentations and the word problem](../../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)

## Proof depends on

- [Holds In iff forall hom](../../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/holds-in-iff-forall-hom.md)
- [Mk eq mk iff](../../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/mk-eq-mk-iff.md)
- [Birkhoff's completeness theorem for equational logic](../../../../first-order-logic/equational-logic/birkhoff-s-completeness-theorem.md)

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: p. 312 (the conditions (W0) and (W1)).
