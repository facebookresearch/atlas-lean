# Subset-blocking tableau for ALC with a general TBox

Given an ALC concept $C_0$ and a finite general TBox $T$, put $C_0$ and the [global concept](alc-tbox-single-global-concept.md) $\widehat C_T$ in negation normal form, with $\top$ and $\bot$ read as in the [ordinary ALC tableau](../alc-tableau-algorithm.md). Start the tableau with the single ABox $\{C_0(x_0)\}$. Enumerate individual names starting with $x_0$, and whenever a rule creates a name use the first name of the enumeration that does not occur in the current ABox, so that it comes after every name already used. For each branch ABox $\mathcal A$, write $L_{\mathcal A}(x)=\{D\mid D(x)\in\mathcal A\}$.

Use the ordinary ALC rules for conjunction, disjunction and universal restriction. Add a rule that puts $\widehat C_T(x)$ into $\mathcal A$ for each name $x$ occurring there, if it is not already present. Use the ordinary existential rule with one further condition: it may not generate a successor at a name $x$ if some earlier name $y$ in $\mathcal A$ satisfies $L_{\mathcal A}(x)\subseteq L_{\mathcal A}(y)$. In that case $y$ *blocks* $x$. Blocking suppresses only successor generation; it is tested on the current ABox, so an added assertion can break a block. Existing explicit successors still receive the ordinary universal rule.

Keep both alternatives of disjunction and stop on a branch when it has a clash or no rule applies. The procedure accepts exactly when there is a clash-free branch to which no rule applies. This page specifies the subset-blocking search, not an optimal exponential-time implementation.

## Depends on

- [Concept](../../alc-description-logic/concept.md)
- [TBox](../../alc-description-logic/tbox.md)
- [ABox](../../alc-description-logic/abox.md)
- [Tableau algorithm for ALC](../alc-tableau-algorithm.md)
- [A single global concept for an ALC TBox](alc-tbox-single-global-concept.md)

## Proof depends on

None.

## Sources

- F. Baader and U. Sattler, “An overview of tableau algorithms for description logics”, *Studia Logica* 69(1):5–40, 2001, <https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf>, §3, Figure 1 and Definition 3 (pp. 7–8), and §5.2 (pp. 17–19 in the linked copy), the global assertion rule, ordered subset blocking and dynamic blocking.
- F. Baader, M. Buchheit and B. Hollunder, “Cardinality Restrictions on Concepts”, *Artificial Intelligence* 88(1–2):195–213, 1996, <https://lat.inf.tu-dresden.de/research/papers/1996/BaaderBuchheit%2B-AIJ-1996.pdf>, §4, Definition 4.1 and Figure 2 (pp. 11–12 in the linked author copy), for the name order and choosing fresh names after the names already used. The extra cardinality rules in that paper are not used here.
