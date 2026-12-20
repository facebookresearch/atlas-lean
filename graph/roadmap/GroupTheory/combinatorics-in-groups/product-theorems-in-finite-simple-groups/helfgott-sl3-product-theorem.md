# Helfgott's product theorem in $\mathrm{SL}_3(\mathbb{F}_p)$

For every $\delta \in (0, 1)$, there exist $\varepsilon(\delta) > 0$ and $c(\delta) > 0$ such that every generating subset $A \subseteq \mathrm{SL}_3(\mathbb{F}_p)$ with $|A| < |\mathrm{SL}_3(\mathbb{F}_p)|^{1 - \delta}$ grows polynomially: $|A \cdot A \cdot A| \ge c |A|^{1 + \varepsilon}$.

For every real $\delta \in (0, 1)$, there exist constants $\varepsilon = \varepsilon(\delta) > 0$ and $c = c(\delta) > 0$ depending only on $\delta$ such that for every prime $p$ and every generating subset $A \subseteq \mathrm{SL}_3(\mathbb{F}_p)$ satisfying

$$|A| < |\mathrm{SL}_3(\mathbb{F}_p)|^{1 - \delta},$$

the threefold product set $A \cdot A \cdot A = \{a_1 a_2 a_3 : a_i \in A\}$ satisfies

$$|A \cdot A \cdot A| \ge c |A|^{1 + \varepsilon}.$$

Extending the $\mathrm{SL}_2(\mathbb{F}_p)$ product theorem to rank $2$, Helfgott's proof introduces dimensional estimates for intersections of $A^k$ with maximal tori and Borel/parabolic subgroups, conjugacy-class lower bounds via escape from subvarieties, and growth in solvable subgroups.

## Depends on

None.

## Proof depends on

- [Escape from proper algebraic subvarieties in algebraic groups](escape-from-subvarieties-lemma.md)
- [Tao's non-commutative tripling-to-approximate-subgroup theorem](tao-noncommutative-tripling-approximate-subgroup.md)
- [Helfgott's product theorem in $\mathrm{SL}_2(\mathbb{F}_p)$](../../../GraphTheory/algebraic-graph-theory/bourgain-gamburd-spectral-expansion/helfgott-sl2-product-theorem.md)

## Expansion

- Prove that $|A|\le|\mathrm{SL}_3(\mathbb F_p)|^{1-\delta}$ implies $|A|<p^{8-\delta}$ (Helfgott, 2011, proof of the Main Theorem, §10.1, p. 845).
- Prove that, for every $\eta>0$, a generating set $A\subseteq\mathrm{SL}_3(\mathbb F_p)$ with $|A|\le p^{4-\eta}$ or $p^{4+\eta}\le|A|\le p^{8-\eta}$ satisfies $|A\cdot A\cdot A|\ge c|A|^{1+\varepsilon}$ with $c,\varepsilon>0$ depending only on $\eta$ (Helfgott, 2011, Proposition 6.3, p. 816).
- Prove that, for every $\eta>0$, a generating set $A\subseteq\mathrm{SL}_3(\mathbb F_p)$ with $p^{3.2+\eta}\le|A|\le p^{8-\eta}$ satisfies $|A\cdot A\cdot A|\ge c|A|^{1+\varepsilon}$ with $c,\varepsilon>0$ depending only on $\eta$ (Helfgott, 2011, Proposition 9.6, p. 844).

Decompose Helfgott's $\mathrm{SL}_3(\mathbb{F}_p)$ theorem into: (1) escape from proper subvarieties and construction of regular semisimple elements in $A^k$, (2) upper and lower bounds on intersections $|A^k \cap T|$ with maximal tori $T$ and on the number of conjugacy classes meeting $A^k$ (the $\mathrm{SL}_3$ precursor to Larsen–Pink dimensional estimates), (3) growth in proper parabolic and Borel subgroups using sum-product estimates in $(\mathbb{F}_p)^n$ and the $\mathrm{SL}_2(\mathbb{F}_p)$ product theorem, and (4) pivot/orbit arguments assembling polynomial tripling growth for all scales $|A| < |\mathrm{SL}_3(\mathbb{F}_p)|^{1 - \delta}$.

## Sources

- H. A. Helfgott, *Growth in $\mathrm{SL}_3(\mathbb{Z}/p\mathbb{Z})$*, J. Eur. Math. Soc. 13(3) (2011), 761–851, Main Theorem (Section 1.2), [DOI: 10.4171/jems/267](https://doi.org/10.4171/jems/267).
