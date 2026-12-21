# Definable closure as an elementary substructure and prime model in o-minimal structures

1. **Definable closure is an elementary substructure via definable Skolem functions.** Let $\mathcal{L}$ be a first-order language expanding $\{+, -, 0, 1, <\}$, and let $\mathcal{M}$ be an o-minimal $\mathcal{L}$-structure whose $\{+, -, 0, <\}$-reduct is a divisible ordered abelian group with $0 < 1$. Then for every subset $A \subseteq M$, the definable closure $\operatorname{dcl}(A; \mathcal{M})$ (the set of all values $f(\bar{a})$ of $0$-definable functions $f : M^n \to M$ at tuples $\bar{a} \in A^n$ when $A \ne \emptyset$, or $0$-definable constants when $A = \emptyset$) is the domain of an elementary substructure of $\mathcal{M}$:

    $$
    \operatorname{dcl}(A; \mathcal{M}) \preceq \mathcal{M}.
    $$

2. **Unique prime model over the empty set.** Let $\mathcal{M} = (M, +, -, 0, c, <, \dots)$ be an o-minimal expansion of an ordered abelian group with a distinguished constant symbol $c$ interpreted by a nonzero element $c \ne 0$. Then $\operatorname{dcl}(\emptyset; \mathcal{M})$ is the domain of the unique prime model of $\operatorname{Th}(\mathcal{M})$ (up to isomorphism). In particular, for every o-minimal $\mathrm{EXP}$-field $(K, \exp)$, the substructure $(\operatorname{dcl}(\emptyset; (K, \exp)), \exp)$ is the unique prime model of $\operatorname{Th}(K, \exp)$.

## Depends on

- [Ordered exponential fields, EXP-fields and the real exponential field](ordered-exponential-fields-and-exp-fields.md)
- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](o-minimal-definably-complete-and-baire-structures.md)

## Proof depends on

- Tarski–Vaught test for elementary substructures (Krapp 2019, Doctoral Thesis, Appendix A.2, Proposition A.2.11, p. 222): applied to explicit $0$-definable Skolem functions selecting a point from each nonempty definable subset of $M$, which by o-minimality is a finite union of points and open intervals (Krapp 2019, Lemma 4.39, pp. 66–67)
- Existence and uniqueness of prime models for complete o-minimal theories (Krapp 2019, Doctoral Thesis, §4.5, p. 85, citing Pillay and Steinhorn 1986, Theorem 5.1 (not read; unverified))

## Remarks

Every o-minimal ordered group is a divisible ordered abelian group (Krapp 2019, Doctoral Thesis, §4.3, p. 75, citing van den Dries 1998, Chapter 1, Proposition 4.2 (not read; unverified)), so the divisibility hypothesis of part (1) is satisfied automatically in part (2) with $|c|$ in place of $1$.

## Sources

- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §4.1.5, Lemma 4.39, pp. 66–67; §4.5, Proposition 4.75 and Corollary 4.76, pp. 85–86; Appendix A.2, Definition A.2.6, p. 221, and Proposition A.2.11, p. 222.
- L. S. Krapp, "Embedding the prime model of real exponentiation into o-minimal exponential fields", *Bulletin of the London Mathematical Society* 56(3) (2024), 907–913, doi:10.1112/blms.12972 (<https://kops.uni-konstanz.de/handle/123456789/68933>): §3, p. 911 (recalling definable Skolem functions and $(\operatorname{dcl}(\emptyset; (K, E)), E)$ as the unique prime model of $\operatorname{Th}(K, E)$).
