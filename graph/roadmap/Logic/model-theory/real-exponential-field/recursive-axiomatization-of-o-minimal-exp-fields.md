# Recursive axiomatization of o-minimal EXP-fields

1. Let $(K, e)$ be a definably complete $\mathcal{L}_{\exp}$-structure expanding a real closed field $K$ such that $(K, e) \models \mathrm{EXP}$ (that is, $e : K \to K$ is differentiable on $K$ with $e'(x) = e(x)$ for all $x \in K$ and $e(0) = 1$). Then $(K, e)$ is an o-minimal $\mathrm{EXP}$-field: in particular, $e$ is an order-preserving isomorphism from $(K, +, 0, <)$ onto $(K^{>0}, \cdot, 1, <)$ and $(K, e)$ is o-minimal.
2. An $\mathcal{L}_{\exp}$-structure $(K, \exp)$ is an o-minimal $\mathrm{EXP}$-field if and only if $(K, \exp) \models T_{\mathrm{dc}}$, where $T_{\mathrm{dc}}$ is the computable set of first-order $\mathcal{L}_{\exp}$-axioms for definably complete $\mathrm{EXP}$-fields. Hence $T_{\mathrm{dc}}$ recursively axiomatizes the class of o-minimal $\mathrm{EXP}$-fields (its set of logical consequences is recursively enumerable, not asserted to be complete or decidable), and the class of definably complete $\mathrm{EXP}$-fields coincides with the class of o-minimal $\mathrm{EXP}$-fields.

## Depends on

- [Ordered exponential fields, EXP-fields and the real exponential field](ordered-exponential-fields-and-exp-fields.md)
- [O-minimal, definably complete, definably Baire structures and Pfaffian chains](o-minimal-definably-complete-and-baire-structures.md)

## Proof depends on

- [Definably complete expansions of ordered fields are definably Baire](definably-complete-ordered-fields-are-definably-baire.md): supplies the definably Baire property for every definably complete expansion of a real closed field
- [Pfaffian reducts of definably complete Baire structures are o-minimal](pfaffian-reducts-of-definably-complete-baire-structures-are-o-minimal.md): applied to the length-$1$ Pfaffian chain $(e)$ to establish that $(K, e)$ is o-minimal

## Remarks

In proving Theorem 4.28 and Theorem 4.30, Krapp (2019, Doctoral Thesis, §4.1.3, pp. 59–63) uses Taylor's theorem and uniqueness of definable solutions to $y' = y$ with $y(0) = 1$ in definably complete expansions of real closed fields (citing Servi 2008, Theorems 1.3.3 and 1.5.1 (not read; unverified)), the fact that every definably complete ordered field has the intermediate value property and is therefore a real closed field (p. 59, citing Servi 2008, Theorem 1.2.3 (not read; unverified), and p. 63, citing Miller 2001, Proposition 2.5 (not read; unverified)), and Miller's growth dichotomy for o-minimal expansions of real closed fields (citing Miller 1996, Theorem 3.6 and p. 386 (not read; unverified)) to show that $e$ is not power bounded and therefore coincides with a definable $\mathrm{EXP}$-exponential on $K$. Note that $T_{\mathrm{dc}}$ is formulated here over the ordered-field axioms $T_{\mathrm{of}}$ (see [O-minimal, definably complete, definably Baire structures and Pfaffian chains](o-minimal-definably-complete-and-baire-structures.md)) rather than $T_{\mathrm{or}}$.

## Sources

- L. S. Krapp, *Algebraic and Model Theoretic Properties of O-minimal Exponential Fields*, Doctoral Thesis, Universität Konstanz, 2019 (<https://kops.uni-konstanz.de/handle/123456789/47905>): §4.1.3, Corollary 4.23, p. 60; Lemmas 4.25 and 4.27, pp. 61–62; Theorem 4.28, p. 62; Theorem 4.30, p. 63.
- L. S. Krapp, "Value Groups and Residue Fields of Models of Real Exponentiation", *Journal of Logic and Analysis* 11:1 (2019), 1–23, doi:10.4115/jla.2019.11.1 (<https://kops.uni-konstanz.de/handle/123456789/54697>, direct PDF <https://kops.uni-konstanz.de/server/api/core/bitstreams/89b7c4e7-8f76-4853-a9aa-3e51be06c279/content>): §3, p. 7 (noting that every definably complete $\mathrm{EXP}$-field is o-minimal by Fornasiero and Servi 2010 and Hieronymi 2013).
