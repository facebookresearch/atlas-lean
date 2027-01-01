# A logarithmic correction of length floor N over j

Let $k$ be a commutative ring with identity of prime characteristic $p$, let $A$ be a commutative $k$-algebra, and let $I$ be an ideal of $A$. Write $\operatorname{IDer}_k(\log I;M)$ for the first components of length-$M$ Hasse–Schmidt derivations of $A$ over $k$ that preserve $I$ in every degree.

Fix an integer $n\ge 2$. Assume that for every integer $1<M<n$ that is not a power of $p$,

$$
\operatorname{IDer}_k(\log I;M-1)=\operatorname{IDer}_k(\log I;M).
$$

Let $j,N$ be integers with $1\le j<N<jn$ and $N\ne jp^s$ for every integer $s\ge 0$. Let $G$ be a length-$N$ Hasse–Schmidt derivation of $A$ over $k$ with $G_i(I)\subseteq I$ for $0\le i<N$ and $G_i=0$ for $1\le i<j$.

Then $G_j$ has an $I$-logarithmic integral of length $m=\lfloor N/j\rfloor$. That is, there is a length-$m$ Hasse–Schmidt derivation $E$ of $A$ over $k$ with

$$
E_1=G_j,\qquad E_i(I)\subseteq I\quad(0\le i\le m).
$$

Only the first positive component is prescribed. In particular, the conclusion does not require an extension of a chosen shorter integral.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Logarithmic integrals of higher derivations](logarithmic-integrals.md), for the first components at each length

## Proof depends on

- [A component outside an additively closed set of indices is a derivation](component-outside-an-additive-set-is-a-derivation.md), with the empty set of indices
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md), for truncation
- [The no-leap condition at nonpower lengths below a bound](nonpower-logarithmic-integrability.md), for bounds of the form $p^s$ with $s\ge 1$
- [Integrating an early component with control of the final operator](extracting-a-first-component.md)

## Sources

For context only:

- M. de la Paz Tirado Hernández, *Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*, *Journal of Pure and Applied Algebra* 224 (2020), article 106209; in arXiv:1901.03580v1, §4, the proof of Theorem 4.1, pp. 20–22, for the use of such a step (not read; unverified). The form given here and its proof are derived here.
