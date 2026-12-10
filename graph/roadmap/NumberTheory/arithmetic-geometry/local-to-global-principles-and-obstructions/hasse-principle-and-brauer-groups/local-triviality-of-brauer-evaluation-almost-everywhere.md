# Almost-everywhere local triviality of Brauer evaluations

For a proper variety $X$ over a number field $K$ and any Brauer class $\mathcal{A} \in \operatorname{Br}(X)$, the local evaluation $\mathcal{A}(P_v) \in \operatorname{Br}(K_v)$ vanishes for every $P_v \in X(K_v)$ at all but finitely many places $v$ of $K$.

**Lemma (Spreading out and vanishing at almost all places).** Let $K$ be a number field, let $X$ be a proper $K$-variety, and let $\mathcal{A} \in \operatorname{Br}(X)$. Then there exists a finite set $S$ of places of $K$ (containing all archimedean places) such that for every place $v \notin S$ and every local point $P_v \in X(K_v)$,

$$
\mathcal{A}(P_v) := P_v^*(\mathcal{A}) = 0 \in \operatorname{Br}(K_v),
$$

and consequently $\operatorname{inv}_v(\mathcal{A}(P_v)) = 0$ in $\mathbb{Q}/\mathbb{Z}$. Moreover, for every place $v$ of $K$, the evaluation map $X(K_v) \to \mathbb{Q}/\mathbb{Z}$, $P_v \mapsto \operatorname{inv}_v(\mathcal{A}(P_v))$, is locally constant with respect to the $v$-adic topology on $X(K_v)$.

## Depends on

- [Cohomological and Azumaya Brauer groups of a scheme](cohomological-brauer-group-of-a-scheme.md)
- [Brauer–Hasse–Noether exact sequence](brauer-hasse-noether-exact-sequence.md)

## Proof depends on

- [Cohomological and Azumaya Brauer groups of a scheme](cohomological-brauer-group-of-a-scheme.md)
- [Brauer–Hasse–Noether exact sequence](brauer-hasse-noether-exact-sequence.md)

## Sources

- Bjorn Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics 186, American Mathematical Society, 2017, §8.2, <https://doi.org/10.1090/gsm/186>.
- Alexei N. Skorobogatov, *Torsors and Rational Points*, Cambridge Tracts in Mathematics 144, Cambridge University Press, 2001, §5.2, <https://doi.org/10.1017/CBO9780511549588>.
