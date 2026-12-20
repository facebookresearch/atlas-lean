# Bounding a minus spin by negative contour aggregates

Let $\Lambda\subset\mathbb Z^3$ be a centered rectangular box with plus exterior spins and
independent $\mathcal N(0,\epsilon^2)$ fields for small $\epsilon>0$. For $i\in\Lambda$,
Imbrie bounds the probability of a minus spin by

$$
\begin{aligned}
\mathbb P\{s_\Lambda^+(i)=-1\}
&\leq \mathbb P\left\{\sum_{\gamma:\,i\in V(\gamma)} r_\gamma<0\right\}\\
&\leq \mathbb P\left\{\sum_{k,x:\,i\in B_{k,x}}\ \sum_{a,w,v} r_{k,a,w,v,x}<0\right\}.
\end{aligned}
$$

The first sum runs over external contours enclosing the site. The second uses all boxes
containing it and the dyadic classes of area, volume and favored-contour count. The
probabilities are over the fields.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md)
- [Local RFIM ground states in a fixed rectangle](imbrie-local-ground-state.md)
- [RFIM contours, enclosed sites and dyadic boxes](imbrie-contours-and-dyadic-boxes.md)
- [External contours assembled from an outer RFIM contour](imbrie-external-contours.md)
- [Locally favored and maximal RFIM contours](imbrie-favored-and-maximal-contours.md)
- [Energy increment of an RFIM external contour](imbrie-contour-energy-increment.md)
- [Dyadic aggregates of RFIM contour increments](imbrie-dyadic-contour-aggregate.md)

## Proof depends on

- [Almost sure uniqueness of the plus-boundary RFIM minimizer](imbrie-finite-volume-uniqueness.md): exclusion of an energy tie with a different configuration in $\Lambda$.
- [A local criterion for a minus spin in the RFIM ground state](imbrie-minus-site-criterion.md): the enclosing favored contours at $i$.
- [Energy of the RFIM comparison configuration](imbrie-comparison-configuration-energy.md): the competitor built from maximal proper volumes in Proposition 3.1.
- [Telescoping sums for the RFIM minimum and comparison energies](imbrie-telescoping-contour-energies.md): the sums with and without the enclosing increment.
- [The contour energy increment is nonpositive](imbrie-nonpositive-contour-increment.md): the sign of the other terms.

## Expansion

- Strict comparison under uniqueness: for a minus site $i$ in the unique plus-boundary
  minimizer, show that at least one favored external contour $\gamma$ with $i\in V(\gamma)$
  has $r_\gamma<0$. The required comparison is with a configuration differing at $i$,
  not just the non-strict inequality (3.4).

## Remarks

The source's claims beyond the statement above. For the connected domain walls of the
1984 letter, Imbrie states that a favored $(+)$ wall has a strictly negative increment
(p. 1748, after (5)) and that a minus spin at the origin requires such an enclosing wall
(p. 1749, after (8)). The 1985 paper uses generalized contours that need not be connected
(§2, p. 149).

## Sources

- J. Z. Imbrie, [Lower Critical Dimension of the Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/imbrieprl1984.pdf), *Physical Review Letters* **53** (1984), 1747–1750, published version, p. 1748, right column, (2)–(5) and the paragraph following (5); p. 1749, first paragraph after (8).
- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §1, paragraph after (1.2), p. 147; §2, opening paragraph, p. 149; §3, Propositions 3.1–3.2, (3.1)–(3.8), pp. 156–157; §6, uniqueness restriction before (6.1), p. 172, and first display in the proof of Theorem 1.1, p. 173.
