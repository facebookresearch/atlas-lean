# Lower tail of a dyadic RFIM contour aggregate

Use Imbrie’s three-dimensional rectangle construction with independent
$\mathcal N(0,\epsilon^2)$ fields $\xi_i$, for sufficiently small $\epsilon>0$, and the
choice of the integer $N_0$ in the external-contour construction made in Lemma 4.6.
For dyadic area and volume parameters $a,w$ put

$$
N(a,w)=2+\max\left\{0,\left\lfloor\frac23\log_2\frac wa\right\rfloor\right\}.
$$

For the induction cutoff $\overline N$, consider classes with $N(a,w)<\overline N$.
There is a constant $c_0>0$ such that for the box and multiplicity indices $k,x,v$ of
these dyadic aggregates and every $R\geq0$,

$$
\mathbb P\{r_{k,a,w,v,x}(\xi)<-R\}
\leq \exp\left(-\frac{(va+R)^2}{\epsilon^2 v w}
\exp\bigl[-c_0(\log N(a,w))^2\bigr]\right).
$$

The strict inequality in the event applies also at $R=0$.

## Depends on

- [Random-field Ising model Hamiltonian and Gibbs specification](random-field-ising-hamiltonian-and-gibbs-measure.md)
- [Local RFIM ground states in a fixed rectangle](imbrie-local-ground-state.md)
- [RFIM contours, enclosed sites and dyadic boxes](imbrie-contours-and-dyadic-boxes.md)
- [External contours assembled from an outer RFIM contour](imbrie-external-contours.md)
- [Locally favored and maximal RFIM contours](imbrie-favored-and-maximal-contours.md)
- [Energy increment of an RFIM external contour](imbrie-contour-energy-increment.md)
- [Dyadic aggregates of RFIM contour increments](imbrie-dyadic-contour-aggregate.md)

## Proof depends on

- [Auxiliary aggregates for the RFIM contour comparison](imbrie-auxiliary-aggregate.md)
- [Comparison of RFIM contour aggregates](imbrie-aggregate-comparison.md)

## Expansion

Isolate the lower-tail estimate (4.1) for the auxiliary aggregate. Break down its proof
into moment estimates for symmetrized increments (Lemmas 4.2–4.3 and Corollary 4.4),
the field-sum bound (Lemma 4.5), the scale reduction (Lemma 4.6), and the volume and counting
bounds for coarse approximations (Propositions 4.7–4.8). The induction still needs the
geometric estimates (4.6)–(4.7) and the summation in (4.29)–(4.42).

## Sources

- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §2, (2.3), p. 151; §3, (3.13)–(3.18), pp. 158–159; §4, Proposition 4.1 and the application to $r$ at (4.2), p. 161, (4.6)–(4.7), Lemmas 4.2–4.3, Corollary 4.4, Lemmas 4.5–4.6 and Propositions 4.7–4.8, pp. 162–167, (4.29)–(4.42), pp. 167–169; §5, pp. 170–172.
