# Odometer limiting curve is the negative Takagi–Landsberg function

Let $q \in \mathbb{C}$
with $1/2 < |q| < 1$ and put $a = 1/(2q)$. Then for almost every dyadic integer $\omega$ with
respect to the Haar measure on $\mathbb{Z}_2$ there are a sequence $(l_n)$ of natural numbers and
a sequence $(R_n)$ of complex numbers such that $(l_n)$ is a stabilizing sequence for
$(q, \omega)$ with normalizing sequence $(R_n)$ and limiting curve $t \mapsto -\mathcal{T}_a(t)$,
where $\mathcal{T}_a$ is the Takagi–Landsberg function. In particular, with $S_{q,\omega}$ the
interpolated odometer partial sums, the normalized fluctuations
$(S_{q,\omega}(t l_n) - t S_{q,\omega}(l_n))/R_n$ converge uniformly on $[0, 1]$ to
$-\mathcal{T}_a(t)$.

Theorem 2 of the source (§5, p. 15) states that a normalizing sequence $(R_n)$ exists without specifying its scale in the theorem. In this formulation, the scales in a [stabilizing sequence](is-stabilizing-seq.md) must be comparable to the maximal fluctuation $M_{q,\omega}(l_n) = \sup_{t\in[0,1]} |S_{q,\omega}(t l_n)-t S_{q,\omega}(l_n)|$: for some constants $c>0$ and $C>0$, one has $cM_{q,\omega}(l_n)\le |R_n|\le C M_{q,\omega}(l_n)$ for all sufficiently large $n$. This does not require $R_n$ to equal the maximum itself, as in the normalization defined in §4 (p. 12).

## Sources

- Aleksei Minabutdinov, *A q-Weighted Analogue of the Trollope-Delange Formula*, INTEGERS 26 (2026), Article A61, Section 4 (p. 12) and Section 5, Theorem 2 (p. 15).
