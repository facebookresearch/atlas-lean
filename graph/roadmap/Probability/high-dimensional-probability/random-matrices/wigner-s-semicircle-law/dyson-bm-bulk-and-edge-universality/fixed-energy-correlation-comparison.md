# Green function comparison for fixed-energy correlation tests

The transfer step attributed to Bourgade, Erdős, Yau and Yin (not read; unverified)
concerns the original matrix and its moment-matched Gaussian perturbation, not
individual eigenvalue gaps. Fix $\beta\in\{1,2\}$ and a generalized Wigner family
$H_N$ of size $N\ge 2$ satisfying Definition 2.1 and (2.1) (not read; unverified).
The entries on and above the diagonal are independent and centered, with variance
row sums one, variances comparable to $1/N$ and uniformly bounded sufficiently high
moments after scaling by $\sqrt N$. Complex off-diagonal entries have comparable
component variances and either independent components or isotropic law.

Let $M_N=M_N(s_N)$ be a [reverse-matched family](reverse-flow-moment-matching.md)
in this same class. Here $s_0\in(0,1)$ is the bound in the matching statement.
Require deterministic $0<s_N<s_0$ with $s_N\le N^{-\delta}$
for some fixed $\delta>0$ and all sufficiently large $N$. At each upper-triangular
position the $\sqrt N$-scaled entries of $H_N$ and $M_N$ have equal mixed real and
imaginary moments of total degrees one through three; the differences at degree
four are bounded by $K s_N$ with $K$ independent of size and position.

For each fixed integer $k\ge 1$, continuous compactly supported
$O:\mathbb R^k\to\mathbb R$ and $0<\kappa\le 2$, the comparison sought for the
[fixed-energy tests](fixed-energy-correlation-test.md) is

$$
\lim_{N\to\infty}\sup_{|E|\le 2-\kappa}
\bigl|T_N(H_N,E;O)-T_N(M_N,E;O)\bigr|=0.
$$

## Depends on

- [Fixed-energy tests of eigenvalue correlation measures](fixed-energy-correlation-test.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Reverse moment matching with a Gaussian component for generalized Wigner matrices](reverse-flow-moment-matching.md)

## Proof depends on

- [Bulk Green function comparison for smooth observables under subexponential tails](green-function-comparison-theorem.md)
- [Cauchy smoothing of a finite measure](../../stieltjes-inversion/resolvent-transform-cauchy-smoothing.md)

## Expansion

The comparison needs resolvent estimates at imaginary part $\eta=N^{-1-\varepsilon}$
for sufficiently small fixed $\varepsilon>0$ under the finite-moment assumption,
not only for subexponential tails. Separate the estimates for products of resolvents,
the exclusion of repeated indices and the error from removing the smoothing. Each
error must be uniform on the bulk interval without averaging the energy.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau and J. Yin, [*Fixed energy universality for generalized Wigner matrices*](https://doi.org/10.1002/cpa.21624), Comm. Pure Appl. Math. 69 (2016), no. 10, 1815–1881, Definition 2.1, (2.1), Theorem 2.2 and §4, Lemma 4.2 (not read; unverified). The matching conditions here specify the pair for the transfer, not a general version of the lemma.
