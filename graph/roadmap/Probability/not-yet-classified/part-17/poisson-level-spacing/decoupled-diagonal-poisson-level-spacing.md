# Exponential gap density for decoupled diagonal matrices (β = 0)

When all off-diagonal
couplings vanish in an $N \times N$ diagonal matrix $H_0 = \operatorname{diag}(X_1, \dots, X_N)$
with i.i.d. smooth-density entries ($\beta = 0$), the locally unfolded bulk eigenvalues converge
to a unit-intensity Poisson point process whose consecutive spacing density is
$p_{\mathrm{Poi}}(s) = e^{-s}$ with $p_{\mathrm{Poi}}(0) = 1 > 0$.

Let $X_1, X_2, \dots$ be i.i.d. real random variables with common probability density
$\rho : \mathbb{R} \to [0, \infty)$ that is continuous and strictly positive at a bulk energy
$E \in \mathbb{R}$ ($\rho(E) > 0$), and form the $N \times N$ decoupled diagonal matrix
$H_{0,N} := \operatorname{diag}(X_1, \dots, X_N)$, whose eigenvalues are $X_1, \dots, X_N$. Consider
the locally unfolded eigenvalue point process around $E$,
$\Xi_N^{(E)} := \sum_{k=1}^N \delta_{N \rho(E)(X_k - E)}$ (`unfoldedProcess`).

1. **Poisson point process limit:** a homogeneous Poisson point process $\Pi$ on $\mathbb{R}$ of
   intensity $1$ exists (`IsUnitPoissonProcess`), and as $N \to \infty$, $\Xi_N^{(E)}$ converges
   weakly, in the vague topology on locally finite counting measures on $\mathbb{R}$, to every such
   process (`ConvergesInDistributionVague`).
2. **Exponential consecutive spacing density:** for every such process $\Pi$ and every reference
   point $a \in \mathbb{R}$, the spacings between consecutive points of $\Pi$ to the right of $a$,
   the interarrival times after the first of the counting process $t \mapsto \Pi((a, a + t])$
   (`countFrom`, `ProbabilityTheory.PoissonProcess.interarrival`), are i.i.d.
   $\operatorname{Exp}(1)$ (`expMeasure 1`), with normalized gap density
   $p_{\mathrm{Poi}}(s) = e^{-s}$ on $s \ge 0$, the exponential density `gammaPDFReal 1 1`,
   satisfying
   $\int_0^\infty p_{\mathrm{Poi}}(s)\, ds = 1$, $\int_0^\infty s\, p_{\mathrm{Poi}}(s)\, ds = 1$,
   and $p_{\mathrm{Poi}}(0) = 1 > 0$.

The limiting Poisson gap density is maximal at zero, so there is no level repulsion in this model.

The reference point $a$ makes the statement about consecutive spacings precise: the spacing that
contains $a$ is not among them, as its length is the sum of the two independent
$\operatorname{Exp}(1)$ distances from $a$ to the nearest points on either side. The unfolded sum
uses `X 1` through `X N`; the independence and common-law hypotheses are imposed on the whole family
`X`, including `X 0`.

Source of the spacing clause: G. Last and M. Penrose, *Lectures on the Poisson Process*, IMS
Textbooks, Cambridge University Press (2017), Theorem 7.2 (interval theorem), for the homogeneous
Poisson process of rate $1$ on $[0, \infty)$ obtained from $\Pi$ by restricting it to
$(a, \infty)$ (Theorem 5.2) and shifting by $-a$ (Theorem 5.1).

## Sources

- M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Academic Press (2004), Chapter 1, Section 1.5 and Chapter 16; P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs 34, Princeton University Press (2010), Chapter 1, Section 1.3 and Chapter 8. These locators are the page's own: neither book could be read, so they are not checked here.
