# Angular measure and minimum-DAG identifiability of max-linear SCMs

A recursive max-linear SCM with regularly varying innovations has a discrete angular measure supported on the normalized columns of its Kleene star matrix $B$, uniquely identifying $B$ (up to column scaling) and the minimum max-linear DAG of critical edges.

Let $X = B \odot Z$ be a recursive max-linear SCM on a finite DAG $G = (V, E)$ ($|V| = d \ge 1$) with Kleene star coefficient matrix $B = (b_{ij}) = C_0^* \odot D$ having nonzero columns $b_{\cdot j} \in [0, \infty)^d \setminus \{0\}$ (since $b_{jj} = c_{jj} > 0$). Assume $Z_1, \dots, Z_d$ are mutually independent positive random variables with common regular variation index $\alpha > 0$ and $\mathbb{P}(Z_j > t) \sim \bar{F}(t) \in \mathrm{RV}_{-\alpha}$ as $t \to \infty$. Fix any norm $\|\cdot\|$ on $\mathbb{R}^d$.

1. **Discrete angular measure.** $X$ is multivariate regularly varying on $[0, \infty]^d \setminus \{0\}$ with index $\alpha$ and discrete angular probability measure $H$ on $\mathbb{S}_+^{d-1} = \{s \in [0, \infty)^d : \|s\| = 1\}$ supported on the normalized columns of $B$:

$$
H = \frac{\sum_{j=1}^d \|b_{\cdot j}\|^\alpha\, \delta_{b_{\cdot j} / \|b_{\cdot j}\|}}{\sum_{j=1}^d \|b_{\cdot j}\|^\alpha}.
$$

2. **Minimum max-linear DAG identifiability.** Define the weight of a directed path $p \in P_{j \to i}$ by $w(p) = c_{jj} \prod_{(u \to v) \in p} c_{vu}$, and define the **minimum max-linear DAG** $G_{\min} = (V, E_{\min}) \subseteq G$ by retaining an edge $(j \to i) \in E$ if and only if $b_{ij} > \bigvee_{k \in \mathrm{pa}_G(i) \setminus \{j\}} c_{ik} b_{kj}$ (equivalently, $(j \to i)$ is the unique max-weighted path from $j$ to $i$). Because $G$ is acyclic with $b_{jj} > 0$, $B$ is permutable to lower-triangular form with strictly positive diagonal, so its columns are automatically pairwise non-collinear. Consequently, the observational distribution of $X$ uniquely identifies:
   - the normalized columns of $B$ (hence $B$ itself once the diagonal scaling $b_{jj}$ is fixed),
   - the ancestral reachability relation $\mathrm{An}_G(i) = \{j \in V : b_{ij} > 0\}$, and
   - the minimum max-linear DAG $G_{\min}$ together with its edge weights.

Conversely, for any non-critical edge $(j \to i) \in E \setminus E_{\min}$ (where $c_{ij} c_{jj} \le \max_{p \in P_{j \to i},\, |p| \ge 2} w(p)$), removing $(j \to i)$ from $G$ leaves $B$ and the entire distribution of $X$ invariant, so non-critical edges are not identifiable from observational data.

## Depends on

- [Kleene star max-times path-weight representation of max-linear SCMs](kleene-star-max-times-path-weights.md)
- [Polar-coordinate and angular measure characterization of multivariate regular variation](../../infinite-divisibility-regular-variation/multivariate-regular-variation-extremal-graphs/spectral-and-angular-measure-characterization.md)

## Proof depends on

- [Kleene star max-times path-weight representation of max-linear SCMs](kleene-star-max-times-path-weights.md)
- [Polar-coordinate and angular measure characterization of multivariate regular variation](../../infinite-divisibility-regular-variation/multivariate-regular-variation-extremal-graphs/spectral-and-angular-measure-characterization.md)

## Sources

- N. Gissibl and C. Klüppelberg, *Max-linear models on directed acyclic graphs*, Bernoulli 24 (2018), 2693–2720, [DOI:10.3150/17-BEJ941](https://doi.org/10.3150/17-BEJ941), Section 5 (Theorems 5.3 and 5.4).
- N. Gissibl, C. Klüppelberg, and S. Lauritzen, *Identifiability and estimation of recursive max-linear models*, Scandinavian Journal of Statistics 48 (2021), 188–211, [DOI:10.1111/sjos.12446](https://doi.org/10.1111/sjos.12446), Section 3 (Theorems 3.1 and 3.3).
- C. Klüppelberg and M. Krali, *Estimating an extreme Bayesian network via scalings*, Journal of Multivariate Analysis 181 (2021), 104672, [DOI:10.1016/j.jmva.2020.104672](https://doi.org/10.1016/j.jmva.2020.104672), Section 3.1, Eq. (3.4).
