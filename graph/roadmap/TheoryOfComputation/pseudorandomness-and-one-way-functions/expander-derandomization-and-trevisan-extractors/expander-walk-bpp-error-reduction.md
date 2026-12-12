# Randomness-efficient $\mathrm{BPP}$ error reduction via expander walks

Taking a length-$O(k)$ random walk on an explicit power-of-two-degree spectral expander on $2^r$ vertices reduces $\mathrm{BPP}$ two-sided error from $1/3$ to $2^{-k}$ using $r + O(k)$ random bits instead of $O(k r)$.

*Formalization note.* The Lean takes the expander on exactly the $r$-bit seeds ($r' = r$) as an arbitrary rotation map with $b$-bit edge labels and normalized nontrivial spectral norm at most $1/10$, and states no explicitness or running time. Its constant $c$ is a positive integer that does not depend on $b$, $r$, the graph or the algorithm. The walk takes $ck$ steps from a uniform start, visits $ck + 1$ vertices counting repeats, and uses $r + b\,ck$ random bits; a tie in the majority counts as true. It also allows $b$, $r$ and $k$ to be zero, and does not state the $O(kr)$ cost of independent repetition.

## Statement

Let $L$ be a language decided by a randomized algorithm $A(x; \omega)$ using $r = r(|x|) \ge 1$ random bits with two-sided error at most $1/3$ on every input $x$. Given an explicit family of $(2^{r'}, D, \lambda)$-expanders on vertex set $\{0,1\}^{r'}$ with $r \le r' \le r + O(1)$, power-of-two constant degree $D = 2^b$ ($b \ge 1$) and constant $\lambda \le 1/10$, there is a constant $c > 0$ such that for every integer $k \ge 1$, the majority vote of $A(x; v_1), \dots, A(x; v_t)$ along a uniformly random walk $(v_1, \dots, v_t)$ of length $t = \lceil c k \rceil$ decides $L$ with error at most $2^{-k}$ using $r' + (t - 1) b = r + O(k)$ uniform random bits.

## Proof

Fix an input $x$ and let $B \subseteq \{0,1\}^r$ be the set of bad coin strings on which $A(x; \omega)$ errs, so $\mu = |B| / 2^r \le 1/3$. The majority vote errs only if at least $t/2$ vertices of the random walk $(v_1, \dots, v_t)$ fall into $B$. Applying the expander-walk Chernoff bound with deviation $\gamma = 1/2 - \mu \ge 1/6$ and $\lambda \le 1/10$,

$$
\Pr\!\left[\frac{1}{t} \sum_{j=1}^{t} \mathbf{1}_B(v_j) \ge \frac{1}{2}\right] \le \exp\bigl(-\Omega((1 - \lambda) \gamma^2 t)\bigr) \le 2^{-k}
$$

for $t = \lceil c k \rceil$ with a sufficiently large absolute constant $c > 0$. Choosing the initial vertex $v_1$ uses $r$ uniform bits and each of the $t - 1$ steps samples a uniform neighbor in $[2^b]$ using $b = \log_2 D = O(1)$ bits, for $r + O(k)$ random bits in total.

## Expansion

Statement prerequisites:

- [The zig-zag expander family consists of expanders](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/is-ndlambda-graph-zigzag-family.md)

Proof prerequisites:

- [Chernoff bound for expander walks](../../../GraphTheory/graph-families-and-operations/expander-graphs/chernoff-bound-expander-walk.md)
- [The zig-zag expander family consists of expanders](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/is-ndlambda-graph-zigzag-family.md)

## Background

- [Hitting property of expander walks](../../../GraphTheory/graph-families-and-operations/expander-graphs/hitting-property-of-expander-walks.md): One-sided $\mathrm{RP}$ error reduction uses the expander-walk hitting property.

## Sources

- R. Impagliazzo and D. Zuckerman, "How to recycle random bits", *Proceedings of the 30th Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 248–253, 1989, [https://doi.org/10.1109/SFCS.1989.63486](https://doi.org/10.1109/SFCS.1989.63486).
- S. Hoory, N. Linial, and A. Wigderson, "Expander graphs and their applications", *Bulletin of the American Mathematical Society* 43(4):439–561, 2006, Section 3.3.1, [https://doi.org/10.1090/S0273-0979-06-01126-8](https://doi.org/10.1090/S0273-0979-06-01126-8).
