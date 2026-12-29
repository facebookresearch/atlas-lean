# Local Edgeworth expansion for the Ewens distribution

Let $r \ge 0$ be an integer and let
$L \subseteq (0, \infty)$ be compact. For $\theta > 0$ and integers $n \ge 2$ and $1 \le k \le n$,
let $s(n, k)$ be the unsigned Stirling number of the first kind (the number of permutations of
$n$ elements with exactly $k$ cycles), let
$p_n(k; \theta) = \theta^k s(n, k) / (\theta (\theta + 1) \cdots (\theta + n - 1))$ be the
probability that an Ewens permutation with parameter $\theta$ has exactly $k$ cycles, and let
$x_n(k; \theta) = (k - \theta \log n) / \sqrt{\theta \log n}$. Then there are functions
$H_0, H_1, \dots : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ with the following properties.
For every $\theta \in L$ and every $j \ge 0$, the function $x \mapsto H_j(x, \theta)$ is a
polynomial of degree at most $3j$, and $H_0(x, \theta) = 1$ for all real $x$. For every
$\varepsilon > 0$ there is an $N \ge 2$ such that for all $n \ge N$, all $\theta \in L$ and all
integers $1 \le k \le n$, writing $x = x_n(k; \theta)$,

$$(\log n)^{(r+1)/2} \left| p_n(k; \theta) - \frac{e^{-x^2/2}}{\sqrt{2 \pi \theta \log n}}
\sum_{j=0}^{r} \frac{H_j(x, \theta)}{(\theta \log n)^{j/2}} \right| < \varepsilon.$$

The functions $H_j$ are bound existentially and may depend on both $r$ and $L$. The source gives
explicit polynomials; this statement gives no formula for them.

## Sources

- Zakhar Kabluchko, Alexander Marynych, and Henning Sulzbach, "Mode and Edgeworth Expansion for the Ewens Distribution and the Stirling Numbers," Journal of Integer Sequences 19 (2016), Article 16.8.8, Theorem, lines 207–226, and for $H_0 = 1$ the remark after it, lines 227–233 (Ewens probability mass function at lines 143–146), https://cs.uwaterloo.ca/journals/JIS/VOL19/Kabluchko/kabl2.tex
