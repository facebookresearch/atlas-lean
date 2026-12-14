# Lutz–Lutz point-to-set principle

The classical Hausdorff dimension of any set of Euclidean points equals the least, over oracles, of the supremum of the effective dimensions of its points relative to that oracle.

**Theorem (J. H. Lutz and N. Lutz, 2018).** For $x \in \mathbb{R}^n$ and an oracle $A \subseteq \mathbb{N}$ let $\dim^A(x) = \liminf_{r \to \infty} K^A_r(x)/r$, where $K^A_r(x)$ is the minimum prefix-free complexity relative to $A$ of a rational point within distance $2^{-r}$ of $x$. Here $K^A$ is prefix-free complexity relative to $A$ of rational points of $\mathbb{Q}^n$ under a fixed encoding, and $\dim^A(x)$ takes values in $[0, n]$. For every set $E \subseteq \mathbb{R}^n$ (arbitrary, not necessarily Borel), with $\dim_H$ denoting Hausdorff dimension and the convention $\sup \emptyset = 0$ (so that both sides are $0$ for $E = \emptyset$),

$$
\dim_H(E) = \min_{A \subseteq \mathbb{N}} \; \sup_{x \in E} \dim^A(x),
$$

and in particular the minimum over oracles is attained.

## Expansion

Recall $\dim_H(E) = \inf\{t \ge 0 : \mathcal{H}^t(E) = 0\}$, where $\mathcal{H}^t(E) = \lim_{\delta \to 0} \inf \sum_i \operatorname{diam}(U_i)^t$ over countable covers of $E$ by sets of diameter at most $\delta$. Let $E \ne \emptyset$.

*Every oracle gives an upper bound: $\dim_H(E) \le \sup_{x \in E} \dim^A(x)$.* Let $s$ be the supremum and $t' \gt t \gt s$. Every $x \in E$ satisfies $\liminf_r K^A_r(x)/r \lt t$, so it has infinitely many precisions $r$ with $K^A_r(x) \lt t r$, that is, a rational point $q$ with $|x - q| \le 2^{-r}$ and $K^A(q) \lt t r$. A liminf gives no single good scale shared by all points, so for each $R$ use the union over all scales $r \ge R$: $E$ is covered by the balls $B(q, 2^{-r})$ with $r \ge R$ and $K^A(q) \lt t r$. Since descriptions are prefix-free, fewer than $2^{tr}$ rational points have $K^A(q) \lt t r$, so this cover has diameters at most $2^{1-R}$ and

$$
\sum_{r \ge R} 2^{tr}\, \bigl(2^{1-r}\bigr)^{t'} = 2^{t'} \sum_{r \ge R} 2^{-(t' - t) r} \xrightarrow[R \to \infty]{} 0 .
$$

Hence $\mathcal{H}^{t'}(E) = 0$ and $\dim_H(E) \le t'$ for every $t' \gt s$.

*Some oracle attains the bound.* Let $s \gt \dim_H(E)$ be rational. Then $\mathcal{H}^s(E) = 0$, so for every $k$ there is a countable cover $(U_{k,i})_i$ of $E$ with $\sum_i \operatorname{diam}(U_{k,i})^s \lt 2^{-k-1}$; replace each $U_{k,i}$ by a ball $B(c_{k,i}, d_{k,i})$ with rational center and rational radius $d_{k,i} \gt 0$, at most a constant multiple of the diameter plus a summable correction, so that still $\sum_i d_{k,i}^s \le 2^{-k}$ after adjusting constants. Let $A$ encode the list $(k, i) \mapsto (c_{k,i}, d_{k,i})$. The requests $\bigl(\lceil s \log_2(1/d_{k,i}) \rceil + c_0,\ c_{k,i}\bigr)$, for a fixed constant $c_0$, form an $A$-computable bounded request set because $\sum_{k,i} d_{k,i}^s \le \sum_k 2^{-k}$, so the relativized Kraft–Chaitin theorem gives $K^A(c_{k,i}) \le s \log_2(1/d_{k,i}) + O(1)$. A point $x \in E$ lies in some ball $B(c_{k,i}, d_{k,i})$ for every $k$, and $d_{k,i} \le 2^{-k/s} \to 0$, so for the precisions $r = \lfloor \log_2(1/d_{k,i}) \rfloor$, which tend to infinity, $K^A_r(x) \le s\,r + O(1)$. Thus $\dim^A(x) \le s$ for all $x \in E$.

*The minimum is attained.* Take rationals $s_j \downarrow \dim_H(E)$ with oracles $A_j$ as above and let $A = \bigoplus_j A_j$. Since $K^{A}(q) \le K^{A_j}(q) + O_j(1)$, $\dim^A(x) \le s_j$ for all $j$ and $x \in E$; with the first part, $\sup_{x \in E} \dim^A(x) = \dim_H(E)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Effective dimension of points of $\mathbb{R}^n$ via the complexities $K^A_r(x)$ of rational approximations, and its relativization.
- Counting bound: fewer than $2^{m}$ strings have prefix-free complexity less than $m$ relative to any oracle.
- Relativized Kraft–Chaitin bounded request theorem, turning a summable family of cover weights into descriptions of the centers relative to the oracle encoding the covers.
- Hausdorff measure and dimension, including the replacement of arbitrary cover sets by balls of comparable radius.

## Depends on

- [Hausdorff dimension function](../../../MeasureTheory/geometric-measure-theory/dimension-functions-for-hausdorff-measures/hausdorff-dimension-function.md)
- [Kolmogorov complexity](../k.md)

## Proof depends on

- [Hausdorff dimension function](../../../MeasureTheory/geometric-measure-theory/dimension-functions-for-hausdorff-measures/hausdorff-dimension-function.md)
- [Kolmogorov complexity](../k.md)
- [Kraft's inequality for prefix codes](../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)
- [Kraft–Chaitin bounded request theorem](../prefix-complexity-and-algorithmic-probability/kraft-chaitin-machine-existence.md)

## Sources

- J. H. Lutz and N. Lutz, "Algorithmic information, plane Kakeya sets, and conditional dimension", *ACM Transactions on Computation Theory* 10 (2018), Article 7, [https://doi.org/10.1145/3201783](https://doi.org/10.1145/3201783) (the point-to-set principle).
