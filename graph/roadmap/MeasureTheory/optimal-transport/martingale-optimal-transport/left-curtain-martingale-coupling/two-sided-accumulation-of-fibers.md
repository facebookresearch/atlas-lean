# Two-sided accumulation of fibers of uncountably many sizes

Let $k \ge 1$ and $\Gamma \subseteq \mathbb R^2$, and write $\Gamma_a = \{y : (a, y) \in \Gamma\}$. If $|\Gamma_a| \ge k$ for uncountably many $a$, then there are $a$ and $b_1 < \dots < b_k$ in $\Gamma_a$ such that for every $\varepsilon > 0$ there are $a' > a$ and $b'_1 < \dots < b'_k$ in $\Gamma_{a'}$, and also $a'' < a$ and $b''_1 < \dots < b''_k$ in $\Gamma_{a''}$, within distance $\varepsilon$ of $(a, b_1, \dots, b_k)$ in each coordinate.

## Depends on

- [The martingale optimal transport problem and competitors](martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [The martingale optimal transport problem and competitors](martingale-optimal-transport-problem-and-competitors.md)

## Proof

Let $A$ be the set of $a$ with $|\Gamma_a| \ge k$, choose $b^a_1 < \dots < b^a_k$ in $\Gamma_a$ for each $a \in A$, and let

$$\Gamma_A = \{p_a = (a, b^a_1, \dots, b^a_k) : a \in A\} \subseteq \mathbb R^{k+1}.$$

Call $p_a$ *right-isolated* if for some $\varepsilon_a > 0$ no $p_{a'}$ with $a' \in\, ]a, a + \varepsilon_a[$ has $|b^{a'}_i - b^a_i| < \varepsilon_a$ for all $i$. If uncountably many points were right-isolated, uncountably many would have $\varepsilon_a > \zeta$ for some fixed $\zeta > 0$, and the open boxes $p_a + (]0, \zeta/2[ \times\, ]-\zeta/2, \zeta/2[^k)$ of those points would be pairwise disjoint: if two of them met, the point with the smaller first coordinate would have the other within its isolating box. Uncountably many pairwise disjoint nonempty open sets cannot exist in $\mathbb R^{k+1}$, which has a countable dense subset. So all but countably many points are right-accumulation points, and likewise left-accumulation points; since $A$ is uncountable, some $p_a$ is both.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 3, Lemma 3.2 and its proof.
