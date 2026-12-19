# Stieltjes measure of a non-decreasing right-continuous function

Let $R$ be a linearly ordered set with the order topology, densely ordered and second countable, in which closed bounded intervals are compact, with its Borel σ-algebra; for example $R = \mathbb R$ or $R = [0, \infty)$. Let $f \colon R \to \mathbb R$ be non-decreasing and right-continuous. Let $Z$ be the set of least elements of $R$, which is $\{0\}$ for $R = [0, \infty)$ and empty for $R = \mathbb R$. For a set $s \subseteq R$ let $\ell(s)$ be the infimum of $\max(f(b) - f(a), 0)$ over all $a, b \in R$ with $s \setminus Z \subseteq (a, b]$, which is $\infty$ when there are no such $a, b$, and let $\ell(s) = 0$ if $R$ is empty. The Stieltjes measure of $f$ is the restriction to the Borel sets of the outer measure

$$s \mapsto \inf\Bigl\{\sum_{k \ge 0} \ell(s_k) : s \subseteq \bigcup_{k \ge 0} s_k\Bigr\},$$

the infimum over all sequences $(s_k)_{k \ge 0}$ of subsets of $R$ that cover $s$.
