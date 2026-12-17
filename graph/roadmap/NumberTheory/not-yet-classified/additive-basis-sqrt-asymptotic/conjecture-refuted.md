# Conjecture refuted

Let $g(n)$ be the least size of a set $A\subseteq\{0,\dots,n\}$ such that every $m\le n$ is a sum $a+b$ with $a,b\in A$ (an additive basis of $\{0,\dots,n\}$). Then $g(n)/(2\sqrt n)$ does not tend to $1$ as $n\to\infty$: the conjecture $g(n)\sim2\sqrt n$ is false.

## Remarks

The source poses the problem as follows (Erdős Problem 791): with $g(n)$ the least size of a set $A\subseteq \{0,\ldots,n\}$ such that $\{0,\ldots,n\}\subseteq A+A$, estimate $g(n)$, and in particular decide whether $g(n)\sim 2n^{1/2}$.

**The source's claims beyond the statement above.** The problem page (Erdős Problem 791) records the best bounds now known, $(2.181\cdots+o(1))n\leq g(n)^2 \leq (3.458\cdots+o(1))n$, the lower one due to Yu [Yu15] and the upper one to Kohonen [Ko17], and notes that Mrose [Mr79] disproved $g(n)\sim 2n^{1/2}$ with a construction giving $g(n)^2 \leq \frac{7}{2}n$. Kohonen states Mrose's result asymptotically, for the maximal range $n(k)=\max_{|A|=k}n(A)$ of an additive 2-basis $A$ of size $k$, a set $A$ of non-negative integers being an additive 2-basis of size $k=|A|$ and range $n=n(A)$ when its sumset $A+A$ covers $0,1,\ldots,n$ but misses $n+1$: Mrose's explicit construction [4] gives the lower bound $\liminf_{k\to\infty}\frac{n(k)}{k^{2}}\geq 2/7>0.2857$ (Section 1), the size including the zero element that every such basis needs (Section 1). His own construction raises this to $\liminf_{k\to\infty}\frac{n(k)}{k^{2}}\geq 85/294>0.2891$ (Section 1, (1)).

The problem database lists problem 791 with status "open" (last update 2025-08-31); the problem also asks to estimate $g(n)$, which the statement does not address.

## Sources

- T. F. Bloom, "Erdős Problem #791" (last edited 24 September 2025), <https://www.erdosproblems.com/791>.
- J. Kohonen, "An improved lower bound for finite additive 2-bases", *J. Number Theory* 174 (2017), 518–524, <https://doi.org/10.1016/j.jnt.2016.11.011>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1606.04770v2.
- J. Kohonen, "An improved lower bound for finite additive 2-bases", preprint arXiv:1606.04770v2 (2017), Section 1, <https://arxiv.org/abs/1606.04770v2>.
- A. Mrose, "Untere Schranken für die Reichweiten von Extremalbasen fester Ordnung", *Abh. Math. Semin. Univ. Hambg.* 48 (1979), 118–124, <https://doi.org/10.1007/BF02941296>, as stated by Kohonen ([4]) and the problem page ([Mr79]).
- The problem database's entry for problem 791, `data/problems.yaml` of teorth/erdosproblems at commit 3c68f89625581208d3f2b47d754403d5893ee74b, <https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/data/problems.yaml>.
