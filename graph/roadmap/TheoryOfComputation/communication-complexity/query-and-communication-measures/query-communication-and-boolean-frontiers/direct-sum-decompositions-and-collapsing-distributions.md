# Direct-sum decompositions and collapsing distributions

Let $B$ be a finite set and $n, k \ge 1$.

- **Direct sum.** Let $f : (B^n)^k \to \{0, 1\}$, and write each argument as $\mathbf{x}_i = (x_{i,1}, \dots, x_{i,n}) \in B^n$, so that its $j$-th column is $(x_{1,j}, \dots, x_{k,j}) \in B^k$. If there are functions $g : \{0, 1\}^n \to \{0, 1\}$ and $h : B^k \to \{0, 1\}$ with

    $$f(\mathbf{x}_1, \dots, \mathbf{x}_k) = g\bigl(h(x_{1,1}, \dots, x_{k,1}), \dots, h(x_{1,n}, \dots, x_{k,n})\bigr)$$

    for all arguments, then $f$ is a *$g$-$h$-direct sum*. For a promise problem $f$ on a set $K_f \subseteq (B^n)^k$ of legal inputs and a promise problem $h$ on $K_h \subseteq B^k$, $f$ is a $g$-$h$-direct sum when this holds for every input in $K_f$ whose columns all lie in $K_h$.
- **Partition.** Random variables $\mathbf{X} = (X_1, \dots, X_k) \in B^k$ and a finite-valued random variable $D$ are given. The variable $D$ *partitions* $\mathbf{X}$ if, for every $d$ with $\Pr(D=d)>0$, the conditional distribution of $\mathbf{X}$ given $D = d$ is the product of the conditional distributions of $X_1, \dots, X_k$ given $D = d$.
- **Collapsing distribution.** Let $g : \{0, 1\}^n \to \{0, 1\}$ and $h : B^k \to \{0, 1\}$, and let $\mathbf{X} \in B^k$ be a random variable. The distribution of $\mathbf{X}$ is *collapsing for $g$ and $h$* if, for every $i \in \{1, \dots, n\}$, every $a \in B^k$ and every $(x_1, \dots, x_n) \in (B^k)^n$ with each $x_j$ in the support of $\mathbf{X}$ (for a promise problem $h$ on $K_h$, the support lies in $K_h$ and $a$ ranges over $K_h$),

    $$g\bigl(h(x_1), \dots, h(x_{i-1}), h(a), h(x_{i+1}), \dots, h(x_n)\bigr) = h(a).$$

## Sources

- A. Gronemeier, "Asymptotically optimal lower bounds on the NIH-multi-party information complexity of the AND-function and disjointness", *Proceedings of STACS 2009*, LIPIcs 3, pp. 505–516, 2009, <https://doi.org/10.4230/LIPIcs.STACS.2009.1846>: Section 2.4, Definitions 2.5, 2.6 and 2.7.
- Z. Bar-Yossef, T. S. Jayram, R. Kumar and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, <https://doi.org/10.1016/j.jcss.2003.11.006>: Section 5, the two-party decomposable functions on legal inputs $\mathcal{L}^n$ with a primitive $h$ on $\mathcal{L}$, mixtures of product distributions and collapsing distributions.
