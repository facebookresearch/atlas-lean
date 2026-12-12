# Weighted extraction and contraction of coloured subforests

For a decorated forest $\tau=(F,c,\mathfrak n,\mathfrak o,\mathfrak e)$ using colours $0,1,2$, let $\mathcal A_1(F,c)$ comprise the subforests containing $F_1$ and disjoint from $F_2$. Let $\mathcal A_2(F,c)$ comprise those containing $F_2$, meeting each nonempty component $T$ of $F$ in a connected subforest containing its root, and containing or avoiding each component of $F_1$ in its entirety. Write $c\cup_i A$ for recolouring $A$ with colour $i$.

For a subforest $A$, let $\partial(A,F)$ be the edges outside $A$ whose parent belongs to $A$. For a function $f$ on edges let $\pi f(x)=\sum_{(x,y)\in E_F}f(x,y)$. In (3.7), $\mathfrak n_A$ ranges over node multiindices supported on $N_A$ with $0\le\mathfrak n_A\le\mathfrak n$, and $\varepsilon$ over edge multiindices supported on $\partial(A,F)$, extended by zero. Use $\mathfrak e_A^F=\mathfrak e\mathbf 1_{E_F\setminus E_A}$. The triangular operator $\Delta_i$ is

$$
\begin{aligned}
\Delta_i\tau={}&\sum_{A\in\mathcal A_i(F,c)}\sum_{\mathfrak n_A,\varepsilon}
  \frac{1}{\varepsilon!}\binom{\mathfrak n}{\mathfrak n_A}
  (A,c|_A,(\mathfrak n_A+\pi\varepsilon)|_{N_A},\mathfrak o|_{N_A},\mathfrak e|_{E_A})\\
 &\qquad\otimes(F,c\cup_i A,\mathfrak n-\mathfrak n_A,
   \mathfrak o+\mathfrak n_A+\pi(\varepsilon-\mathfrak e|_{E_A}),
   \mathfrak e_A^F+\varepsilon),
\end{aligned}
$$

where edge restrictions in $\pi$ are zero-extended and the multinode binomial and factorial are products of the coordinatewise ones. The bigrading of a forest is $(\sum_{e,j}\mathfrak e(e)_j,b)$, where $b$ counts the colour-zero edges and non-root colour-zero vertices. The space consists of formal sums of homogeneous components with the second index bounded for each element. The graded pieces of its tensor product are the sums of tensor products of pieces whose bidegrees add to the output degree. The Taylor sum is interpreted in that tensor space, not as an a priori finite sum of trees.

For contraction $K$, identify vertices joined by a path of positive-colour edges, remove the contracted edges, and retain the colour of each contracted component at its image vertex. At a contracted vertex $[x]$ the new polynomial label is $\sum_{y\in[x]}\mathfrak n(y)$ and its extended label is

$$
\sum_{y\in[x]}\mathfrak o(y)+\sum_{e\in E_F\cap[x]^2}t(e),
$$

where $t(e)$ is a basis element of $\mathbb Z(L)$. Surviving edges retain their derivative labels. On the class $\mathcal F_i$ of forests using colours at most $i$ with $F,F_i\in\mathcal A_i(F,c)$, partition the forest into the components entirely of colour $i$ and all other components. The operator $\Pi_i$ replaces the first group by one vertex of colour $i$, with their total polynomial label and zero extended label, and leaves the other components unchanged. Let $\widehat P_i$ erase the extended labels on every colour-$i$ component containing a root of the forest. The contractions used on the colour-restricted spaces are $K_i=\Pi_i K$ and $\widehat K_i=\widehat P_i\Pi_i K$.

## Depends on

- [Decorated rooted forests for regularity structures](decorated-rooted-forests.md)

## Sources

- Y. Bruned, M. Hairer, and L. Zambotti, *Algebraic renormalisation of regularity structures*, Invent. Math. 215 (2019), 1039–1156, §2.3, (3.7)–(3.8), Definition 3.18 with (3.33) and (3.39), and Definition 4.1, pp. 1056–1059, 1063–1064, 1077–1080, 1089–1090, [published article](https://doi.org/10.1007/s00222-018-0841-x).
