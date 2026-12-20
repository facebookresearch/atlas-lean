# Generic identifiability of latent structure models via Kruskal's theorem

This is the fixed-positive-mixing-proportions clause of Allman, Matias and Rhodes's Theorem 4.

Let $r\ge 1$ and $p\ge 3$ be integers. For each positive integer $m$, write $[m]=\{1,\ldots,m\}$. For $j\in[p]$, let $k_j\ge 1$ be the number of states of the observed variable $X_j$. Fix a vector $\pi=(\pi_1,\ldots,\pi_r)$ with $\pi_i>0$ for every $i\in[r]$ and $\sum_{i=1}^r\pi_i=1$. The hidden class $Z$ takes values in $[r]$ with probabilities $\pi_i$. Given $Z=i$, the $X_j$ are mutually independent, with $q_{ij}(u)=\Pr(X_j=u\mid Z=i)$ for $u\in[k_j]$.

Let $H$ be the real affine space of arrays $q=(q_{ij}(u))_{i\in[r],\,j\in[p],\,u\in[k_j]}$ satisfying $\sum_{u=1}^{k_j}q_{ij}(u)=1$ for every $i,j$, and let $\Theta\subseteq H$ be the set of arrays with nonnegative entries. The observed law associated with $q\in\Theta$ is

$$
P_q(x_1,\ldots,x_p)=\sum_{i=1}^r\pi_i\prod_{j=1}^p q_{ij}(x_j),\qquad (x_1,\ldots,x_p)\in\prod_{j=1}^p[k_j].
$$

Suppose $[p]$ has a partition into three nonempty blocks $S_1,S_2,S_3$. Set $\kappa_b=\prod_{j\in S_b}k_j$ for $b\in[3]$, and suppose

$$
\min(r,\kappa_1)+\min(r,\kappa_2)+\min(r,\kappa_3)\ge 2r+2.
$$

Then there is a proper algebraic subset $E\subsetneq H$ such that, for every $q\in\Theta\setminus E$ and every $q'\in\Theta$ with $P_q=P_{q'}$, there is a permutation $\sigma$ of $[r]$ satisfying $\pi_{\sigma(i)}=\pi_i$ and $q'_{ij}(u)=q_{\sigma(i)j}(u)$ for all $i,j,u$. Here a proper algebraic subset is the common zero set in $H$ of finitely many real polynomials that do not all vanish identically on $H$. Thus possible failures of identifiability lie in a set of Lebesgue measure zero in the affine parameter coordinates. When the fixed weights are pairwise distinct, the only weight-preserving permutation is the identity.

## Proof depends on

- [Conditional independence and row-wise tensor products](conditional-independence-and-row-wise-tensor-products.md) — form the conditional probability table for each block and recover the original conditional marginals from its rows.
- [Generic Kruskal rank of stochastic row-wise tensor products](generic-kruskal-rank-of-stochastic-row-products.md) — obtain Kruskal rank $\min(r,\kappa_b)$ for every block outside a proper algebraic subset. The rank conditions involve only the conditional tables, not the fixed weights.
- [Kruskal's rank criterion for three-variable latent class models](kruskal-criterion-for-three-variable-latent-class-models.md) — recover the three block tables and their weights up to a common permutation. Since both representations use the same ordered weight vector, that permutation must preserve the weights.

## Remarks

[Generic identifiability of latent class models](../../../../../Biology/phylogenetics/inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/identifiability-of-latent-structure-models/generic-identifiable.md) is the companion statement in which the mixing proportions are among the unknown parameters.

The paper treats the following applications as separate results:

- **Stationary hidden Markov models (Theorem 6).** Let the hidden chain have $r$ states, transition matrix $A$, and a stationary initial law. Given the hidden path, the observations are independent, and the distribution of the observation at each time is the row of a common $r\times\kappa$ emission matrix $B$ indexed by the hidden state at that time. With $r$ and the number $\kappa$ of observable states fixed, the joint law of $2k+1$ consecutive observations generically determines $A$ and $B$ up to a simultaneous relabeling of the hidden states whenever the nonnegative integer $k$ satisfies $\binom{k+\kappa-1}{\kappa-1}\ge r$. The three observed blocks are the past block, the middle observation, and the future block, which are mutually independent given the middle hidden state.
- **Two-class random graph mixtures (Theorem 7).** In an undirected graph on $n\ge 16$ labeled vertices, assign each vertex an independent hidden class with common probabilities $\rho_1,\rho_2>0$ summing to $1$. Conditional on the classes, edge indicators for distinct unordered vertex pairs are independent, and a pair with classes $a,b\in\{1,2\}$ has edge probability $p_{ab}=p_{ba}\in[0,1]$. If $p_{11},p_{12},p_{22}$ are pairwise distinct, the graph law determines the class probabilities and the connection probabilities up to swapping the two classes. This conclusion holds at every parameter satisfying the hypotheses, not only generically.
- **Nonparametric mixtures of product measures (Theorem 8).** Let $s\ge 1$ be a known number of components and let $d\ge 3$ be the number of coordinates. On $\mathbb R^d$, consider $P=\sum_{i=1}^s w_i\bigotimes_{j=1}^d\mu_i^j$, with $w_i>0$, $\sum_{i=1}^s w_i=1$, and each $\mu_i^j$ a Borel probability measure on $\mathbb R$. If, for every $j$, the family $(\mu_i^j)_{i=1}^s$ is linearly independent in the real vector space of finite signed measures, then $P$ determines the weights and factor measures up to a common permutation of components.
- **Nonparametric mixtures with independent blocks (Theorem 9).** The analogous pointwise conclusion holds for $d\ge 3$ blocks of positive integer dimensions $b_1,\ldots,b_d$, with each $\mu_i^j$ now an absolutely continuous probability measure on $\mathbb R^{b_j}$ and with linear independence of the $s$ factor measures in each block. The mixture law is on $\prod_{j=1}^d\mathbb R^{b_j}$; no independence among coordinates within an individual block is required.

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure models with many observed variables*, Annals of Statistics 37 (2009), 3099–3132, §2 (algebraic terminology, arXiv p. 8), §5 (Theorem 4, arXiv p. 13), and §8 (proof, arXiv pp. 22–24). The separate applications are Theorem 6 in §6.1, Theorem 7 in §6.2, and Theorems 8–9 in §7 (arXiv pp. 15, 17–19). <https://arxiv.org/pdf/0809.5032>
