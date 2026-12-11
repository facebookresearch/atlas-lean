# Compact conditional representation of a max-linear network

Fix a recursive max-linear Bayesian network $X=C^*\odot Z$ on a finite DAG $\mathcal D=(V,E)$ with unit innovation coefficients and mutually independent innovations with strictly positive continuous densities on $(0,\infty)$. For a possible context $X_K=x_K$, with $K\subseteq V$, let $\mathcal C$ be its source DAG, $E^-$ the redundant edges removed from the total impact graph, and $K^*$ the set of vertices fixed by the context. For $k\in K^*$ let $x_k$ be its forced value. Let $A=V\setminus K^*$ be the active vertices.

Use the following partition of $K^*$ from Proposition 3.18. A vertex $u$ belongs to $U$ when $x_u=c_{uk}^*x_k$ for some other $k\in K^*$; a vertex $h$ belongs to $H$ when it is a root of at least one compatible impact graph; and $L=K^*\setminus(U\cup H)$. Partition $L$ by equality of parent sets in $\mathcal C$ into $L_1,\ldots,L_m$, and pick one $\ell_t\in L_t$ per block. Write $\operatorname{pa}_{\mathcal C}(a)$ for the parents of $a$ in $\mathcal C$.

The conditional law of the active coordinates is represented by the maxima

$$
X_a=\alpha_a\vee Z_a\vee \bigvee_{j\in\operatorname{pa}_{\mathcal C}(a)}c_{aj}^*Z_j,
\qquad a\in A,
$$

where $\vee$ is maximum and the constants are

$$
\alpha_a=\bigvee_{k\in K^*}c_{ak}^*x_k\ \vee\!
\bigvee_{\substack{j\in A\\j\to a\in E^-}}c_{aj}^*
\bigwedge_{\substack{k\in K^*\\c_{kj}^*>0}}\frac{x_k}{c_{kj}^*}.
$$

The inner minimum is the tight bound $b_j$ on the innovation $Z_j$. It runs over every fixed vertex that $j$ reaches, not only over the children of $j$ in the original DAG. A removed edge $j\to a$ between active vertices occurs only in scenarios in which $j$ is fixed, that is $Z_j=b_j$, and there $X_a=c_{aj}^*b_j$. In every other scenario $X_a\ge c_{aj}^*b_j$ as well: otherwise $Z_j$ could take a value just below $b_j$ at which it wins $a$ without being fixed, and the edge would not have been removed.

In this representation the law of $Z$ is the law of the independent innovations conditioned by the individual bounds and the following maximum equations:

$$
\begin{aligned}
Z_i &\le \bigwedge_{\substack{k\in K^*\\c_{ki}^*>0}} x_k/c_{ki}^* &&(i\in V),\\
x_h &= Z_h\vee\bigvee_{j\in\operatorname{pa}_{\mathcal C}(h)}c_{hj}^*Z_j &&(h\in H),\\
x_{\ell_t} &= \bigvee_{j\in\operatorname{pa}_{\mathcal C}(\ell_t)}c_{\ell_tj}^*Z_j &&(1\le t\le m).
\end{aligned}
$$

Use $0$ for the empty maximum and $+\infty$ for the empty upper-bound minimum. Conditioning is in the sense of the specified density-based conditional law at a possible context, not division by the probability of an exact-value event. Under this law, compatible minimum-rank scenarios have positive weights. Every innovation term in the active-coordinate formula or the maximum equations can attain its displayed maximum with positive probability under the conditional law. Distinct maximum equations involve disjoint groups of innovations; the single-coordinate bounds do not join those groups, which are independent under the conditional law.

## Depends on

- [Source DAG of a possible max-linear context](max-linear-source-dag.md)
- [Regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)

## Proof depends on

- [Kleene star max-times path-weight representation of max-linear SCMs](kleene-star-max-times-path-weights.md): the context imposes bounds on the original max-times representation before the redundant equations are removed.

## Sources

- C. Améndola, C. Klüppelberg, S. L. Lauritzen, and N. M. Tran, *Conditional independence in max-linear Bayesian networks*, Annals of Applied Probability 32 (2022), 1–45, [DOI:10.1214/21-AAP1670](https://doi.org/10.1214/21-AAP1670), Proposition 3.18, Theorem 4.3, equations (4.5)–(4.9), and Corollary 4.5.
