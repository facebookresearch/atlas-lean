# Levin reductions (witness-preserving many-one reductions)

A Levin reduction maps instances and translates witnesses in both directions: it sends a witness for the original instance to one for its image and pulls back **any** witness for the image.

Let $B=\{0,1\}^*$ be the set of finite bitstrings, including the empty string, and let $R_1,R_2\subseteq B\times B$ be relations. A triple of functions $f:B\to B$ and $g,h:B\times B\to B$ is a **Levin reduction** from $R_1$ to $R_2$ exactly when all three functions are [polynomial-time computable](../../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md) under the canonical bitstring encodings (including the encoding of pairs) and, for every $x,w\in B$,

- if $(x,w)\in R_1$, then $(f(x),g(x,w))\in R_2$, and
- if $(f(x),w)\in R_2$, then $(x,h(x,w))\in R_1$.

For a relation $R$, write $L(R)=\{x:\exists w,\ (x,w)\in R\}$. The two witness maps give the two directions of $x\in L(R_1)\iff f(x)\in L(R_2)$, so $f$ is a Karp reduction. The reduction is **honest** if there is $\delta>0$ with $|f(x)|\ge|x|^{\delta}$ for all large $|x|$. A language $L(R)$ with its witness relation $R$ is NP-hard under Levin reductions if [SAT](../../../np-completeness/cook-levin/cook-levin-sat-np-complete.md), with canonical relation $R_{\mathrm{SAT}}=\{(\phi,v):\phi[v]=1\}$, Levin-reduces to $R$.

## Promise problems

For relations $R_Y\subseteq R_N$, the yes-instances are $L(R_Y)$ and the no-instances are $B\setminus L(R_N)$. Thus $R_N$ witnesses that an instance is **not** a no-instance. A Levin reduction between two such pairs uses polynomial-time maps $f,g,h$ as above, but the forward condition uses the yes relations and the backward condition uses the non-no relations: for every $x,w\in B$,

- if $(x,w)\in R^1_Y$, then $(f(x),g(x,w))\in R^2_Y$, and
- if $(f(x),w)\in R^2_N$, then $(x,h(x,w))\in R^1_N$.

A **randomized Levin reduction with $\epsilon$-error** uses polynomial-time maps $f(x;r_1)$, $g(x,w;r_1)$ and $h(x,w';r_1,r_2)$. Here $\epsilon$ is real, and the random strings $r_1$ and $r_2$ are independently uniform of lengths $\ell(|x|)$ and $m(|x|+|w'|)$, respectively, for polynomials $\ell,m$ with natural-number coefficients. The conditions are:

- For every $(x,w)\in R^1_Y$, with probability at least $1-\epsilon$ over $r_1$, both $(f(x;r_1),g(x,w;r_1))\in R^2_Y$ and, for every $w'$ with $(f(x;r_1),w')\in R^2_N$, $\Pr_{r_2}[(x,h(x,w';r_1,r_2))\in R^1_N]\ge 1-\epsilon$.
- For every $x\notin L(R^1_N)$, $\Pr_{r_1}[f(x;r_1)\in L(R^2_N)]\le\epsilon$.

## Expansion

Cook reductions use an oracle, Karp reductions map instances, and Levin's original notion additionally maps witnesses; most natural NP-completeness proofs, including the PCP theorem, are Levin reductions, and constructive applications such as zero-knowledge proofs of knowledge for all of NP need the witness maps. For a gap problem like GapMCSP the natural relations are: $R_Y$ pairs a truth table with a circuit of size at most the yes-threshold computing it, and $R_N$ pairs it with a circuit of size at most the no-threshold.

## Sources

- Noam Mazor and Rafael Pass, "Gap MCSP is not (Levin) NP-complete in Obfustopia", *39th Computational Complexity Conference (CCC 2024)*, LIPIcs, 2024, https://doi.org/10.4230/LIPIcs.CCC.2024.36 (Definitions 7, 9 and 10, Remark 8).
