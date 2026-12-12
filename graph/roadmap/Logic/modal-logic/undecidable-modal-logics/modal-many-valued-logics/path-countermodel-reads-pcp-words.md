# Reading PCP word codes from a path countermodel

Let $P$ be a numerical Post correspondence instance, and let $(\Gamma_P,\varphi_P)$ be its three-variable modal encoding. Let $\mathsf A$ be a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound. Let a safe $A$-Kripke model, $A\in\mathsf A$, consist of $k\ge1$ worlds $u_1,\ldots,u_k$ with exactly the edges $u_{j+1}Ru_j$ for $1\le j<k$. Suppose $M\models\Gamma_P$ and $e(u_k,\varphi_P)<1$. For $a=e(u_k,z)$ there exist tile indices $i_1,\ldots,i_k\in\{1,\ldots,n\}$ such that for each $1\le j\le k$,

$$
e(u_j,x)=a^{x_{i_1}\mathbin{\smallfrown}\cdots\mathbin{\smallfrown}x_{i_j}},\qquad
e(u_j,y)=a^{y_{i_1}\mathbin{\smallfrown}\cdots\mathbin{\smallfrown}y_{i_j}}.
$$

At each $u_j$ the two values are equal if and only if the two corresponding concatenations are equal.

## Depends on

- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Finite successor-path frames](successor-path-frames.md)

## Proof depends on

- [The PCP parameter is constant on a rooted countermodel](constant-z.md)

## Expansion

Use a single disjunct of (3) for both variables at each world, then the arithmetic of the concatenations and the monoid power identities. For the equality test, isolate stabilization of powers and the growth of the encoded prefixes along this path, and use the strict drop required at the root by the failure of $\varphi_P$.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, Lemma 3.9 and its proof (pp. 1590–1591); the proof selects indices from $\{1,\ldots,n\}$.
