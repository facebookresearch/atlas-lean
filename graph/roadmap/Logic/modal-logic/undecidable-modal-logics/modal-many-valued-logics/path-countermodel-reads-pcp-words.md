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

- Prove that at $u_1$, which has no successors, the disjunction in $\Gamma_P$ and the linearity of $A$ give a single index $i_1$ with $e(u_1,x)=a^{x_{i_1}}$ and $e(u_1,y)=a^{y_{i_1}}$ (Vidal, 2022, proof of Lemma 3.9).
- Prove that if $1 \le r < k$, $e(u_r,x)=a^{X}$ and $e(u_r,y)=a^{Y}$, then the disjunction in $\Gamma_P$ at $u_{r+1}$, whose only successor is $u_r$, gives an index $i$ with $e(u_{r+1},x)=(a^{X})^{s^{m}}\,a^{x_{i}}$ and $e(u_{r+1},y)=(a^{Y})^{s^{m'}}\,a^{y_{i}}$, where $m$ and $m'$ are the numbers of base-$s$ digits of $x_i$ and $y_i$ (Vidal, 2022, proof of Lemma 3.9).
- Prove that $(a^{X})^{s^{m}}\,a^{w}=a^{X\mathbin{\smallfrown}w}$ when $w$ has $m$ base-$s$ digits (Vidal, 2022, proof of Lemma 3.9).
- Prove that in $A$, if $a^{X}=a^{Y}$ for natural numbers $X<Y$, then $a^{n}=a^{X}$ for every $n\ge X$ (Vidal, 2022, proof of Lemma 3.9).
- Prove that if at some $u_j$ the two concatenations differ but $e(u_j,x)=e(u_j,y)$, then $e(u_k,x)\,a=e(u_k,x)$ (Vidal, 2022, proof of Lemma 3.9).
- Prove that $e(u_k,\varphi_P)<1$ forces $e(u_k,x)\,a<e(u_k,x)$ (Vidal, 2022, proof of Lemma 3.9).

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, Lemma 3.9 and its proof (pp. 1590–1591); the proof selects indices from $\{1,\ldots,n\}$.
