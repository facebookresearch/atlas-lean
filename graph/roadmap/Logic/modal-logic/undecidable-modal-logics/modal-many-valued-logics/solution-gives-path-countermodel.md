# A PCP solution gives a finite path countermodel

Let $P$ be a numerical Post correspondence instance, and let $(\Gamma_P,\varphi_P)$ be its three-variable modal encoding. Let $\mathsf A$ be a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound. If $i_1,\ldots,i_k$ solves $P$ with common concatenation of numerical code $r$, choose $A\in\mathsf A$ and $a\in A$ with $a^{r+1}<a^r$. On the $k$ worlds $v_1,\ldots,v_k$, take exactly the edges $v_jRv_{j-1}$ for $2\le j\le k$. Assign $z$ the value $a$ at each world and assign at $v_j$ the values

$$
e(v_j,x)=a^{x_{i_1}\mathbin{\smallfrown}\cdots\mathbin{\smallfrown}x_{i_j}},\qquad
e(v_j,y)=a^{y_{i_1}\mathbin{\smallfrown}\cdots\mathbin{\smallfrown}y_{i_j}},
$$

where $\smallfrown$ denotes concatenation of numbers in base $s$. The resulting model is in $\mathcal L_{\mathsf A}$, satisfies $\Gamma_P$ globally, and has $e(v_k,\varphi_P)<1$.

## Depends on

- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Finite successor-path frames](successor-path-frames.md)

## Proof depends on

None.

## Expansion

- Prove that $a^{n}a^{m}=a^{n+m}$ and $(a^{n})^{m}=a^{nm}$ for every $a\in A$ and $n,m\in\mathbb N$ (stated without proof in Vidal, 2022, proof of Theorem 3.2).
- Prove that $(a^{X})^{s^{m}}\,a^{w}=a^{X\mathbin{\smallfrown}w}$ when $w$ has $m$ base-$s$ digits (Vidal, 2022, proof of Theorem 3.2).
- Prove that in this model $\neg\square 0$ takes the value $0$ at $v_1$ and $1$ at every other world (Vidal, 2022, proof of Theorem 3.2).
- Prove that the formulas $\neg\square 0\to(\square p\leftrightarrow\lozenge p)$ and $\neg\square 0\to(z\leftrightarrow\square z)$ of $\Gamma_P$ hold at every world (Vidal, 2022, proof of Theorem 3.2).
- Prove that the disjunction in $\Gamma_P$ holds at $v_1$ (Vidal, 2022, proof of Theorem 3.2).
- Prove that the disjunction in $\Gamma_P$ holds at $v_j$ for $2\le j\le k$ (Vidal, 2022, proof of Theorem 3.2).
- Prove that $e(v_k,x)=e(v_k,y)$ (Vidal, 2022, proof of Theorem 3.2).
- Prove that $e(v_k,xz)<e(v_k,x)$ (Vidal, 2022, proof of Theorem 3.2).

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, proof of Theorem 3.2, implication (1) ⇒ (4) (pp. 1586–1587).
