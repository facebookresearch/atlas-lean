# Translating LTL from the root convention of A₀ to split-input traces

Let $a,b,c,d$ be distinct propositions. In architecture $A_0$ take the root direction to be $\emptyset$, so neither input signals a start at the root. Fix arbitrary local strategies $f_c:(2^{\{a\}})^*\to 2^{\{c\}}$ and $f_d:(2^{\{b\}})^*\to 2^{\{d\}}$. For an infinite sequence $w$ of subsets of $\{a,b\}$, let $o_n$ be the union of the two outputs on the first $n$ letters of $w$ projected to the respective local inputs. In particular $o_0=f_c(\varepsilon)\cup f_d(\varepsilon)$. Write $u$ for the path labels in the computation tree of $A_0$ and $v$ for the split-input trace:

$$
u_0=o_0,\qquad u_{n+1}=w_n\cup o_{n+1},\qquad v_n=w_n\cup o_n\quad(n\ge 0).
$$

Define two maps $B,R$ on LTL formulas over these four propositions. Both preserve $\top$ and commute with negation and conjunction. The map $B$ fixes $a,b$, sends $c,d$ to $\mathbf X c,\mathbf X d$ respectively, and commutes with next and until. The map $R$ sends $a,b$ to $\bot$, fixes $c,d$, and has temporal clauses

$$
\begin{aligned}
R(\mathbf X\psi)&=B(\psi),\\
R(\psi\mathbin{\mathbf U}\chi)&=R(\chi)\vee\bigl(R(\psi)\wedge B(\psi\mathbin{\mathbf U}\chi)\bigr).
\end{aligned}
$$

The translation $\varphi\mapsto R(\varphi)$ is computable on finite formula trees. For every $\varphi$, every pair of strategies and every $w$, with atoms evaluated by membership and both words read from position zero,

$$
u\models\varphi\quad\Longleftrightarrow\quad v\models R(\varphi).
$$

In particular, unrestricted LTL realizability on $A_0$ with this root direction reduces to split-input LTL realizability without changing the strategies.

## Depends on

- [Distributed architectures and uniform distributed synthesis](../lower-bounds-for-hyperltl-and-hyperctl-star/distributed-architectures-and-synthesis.md)
- [Encoding split-input LTL synthesis in universal HyperLTL](split-input-synthesis-to-hyperltl.md)
- [Formulas of linear temporal logic](../../linear-temporal-logic/formula.md)
- [Falsity in LTL](../../linear-temporal-logic/bot.md)
- [Disjunction in LTL](../../linear-temporal-logic/or.md)
- [Satisfaction of LTL formulas on ω-words](../../linear-temporal-logic/satisfies.md)

## Proof depends on

- [Expansion law for until](../../linear-temporal-logic/until-expansion.md)

## Expansion

Separate the computability of the two syntax maps from the comparison of suffixes: for every $n\ge 0$, compare a formula at position $n+1$ of $u$ with its $B$-image at position $n$ of $v$. The root comparison for $R$ must retain the empty-history outputs even when $w_0$ is nonempty.

## Sources

- The translation and its correctness are derived here. For the computation-tree convention only: B. Finkbeiner and S. Schewe, “Uniform Distributed Synthesis”, LICS 2005, doi:10.1109/LICS.2005.53, [authors' PDF](https://finkbeiner.groups.cispa.de/_assets/paper.BUE6QkoK.pdf), Figure 1(a), Section 2, pp. 2–3 (composition, directions and computation tree), and Section 5, proof of Lemma 5.1, p. 9 (start commands). Section 2 designates a root direction without specifying its value.
- For the strategy traces and the split of inputs and outputs only: B. Finkbeiner, C. Hahn, P. Lukert, M. Stenger and L. Tentrup, “Synthesizing Reactive Systems from Hyperproperties”, CAV 2018, doi:10.1007/978-3-319-96145-3_16, [arXiv:1905.13511v1](https://arxiv.org/abs/1905.13511v1), Section 2 (strategies), p. 4, and Section 3, Figure 1(a) and proof of Theorem 2, p. 6.
