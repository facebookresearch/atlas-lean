# The problem ETR and the class $\exists\mathbb{R}$

The first-order theory of the reals has formulas built from variables $X_1, X_2, \dots$, which range over $\mathbb{R}$, the constants $0$ and $1$, the operations $+$, $-$ and $\cdot$, the relations $=$, $<$ and $\le$, the connectives $\wedge$, $\vee$ and $\neg$, the quantifiers $\forall$ and $\exists$, and parentheses, all with their usual meaning on the real numbers. The length of a formula is its number of symbols. An integer constant $k \ge 2$ can be written with $O(\log k)$ symbols through its binary expansion, whereas a power $X^k$ only abbreviates a product of $k$ factors, and a polynomial counts with the symbols it is written with, not with those of its expansion into monomials. A sentence is a formula in which every variable is bound by a quantifier. An existential sentence is a sentence of the form

$$
(\exists X_1)(\exists X_2) \cdots (\exists X_n)\, \Phi(X_1, \dots, X_n)
$$

with $\Phi$ quantifier-free; it is true exactly when some point of $\mathbb{R}^n$ satisfies $\Phi$.

ETR (short for existential theory of the reals) denotes the decision problem whose instances are the existential sentences and whose yes-instances are the true ones. A decision problem $A$ reduces to a decision problem $B$ in polynomial time when there is a [polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md) from $A$ to $B$, a polynomial-time computable map $f$ on instances such that $x$ is a yes-instance of $A$ if and only if $f(x)$ is a yes-instance of $B$. The class $\exists\mathbb{R}$ is made of all decision problems with a polynomial-time reduction to ETR. A decision problem $B$ is $\exists\mathbb{R}$-hard if ETR reduces to $B$ in polynomial time, and $\exists\mathbb{R}$-complete if it is $\exists\mathbb{R}$-hard and belongs to $\exists\mathbb{R}$.

## Remarks

The source's claims beyond the statement above. ETR is $\exists\mathbb{R}$-complete by definition (Matoušek, §3, p. 8). ETR is NP-hard, which gives $\mathrm{NP} \subseteq \exists\mathbb{R}$, and ETR can be decided in polynomial space, a result of Canny, which gives $\exists\mathbb{R} \subseteq \mathrm{PSPACE}$ (Abrahamsen, Adamaszek and Miltzow, §1.2, p. 4; Matoušek, §2, p. 7).

## Depends on

- [Polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None.

## Sources

- J. Matoušek, *Intersection graphs of segments and $\exists\mathbb{R}$*, expository paper, arXiv:1406.2636v1, 2014: §2, p. 5, for the symbols of formulas, their meaning over the reals and sentences; p. 6, for the length of a formula, integer constants written in binary, powers as repeated products and polynomials that are not expanded; p. 7, for ETR and its decision in polynomial space, credited to Canny; §3, p. 8, for $\exists\mathbb{R}$, defined through polynomial-time many-one reductions to ETR as for NP, with ETR complete for $\exists\mathbb{R}$ by definition. <https://arxiv.org/abs/1406.2636v1>
- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:[10.1145/3486220](https://doi.org/10.1145/3486220) (not read; unverified), and in Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 65–73, doi:[10.1145/3188745.3188868](https://doi.org/10.1145/3188745.3188868) (not read; unverified); read in the full version arXiv:1704.06969v4, whose numbering and pages are used: §1.2, p. 4, for the symbols used, the existential theory of the reals, ETR, the class $\exists\mathbb{R}$ and the inclusions $\mathrm{NP} \subseteq \exists\mathbb{R} \subseteq \mathrm{PSPACE}$; §3, p. 11, where $\exists\mathbb{R}$-hardness is shown by polynomial-time reductions starting from ETR. <https://arxiv.org/abs/1704.06969v4>
