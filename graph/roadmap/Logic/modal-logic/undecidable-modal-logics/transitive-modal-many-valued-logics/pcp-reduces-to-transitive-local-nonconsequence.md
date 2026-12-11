# Post correspondence reduces to transitive local nonconsequence

Let $\mathsf{A}$ be a class of weakly saturated $\mathrm{FL}_{ew}$-chains [with no uniform contraction bound](../modal-many-valued-logics/unbounded-noncontractivity.md). Let $s \geq 2$ be a base and, for natural numbers $\mathtt{x}$ and $\mathtt{y}$, let $\mathtt{x}\mathtt{y} = \mathtt{x} \cdot s^{\lVert \mathtt{y} \rVert} + \mathtt{y}$ be their concatenation, where $\lVert \mathtt{y} \rVert$ is the number of digits of $\mathtt{y}$ in base $s$. An instance of the Post correspondence problem in base $s$ is a list $P = \langle (\mathtt{v}_1, \mathtt{w}_1), \dots, (\mathtt{v}_m, \mathtt{w}_m) \rangle$ of pairs of natural numbers, no two of them equal, and a solution of $P$ is a sequence $i_1, \dots, i_k$ of indices in $\{1, \dots, m\}$ with $\mathtt{v}_{i_1}\mathtt{v}_{i_2} \cdots \mathtt{v}_{i_k} = \mathtt{w}_{i_1}\mathtt{w}_{i_2} \cdots \mathtt{w}_{i_k}$. The page assumes that every $\mathtt{v}_i$ and every $\mathtt{w}_i$ is positive, and that a solution has $k \geq 1$ indices.

For three distinct variables $y$, $v$ and $w$, let $\Gamma_P$ be the set of the following three [many-valued modal formulas](../modal-many-valued-logics/modal-formula.md), in which $\alpha\beta$ is the product $\alpha \cdot \beta$ and $\alpha^n$ the $n$-fold product of $\alpha$:

1. $\square y \leftrightarrow \lozenge y$;
2. $\square \bigvee_{1 \leq i \leq m} \big((v \leftrightarrow (\square v)^{s^{\lVert \mathtt{v}_i \rVert}} y^{\mathtt{v}_i}) \wedge (w \leftrightarrow (\square w)^{s^{\lVert \mathtt{w}_i \rVert}} y^{\mathtt{w}_i})\big)$;
3. $\square(\square(vw) \to \square v \cdot \square w)$;

and let $\varphi_P = (v \leftrightarrow w) \to (y \vee (vw \to vwy))$. Then the following are equivalent, where $\vdash^l$ is [local consequence](../modal-many-valued-logics/local-consequence.md) and $4K_{\mathsf{A}}$ and $\omega 4K_{\mathsf{A}}$ are the classes of [transitive safe models](transitive-safe-kripke-models.md) over $\mathsf{A}$ and of their finite members:

1. $P$ has a solution;
2. $\Gamma_P \nvdash^l_{4K_{\mathsf{A}}} \square\varphi_P$;
3. $\Gamma_P \nvdash^l_{\omega 4K_{\mathsf{A}}} \square\varphi_P$.

## Remarks

The source states: "**Proposition 3.9.** *Let $P$ be an instance of the Post Correspondence Problem. Then the following are equivalent: (1) $P$ is satisfiable; (2) $\Gamma_P \nvdash_{4\mathbb{K}_{\mathcal{A}}} \square\varphi_P$; (3) $\Gamma_P \nvdash_{\omega 4\mathbb{K}_{\mathcal{A}}} \square\varphi_P$.*" (p. 12).

On the class of algebras, the source states: "we let $\mathcal{A}$ to be a class of weakly-archimedean linearly ordered $\mathbf{FL_{ew}}$ algebras such that for any $n \in \omega$ there is some $\mathbf{A}_n \in \mathcal{A}$ such that $\mathbf{A}_n$ is non n-contractive. That is to say, there is some $a \in A_n$ such that $a^{n+1} < a^n$." (p. 6), where "$\mathbf{A}$ is ***weakly-archimedean*** if for any two elements $a, b \in A$, if $a \leqslant b^n$ for all $n \in \omega$ then $ab = a$." (Definition 2.2, p. 4).

On the instances, the source states: "An instance $P$ of the PCP consists on a list $\langle \mathtt{v}_1, \mathtt{w}_1 \rangle \dots \langle \mathtt{v}_n, \mathtt{w}_n \rangle$ of pairs of numbers without repetitions in some base $s \geqslant 2$. A solution for $P$ is a sequence of indices $i_1, \dots, i_k$ with $1 \leqslant i_j \leqslant n$ such that $\mathtt{v}_{i_1}\mathtt{v}_{i_2} \dots \mathtt{v}_{i_k} = \mathtt{w}_{i_1}\mathtt{w}_{i_2} \dots \mathtt{w}_{i_k}$." (Definition 2.8, p. 6), with the footnote "That is, for each $1 \leqslant i \neq j \leqslant n$ either $\mathtt{v}_i \neq \mathtt{v}_j$ or $\mathtt{w}_i \neq \mathtt{w}_j$." (p. 6), and its proof of Lemma 3.3 uses that "$P$ does not have empty words" (p. 8). Of formula (2) it states: "Indeed, do not forget that (2) determines with the same index the value of $v$ and that of $w$." (p. 11).

## Depends on

- [Bounded commutative integral residuated lattice](../modal-many-valued-logics/flew-algebra.md)
- [Classes with no uniform contraction bound](../modal-many-valued-logics/unbounded-noncontractivity.md)
- [Weak saturation](../modal-many-valued-logics/weakly-saturated.md)
- [Many-valued modal formula](../modal-many-valued-logics/modal-formula.md)
- [Local consequence in many-valued Kripke models](../modal-many-valued-logics/local-consequence.md)
- [Transitive safe many-valued Kripke models](transitive-safe-kripke-models.md)

## Proof depends on

None.

## Sources

- A. Vidal, "On transitive modal many-valued logics", *Fuzzy Sets and Systems* 407:97–114, 2021, [doi:10.1016/j.fss.2020.01.011](https://doi.org/10.1016/j.fss.2020.01.011); read as [arXiv:1904.01407v1](https://arxiv.org/abs/1904.01407v1), whose numbering and page numbers are used here: Section 2, Definitions 2.2 and 2.8, pp. 4–6, and Section 3, pp. 6–13 (the class $\mathcal{A}$, the formulas $\Gamma_P$ and $\varphi_P$, Lemmas 3.2 to 3.7, Corollary 3.8 and Proposition 3.9 with its proof).
