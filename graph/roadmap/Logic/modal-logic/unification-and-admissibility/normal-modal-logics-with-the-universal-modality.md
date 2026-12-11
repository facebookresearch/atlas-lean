# Normal modal logics with the universal modality

A normal modal logic with the universal modality is a set of formulas in a language with a relational box $\Box$ and a universal box $\forall$ that contains the axioms of $\mathbf{K}$ for both boxes and the S5 axioms for $\forall$, with $\forall p \to \Box p$. The least such logic is $\mathbf{K}_u$; adding $\Box p \to \Box\Box p$ gives $\mathbf{K4}_u$.

The language $\mathcal{L}$ has infinitely many propositional variables $p_0, p_1, \dots$, the Boolean connectives $\wedge, \neg$ (and the derived $\vee, \to, \bot$), and two unary modal operators $\Box$ and $\forall$, with duals $\Diamond = \neg\Box\neg$ and $\exists = \neg\forall\neg$.

A *normal modal logic with the universal modality* is a set $L$ of $\mathcal{L}$-formulas that contains all propositional tautologies and the axioms

$$
\Box(p \to q) \to (\Box p \to \Box q), \quad \forall(p \to q) \to (\forall p \to \forall q), \quad \forall p \to p, \quad \forall p \to \forall\forall p, \quad p \to \forall\exists p, \quad \forall p \to \Box p,
$$

and is closed under modus ponens, the necessitation rules $\varphi / \Box\varphi$ and $\varphi / \forall\varphi$, and uniform substitution. $\mathbf{K}_u$ is the smallest such logic and $\mathbf{K4}_u$ is the smallest one containing $\Box p \to \Box\Box p$. A logic $L$ lies *between* $\mathbf{K}_u$ and $\mathbf{K4}_u$ when $\mathbf{K}_u \subseteq L \subseteq \mathbf{K4}_u$.

## Remarks

The source's claims beyond the statement above. On the semantics (§2, pp. 3–4): "A *frame* for $\mathcal{L}$ is a directed graph $\mathfrak{F} = (W, R)$, that is, $R \subseteq W \times W$. A *model* for $\mathcal{L}$ is a pair $\mathfrak{M} = (\mathfrak{F}, \mathfrak{V})$ where $\mathfrak{F}$ is a frame and $\mathfrak{V}$ a *valuation* mapping the set of propositional variables to $2^W$", with "$(\mathfrak{M}, x) \models \Box\psi$ iff $(\mathfrak{M}, y) \models \psi$ for all $y \in W$ with $xRy$" and "$(\mathfrak{M}, x) \models \forall\varphi$ iff $(\mathfrak{M}, y) \models \varphi$ for all $y \in W$." On validity (§2, p. 4): "A formula $\varphi$ is *valid* in a frame $\mathfrak{F}$, $\mathfrak{F} \models \varphi$ in symbols, if $\varphi$ is true at every point of every model based on $\mathfrak{F}$. The following facts are well known (see, for example, [Areces et al. 2000])", followed by Fact 2.1 (§2, p. 4): "$\mathsf{K}_u$ is the set of formulas that are valid in all frames. $\mathsf{K4}_u$ is the set of formulas that are valid in all transitive frames. The satisfiability problem is ExpTime-complete for $\mathsf{K}_u$, and PSpace-complete for $\mathsf{K4}_u$."

## Sources

- F. Wolter and M. Zakharyaschev, "Undecidability of the unification and admissibility problems for modal and description logics", *ACM Transactions on Computational Logic* 9(4):1–20, 2008, doi:10.1145/1380572.1380574; read as arXiv:cs/0609052v1, <https://arxiv.org/abs/cs/0609052v1>: Section 2, the definitions of $\mathcal{L}$, $\mathbf{K}_u$ and $\mathbf{K4}_u$, Fact 2.1 and Definition 2.2.
