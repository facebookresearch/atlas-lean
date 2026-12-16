# Normal modal logics with the universal modality

A normal modal logic with the universal modality is a set of formulas, in a language with a relational box $\Box$ and a universal box $\forall$, that contains the propositional tautologies, the axioms of $\mathbf{K}$ for both boxes, the S5 axioms for $\forall$ and $\forall\varphi \to \Box\varphi$, and is closed under modus ponens, both necessitation rules and uniform substitution.

The language $\mathcal{L}$ is built from a set of propositional variables, which may be any set (finite or empty included), the constant $\bot$ and implication $\to$ (the other Boolean connectives are defined from them), and two unary modal operators $\Box$ and $\forall$, with duals $\Diamond = \neg\Box\neg$ and $\exists = \neg\forall\neg$.

A *normal modal logic with the universal modality* is a set $L$ of $\mathcal{L}$-formulas that contains every propositional tautology, that is, every formula true under every truth assignment to the inputs of its Boolean skeleton, which are its variables and its subformulas of the form $\Box\psi$ and $\forall\psi$; that contains, for all formulas $\varphi$ and $\psi$, the formulas

$$
\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi), \quad \forall(\varphi \to \psi) \to (\forall\varphi \to \forall\psi), \quad \forall\varphi \to \varphi, \quad \forall\varphi \to \forall\forall\varphi, \quad \varphi \to \forall\exists\varphi, \quad \forall\varphi \to \Box\varphi;
$$

and that is closed under modus ponens, the necessitation rules $\varphi / \Box\varphi$ and $\varphi / \forall\varphi$, and uniform substitution. When there are two distinct variables $p$ and $q$, requiring the six axioms only for $\varphi = p$ and $\psi = q$ is equivalent, since uniform substitution then gives every instance.

The least such logic is $\mathbf{K}_u$, and the least one containing every instance of $\Box\varphi \to \Box\Box\varphi$ is $\mathbf{K4}_u$; a logic $L$ lies *between* them when $\mathbf{K}_u \subseteq L \subseteq \mathbf{K4}_u$. In Lean these are `Ku` and `K4u`, with their leastness as `Ku.least` and `K4u.least`.

## Remarks

The source's claims beyond the statement above. For frames $(W, R)$ in which $\Box\psi$ holds at a point when $\psi$ holds at all its $R$-successors, and $\forall\psi$ when $\psi$ holds at every point of $W$, the source recalls as well known, citing Areces, Blackburn and Marx, that $\mathbf{K}_u$ is the set of formulas valid in all frames and $\mathbf{K4}_u$ the set of formulas valid in all transitive frames, and that satisfiability is EXPTIME-complete for $\mathbf{K}_u$ and PSPACE-complete for $\mathbf{K4}_u$ (§2, pp. 3–4, and Fact 2.1, p. 4).

## Sources

- F. Wolter and M. Zakharyaschev, "Undecidability of the unification and admissibility problems for modal and description logics", *ACM Transactions on Computational Logic* 9(4):1–20, 2008, doi:10.1145/1380572.1380574; read as arXiv:cs/0609052v1, <https://arxiv.org/abs/cs/0609052v1>: Section 2, the definitions of $\mathcal{L}$, $\mathbf{K}_u$ and $\mathbf{K4}_u$, Fact 2.1 and Definition 2.2.
