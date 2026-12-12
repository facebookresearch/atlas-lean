# Jovanović–de Moura NLSAT for nonlinear real arithmetic

NLSAT decides quantifier-free nonlinear real arithmetic ($\mathrm{QF\_NRA}$) by building a real assignment variable-by-variable and explaining infeasible univariate polynomial constraints via model-based projection into extended polynomial-root lemmas.

Let $F$ be a finite set of quantifier-free clauses whose atoms are polynomial sign constraints $p(x_1, \dots, x_n) \bowtie 0$ ($\bowtie \in \{=, <, \le, >, \ge, \ne\}$) with $p \in \mathbb{Z}[x_1, \dots, x_n]$.

In the *NLSAT* algorithm (Jovanović–de Moura 2012, Sections 3–4), the solver maintains a mixed trail of Boolean literals and real algebraic variable assignments $(a_1, \dots, a_{k-1}) \in \mathbb{R}^{k-1}$ ordered by variable stage. Whenever the asserted constraints univariate in $x_k$ at $\bar{a} = (a_1, \dots, a_{k-1})$ leave no feasible real value for $x_k$:

- Let $Q \subset \mathbb{Z}[x_1, \dots, x_k]$ be the finite subset of polynomials participating in the conflicting univariate constraints;
- Apply Jovanović and de Moura's *model-based projection* operator (Definition 3, built from Collins's projection polynomials evaluated around $\bar{a}$) to characterize a sign-invariant cell containing $\bar{a}$ in $\mathbb{R}^{k-1}$;
- Emit a valid explanation lemma over polynomial sign constraints and indexed root comparisons $x_j \bowtie \mathrm{root}_i(p)$ ruling out the conflicting combination, and resolve/backjump in the NLSAT transition system.

**Theorem (Jovanović–de Moura, Theorems 1 and 3).** Because the model-based projection explanation procedure is a finite-basis explanation over the input polynomials of $F$ (Theorem 3), NLSAT:

1. *Terminates* on every finite set $F$ of quantifier-free nonlinear real arithmetic clauses (Theorem 1);
2. Is *sound and complete*: it returns SAT with a real algebraic model $(a_1, \dots, a_n) \in \mathbb{R}^n$ if $F$ is satisfiable over $\mathbb{R}$, and UNSAT if and only if $F$ is unsatisfiable over $\mathbb{R}$ (Theorem 1).

## Depends on

- [Model-Constructing Satisfiability Calculus (MCSAT)](mcsat-transition-system.md)
- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)

## Proof depends on

- [Model-Constructing Satisfiability Calculus (MCSAT)](mcsat-transition-system.md)
- [Delineability and Collins's projection theorem](delineability-and-collins-projection-operator.md)

## Sources

- D. Jovanović and L. de Moura, "Solving non-linear arithmetic", in *IJCAR 2012*, LNCS 7364, Springer, 2012, pp. 339–354, [doi:10.1007/978-3-642-31365-3_27](https://doi.org/10.1007/978-3-642-31365-3_27), author's copy [https://leodemoura.github.io/files/IJCAR2012.pdf](https://leodemoura.github.io/files/IJCAR2012.pdf) (Definition 3, Sections 3–4, and Theorems 1 and 3: NLSAT transition system, model-based projection finite-basis explanation, termination, soundness, and completeness).
- L. de Moura and D. Jovanović, "A model-constructing satisfiability calculus", in *VMCAI 2013*, LNCS 7737, Springer, 2013, pp. 1–16, [doi:10.1007/978-3-642-35873-9_1](https://doi.org/10.1007/978-3-642-35873-9_1), author's copy [https://dddejan.github.io/papers/mcsat-vmcai2013.pdf](https://dddejan.github.io/papers/mcsat-vmcai2013.pdf) (Section 2.3: CAD-based explanations in MCSAT).
