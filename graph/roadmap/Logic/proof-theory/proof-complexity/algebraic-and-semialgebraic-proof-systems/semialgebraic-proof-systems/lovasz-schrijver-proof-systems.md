# Lovász-Schrijver proof systems LS and LS+

Work over $\mathbb{R}$ with variables $X_i$ and twins $\bar{X}_i$ for $i$ in any index set, such as $\{1, \dots, n\}$, subject to the axioms

$$
X_i^2 - X_i = 0, \qquad \bar{X}_i^2 - \bar{X}_i = 0, \qquad X_i + \bar{X}_i - 1 = 0 ,
$$

and the semialgebraic axioms $X_i \ge 0$, $\bar{X}_i \ge 0$, $1 - X_i \ge 0$, $1 - \bar{X}_i \ge 0$, $1 \ge 0$. Hypotheses are polynomial equations $P = 0$ and inequalities $P \ge 0$; each equation, whether an axiom or a hypothesis, is read as the two inequalities $P \ge 0$ and $-P \ge 0$.

- An **LS proof** of $Q \ge 0$ from hypotheses $H$ is a sequence of inequalities ending with $Q \ge 0$, each a hypothesis, an axiom, or obtained from earlier lines by *addition* ($P \ge 0, R \ge 0 \vdash P + R \ge 0$), by *multiplication by a positive scalar*, which needs no premise for the scalar ($P \ge 0 \vdash cP \ge 0$ for a real $c > 0$), or by *multiplication by a variable* ($P \ge 0, X_i \ge 0 \vdash X_i P \ge 0$, and likewise with $\bar{X}_i$).
- An **LS+ proof** (positive semidefinite Lovász-Schrijver) may also use *positivity of squares* ($\vdash P^2 \ge 0$ for any polynomial $P$).
- A **refutation** of $H$ is a proof of $-1 \ge 0$. $\mathrm{LS}_d$ and $\mathrm{LS}^+_d$ denote the degree-$d$ versions, whose proofs have degree at most $d$.

Size is the number of symbols needed to write the polynomials as explicit sums of monomials, where a monomial of degree $k$ counts as $k + 1$ symbols: its coefficient and its $k$ variable factors. Degree is the maximum total degree in the proof, and **rank** the maximum nesting depth of multiplications by a variable.

## Remarks

The source's claims beyond the statement above. In the source (Atserias and Ochremiak, Section 2.3), Lovász-Schrijver (LS) proofs are semialgebraic derivations over $\{0,1\}$-valued variables in which an inequality may be multiplied only by a positive scalar or by a variable or its twin; LS+ also admits squares $P^2 \ge 0$. Semi-algebraic proofs use the rules (5), *addition*, *multiplication* and *positivity of squares*, and LS restricts $Q$ in the multiplication rule to a positive scalar or a variable (p. 9). With $Q$ a variable the second premise $Q \ge 0$ is an axiom. The original systems of Lovász and Schrijver manipulate quadratic polynomials only and are $\mathrm{LS}_2$ and $\mathrm{LS}^+_2$. Because of cancellations the degree could in principle be much smaller than the rank.

Rule (5) (p. 8) reads as two-premise, $P \ge 0, Q \ge 0 \vdash PQ \ge 0$. The reading above, in which multiplication by a positive scalar needs no premise for the scalar, follows the source's definition of Sherali-Adams as the subsystem of LS in which all multiplications precede all additions (p. 9) and its static form (6) of such proofs, which multiplies hypotheses and axioms by arbitrary positive scalars (p. 10).

The source relates these systems (Section 2.3): Sherali-Adams and positive semidefinite Sherali-Adams are the subsystems of LS and LS+ in which all multiplications precede all additions, and each positive semidefinite Sherali-Adams proof converts into a Sums-of-Squares proof of twice the degree; for Sherali-Adams itself see [Sums-of-Squares simulates Sherali-Adams and Polynomial Calculus](sum-of-squares-simulates-sherali-adams.md). Sums-of-Squares refutations of sublinear degree exist exactly for the constraint languages of bounded width ([gap theorem for constraint satisfaction](csp-proof-complexity-gap-theorem.md)), and by the source's Corollary 1 so do Sherali-Adams ones, whereas unsatisfiable systems of linear equations over $\mathbb{Z}_2$ have LS refutations of bounded degree and polynomial size ([bounded-degree Lovász-Schrijver refutes linear equations over Z2](lovasz-schrijver-refutes-parity-equations.md)); the source states these as its Theorem 1, Corollary 1 and Theorem 2.

## Sources

- Albert Atserias, Joanna Ochremiak, "Proof complexity meets algebra", *ACM Transactions on Computational Logic* 20(1), 2019, https://doi.org/10.1145/3265985; numbering of arXiv:1711.07320v2 (Section 2.3: the axioms (2) and (4), the rules (5), semi-algebraic proofs and refutations, size and degree, under "Some proof systems from the literature", LS, LS+, their degree-$d$ versions and rank, and the static form (6) of Sherali-Adams and the relations between the systems; Section 1, Theorem 1, Corollary 1 and Theorem 2).
