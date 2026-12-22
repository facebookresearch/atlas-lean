# $\mathrm{NEXP}$-completeness of Oracle 3-SAT

Oracle 3-SAT—deciding whether a Boolean formula $\psi(z, i_1, i_2, i_3, b_1, b_2, b_3)$ admits a Boolean oracle $A : \{0,1\}^m \to \{0,1\}$ satisfying every tuple—is $\mathrm{NEXP}$-complete.

## Statement

An instance of *Oracle 3-SAT* is a Boolean formula $\psi(z, i_1, i_2, i_3, b_1, b_2, b_3)$ on $r + 3m + 3$ variables, given explicitly together with $r$ and $m$ (where $z \in \{0,1\}^r$ indexes clauses, $i_1, i_2, i_3 \in \{0,1\}^m$ index variables, and $b_1, b_2, b_3 \in \{0,1\}$ are Boolean values). The instance is satisfiable if there exists a Boolean oracle $A : \{0,1\}^m \to \{0,1\}$ such that for all $z \in \{0,1\}^r$ and $i_1, i_2, i_3 \in \{0,1\}^m$,

$$
\psi\bigl(z, i_1, i_2, i_3, A(i_1), A(i_2), A(i_3)\bigr) = 1.
$$

Oracle 3-SAT is $\mathrm{NEXP}$-complete under polynomial-time many-one reductions.

The formula $\psi$ is an arbitrary Boolean formula; the "3" refers to the three oracle values it reads.

## Proof

Membership in $\mathrm{NEXP}$ follows by guessing the truth table of $A$ (of size $2^m$) and checking $\psi$ over all $2^{r + 3m}$ tuples. For hardness, convert the tableau of a $\mathrm{NEXP}$ machine on input $x$ into an exponential-size 3-CNF whose variables are labelled by strings $i \in \{0,1\}^m$; a clause has the form $C(i, f, X) = (\varphi_1 \oplus X(i_1)) \vee (\varphi_2 \oplus X(i_2)) \vee (\varphi_3 \oplus X(i_3))$ with sign bits $f = \varphi_1\varphi_2\varphi_3$, and a polynomial-time predicate $p(x, i, f)$ recognizes the clauses. Apply Cook–Levin to $p$ to get a 3-CNF $B_2(u, i, f)$, satisfiable in the witness $u$ exactly when $p(x, i, f)$ holds, and take $\psi := B_1(f, t) \vee \neg B_2(u, i, f)$ with $B_1(f, t) = (\varphi_1 \oplus t_1) \vee (\varphi_2 \oplus t_2) \vee (\varphi_3 \oplus t_3)$ and $z = uf$. A function $A$ satisfies $\psi$ on every tuple exactly when $A$ satisfies every clause of the tableau formula, that is, when $x$ is accepted.

## Depends on

- [Succinct 3SAT is NEXP-complete](../../../../computational-complexity/reductions-and-completeness/completeness-other-classes/succinct-3sat/succinct-three-sat-nexp-complete.md)
- [The complexity class NEXP](../../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [Succinct 3SAT is NEXP-complete](../../../../computational-complexity/reductions-and-completeness/completeness-other-classes/succinct-3sat/succinct-three-sat-nexp-complete.md)
- [The complexity class NEXP](../../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, "Non-deterministic exponential time has two-prover interactive protocols", *Computational Complexity* 1(1):3–40, 1991, Section 4.2, Definition 4.1 and Proposition 4.2, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
