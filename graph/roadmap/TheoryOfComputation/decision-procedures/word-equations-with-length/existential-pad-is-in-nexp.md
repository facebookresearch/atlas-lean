# Existential Presburger arithmetic with divisibility is in NEXP

Satisfiability of existential formulas of Presburger arithmetic with divisibility is decidable, in nondeterministic exponential time.

The problem of deciding whether a given [existential PAD formula](existential-presburger-arithmetic-with-divisibility.md), with coefficients in binary, is satisfiable is decidable and belongs to [NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md).

## Depends on

- [Existential Presburger arithmetic with divisibility](existential-presburger-arithmetic-with-divisibility.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

None.

## Expansion

Decidability is due to Lipshitz and, independently, Bel'tyukov. Lechner, Ouaknine and Worrell prove the NEXP bound for variables ranging over $\mathbb Z$. If an existential PAD formula $\varphi(x_1, \dots, x_n)$ has an integer solution, it has one whose entries have bit length at most $|\varphi|^{p(n)}$ for a fixed polynomial $p$ (their Theorem 14). So a nondeterministic machine guesses such a solution and checks it in time exponential in $|\varphi|$ (their Corollary 15). Lin and Majumdar use the bound for variables ranging over $\mathbb N$; that case is the integer case of $\varphi \wedge \bigwedge_i 0 \le x_i$, whose size is polynomial in that of $\varphi$. Lechner, Ouaknine and Worrell also recall that the problem is NP-hard, and that its exact complexity is open as of 2015.

## Sources

- Antonia Lechner, Joël Ouaknine and James Worrell, "On the Complexity of Linear Arithmetic with Divisibility", 30th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2015), pp. 667–676, <https://doi.org/10.1109/LICS.2015.67>; read in the authors' copy <http://www.cs.ox.ac.uk/people/james.worrell/LICS-main.pdf>: Section I (history: decidability by Lipshitz and by Bel'tyukov, NP-hardness), Theorem 14 (solutions of exponential bit length) and Corollary 15 (NEXPTIME).
- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: abstract and Section 2 (the existential fragment of PAD over $\mathbb N$ is decidable and in NEXP, citing Lipshitz and Lechner–Ouaknine–Worrell).
- L. Lipshitz, "The Diophantine problem for addition and divisibility", *Transactions of the American Mathematical Society* 235 (1978), 271–283, <https://doi.org/10.1090/S0002-9947-1978-0469886-1>, cited after the two sources above; not read here.
