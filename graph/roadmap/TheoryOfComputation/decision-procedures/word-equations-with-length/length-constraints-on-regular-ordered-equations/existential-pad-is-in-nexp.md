# Existential Presburger arithmetic with divisibility is in NEXP

Satisfiability of existential formulas of Presburger arithmetic with divisibility is decidable, in nondeterministic exponential time.

The problem of deciding whether a given [existential PAD formula](existential-presburger-arithmetic-with-divisibility.md), with coefficients in binary, is satisfiable is decidable and belongs to [NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md).

## Remarks

The source's claims beyond the statement above. Lechner, Ouaknine and Worrell (LICS 2015, Section VI): “An intriguing open problem is to find matching complexity bounds for the satisfiability problem for this language, which has been known to be NP-hard for a long time and has now been proved to be in NEXPTIME.”

## Depends on

- [Existential Presburger arithmetic with divisibility](existential-presburger-arithmetic-with-divisibility.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

None.

## Expansion

Decidability is due to Lipshitz and, independently, Bel'tyukov (Lechner, Ouaknine and Worrell, Section I). Lechner, Ouaknine and Worrell work over the integers. If an existential formula $\varphi(x_1, \dots, x_n)$ of their language has an integer solution, it has one in which each entry has bit length at most $|\varphi|^{\mathrm{poly}(n)}$ (their Theorem 14), and the decision problem is in NEXPTIME (their Corollary 15). Lin and Majumdar state the NEXP bound for variables ranging over $\mathbb N$ (abstract and Section 1), citing Lechner, Ouaknine and Worrell.

## Sources

- Antonia Lechner, Joël Ouaknine and James Worrell, "On the Complexity of Linear Arithmetic with Divisibility", 30th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2015), pp. 667–676, <https://doi.org/10.1109/LICS.2015.67>; read in the authors' copy <http://www.cs.ox.ac.uk/people/james.worrell/LICS-main.pdf>: Section I (decidability by Lipshitz and by Bel'tyukov), Theorem 14 (solutions of exponential bit length), Corollary 15 (NEXPTIME) and Section VI (NP-hardness and the open exact complexity).
- Anthony W. Lin and Rupak Majumdar, "Quadratic Word Equations with Length Constraints, Counter Systems, and Presburger Arithmetic with Divisibility", *Logical Methods in Computer Science* 17(4:4), 2021, <https://doi.org/10.46298/lmcs-17(4:4)2021>; numbers from the accepted version arXiv:2007.15478v6: abstract and Section 1 (existential PAD is NP-hard and in NEXP, citing Lechner–Ouaknine–Worrell) and Section 2 (the existential fragment of PAD over $\mathbb N$ is decidable, citing Lipshitz and Lechner–Ouaknine–Worrell).
- L. Lipshitz, "The Diophantine problem for addition and divisibility", *Transactions of the American Mathematical Society* 235 (1978), 271–283, <https://doi.org/10.1090/S0002-9947-1978-0469886-1>, cited after the two sources above; not read here.
