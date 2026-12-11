# Davenport–Heintz doubly-exponential lower bound for real quantifier elimination and CAD

Real quantifier elimination has an inherent doubly-exponential worst-case lower bound in the number of variables and quantifier alternations: Davenport and Heintz proved $e_d, e_m \ge n/5 + O(1)$ for any real quantifier-elimination algorithm, and Brown and Davenport sharpened $e_m \ge n/3 + O(1)$ even at degree $1$.

Consider the first-order theory of real closed fields $\mathrm{Th}(\mathbb{R}, +, \cdot, 0, 1, <)$ with $m$ input polynomials of total degree at most $d$, $n$ variables, and $a \le n - 1$ quantifier alternations, writing doubly-exponential complexity as $d^{2^{e_d}} m^{2^{e_m}}$.

**Theorem (Davenport–Heintz; Brown–Davenport; Davenport, Theorem 1; Basu, Section 2.1.3).**

1. *Doubly-exponential real quantifier elimination lower bound (Davenport–Heintz 1988; Davenport 2022, Theorem 1; Basu, Section 2.1.3):* There exists an explicit family of first-order formulas over $(\mathbb{R}, +, \cdot, 0, 1, <)$ with $a = 2n/5 + O(1)$ quantifier alternations whose equivalent quantifier-free formulas necessarily exhibit doubly-exponential growth in size; for any algorithm solving real quantifier elimination (whether or not via CAD), both double exponents satisfy $e_d \ge n/5 + O(1)$ and $e_m \ge n/5 + O(1)$.
2. *Sharpened lower bound at degree $1$ (Brown–Davenport 2007; Davenport 2022, Theorem 1):* With $a = 2n/3 + O(1)$ quantifier alternations, Brown and Davenport proved $e_m \ge n/3 + O(1)$ even when all input polynomials have degree $d = 1$.

## Depends on

- [Collins's CAD algorithm and quantifier elimination for real closed fields](collins-cad-existence-and-quantifier-elimination.md)
- [The first-order theory of the real field is exponentially hard](../elementary-algebra-of-the-reals-is-exponentially-hard.md)

## Proof depends on

- [Collins's CAD algorithm and quantifier elimination for real closed fields](collins-cad-existence-and-quantifier-elimination.md)

## Sources

- J. H. Davenport, "Varieties of doubly-exponential behaviour in cylindrical algebraic decomposition", in *$\mathrm{SC}^2$ 2021*, CEUR Workshop Proceedings 3273, 2022, [https://ceur-ws.org/Vol-3273/paper3.pdf](https://ceur-ws.org/Vol-3273/paper3.pdf) (Section 1, Theorem 1: Davenport–Heintz $n/5 + O(1)$ and Brown–Davenport $n/3 + O(1)$ double-exponent lower bounds).
- S. Basu, "Algorithms in real algebraic geometry: a survey", in *Real Algebraic Geometry*, Panoramas et Synthèses 51, SMF, 2017, author's copy [https://www.math.purdue.edu/~sbasu/raag_survey2011_final.pdf](https://www.math.purdue.edu/~sbasu/raag_survey2011_final.pdf) (Section 2.1.3: Davenport–Heintz doubly-exponential quantifier-free output size lower bound).
- J. H. Davenport and J. Heintz, "Real quantifier elimination is doubly exponential", *Journal of Symbolic Computation* 5(1–2):29–35, 1988, [doi:10.1016/S0747-7171(88)80004-X](https://doi.org/10.1016/S0747-7171(88)80004-X) (Theorem: doubly-exponential quantifier-elimination lower bound).
- C. W. Brown and J. H. Davenport, "The complexity of quantifier elimination and cylindrical algebraic decomposition", in *ISSAC 2007*, ACM, 2007, pp. 54–60, [doi:10.1145/1277548.1277557](https://doi.org/10.1145/1277548.1277557) (Section 3: $n/3 + O(1)$ double-exponent lower bound even for $d = 1$).
