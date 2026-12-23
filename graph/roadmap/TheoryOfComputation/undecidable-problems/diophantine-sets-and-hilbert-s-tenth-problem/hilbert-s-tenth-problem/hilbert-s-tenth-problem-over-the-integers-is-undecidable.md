# Hilbert's tenth problem over the integers is undecidable

[Hilbert's tenth problem](../hilbert-s-tenth-problem-over-a-ring.md) over $\mathbb{Z}$ with coefficients in $\mathbb{Z}$ is undecidable. An instance is a number $n \ge 1$ of unknowns and a polynomial $f \in \mathbb{Z}[x_1, \dots, x_n]$, given by its coefficients written in decimal, and it is a yes-instance when $f(a_1, \dots, a_n) = 0$ for some integers $a_1, \dots, a_n$. No Turing machine halts on every instance and accepts exactly the yes-instances.

The same is true when the zeros are sought in $\mathbb{N}^n$ instead of $\mathbb{Z}^n$.

Stronger forms bound the number of unknowns: the problem is already undecidable for [eleven unknowns in $\mathbb{Z}$](../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z-with-eleven-unknowns.md) and for [nine unknowns in $\mathbb{N}$](../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md).

**Proof.** Let $H$ be the set of codes of partial recursive functions that halt on input $0$. It is recursively enumerable and not decidable. By the Davis–Putnam–Robinson–Matiyasevich theorem there are $k$ and a polynomial $p \in \mathbb{Z}[x, t_1, \dots, t_k]$ such that $c \in H$ exactly when $p(c, t_1, \dots, t_k) = 0$ for some natural numbers $t_1, \dots, t_k$. A machine that decides which integer polynomials have a zero in natural numbers would therefore decide $H$: on input $c$ it would form the polynomial $p(c, t_1, \dots, t_k)$ in the unknowns $t_i$ and ask whether it has a zero. So the problem over $\mathbb{N}$ is undecidable.

By Lagrange's theorem the natural numbers are the integers of the form $a^2 + b^2 + c^2 + d^2$. So a polynomial $g(t_1, \dots, t_k)$ has a zero in $\mathbb{N}^k$ exactly when the polynomial obtained by replacing each $t_i$ by $a_i^2 + b_i^2 + c_i^2 + d_i^2$ has a zero in $\mathbb{Z}^{4k}$, and a machine that decides the problem over $\mathbb{Z}$ would decide the problem over $\mathbb{N}$.

## Depends on

- [Hilbert's tenth problem over a ring](../hilbert-s-tenth-problem-over-a-ring.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [The halting problem is recognizable by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Lagrange's four-square theorem](../../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 10, p. 458. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- M. Davis, H. Putnam and J. Robinson, *The decision problem for exponential Diophantine equations*, Ann. of Math. 74 (1961), 425–436.
- Yu. V. Matiyasevich, *Enumerable sets are Diophantine*, Dokl. Akad. Nauk SSSR 191 (1970), 279–282; English translation in Soviet Math. Dokl. 11 (1970), 354–358.
- M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), 233–269.
- J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, for nine unknowns in $\mathbb{N}$, as the page on nine unknowns cites it, and Z.-W. Sun, *Further results on Hilbert's Tenth Problem*, Sci. China Math. 64 (2021), 281–306, for eleven unknowns in $\mathbb{Z}$ (abstract read in arXiv:1704.03504v7).
- M. Davis, Yu. Matijasevič and J. Robinson, *Hilbert's tenth problem: Diophantine equations: positive aspects of a negative solution*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 323–378.
