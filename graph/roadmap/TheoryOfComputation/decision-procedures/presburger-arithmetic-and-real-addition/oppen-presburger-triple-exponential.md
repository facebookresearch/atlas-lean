# Oppen's triple-exponential upper bound for Presburger arithmetic

Presburger arithmetic, the first-order theory of the natural numbers with addition, is decidable in deterministic time triply exponential in the length of the sentence, by an analysis of the growth of formulas in Cooper's quantifier elimination.

**Theorem (Oppen, 1978).** Let $\mathrm{Th}(\mathbb N, +, <, 0, 1)$ be Presburger arithmetic. There is a constant $p > 0$ such that the truth of every Presburger sentence of length $n$ can be decided in deterministic time $2^{2^{2^{pn}}}$, by Cooper's quantifier-elimination procedure.

## Expansion

Oppen analyses Cooper's elimination of an existential quantifier over a linear formula with divisibility constraints: after normalizing the coefficients of the eliminated variable to $1$ by multiplying through by their least common multiple, the quantifier is replaced by a disjunction over test points determined by the lower-bound terms and by the least common multiple of the moduli. Across the eliminations of all quantifiers of a sentence of length $n$, Oppen bounds the absolute values of all coefficients, constants and moduli, and the number of distinct atoms, by doubly exponential functions of $n$; the length of the formulas produced, in which these atoms are combined by the nested disjunctions and conjunctions created by the eliminations and by negation normal forms, is then bounded by a triply exponential function, and this length dominates the running time. The final closed quantifier-free formula is evaluated in time polynomial in its explicit length; the third exponential comes from formula length, not from coefficient size.

Key unstated prerequisites needed before this node is ready for formalization:

- Cooper's quantifier elimination with divisibility constraints
- Bounds on coefficients, constants, moduli and number of atoms during elimination
- Distinguishing coefficient size from total formula length

## Depends on

- [Cooper's theorem](cooper-s-theorem.md)

## Proof depends on

- [Cooper's theorem](cooper-s-theorem.md)

## Sources

- D. C. Oppen, "A $2^{2^{2^{pn}}}$ upper bound on the complexity of Presburger arithmetic", Journal of Computer and System Sciences 16(3) (1978), 323–332, [doi:10.1016/0022-0000(78)90021-1](https://doi.org/10.1016/0022-0000%2878%2990021-1) (main theorem and the bounds on formula growth).
