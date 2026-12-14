# Oppen's triple-exponential upper bound for Presburger arithmetic

Presburger arithmetic, the first-order theory of the natural numbers with addition, is decidable in deterministic time triply exponential in the length of the sentence, by an analysis of the growth of formulas in Cooper's quantifier elimination.

**Theorem (Oppen, 1978).** Let $\mathrm{Th}(\mathbb N, +, <, 0, 1)$ be Presburger arithmetic. There is a constant $p > 0$ such that the truth of every Presburger sentence of length $n$ can be decided in deterministic time $2^{2^{2^{pn}}}$, by Cooper's quantifier-elimination procedure.

## Expansion

Oppen analyses Cooper's elimination of an existential quantifier over a linear formula with divisibility constraints: after normalizing the coefficients of the eliminated variable to $1$ by multiplying through by their least common multiple, the quantifier is replaced by a disjunction over test points determined by the lower-bound terms and by the least common multiple of the moduli. Across the eliminations of all quantifiers of a sentence of length $n$, Oppen follows the growth of the coefficients, constants and moduli and of the number of atoms, and bounds the total cost of the successive eliminations by a triply exponential function of $n$. In particular the length of the formulas produced, in which the atoms are combined by the nested disjunctions and conjunctions created by the eliminations and by negation normal forms, is at most triply exponential; writing such a formula out costs at least its length, and the total cost is bounded as above. The final closed quantifier-free formula is evaluated in time polynomial in its explicit length.

The absolute value of a number and its binary length have to be distinguished here. A number of triply exponential absolute value has only doubly exponential length, and constants of this size do occur. Fischer and Rabin construct, for each $n$, a formula of length linear in $n$ that defines multiplication of natural numbers below some $g(n)$, where $g(n) \ge 2^{2^{2^{n+1}}}$ for all sufficiently large $n$; with $1$ as one factor it defines the set of all numbers below $g(n)$. Write each comparison in a quantifier-free formula as a linear atom with a single integer constant, as in [Cooper's theorem](cooper-s-theorem.md). Then every quantifier-free formula for this set has a comparison whose constant has absolute value at least $g(n) - 1$. For if all these constants were smaller, the comparisons would have fixed truth values from $g(n) - 1$ on; since the divisibility tests are periodic, the formula would then hold at larger numbers too.

Key unstated prerequisites needed before this node is ready for formalization:

- Cooper's quantifier elimination with divisibility constraints
- Bounds on coefficients, constants, moduli and number of atoms during elimination
- Distinguishing the absolute value of the numbers, their binary length and the total formula length

## Depends on

- [Cooper's theorem](cooper-s-theorem.md)

## Proof depends on

- [Cooper's theorem](cooper-s-theorem.md)

## Sources

- D. C. Oppen, "A $2^{2^{2^{pn}}}$ upper bound on the complexity of Presburger arithmetic", Journal of Computer and System Sciences 16(3) (1978), 323–332, [doi:10.1016/0022-0000(78)90021-1](https://doi.org/10.1016/0022-0000%2878%2990021-1) (main theorem and the bounds on formula growth).
- C. Haase, S. N. Krishna, K. Madnani, O. S. Mishra and G. Zetzsche, "An efficient quantifier elimination procedure for Presburger arithmetic" (2024), [arXiv:2405.01183](https://arxiv.org/abs/2405.01183) (Appendix C: the formulas of Fischer and Rabin and the size of equivalent quantifier-free formulas).
