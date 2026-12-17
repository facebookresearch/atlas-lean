# Hilbert's tenth problem is undecidable over the Gaussian integers with twenty unknowns

There is no algorithm that decides, for an arbitrary polynomial $P(x_1, \dots, x_{20})$ with integer coefficients, whether the equation $P = 0$ has a solution with all twenty unknowns in the ring $\mathbb{Z}[i]$ of Gaussian integers.

Let $\mathbb{Z}[i] = \{a + bi : a, b \in \mathbb{Z}\}$ be the ring of Gaussian integers, the ring of integers of $\mathbb{Q}(i)$.

**Theorem (Matiyasevich–Sun).** There is no algorithm that decides, for any polynomial $P(x_1, \dots, x_{20}) \in \mathbb{Z}[x_1, \dots, x_{20}]$, whether the equation

$$
P(x_1, \dots, x_{20}) = 0
$$

has a solution with $x_1, \dots, x_{20} \in \mathbb{Z}[i]$.

Conventions: the polynomials have integer coefficients, not Gaussian ones, and exactly $20$ unknowns; the count is a fixed bound, and the problem is undecidable already for polynomials in $20$ unknowns. Hilbert's tenth problem over $\mathbb{Z}[i]$ without a bound on the number of unknowns was known to be undecidable since Denef's work on imaginary quadratic fields; the earlier record for a bounded number of unknowns over $\mathbb{Z}[i]$ was $52$.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [A rationality criterion for tuples of integers in an imaginary quadratic field](imaginary-quadratic-integer-criterion.md)
- [One polynomial encodes two square conditions and a divisibility condition](combine-two-squares-and-divisibility.md)

## Expansion

The [imaginary quadratic rationality criterion](imaginary-quadratic-integer-criterion.md), applied with $d=1$ and $n=10$, reduces the integrality of the Gaussian unknowns $z_1,\ldots,z_{10}$ to the rationality of $R=y+\sum_{k=1}^{10}z_k/y^k$, where $y=2\prod_{k=1}^{10}(3z_k+1)$. The starting input still needed is Sun’s representation of a recursively enumerable but nonrecursive set $\mathcal{A}\subseteq\{0,1,2,\ldots\}$ by $P(a,z_1,\ldots,z_{10})=0$ with integer witnesses and $z_{10}\ne 0$; Section 3 invokes Sun’s Theorem 1.1(ii) for this step.

Rationality of $R$ is equivalent to the existence of a nonzero $t\in\mathbb{Z}$ with $tR\in\mathbb{Z}$. The divisibility step in Section 3 needs correction or independent justification: the additional condition $ty^{10}\mid\sum_{k=1}^{10}z_k y^{10-k}$ does not follow. For $z_1=\cdots=z_9=0$ and $z_{10}=1$, it would require $t8^{10}$ to divide $1$ in $\mathbb{Z}[i]$. With a valid denominator condition, the remaining encoding must justify the Pell-type tests for integrality of both $t$ and $tR$, including the existence of integer witnesses for integer inputs. The [square-and-divisibility lemma](combine-two-squares-and-divisibility.md) then supplies the polynomial combining the two square tests with the divisibility test, once its hypotheses are verified.

The final reduction still needs to justify encoding the nonzero product $z_{10}tv_0v_1$ as $(2r+1)(3s+1)$ and merging the resulting equations using $X^2+2Y^2=0$ over $\mathbb{Z}[i]$. The count after fixing the input $a$ is ten original unknowns, one multiplier, two triples of Pell witnesses, one witness for the square-and-divisibility lemma, and two witnesses for the nonzero condition. The reduction must establish that the resulting single polynomial has integer coefficients and is solvable over $\mathbb{Z}[i]$ exactly when $a\in\mathcal{A}$; a solver for that polynomial family would decide membership in $\mathcal{A}$.

## Sources

- Yuri Matiyasevich and Zhi-Wei Sun, *Undecidability on Diophantine equations over $\mathbb{Z}[i]$ with $20$ unknowns*, J. Number Theory 290 (2027), 210–219, https://doi.org/10.1016/j.jnt.2026.05.009, read in the copy arXiv:2510.18794v1: the statement is Theorem 1.1 there, the criterion for rational integers is Theorem 1.2, and the proof of Theorem 1.1 is in its Section 3.
