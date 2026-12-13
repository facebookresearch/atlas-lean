# Amicable pairs with a member in $\mathcal A_7$

Let $\mathcal A_7$ be as in [the Nguyen–Pomerance subfamilies](nguyen-pomerance-subfamilies.md): the
amicable numbers $n$ with neither $n$ nor $n'$ in $\mathcal A_j$ for $j < 7$ and with
$P(\sigma(m)) \le 100 L(n)$. The sum of $1/n$ over the amicable numbers $n$ such that $n$ or $n'$ is
greater than $e^{750}$ in the even case and greater than $e^{1500}$ in the odd case, and $n$ or $n'$
lies in $\mathcal A_7$, is at most $11.399$.

## Depends on

- [The Nguyen–Pomerance subfamilies of the amicable numbers](nguyen-pomerance-subfamilies.md)

## Proof depends on

- [Three cases for the members of $\mathcal A_7$](a7-pairs-reciprocal-sum-proof/a7-case-split.md)
- [Case (1) bound for $\mathcal A_7$](a7-pairs-reciprocal-sum-proof/a7-case-one-bound.md)
- [Case (2) bound for $\mathcal A_7$](a7-pairs-reciprocal-sum-proof/a7-case-two-bound.md)
- [Case (3) bound for $\mathcal A_7$](a7-pairs-reciprocal-sum-proof/a7-case-three-bound.md)
- [Computed sums for case (1) of $\mathcal A_7$](a7-pairs-reciprocal-sum-proof/a7-case-one-sums.md)
- [Computed sums for case (2) of $\mathcal A_7$](a7-pairs-reciprocal-sum-proof/a7-case-two-sums.md)
- [Computed sums for case (3) of $\mathcal A_7$](a7-pairs-reciprocal-sum-proof/a7-case-three-sums.md)

## Remarks

Nguyen and Pomerance split $\mathcal A_7$ into three cases and bound each by reciprocal sums of smooth
numbers. They use their Lemma 2.6 (the Rosser–Schoenfeld estimate, their reference [18], Theorem 5),
their Corollary 2.1, the parity refinements of their Remark 2.1 (with
$\theta(t) < (1 + \varepsilon)t$, $\varepsilon = 2.3 \times 10^{-8}$, from Büthe, their references [4]
and [5]), the linked bound in the range $750 \le k \le 5000$ (even) and $1500 \le k \le 5000$ (odd),
and the linked Lemma 2.10 bound for $k \ge 5001$. The computed totals are less than $7.1773$ and
$0.9149$ in case (3), with less than $0.0254$ beyond $k = 5000$, and the whole contribution is less
than $11.3988$.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of
  Computation 88 (2019), no. 317, 1503–1526, <https://doi.org/10.1090/mcom/3362>, Proposition 4.4
  and its proof, pp. 1521–1523, with Lemmas 2.9 and 2.10 and Remark 2.1, pp. 1507–1509. Publisher's
  offprint: <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
