# Logarithmic lower bound for worst-case word separation

For each integer $n\ge 1$, let $S(n)$ be the maximum, over ordered pairs of distinct binary
words of length $n$, of the minimum number of states of a complete deterministic finite
automaton accepting the first word and rejecting the second. Then $S(n)=\Omega(\log n)$:
there are constants $c>0$ and $n_0\ge 2$ such that $S(n)\ge c\log n$ for every integer
$n\ge n_0$, with $\log$ the natural logarithm.

## Depends on

- [Worst-case separation of equal-length words](worst-case-separation-of-equal-length-words.md)

## Proof depends on

- [Equal-length binary words that require more than $m$ states](two-block-words.md)
- [Exponential bound for the least common multiple](../../../../NumberTheory/primes-primality/divisibility-factorization/lcm-upto-le-mul-pow-three.md)

## Sources

- Z. Chase, *Separating words and trace reconstruction*, STOC 2021, pp. 21–31, author version
  *A new upper bound for separating words*, arXiv:2007.12097v3, §1 (p. 1), the lower bound for
  $f(n)$, denoted here by $S(n)$.
- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, *Remarks on separating words*,
  DCFS 2011, LNCS 6808, pp. 147–157, author version arXiv:1103.4513v1, §4, Theorem 1 (p. 4),
  for the explicit pairs.
