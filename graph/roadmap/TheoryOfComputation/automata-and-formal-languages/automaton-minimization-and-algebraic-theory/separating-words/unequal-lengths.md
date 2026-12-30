# Separating words of unequal lengths

Fix a finite nonempty alphabet $\Sigma$. For distinct words $w,x$ over $\Sigma$, let
$\operatorname{sep}(w,x)$ be the minimum number of states of a complete deterministic finite
automaton accepting $w$ and rejecting $x$. There are absolute constants $C,c>0$ and an integer
$n_0\ge 2$ with the following properties, where $\log$ is the natural logarithm:

- For every integer $n\ge n_0$ and all $w,x$ of different lengths at most $n$,
  $\operatorname{sep}(w,x)\le C\log n$. One of the words may be empty.
- For infinitely many integers $n\ge n_0$, there are words $w,x$ of different lengths with
  $\max\{|w|,|x|\}=n$ and $\operatorname{sep}(w,x)\ge c\log n$.

## Depends on

- [Separating two words by a finite automaton](separating-two-words-by-a-finite-automaton.md)

## Proof depends on

- [A small prime distinguishing two counts](small-distinguishing-prime.md)
- [Repeating one letter in a finite automaton](repeated-letter.md)
- [Prime-number-theorem asymptotic for the least common multiple](../../../../NumberTheory/diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)

## Sources

- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, *Remarks on separating words*,
  DCFS 2011, LNCS 6808, pp. 147–157, author version arXiv:1103.4513v1, §1, Proposition 1 and
  its proof (p. 2).
