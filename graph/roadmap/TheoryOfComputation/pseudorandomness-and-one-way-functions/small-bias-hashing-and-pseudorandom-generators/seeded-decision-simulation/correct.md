# Correct decisions from fooling the tests with each input fixed

Let the coin space be finite and the
seed space finite and nonempty. Fix a family containing the acceptance test for
each input. If uniform-coin error is at most $a$ for every input, and the generator fools
the family within $e$ with $a+e<1/2$, exhaustive enumeration on any duplicate-free complete
seed list returns the correct bit on every input. Its cost is the sum over seeds of their
generation cost plus the evaluation cost for that input and generated coin string.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.1.2, Theorem 7.5 and Claim 7.6, pp. 216–217, use uniform error $1/3$ and fooling error $1/8$; this finite margin and cost identity are proved here.
