# Dense sets need not contain three equal prime multiples

It is not the case that for every real $\varepsilon > 0$ there is $N_0$ such that for every
$N \ge N_0$, every set $A \subseteq \{1, \dots, N\}$ with $|A| \ge \varepsilon N$ contains
$a_1, a_2, a_3$ with $a_1 p_1 = a_2 p_2 = a_3 p_3$ for some distinct primes $p_1, p_2, p_3$.

This refutes
[Erdős Problem 537 (equal prime multiples in dense sets)](dense-set-has-prime-multiple-triple.md),
the statement recorded as a proposition.

The proof uses its own construction: the integers $a$ such that any two distinct primes $p < q$
dividing $a$ satisfy $q > 2p$ (prime powers allowed). For every positive integer $N$, at least
$N/100$ integers in $\{1, \ldots, N\}$ have this property, and there is $\varepsilon > 0$ such
that, for arbitrarily large $N$, at least $\varepsilon N$ of them lie in $(N/2, N]$; such
integers in $(N/2, N]$ contain no such triple.

## Sources

- T. F. Bloom, Erdős Problems, Problem #537, https://www.erdosproblems.com/537; listed as disproved on Erdős Problems #537 (consulted 9 December 2026). A different counterexample, I. Z. Ruzsa's construction, is credited as listed in Erdős Problems #537 (as described by Erdős).
