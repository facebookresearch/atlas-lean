# Negation of the uniform form of Vardi's prime-gap asymptotic, as a statement

Let $\pi$ be the prime-counting function and, for
real $x$, let $d(x)$ be the largest prime gap $p_{n+1} - p_n$ over the primes $p_n < x$. It is
not true that for every real $C > 1$,
$\pi(\lfloor y + C\,d(x) \rfloor) - \pi(\lfloor y \rfloor)$ is asymptotically equivalent to
$C\,d(x) / \log y$ as $x \to \infty$ over pairs $(x, y)$ with $x/2 < y < x$.

erdosproblems.com/1138 states: "This was disproved by Sunder, Kumrawat, Cheri, and GPT 5.5".

As of 7 December 2026, the Lean statement `vardiAsymptotic_refuted` is proved in this library
(Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
The problem is solved in the form of this Lean statement only.

## Sources

- T. F. Bloom, Erdős Problems, Problem #1138, https://www.erdosproblems.com/1138 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 21443–21447, informal status "disproved", last update 2026-05-11); H. Sunder, S. Kumrawat and K. Cheri, An Elementary Obstruction to a Uniform Prime-Gap Asymptotic, unrefereed (April 2026), sourish-kumrawat/sourish-kumrawat.github.io at commit adcbf7ea4e6f57b84001c372a7f8093c95fe7b10, papers/Erdos_1138.pdf, https://github.com/sourish-kumrawat/sourish-kumrawat.github.io/blob/adcbf7ea4e6f57b84001c372a7f8093c95fe7b10/papers/Erdos_1138.pdf.
