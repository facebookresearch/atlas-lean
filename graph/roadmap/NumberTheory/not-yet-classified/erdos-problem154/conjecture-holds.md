# Erdős Problem 154 in a strengthened fixed-modulus form, as a statement

The following holds for
every natural number $m \ge 2$, every sequence $(N_k)$ of natural numbers with $N_k \to \infty$ and
every sequence of finite Sidon sets $A_k \subseteq \{0, \dots, N_k\}$ with
$|A_k| / \sqrt{N_k} \to 1$, and for every residue $i < m$: the proportion of the elements of the
sumset $A_k + A_k = \{a + b : a, b \in A_k\}$ that are congruent to $i$ modulo $m$ tends to $1/m$,
and the number of elements of $A_k$ congruent to $i$ modulo $m$, divided by $\sqrt{N_k}$, tends to
$1/m$.

erdosproblems.com/154 states: "Lindström [Li98] has shown this is true for $A$ itself, subsequently
strengthened by Kolountzakis [Ko99]. It follows immediately using the Sidon property that $A+A$ is
similarly well-distributed."

As of 7 December 2026, the Lean statement `conjecture_holds` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
The problem is solved in the form of this Lean statement only.

## Sources

- T. F. Bloom, Erdős Problems, Problem #154, https://www.erdosproblems.com/154 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 2845–2849, informal status "proved", last update 2026-02-06); B. Lindström, Well distribution of Sidon sets in residue classes, J. Number Theory 69 (1998), 197–200, https://doi.org/10.1006/jnth.1997.2217; M. N. Kolountzakis, On the uniform distribution in residue classes of dense sets of integers with distinct sums, J. Number Theory 76 (1999), 147–153, https://doi.org/10.1006/jnth.1998.2351.
