# Negation of Erdős Problem 1216, as a statement

It is not the case that $f(n) = \lfloor \log_2 n \rfloor + 1$ for
every $n \ge 1$, where $f(n)$ is the largest $m$ such that every tournament on $n$ vertices
contains a transitive subtournament on $m$ vertices.

erdosproblems.com/1216 states (as read on 28 November 2026): "Reid and Parker [RePa70] answered this question in
the negative for all $n\geq 14$, proving that $f(n) \geq \lfloor \log_2n + 4-\log_27\rfloor$ for all
$n\geq 14$."

As of 7 December 2026, the Lean statement `transitiveSubtournamentNumberEqLogTwo_refuted` is proved
in this library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- T. F. Bloom, Erdős Problems, Problem #1216, https://www.erdosproblems.com/1216 (listed as "disproved" in teorth/erdosproblems, data/problems.yaml at commit bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 7 December 2026); K. B. Reid and E. T. Parker, Disproof of a conjecture of Erdős and Moser on tournaments, J. Combinatorial Theory 9 (1970), 225-238.
