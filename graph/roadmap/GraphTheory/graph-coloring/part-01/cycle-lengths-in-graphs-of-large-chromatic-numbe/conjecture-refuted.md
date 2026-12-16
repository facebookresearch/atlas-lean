# Negation of Erdős Problem 751, as a statement

It is not the case that both of the following hold:
(i) for every natural number $k$ there is a simple graph $G$ with chromatic number $4$ in
which any two distinct cycle lengths of $G$ differ by at least $k$; (ii) for all natural numbers
$k$ and $g$ there is a simple graph $G$ with chromatic number $4$ and girth at least $g$ in which
any two distinct cycle lengths of $G$ differ by at least $k$.

As of 7 December 2026, the Lean statement `conjecture_refuted` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- J. A. Bondy and A. Vince, Cycles in a graph whose lengths differ by one or two, Journal of Graph Theory 27 (1998), 11-15, https://doi.org/10.1002/(SICI)1097-0118(199801)27:1%3C11::AID-JGT3%3E3.0.CO;2-J; Jun Gao, Qingyi Huo, Chun-Hung Liu, and Jie Ma, A unified proof of conjectures on cycle lengths in graphs, arXiv:1904.08126v3, https://arxiv.org/abs/1904.08126v3.
