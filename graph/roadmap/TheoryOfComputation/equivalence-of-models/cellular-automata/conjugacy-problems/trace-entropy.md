# Entropy of a one-sided automaton from a radius-wide trace

Let $F:A^{\mathbb N}\to A^{\mathbb N}$ be a cellular automaton on a finite-alphabet full shift, and let $r$ be a radius of $F$. Its $r$-cell trace $\tau_r(F)$ consists of the sequences $((F^i(c))_{[0,r)})_{i\in\mathbb N}$ as $c$ ranges over $A^{\mathbb N}$. If $p_t(\tau_r(F))$ counts the distinct words of length $t$ in this trace, then

$$
h(F)=\lim_{t\to\infty}\frac{1}{t}\log_2 p_t(\tau_r(F)).
$$

## Depends on

- [Local rules on the one-sided full shift](one-sided-local-rules.md)
- [Space–time formula for cellular automaton entropy](space-time-entropy.md)

## Proof depends on

None.

## Sources

- J. Jalonen and J. Kari, “On the conjugacy problem of cellular automata,” *Information and Computation* 274 (2020), 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531). Numbering in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1): §3.1, definition of the trace subshift and Proposition 2.
