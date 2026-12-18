# A reversible three-state automaton of entropy one half

On $A=\{0,1,2\}$ let $\rho_0=\rho_2=(1\;2)$ and $\rho_1=(0\;1\;2)$ in cycle notation. Define $Z:A^{\mathbb N}\to A^{\mathbb N}$ by $Z(c)_i=\rho_{c_{i+1}}(c_i)$. This one-sided cellular automaton has a cellular automaton of radius one as its inverse, and its topological entropy with logarithms to base two is $h(Z)=1/2$.

## Depends on

- [Local rules on the one-sided full shift](one-sided-local-rules.md)
- [Space–time formula for cellular automaton entropy](space-time-entropy.md)

## Proof depends on

- [Entropy of a one-sided automaton from a radius-wide trace](trace-entropy.md)

## Sources

- J. Jalonen and J. Kari, “On the conjugacy problem of cellular automata,” *Information and Computation* 274 (2020), 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531). Numbering in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1): §3.2, the permutations defining the three-state automaton, the inverse rule, and Proposition 5.
