# Subquadratic acyclic chromatic number

For every $\varepsilon>0$ and all sufficiently
large $d$, every finite graph of maximum degree at most $d$ has a proper coloring with
$\lfloor\varepsilon d^2\rfloor$ colors in which each pair of color classes induces a forest.

## Sources

- N. Alon, C. McDiarmid and B. Reed, *Acyclic coloring of graphs*, Random Structures & Algorithms 2 (1991), 277–288, authors' copy, [§1, Theorem 1.1, p. 278](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Acyclic%20colouring%20of%20graphs.pdf#page=2), which proves the stronger upper bound $O(d^{4/3})$. The theorem above is proved here by the counting argument described in the module docstring.
- Erdős Problems, Problem 797 (not read; unverified), which asks whether the least such number of colours $f(d)$ is $o(d^2)$ and records the bounds $d^{4/3}/(\log d)^{1/3}\ll f(d)\ll d^{4/3}$ of Alon, McDiarmid and Reed.
