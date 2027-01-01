# Fractional block sensitivity and randomized certificate complexity

The fractional block sensitivity $\mathrm{fbs}(f, x)$ is the linear-programming relaxation of block sensitivity, maximizing total nonnegative weight on sensitive blocks at $x$ subject to at most unit weight per coordinate; it matches randomized certificate complexity up to constants.

## Definition

Let $f : \{0,1\}^n \to \{0,1\}$ and $x \in \{0,1\}^n$. Let $\mathcal{B}(f, x)$ denote the collection of all nonempty blocks $B \subseteq \{1, \dots, n\}$ sensitive for $f$ at $x$ (meaning $f(x^{\oplus B}) \ne f(x)$). The *fractional block sensitivity* of $f$ at $x$ is the optimal value of the linear program

$$
\mathrm{fbs}(f, x) = \max \left\{ \sum_{B \in \mathcal{B}(f, x)} w_B : w_B \ge 0,\; \forall i \in \{1, \dots, n\},\; \sum_{B \ni i} w_B \le 1 \right\},
$$

and $\mathrm{fbs}(f) = \max_{x \in \{0,1\}^n} \mathrm{fbs}(f, x)$ (with $\mathrm{fbs}(f, x) = 0$ if $\mathcal{B}(f, x) = \emptyset$). By linear-programming duality, $\mathrm{fbs}(f, x)$ equals the minimum $\sum_{i=1}^n p_i$ over $p \in [0, 1]^n$ such that $\sum_{i \in B} p_i \ge 1$ for every $B \in \mathcal{B}(f, x)$, which is the *fractional certificate complexity* $\mathrm{FC}(f, x)$ (and equals randomized certificate complexity $\mathrm{RC}(f, x)$ up to constant factors). Restricting $w_B \in \{0,1\}$ recovers $\mathrm{bs}(f, x)$ and $p_i \in \{0,1\}$ recovers $C(f, x)$, so $s(f) \le \mathrm{bs}(f) \le \mathrm{fbs}(f) \le C(f) \le D(f)$.

## Depends on

- [Decision-tree depth of a Boolean function](../decision-tree-depth-and-degree-of-a-boolean.md)
- [Sensitivity, block sensitivity, and certificates](../sensitivity-and-certificates.md)
- [Certificate complexity, degree and decision-tree depth](../certificate-complexity-degree-and-decision-tree.md)

## Proof depends on

- [Decision-tree depth of a Boolean function](../decision-tree-depth-and-degree-of-a-boolean.md)
- [Sensitivity, block sensitivity, and certificates](../sensitivity-and-certificates.md)
- [Certificate complexity, degree and decision-tree depth](../certificate-complexity-degree-and-decision-tree.md)

## Sources

- A. Tal, "Properties and applications of Boolean function composition", *Proceedings of the 4th Conference on Innovations in Theoretical Computer Science (ITCS)*, pp. 441–454, 2013, Section 2, [https://doi.org/10.1145/2422436.2422485](https://doi.org/10.1145/2422436.2422485).
- S. Aaronson, "Quantum certificate complexity", *Journal of Computer and System Sciences* 74(3):313–322, 2008, [https://doi.org/10.1016/j.jcss.2007.06.020](https://doi.org/10.1016/j.jcss.2007.06.020).
