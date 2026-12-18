# Weak self-assembly characterizes recursively enumerable sets along the positive x-axis

For the strictly increasing quadratic-order spacing function $f$ of Lathrop, Lutz, Patitz and Summers, a set of positive integers is recursively enumerable if and only if its image along the positive $x$-axis weakly self-assembles in the abstract tile assembly model.

Write $\mathbb{Z}^+ = \{n \in \mathbb{Z} : n \ge 1\}$ and define $f : \mathbb{Z}^+ \to \mathbb{Z}^+$ by

$$
f(n) = \binom{n + 1}{2} + (n + 1)\lfloor\log_2 n\rfloor + 6n - 2^{1 + \lfloor\log_2 n\rfloor} + 2.
$$

**Theorem (Lathrop, Lutz, Patitz and Summers).** For every set $A \subseteq \mathbb{Z}^+$, $A$ is recursively enumerable if and only if the set

$$
X_A = \{(f(n), 0) \mid n \in A\} \subseteq \mathbb{Z}^2
$$

weakly self-assembles in the [abstract tile assembly model](abstract-tile-assembly-model.md) (that is, there exist a finite tile assembly system $\mathcal{T} = (T, \sigma, \tau)$ and a subset $B \subseteq T$ such that $\alpha^{-1}(B) = X_A$ for every terminal assembly $\alpha \in \mathcal{A}_\square[\mathcal{T}]$).

## Depends on

- [Abstract tile assembly model](abstract-tile-assembly-model.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Directed tile assembly systems encode recursively enumerable sets along the positive x-axis](directed-atam-encoding-of-recursively-enumerable-sets.md)
- [Directed tile assembly systems have a unique terminal assembly](directed-tile-assembly-systems-have-unique-terminal-assembly.md)

## Sources

- James I. Lathrop, Jack H. Lutz, Matthew J. Patitz and Scott M. Summers, "Computability and Complexity in Self-Assembly", *Theory of Computing Systems* 48(3) (2011), 617-647, doi:[10.1007/s00224-010-9252-0](https://doi.org/10.1007/s00224-010-9252-0); read in the authors' manuscript copy (<http://www.self-assembly.net/mpatitz/papers/CCSA_journal.pdf>, 29 pp.): Section 1 (definition of $f$, p. 2) and Section 4, Theorem 4.1 and its proof (p. 6).
