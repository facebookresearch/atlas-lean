# Universal levels are complements of the existential levels

For each integer $k\ge 1$, a decision problem $L$ belongs to $\Pi_k^p$ if and only if its
complement belongs to $\Sigma_k^p$. Equivalently, $\Pi_k^p=\mathrm{co}\Sigma_k^p$, where
$\mathrm{co}\Sigma_k^p$ is the class of complements of problems in $\Sigma_k^p$.

Negating an alternating certificate statement swaps every existential block with a universal
block and every universal block with an existential block, with the same bound on certificate
length. The final Boolean verifier is negated, which preserves polynomial-time computability.

## Depends on

- [The class $\Sigma_k^p$](../time-and-space-complexity-classes/sigma-k.md)
- [The universal levels of the polynomial hierarchy](../time-and-space-complexity-classes/pi-k.md)

## Proof depends on

- [Alternating bounded quantifiers](../time-and-space-complexity-classes/alt-quant.md)

## Sources

- Markus Krötzsch, Stephan Mennicke and Lukas Gerlach, *Complexity Theory*, Lecture 17:
  The Polynomial Hierarchy, TU Dresden, 11 December 2023,
  <https://iccl.inf.tu-dresden.de/w/images/e/e5/CT2023-Lecture-17-print.pdf>, Theorems 17.6
  and 17.9 (complementation and the bounded-certificate characterization).
