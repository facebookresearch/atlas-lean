# Each existential level lies in the next universal level

For every natural number $k$, the bounded-certificate levels satisfy

$$
\Sigma_k^p\subseteq\Pi_{k+1}^p.
$$

The same polynomial bounds the certificates on both sides. Prepend a universal block whose
certificate the verifier ignores. Dropping that certificate before running the old verifier
preserves polynomial-time computability. This includes $k=0$, where the original verifier is
run on an empty certificate list. In particular, a zero length bound still lets the new
universal block range over the empty bitstring.

## Depends on

- [The class $\Sigma_k^p$](../time-and-space-complexity-classes/sigma-k.md)
- [The universal levels of the polynomial hierarchy](../time-and-space-complexity-classes/pi-k.md)

## Proof depends on

- [Prepending an ignored universal certificate](alt-quant-prepend-ignored-universal.md)

## Sources

- Markus Krötzsch, Stephan Mennicke and Lukas Gerlach, *Complexity Theory*, Lecture 17:
  The Polynomial Hierarchy, TU Dresden, 11 December 2023,
  <https://iccl.inf.tu-dresden.de/w/images/e/e5/CT2023-Lecture-17-print.pdf>, Theorems 17.7 and
  17.9. The zero-block case is the same dummy-certificate argument applied to the verifier
  evaluated on the empty list.
