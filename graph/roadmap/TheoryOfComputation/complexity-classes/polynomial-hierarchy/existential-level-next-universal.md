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
  17.9, for the positive levels.
- The Lean proof
  [`Cslib.PolynomialHierarchyCollapseWanted.sigma_subset_pi_succ`](https://github.com/facebookresearch/atlas-lean/blob/fa16442af9f88405d3cddad18a5dcbd03535a642/CSLibExt/Complexity/KeyTheorems/PolynomialHierarchyCollapse.lean#L319-L350)
  proves the inclusion for every natural $k$, including zero, with the certificate conventions
  above. Its polynomial-time encoded verifier ignores the first certificate. The theorem is
  module-private and is cited here as the source for the zero-block case.
