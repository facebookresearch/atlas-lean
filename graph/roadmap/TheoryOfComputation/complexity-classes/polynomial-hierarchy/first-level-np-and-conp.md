# The first levels are NP and coNP

The first levels of the polynomial hierarchy are

$$
\Sigma_1^p = \mathsf{NP},\qquad \Pi_1^p = \mathsf{coNP}.
$$

Here the existential verifier for $\Sigma_1^p$ and the universal verifier for $\Pi_1^p$ each
have one bitstring certificate of length at most a polynomial in the input length. The
existential verifier is the one in the certificate definition of NP. Negating its acceptance
condition gives a universal verifier for the complement language, which gives the identity
with coNP.

## Depends on

- [The class $\Sigma_k^p$](../time-and-space-complexity-classes/sigma-k.md)
- [The universal levels of the polynomial hierarchy](../time-and-space-complexity-classes/pi-k.md)
- [The complexity class NP](../the-classes-p-np-and-conp/np.md)
- [The class coNP](../the-classes-p-np-and-conp/co-np.md)

## Proof depends on

- [Alternating bounded quantifiers](../time-and-space-complexity-classes/alt-quant.md)

## Sources

- Markus Krötzsch, Stephan Mennicke and Lukas Gerlach, *Complexity Theory*, Lecture 17:
  The Polynomial Hierarchy, TU Dresden, 11 December 2023,
  <https://iccl.inf.tu-dresden.de/w/images/e/e5/CT2023-Lecture-17-print.pdf>, Theorems 17.5 and
  17.9. The latter uses the length-at-most certificate convention.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, web draft of
  8 January 2007, <https://theory.cs.princeton.edu/complexity/>, Definition 5.4 and Remark 5.5
  (exact-length certificates; the universal first-level index intended in Remark 5.5 is $1$).
