# Testing a fundamental weight against the highest coroot

Let $\Phi$ be a nonempty finite, reduced, irreducible crystallographic root system, and choose simple roots $\alpha_1,\ldots,\alpha_\ell$ in it. Write the highest root of the **dual** system $\Phi^\vee$ as $\sum_j c_j\alpha_j^\vee$ in the basis of simple coroots. The fundamental weight $\omega_i$ dual to $\alpha_i^\vee$ is minuscule if and only if $c_i=1$.

## Depends on

- [Finite reduced root systems](root-system.md)
- [Dual root systems](dual-root-system.md)
- [The dual of a root system is a root system](dual-root-system-is-a-root-system.md)
- [Simple roots and positive roots](simple-roots.md)
- [Weight lattice of a crystallographic root system](weight-lattice.md)
- [Fundamental weights](fundamental-weights.md)
- [The highest root](highest-root.md)
- [Minuscule weights](minuscule-weight.md)

## Proof depends on

None.

## Expansion

Every step keeps the hypotheses on $\Phi$ above and the chosen simple roots. In particular $\Phi$ is nonempty: the empty root system has no positive root, so its dual has no highest root.

- Prove that, for $\Phi$ finite, reduced, irreducible and crystallographic, the dual root system $\Phi^\vee$ is irreducible (used without proof in Benkart, Klivans and Reiner, 2016, arXiv:1601.06849v2, §3.3(b), p. 10).
- Prove that, for $\Phi$ finite, reduced, irreducible and crystallographic, the dual root system $\Phi^\vee$ is crystallographic (used without proof in Benkart, Klivans and Reiner, 2016, arXiv:1601.06849v2, §3.3(b), p. 10).
- Prove that the simple coroots $(\alpha_1^\vee,\ldots,\alpha_\ell^\vee)$ form a choice of simple roots for $\Phi^\vee$ (used without proof in Benkart, Klivans and Reiner, 2016, arXiv:1601.06849v2, §3.3(b), p. 10).
- Prove that $(\lambda,\alpha^\vee)\le(\lambda,\widetilde\alpha(\Phi^\vee))$ for every dominant weight $\lambda$ and every $\alpha\in\Phi^+$ (not covered in Benkart, Klivans and Reiner, 2016, arXiv:1601.06849v2, §3.5, p. 12).
- Prove that every coefficient $c_j$ of $\widetilde\alpha(\Phi^\vee)$ in the simple coroots is a positive integer (not covered in Benkart, Klivans and Reiner, 2016, arXiv:1601.06849v2, §3.5, p. 12).

## Sources

- G. Benkart, C. Klivans and V. Reiner, [*Chip Firing on Dynkin Diagrams and McKay Quivers*](https://arxiv.org/pdf/1601.06849v2), §3.5, Proposition 3.10(a), (3.11), p. 12.
- G. Benkart, C. Klivans and V. Reiner, *Chip firing on Dynkin diagrams and McKay quivers*, Math. Z. 290 (2018), [doi:10.1007/s00209-017-2034-5](https://doi.org/10.1007/s00209-017-2034-5).
- Benkart, Klivans and Reiner, arXiv:1601.06849v2 (2016), read; published as the work cited above.
