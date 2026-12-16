# Nishida nilpotence theorem

Every element $\alpha \in \pi_k^s$ of strictly positive degree $k > 0$ in the stable homotopy ring of spheres is nilpotent: there exists a positive integer $m \ge 1$ such that $\alpha^m = 0$ in $\pi_{mk}^s$.

Let $\pi_*^s = \bigoplus_{k \ge 0} \pi_k(\mathbb{S})$ be the graded-commutative stable homotopy ring of spheres under composition (equivalently smash product). For every integer $k \ge 1$ and every element $\alpha \in \pi_k^s$, there exists $m \ge 1$ with

$$
\alpha^m = 0 \in \pi_{mk}^s.
$$

This follows directly from the Devinatz–Hopkins–Smith nilpotence theorem applied to the sphere ring spectrum $R = \mathbb{S}$: by Serre's finiteness theorem, $\pi_k^s$ is finite (hence torsion) for every $k > 0$, whereas $\pi_*(MU) \cong \mathbb{Z}[x_1, x_2, \dots]$ is torsion-free; therefore the $MU$-Hurewicz homomorphism $\pi_k(\mathbb{S}) \to \pi_k(MU)$ vanishes identically for all $k > 0$, forcing $\alpha$ to be nilpotent. (Nishida's original 1973 proof establishes this directly via extended powers and Steenrod operations.)

## Depends on

- [The nilpotence theorem](../nilpotence-theorem.md)
- [Homotopy groups of a spectrum](../../stable-homotopy-theory/spectra-and-the-stable-homotopy-category/stable-homotopy-groups.md)
- [Serre finiteness theorem for homotopy groups of spheres](../../stable-homotopy-theory/unstable-to-stable-and-serre-finiteness/serre-finiteness-theorem.md)

## Proof depends on

- [The nilpotence theorem](../nilpotence-theorem.md)
- [Quillen's theorem on complex cobordism](../../complex-oriented-cohomology/quillen-theorem.md)
- [Serre finiteness theorem for homotopy groups of spheres](../../stable-homotopy-theory/unstable-to-stable-and-serre-finiteness/serre-finiteness-theorem.md)

## Sources

- G. Nishida, [“The nilpotency of elements of the stable homotopy groups of spheres”](https://doi.org/10.2969/jmsj/02540707), *Journal of the Mathematical Society of Japan* **25** (1973), 707–732, Theorem 1.1.
- E. S. Devinatz, M. J. Hopkins, and J. H. Smith, [“Nilpotence and stable homotopy theory I”](https://doi.org/10.2307/1971440), *Annals of Mathematics* **128** (1988), 207–241, Corollary 2.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 1, Theorem 1.1.9.
