# The Verlinde formula for modular tensor categories

In a modular tensor category $\mathcal{B}$ over $\mathbb{C}$, the modular $S$-matrix simultaneously diagonalizes all fusion matrices and expresses every fusion multiplicity $N_{ab}^c$ explicitly as a rational expression in the entries of $S$.

Let $\mathcal{B}$ be a [modular tensor category](modular-tensor-category-and-nondegeneracy.md) over $\mathbb{C}$ with simple objects $\mathrm{Irr}(\mathcal{B})$, [fusion rules](fusion-ring-and-fusion-rules.md) $N_{ab}^c$, [quantum dimensions](quantum-dimension-and-global-dimension.md) $d_x \ne 0$, total quantum dimension $\mathcal{D} = \sqrt{\dim(\mathcal{B})} > 0$, and invertible normalized [$S$-matrix](modular-s-and-t-matrices.md) $S$ satisfying $S_{1 x} = d_x / \mathcal{D} \ne 0$ for every $x \in \mathrm{Irr}(\mathcal{B})$.

**Theorem (Verlinde formula).**

1. For every fixed $x \in \mathrm{Irr}(\mathcal{B})$, the assignment $\chi_x(a) = S_{ax} / S_{1x}$ is a one-dimensional character of the [fusion ring](fusion-ring-and-fusion-rules.md) $K_0(\mathcal{B})$:

$$
\frac{S_{ax}}{S_{1x}} \cdot \frac{S_{bx}}{S_{1x}} = \sum_{c \in \mathrm{Irr}(\mathcal{B})} N_{ab}^c \, \frac{S_{cx}}{S_{1x}}.
$$

2. Equivalently, $S$ simultaneously diagonalizes the fusion matrices $N_a$ ($a \in \mathrm{Irr}(\mathcal{B})$), and for all $a, b, c \in \mathrm{Irr}(\mathcal{B})$,

$$
N_{ab}^c = \sum_{x \in \mathrm{Irr}(\mathcal{B})} \frac{S_{ax} S_{bx} (S^{-1})_{xc}}{S_{1x}} = \sum_{x \in \mathrm{Irr}(\mathcal{B})} \frac{S_{ax} S_{bx} S_{c^* x}}{S_{1x}}.
$$

3. When $\mathcal{B}$ is unitary (so $S$ is symmetric and unitary, $S^{-1} = S^\dagger$, and $S_{c^* x} = \overline{S_{cx}}$), the formula takes the Hermitian form

$$
N_{ab}^c = \sum_{x \in \mathrm{Irr}(\mathcal{B})} \frac{S_{ax} S_{bx} \overline{S_{cx}}}{S_{1x}}.
$$

Non-degeneracy of the braiding (invertibility of $S$) is essential: without it, the characters $\chi_x$ fail to span the dual of $K_0(\mathcal{B}) \otimes \mathbb{C}$ and $S$ is singular.

## Depends on

- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)
- [Modular S- and T-matrices and Gauss sums](modular-s-and-t-matrices.md)
- [Non-degenerate braiding and modular tensor categories](modular-tensor-category-and-nondegeneracy.md)

## Proof depends on

- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)
- [Modular S- and T-matrices and Gauss sums](modular-s-and-t-matrices.md)
- [Non-degenerate braiding and modular tensor categories](modular-tensor-category-and-nondegeneracy.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Theorem 8.14.6](https://doi.org/10.1090/surv/205)
- [B. Bakalov, A. Kirillov Jr., *Lectures on Tensor Categories and Modular Functors*, University Lecture Series 21, AMS (2001), Theorem 3.1.14](https://doi.org/10.1090/ulect/021)
- [A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006), 2–111, Appendix E.4](https://doi.org/10.1016/j.aop.2005.10.005)
