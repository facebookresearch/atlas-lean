# Quantum dimensions and global categorical dimension

In a spherical fusion category $\mathcal{C}$ over $\mathbb{C}$, the quantum dimension of an object is its categorical trace $d_X = \operatorname{tr}(\mathrm{id}_X)$, and the global dimension is $\dim(\mathcal{C}) = \sum_{a \in \mathrm{Irr}(\mathcal{C})} d_a^2$.

Let $\mathcal{C}$ be a [spherical fusion category](pivotal-and-spherical-fusion-categories.md) over $\mathbb{C}$ with simple objects $\mathrm{Irr}(\mathcal{C})$ and [fusion rules](fusion-ring-and-fusion-rules.md) $N_{ab}^c$. For any object $X \in \mathcal{C}$, its **quantum dimension** (or **categorical dimension**) is

$$
d_X = \operatorname{tr}(\mathrm{id}_X) \in \mathbb{C},
$$

writing $d_a = d_{X_a}$ for $a \in \mathrm{Irr}(\mathcal{C})$. Because $\operatorname{tr}$ is additive on direct sums, multiplicative on tensor products, and spherical, the map $[X] \mapsto d_X$ defines a ring homomorphism $K_0(\mathcal{C}) \to \mathbb{C}$ satisfying $d_{\mathbf{1}} = 1$, $d_{a^*} = d_a$, $d_a \in \mathbb{R} \setminus \{0\}$ (over $\mathbb{C}$, $d_a$ is a nonzero real algebraic integer), and

$$
d_a d_b = \sum_{c \in \mathrm{Irr}(\mathcal{C})} N_{ab}^c d_c.
$$

The **global categorical dimension** of $\mathcal{C}$ is

$$
\dim(\mathcal{C}) = \sum_{a \in \mathrm{Irr}(\mathcal{C})} d_a^2 \in \mathbb{R}_{>0},
$$

which is strictly positive over $\mathbb{C}$ by Etingof–Nikshych–Ostrik (Theorem 2.3), and satisfies $\dim(\mathcal{C}) \le \operatorname{FPdim}(\mathcal{C})$. The category $\mathcal{C}$ is **pseudo-unitary** if $\dim(\mathcal{C}) = \operatorname{FPdim}(\mathcal{C})$; every unitary fusion category is pseudo-unitary and admits a unique spherical structure (the **canonical spherical structure**) for which $d_a = \operatorname{FPdim}(X_a) \ge 1$ for all $a \in \mathrm{Irr}(\mathcal{C})$. In any spherical fusion category over $\mathbb{C}$, the **total quantum dimension** is the positive square root $\mathcal{D} = \sqrt{\dim(\mathcal{C})} > 0$.

## Depends on

- [Pivotal and spherical fusion categories](pivotal-and-spherical-fusion-categories.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)
- [Frobenius–Perron dimension of a fusion category](frobenius-perron-dimension.md)

## Proof depends on

- [Pivotal and spherical fusion categories](pivotal-and-spherical-fusion-categories.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)
- [Frobenius–Perron dimension of a fusion category](frobenius-perron-dimension.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Sections 4.7 and 9.4](https://doi.org/10.1090/surv/205)
- [P. Etingof, D. Nikshych, V. Ostrik, *On fusion categories*, Ann. of Math. 162 (2005), 581–642, Theorem 2.3 and Section 8.2](https://doi.org/10.4007/annals.2005.162.581)
