# Frobenius–Perron dimension of a fusion category

Every fusion category $\mathcal{C}$ over an algebraically closed field admits a unique ring homomorphism $\operatorname{FPdim} : K_0(\mathcal{C}) \to \mathbb{R}$ taking strictly positive values on all simple objects, where $\operatorname{FPdim}(X_a) \ge 1$ is the spectral radius of the left fusion matrix $N_a$.

Let $\mathbb{F}$ be an algebraically closed field and let $\mathcal{C}$ be a [fusion category over $\mathbb{F}$](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md) with [fusion ring](fusion-ring-and-fusion-rules.md) $K_0(\mathcal{C})$ and simple objects $\mathrm{Irr}(\mathcal{C}) = \{X_0, \dots, X_{r-1}\}$. For each simple object $X_a$, let $N_a \in M_r(\mathbb{Z}_{\ge 0})$ be the left fusion matrix $(N_a)_{c,b} = N_{ab}^c$, and let $R_{\mathrm{reg}} \in M_r(\mathbb{Z}_{\ge 0})$ be the right multiplication matrix of $\sum_{b \in \mathrm{Irr}(\mathcal{C})} [X_b]$, with entries $(R_{\mathrm{reg}})_{c,a} = \sum_b N_{ab}^c$.

**Theorem (Frobenius–Perron dimension).**

1. Every entry of $R_{\mathrm{reg}}$ satisfies $(R_{\mathrm{reg}})_{c,a} \ge 1$, so $R_{\mathrm{reg}}$ is irreducible and admits a unique strictly positive right eigenvector $v \in \mathbb{R}_{>0}^r$ normalized by $v_{\mathbf{1}} = 1$.
2. For every $a \in \mathrm{Irr}(\mathcal{C})$, associativity gives $N_a R_{\mathrm{reg}} = R_{\mathrm{reg}} N_a$, so $v$ is simultaneously a strictly positive eigenvector of every $N_a$ with eigenvalue $\operatorname{FPdim}(X_a) > 0$, equal to the spectral radius of $N_a$.
3. Extending linearly gives the unique ring homomorphism $\operatorname{FPdim} : K_0(\mathcal{C}) \to \mathbb{R}$ satisfying $\operatorname{FPdim}(X_a) > 0$ for all $a \in \mathrm{Irr}(\mathcal{C})$:

$$
\operatorname{FPdim}(X_a) \operatorname{FPdim}(X_b) = \sum_{c \in \mathrm{Irr}(\mathcal{C})} N_{ab}^c \operatorname{FPdim}(X_c).
$$

4. For every simple object $X_a$, $\operatorname{FPdim}(X_a)$ is a real algebraic integer satisfying $\operatorname{FPdim}(X_a) = \operatorname{FPdim}(X_a^*) \ge 1$, with equality $\operatorname{FPdim}(X_a) = 1$ if and only if $X_a$ is invertible ($X_a \otimes X_a^* \cong \mathbf{1}$). The **Frobenius–Perron dimension of $\mathcal{C}$** is the strictly positive real algebraic integer

$$
\operatorname{FPdim}(\mathcal{C}) = \sum_{a \in \mathrm{Irr}(\mathcal{C})} \operatorname{FPdim}(X_a)^2 \ge 1.
$$

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)
- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md)
- [Spectral radius from a Perron–Frobenius eigenpair](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/irreducibility-and-connectivity/spectral-radius-eq-of-perron.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Proposition 3.3.4, Proposition 3.3.6, and Section 4.5](https://doi.org/10.1090/surv/205)
- [P. Etingof, D. Nikshych, V. Ostrik, *On fusion categories*, Ann. of Math. 162 (2005), 581–642, Section 8](https://doi.org/10.4007/annals.2005.162.581)
