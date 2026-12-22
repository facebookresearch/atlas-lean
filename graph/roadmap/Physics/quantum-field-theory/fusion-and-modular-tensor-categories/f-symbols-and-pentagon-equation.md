# F-symbols and the skeletal pentagon equation

In a fusion category with fixed bases for its splitting spaces $V_{ab}^c = \operatorname{Hom}(X_c, X_a \otimes X_b)$, the associator is encoded by invertible matrices $[F^{abc}_d]$ whose entries satisfy the skeletal pentagon equation.

Let $\mathbb{F}$ be an algebraically closed field and let $\mathcal{C}$ be a [fusion category over $\mathbb{F}$](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md) with representative simple objects $\mathrm{Irr}(\mathcal{C})$ and [fusion multiplicities](fusion-ring-and-fusion-rules.md) $N_{ab}^c$. For each triple $a, b, c \in \mathrm{Irr}(\mathcal{C})$, define the finite-dimensional **splitting space** $V_{ab}^c = \operatorname{Hom}_{\mathcal{C}}(X_c, X_a \otimes X_b)$ (of dimension $N_{ab}^c$) and **fusion space** $V_c^{ab} = \operatorname{Hom}_{\mathcal{C}}(X_a \otimes X_b, X_c)$.

For any quadruple $a, b, c, d \in \mathrm{Irr}(\mathcal{C})$, semisimplicity gives two canonical decompositions of $\operatorname{Hom}_{\mathcal{C}}(X_d, (X_a \otimes X_b) \otimes X_c)$ and $\operatorname{Hom}_{\mathcal{C}}(X_d, X_a \otimes (X_b \otimes X_c))$:

$$
\operatorname{Hom}_{\mathcal{C}}(X_d, (X_a \otimes X_b) \otimes X_c) \cong \bigoplus_{e \in \mathrm{Irr}(\mathcal{C})} V_{ab}^e \otimes_{\mathbb{F}} V_{ec}^d, \qquad \operatorname{Hom}_{\mathcal{C}}(X_d, X_a \otimes (X_b \otimes X_c)) \cong \bigoplus_{f \in \mathrm{Irr}(\mathcal{C})} V_{bc}^f \otimes_{\mathbb{F}} V_{af}^d.
$$

Post-composition with the associator $\alpha_{X_a, X_b, X_c} : (X_a \otimes X_b) \otimes X_c \xrightarrow{\sim} X_a \otimes (X_b \otimes X_c)$ induces an invertible $\mathbb{F}$-linear map

$$
F^{abc}_d : \bigoplus_{e} V_{ab}^e \otimes_{\mathbb{F}} V_{ec}^d \xrightarrow{\sim} \bigoplus_{f} V_{bc}^f \otimes_{\mathbb{F}} V_{af}^d.
$$

Fixing an $\mathbb{F}$-basis $\{|a, b; c, \mu\rangle : 1 \le \mu \le N_{ab}^c\}$ of each $V_{ab}^c$ (with canonical trivializations when $a = \mathbf{1}$ or $b = \mathbf{1}$), the matrix entries $[F^{abc}_d]_{(e,\alpha,\beta),(f,\gamma,\delta)} \in \mathbb{F}$ are the **$F$-symbols** (or **categorical $6j$-symbols**). Mac Lane's pentagon axiom for $\alpha$ is equivalent to the **skeletal pentagon equation**: for all admissible simple objects $a, b, c, d, e, f, g, k, l \in \mathrm{Irr}(\mathcal{C})$ (suppressing multiplicity indices in the multiplicity-free case $N_{xy}^z \in \{0,1\}$),

$$
\sum_{h \in \mathrm{Irr}(\mathcal{C})} [F^{abc}_g]_{f,h} [F^{ahd}_e]_{g,k} [F^{bcd}_k]_{h,l} = [F^{fcd}_e]_{g,l} [F^{abl}_e]_{f,k},
$$

together with the unit normalization $[F^{abc}_d] = 1$ whenever $a = \mathbf{1}$, $b = \mathbf{1}$, or $c = \mathbf{1}$ and the corresponding fusion channels are admissible. Changing the basis of each $V_{ab}^c$ by invertible matrices $u_{ab}^c \in \mathrm{GL}(V_{ab}^c)$ acts on $F^{abc}_d$ by **vertex gauge transformations**, leaving the monoidal equivalence class of $\mathcal{C}$ invariant.

## Depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)

## Proof depends on

- [Fusion category over a field](../../../CategoryTheory/monoidal-categories/additive-rigid-and-fusion-categories/fusion-categories/fusion-category-over-a-field.md)
- [Fusion ring and fusion rules of a fusion category](fusion-ring-and-fusion-rules.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Sections 2.1 and 4.10](https://doi.org/10.1090/surv/205)
- [A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006), 2–111, Appendix E.1](https://doi.org/10.1016/j.aop.2005.10.005)
