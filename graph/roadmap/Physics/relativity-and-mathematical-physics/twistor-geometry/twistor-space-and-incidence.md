# Twistor space and the incidence relation

**Definition.** Twistor space is $\mathbb{T} = \mathbb{C}^4$ with elements $Z^\alpha = (\omega^A, \pi_{A'})$ and the Hermitian form $\Sigma(Z) = \omega^A \bar\pi_A + \pi_{A'} \bar\omega^{A'}$ of signature $(2,2)$. A point $x$ of complexified Minkowski space is incident with $Z$ when $\omega^A = i x^{AA'} \pi_{A'}$.

Conventions. Spinor indices $A, A'$ take the values $0, 1$. Complex conjugation exchanges primed and unprimed indices, so $\bar\pi_A$ is the conjugate of $\pi_{A'}$ and $\bar\omega^{A'}$ that of $\omega^A$. Complexified Minkowski space $\mathbb{CM}$ is the space of complex $2 \times 2$ matrices $x^{AA'}$; real Minkowski space $\mathbb{M} \subset \mathbb{CM}$ consists of the Hermitian ones. With

$$
x^{AA'} = \frac{1}{\sqrt 2}\begin{pmatrix} t + z & x + i y \\ x - i y & t - z \end{pmatrix},
$$

the Minkowski quadratic form $t^2 - x^2 - y^2 - z^2$ equals $2 \det (x^{AA'})$, and two points $x, y \in \mathbb{CM}$ are null separated when $\det(x - y) = 0$.

The form $\Sigma(Z) = 2\,\mathrm{Re}(\omega^A \bar\pi_A)$ is real, and it is a Hermitian form of signature $(2,2)$ on $\mathbb{T}$. It is homogeneous of bidegree $(1,1)$ in $(Z, \bar Z)$, so its sign is well defined on projective twistor space $\mathbb{PT} = \mathbb{P}(\mathbb{T}) \cong \mathbb{CP}^3$, which is divided into

$$
\mathbb{PT}^{+} = \{[Z] : \Sigma(Z) > 0\}, \qquad \mathbb{PN} = \{[Z] : \Sigma(Z) = 0\}, \qquad \mathbb{PT}^{-} = \{[Z] : \Sigma(Z) < 0\}.
$$

The line $I = \{[Z] : \pi_{A'} = 0\}$ is the line at infinity. The incidence condition is unchanged by $Z \mapsto \lambda Z$ with $\lambda \in \mathbb{C}^\times$, so it is a relation between points $x \in \mathbb{CM}$ and points $[Z] \in \mathbb{PT}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

For fixed $x$ the twistors incident with it form the two-dimensional subspace $V_x = \{(i x \pi, \pi) : \pi \in \mathbb{C}^2\}$; the [Klein correspondence](klein-correspondence.md) describes these subspaces, and [real points and light rays](null-twistors-and-light-rays.md) describes which of them lie in $\mathbb{PN}$. The group $SU(2,2)$ of linear maps of determinant one preserving $\Sigma$ acts on $\mathbb{PT}$ and, through incidence, by conformal transformations of compactified Minkowski space ([conformal compactification](../conformal-infinity-and-cosmology/compactified-minkowski-space.md)). Sources differ in the factor $i$ and in signs in the incidence relation; every page of this topic uses the relation stated here, which is eq. (2.7) of Atiyah, Dunajski and Mason. Some sources also remove the line $I$ from projective twistor space; Atiyah, Dunajski and Mason take $\mathbb{PT} = \mathbb{CP}^3 - \mathbb{CP}^1$, which is $\mathbb{PT} \setminus I$ here.

## Sources

- R. Penrose, "Twistor algebra", Journal of Mathematical Physics 8 (1967), 345–366. https://doi.org/10.1063/1.1705200
- R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2: Spinor and Twistor Methods in Space-Time Geometry*, Cambridge University Press, 1986, Chapter 6. https://doi.org/10.1017/CBO9780511524486
- S. A. Huggett and K. P. Tod, *An Introduction to Twistor Theory*, 2nd edition, London Mathematical Society Student Texts 4, Cambridge University Press, 1994. https://doi.org/10.1017/CBO9780511624018
- M. Atiyah, M. Dunajski and L. J. Mason, "Twistor theory at fifty: from contour integrals to twistor strings", Proceedings of the Royal Society A 473 (2017), 20170530; arXiv:1704.07464v2, Section 2.1, eq. (2.7) (the incidence relation). https://doi.org/10.1098/rspa.2017.0530
- M. Dunajski, "Twistor theory and differential equations", Journal of Physics A 42 (2009), 404004; arXiv:0902.0274v2, eq. (1.4). https://doi.org/10.1088/1751-8113/42/40/404004
