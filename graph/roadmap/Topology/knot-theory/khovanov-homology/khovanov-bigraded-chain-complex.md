# Khovanov bigraded cochain complex and Khovanov homology

The Khovanov cochain complex $C^{i,j}(D; R)$ flattens the signed cube of resolutions along Hamming weight, shifted by $(n_-(D), n_+(D) - 2n_-(D))$, and its cohomology defines the bigraded Khovanov homology $\operatorname{Kh}^{i,j}(D; R)$.

Let $D$ be an oriented link diagram with $n_+ = n_+(D)$ positive crossings, $n_- = n_-(D)$ negative crossings, $c = n_+ + n_-$, and commutative coefficient ring $R$. For each integer $i \in \mathbb{Z}$, the $i$-th cochain group (equipped with its quantum $\mathbb{Z}$-grading) is

$$
C^i(D; R) = \bigoplus_{\substack{\alpha \in \{0,1\}^c \\ |\alpha| = i + n_-}} V_\alpha(D; R)\{n_+ - 2 n_-\} = \bigoplus_{j \in \mathbb{Z}} C^{i,j}(D; R).
$$

Explicitly, a basis tensor $v = x_1 \otimes \cdots \otimes x_{k(\alpha)} \in A_R^{\otimes k(\alpha)}$ at state $\alpha$ with $x_t \in \{1, X\}$ lies in homological degree $i$ and quantum degree $j$ given by

$$
i = |\alpha| - n_-, \qquad j = \sum_{t=1}^{k(\alpha)} \deg_q(x_t) + |\alpha| + n_+ - 2n_-.
$$

The differential $d^i : C^i(D; R) \to C^{i+1}(D; R)$ is the sum of the signed edge maps $\sum_{\xi : \alpha \to \beta} \varepsilon(\xi) d_\xi$. By face anticommutativity, $d^{i+1} \circ d^i = 0$ and $d^i$ preserves the quantum degree $j$, so $(C^{\bullet, j}(D; R), d)$ is a bounded cochain complex of finitely generated free $R$-modules for each $j \in \mathbb{Z}$ (nonzero only for $-n_- \le i \le n_+$ and finitely many $j$). The *Khovanov homology* of $D$ with coefficients in $R$ is the bigraded $R$-module

$$
\operatorname{Kh}^{i,j}(D; R) = H^i\bigl(C^{\bullet, j}(D; R), d\bigr) = \ker(d^{i,j}) / \operatorname{im}(d^{i-1, j}).
$$

When $R = \mathbb{Z}$, one writes $\operatorname{Kh}^{i,j}(D) = \operatorname{Kh}^{i,j}(D; \mathbb{Z})$. Notice that every nonzero $C^{i,j}(D; R)$ satisfies $j \equiv |L| \pmod 2$, where $|L|$ is the number of components of the link represented by $D$.

## Depends on

- [Oriented link diagram, crossing sign, and writhe](../combinatorial-link-polynomials/oriented-link-diagram-and-crossing-sign.md)
- [Face commutativity of the resolution cube and sign assignments](cube-face-commutativity-and-sign-assignment.md)
- [Cochain complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)

## Proof depends on

- [Face commutativity of the resolution cube and sign assignments](cube-face-commutativity-and-sign-assignment.md)

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 4.2, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 3.2, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
