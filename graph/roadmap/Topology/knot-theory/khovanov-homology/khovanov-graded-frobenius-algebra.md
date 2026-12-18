# Khovanov's graded rank-two Frobenius algebra

Khovanov's graded Frobenius algebra is the commutative rank-two $\mathbb{Z}$-algebra $A = \mathbb{Z}[X]/(X^2)$ with quantum degrees $\deg_q(1) = +1$ and $\deg_q(X) = -1$, equipped with degree-$-1$ multiplication and comultiplication satisfying the Frobenius compatibility identities.

Let $A = \mathbb{Z}[X]/(X^2) = \mathbb{Z} v_+ \oplus \mathbb{Z} v_-$ as a free $\mathbb{Z}$-module, where $v_+ = 1$ has *quantum degree* $\deg_q(v_+) = +1$ and $v_- = X$ has $\deg_q(v_-) = -1$, so that its graded dimension is $\operatorname{qdim}(A) = q + q^{-1}$. Equip $A$ with four $\mathbb{Z}$-linear structure maps:

- **Unit** $\iota : \mathbb{Z} \to A$, $\iota(1) = 1$ (quantum degree $+1$);
- **Counit** $\varepsilon : A \to \mathbb{Z}$, $\varepsilon(1) = 0$ and $\varepsilon(X) = 1$ (quantum degree $+1$);
- **Multiplication (merge)** $m : A \otimes_{\mathbb{Z}} A \to A$ (quantum degree $-1$):

$$
m(1 \otimes 1) = 1, \quad m(1 \otimes X) = m(X \otimes 1) = X, \quad m(X \otimes X) = 0;
$$

- **Comultiplication (split)** $\Delta : A \to A \otimes_{\mathbb{Z}} A$ (quantum degree $-1$):

$$
\Delta(1) = 1 \otimes X + X \otimes 1, \qquad \Delta(X) = X \otimes X.
$$

Then $(A, m, \iota)$ is a commutative associative unital $\mathbb{Z}$-algebra, $(A, \Delta, \varepsilon)$ is a cocommutative coassociative counital $\mathbb{Z}$-coalgebra, and $(A, m, \iota, \Delta, \varepsilon)$ satisfies the Frobenius identity $(m \otimes \mathrm{id}_A) \circ (\mathrm{id}_A \otimes \Delta) = \Delta \circ m = (\mathrm{id}_A \otimes m) \circ (\Delta \otimes \mathrm{id}_A)$. For any commutative ring $R$, extension of scalars gives the graded Frobenius $R$-algebra $A_R = A \otimes_{\mathbb{Z}} R$. Given any $\mathbb{Z}$-graded module $M = \bigoplus_{j \in \mathbb{Z}} M_j$ and integer $k$, the degree-shifted module $M\{k\}$ is defined by $(M\{k\})_j = M_{j - k}$, so shifting by $+k$ raises the quantum degree of homogeneous elements by $+k$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 2 and Section 4, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 3.2, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
- J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, London Mathematical Society Student Texts 59, Cambridge University Press (2004), Chapter 2, [doi:10.1017/CBO9780511615443](https://doi.org/10.1017/CBO9780511615443).
