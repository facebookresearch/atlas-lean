# Degree-zero morphisms for elliptic line-bundle mirrors

**Lemma (Polishchuk–Zaslow, §3.1, pp. 450–451, and §5.1, pp. 459–460).** Let $T=\mathbb R^2/\mathbb Z^2$ have the flat symplectic form $\omega=A\,dx\wedge dy$, with $A>0$, and let $\mathcal F(T)$ denote the Fukaya category of this torus in the Polishchuk–Zaslow construction. For $i=1,2$, let $L_i$ be the image of the line $y=n_i x-a_i$, where $n_1<n_2$ are integers and $a_1,a_2$ are real. Equip $L_i$ with a flat complex line bundle $\mathcal E_i$ whose monodromy has modulus one and with the principal grading lift $\alpha_i=\arctan(n_i)/\pi\in(-1/2,1/2)$, so $e^{i\pi\alpha_i}$ represents its tangent direction. Write $B_i=(L_i,\mathcal E_i,\alpha_i)$ for the resulting object and $d=n_2-n_1$. The intersection points are

$$
p_k=\left(\frac{k+a_2-a_1}{d},\frac{n_1k+n_1a_2-n_2a_1}{d}\right)\pmod{\mathbb Z^2},\qquad k\in\mathbb Z/d\mathbb Z.
$$

Writing $(\mathcal E_i)_{p_k}$ for the fiber at $p_k$, the degree-zero cohomology morphism space is

$$
H^0\operatorname{Hom}_{\mathcal F(T)}(B_1,B_2)=
\bigoplus_{k\in\mathbb Z/d\mathbb Z}
\operatorname{Hom}_{\mathbb C}\bigl((\mathcal E_1)_{p_k},(\mathcal E_2)_{p_k}\bigr).
$$

Equating the two line equations modulo $1$ gives $dx\equiv a_2-a_1\pmod{1}$, so the displayed labels give all intersections without repetition. In this grading convention the Maslov index of a generator at $p_k$ for morphisms from $B_1$ to $B_2$ is $\mu(p_k)=-\lfloor\alpha_2-\alpha_1\rfloor$. Since $0<\alpha_2-\alpha_1<1$, each summand is in degree zero. The differential $m_1$ raises degree by one, so it vanishes on this morphism complex.

## Depends on

- [The Fukaya $A_\infty$-category of a symplectic manifold](fukaya-category-of-a-symplectic-manifold.md)

## Sources

- A. Polishchuk and E. Zaslow, *Categorical mirror symmetry: the elliptic curve*, Adv. Theor. Math. Phys. 2 (1998), 443–470, §3.1, pp. 450–451 (flat torus, local systems, intersection morphisms, and grading); §§3.2–3.3, pp. 452–454 (degree of the differential and degree-zero cohomology category); and §5.1, pp. 459–460 (line parametrization and intersection labels), [doi:10.4310/ATMP.1998.v2.n2.a9](https://doi.org/10.4310/ATMP.1998.v2.n2.a9).
