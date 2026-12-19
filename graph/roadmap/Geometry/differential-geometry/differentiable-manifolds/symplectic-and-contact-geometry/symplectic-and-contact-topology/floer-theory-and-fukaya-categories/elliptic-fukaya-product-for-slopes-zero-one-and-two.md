# The elliptic Fukaya product for slopes 0, 1, and 2

**Lemma (Polishchuk–Zaslow, §4, pp. 454–456).** Let $T=\mathbb R^2/\mathbb Z^2$ have symplectic form $\omega=A\,dx\wedge dy$, with total area $A>0$, and zero $B$-field. For $j=0,1,2$, let $B_j$ be the object of the torus Fukaya category $\mathcal F(T)$ given by the circle $L_j$ of equation $y=jx$ modulo $\mathbb Z^2$, with grading lift $\arctan(j)/\pi$ and the trivial local system $L_j\times\mathbb C$. In the degree-zero cohomology category $H^0\mathcal F(T)$, let $u:B_0\to B_1$ and $v:B_1\to B_2$ be the generators at the origin, and let $e_a:B_0\to B_2$ be the generator at $(a,0)$ for $a\in\{0,1/2\}$. Each of these generators is the identity $1\in\operatorname{Hom}_{\mathbb C}(\mathbb C,\mathbb C)$ in its intersection summand under the indicated trivialization. With inputs in traversal order, the product is

$$
m_2(u,v)=\sum_{a\in\{0,1/2\}}c_a e_a,\qquad
c_a=\sum_{n\in\mathbb Z}\exp\bigl(-2\pi A(n+a)^2\bigr).
$$

For $a,b\in\mathbb R$, $\operatorname{Im}\tau>0$, and $z\in\mathbb C$, use the theta functions

$$
\theta[a,b](\tau,z)=\sum_{m\in\mathbb Z}\exp\bigl(\pi i(m+a)^2\tau+2\pi i(m+a)(z+b)\bigr),\qquad
\theta(\tau,z)=\theta[0,0](\tau,z).
$$

Set $\tau=iA$ and $E_\tau=\mathbb C/(\mathbb Z+\tau\mathbb Z)$. Let $\mathcal L$ be the degree-one theta line bundle on $E_\tau$: its sections are represented by holomorphic functions $f$ on $\mathbb C$ with $f(z+1)=f(z)$ and $f(z+\tau)=e^{-\pi i\tau-2\pi iz}f(z)$. Identifying each of $u,v$ with $\theta(\tau,z)$ in its own copy of $H^0(E_\tau,\mathcal L)$, and $e_a$ with $\theta[a,0](2\tau,2z)$ in $H^0(E_\tau,\mathcal L^{\otimes 2})$, identifies the product with multiplication of sections. The identity in these bases is

$$
\theta(\tau,z)^2=\sum_{a\in\{0,1/2\}}\theta[a,0](2\tau,0)\,\theta[a,0](2\tau,2z).
$$

For output $e_a$, lift the first input to the origin. The horizontal side then ends at $(n+a,0)$ for an integer $n$, and the slope-one and slope-two sides meet at $(2(n+a),2(n+a))$, a lift of the second input. The resulting triangle $\phi$ has area $\operatorname{Area}_\omega(\phi)=A(n+a)^2$; for $a=0$ and $n=0$ it is the constant triangle at the origin. The weights in this configuration are positive and equal to $\exp(-2\pi\operatorname{Area}_\omega(\phi))$, since the $B$-field is zero and the local systems are trivial. Summing by output gives $c_a=\theta[a,0](2\tau,0)$ at $\tau=iA$, the coefficient in the addition formula.

## Depends on

- [Degree-zero morphisms for elliptic line-bundle mirrors](degree-zero-morphisms-for-elliptic-line-bundle-mirrors.md)

## Sources

- A. Polishchuk and E. Zaslow, *Categorical mirror symmetry: the elliptic curve*, Adv. Theor. Math. Phys. 2 (1998), 443–470, §3.2, pp. 452–453 (polygon weights); and §4, pp. 454–456, especially (4.1), the triangle-area computation on pp. 455–456, and the theta addition formula on p. 456, [doi:10.4310/ATMP.1998.v2.n2.a9](https://doi.org/10.4310/ATMP.1998.v2.n2.a9).
