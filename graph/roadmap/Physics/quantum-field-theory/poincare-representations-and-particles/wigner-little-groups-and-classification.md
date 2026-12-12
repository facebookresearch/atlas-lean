# Wigner classification of positive-energy particle representations

Wigner's theorem lists the irreducible unitary positive-energy representations of the Poincaré group's universal cover: each is induced from a momentum orbit and an irreducible representation of its little group, $\mathrm{SU}(2)$ for mass $m > 0$ and the double cover of $E(2)$ for nonzero null momenta. Elementary particles are labelled by mass and spin or helicity.

**Setting.** Conventions are those of [the Poincaré Lie algebra page](relativistic-angular-momentum-tensor.md), with metric $\eta = \operatorname{diag}(+1, -1, -1, -1)$. Let $\widetilde{\mathcal{P}}_+^\uparrow = \mathbb{R}^{1,3} \rtimes \mathrm{SL}(2, \mathbb{C})$, where $A \in \mathrm{SL}(2, \mathbb{C})$ acts on $\mathbb{R}^{1,3}$ by the covering map $\Lambda : \mathrm{SL}(2, \mathbb{C}) \to \mathrm{SO}^+(1,3)$ of [the spin isomorphism](../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/pin-spin-and-spin-c-groups/low-dimensional-isomorphism-spin13-sl2c.md), $\Lambda(A) p \leftrightarrow A \tilde p A^\dagger$ with $\tilde p = p^0 I + \sum_j p^j \sigma_j$. A strongly continuous unitary representation $U$ of $\widetilde{\mathcal{P}}_+^\uparrow$ on a separable Hilbert space has **positive energy** if the joint spectrum of the translation generators $P^\mu$ ($U(a, 1) = e^{i P \cdot a}$) lies in the closed forward cone $\overline{V}_+ = \{p : p \cdot p \ge 0,\ p^0 \ge 0\}$.

The positive-energy orbits of $\mathrm{SL}(2, \mathbb{C})$ in momentum space, with a base point $k$ and its stabilizer (little group) $G_k$, are:

- the mass hyperboloid $H_m^+ = \{p : p \cdot p = m^2,\ p^0 > 0\}$, $m > 0$, with $k = (m, 0, 0, 0)$ and $G_k = \mathrm{SU}(2)$;
- the punctured forward light cone $\partial V_+ \setminus \{0\} = \{p : p \cdot p = 0,\ p^0 > 0\}$, with $k = (1, 0, 0, 1)$ and $G_k = \left\{ \begin{pmatrix} e^{i\theta/2} & z \\ 0 & e^{-i\theta/2} \end{pmatrix} : \theta \in \mathbb{R},\ z \in \mathbb{C} \right\} \cong \widetilde{E}(2)$, the connected double cover of the Euclidean group $E(2)^+ = \mathbb{R}^2 \rtimes \mathrm{SO}(2)$;
- the origin $\{0\}$, with $G_0 = \mathrm{SL}(2, \mathbb{C})$.

**Theorem (Wigner 1939; Mackey induction).** Every irreducible positive-energy representation of $\widetilde{\mathcal{P}}_+^\uparrow$ is unitarily equivalent to exactly one representation in the following list, and every representation in the list is irreducible with positive energy:

1. **Massive, spin $s$:** for $m > 0$ and $s \in \{0, \tfrac12, 1, \tfrac32, \dots\}$, the representation $[m, s]$ induced from the character $a \mapsto e^{i k \cdot a}$ times the spin-$s$ representation $D^s$ of $\mathrm{SU}(2)$, realised on $L^2(H_m^+, d\mu_m; \mathbb{C}^{2s+1})$ with the invariant measure $d\mu_m = d^3p / ((2\pi)^3\, 2\sqrt{|\mathbf{p}|^2 + m^2})$.
2. **Massless, helicity $h$:** for $h \in \tfrac12 \mathbb{Z}$, the representation $[0, h]$ induced from the one-dimensional representation of $\mathbb{R}^{1,3} \rtimes G_k$ that sends $a$ to $e^{i k \cdot a}$ and the element of $G_k$ with parameters $(\theta, z)$ to $e^{i h \theta}$ (so $z$ acts trivially), realised on $L^2(\partial V_+ \setminus \{0\}, d\mu_0)$ with $d\mu_0 = d^3p / ((2\pi)^3\, 2|\mathbf{p}|)$.
3. **Massless, continuous spin:** for $\rho > 0$ and $\epsilon \in \{0, \tfrac12\}$, the representation induced from the infinite-dimensional irreducible unitary representation of $\widetilde{E}(2)$ in which the translations $z$ act through characters on the circle of radius $\rho$ and the element $\theta = 2\pi$ acts as $e^{2\pi i \epsilon}$.
4. **Zero momentum:** the representations $(a, A) \mapsto V(A)$ with $V$ an irreducible unitary representation of $\mathrm{SL}(2, \mathbb{C})$; the trivial one-dimensional one is the vacuum.

Moreover (Bargmann 1954), every strongly continuous projective unitary representation of $\mathcal{P}_+^\uparrow$ is of the form $g \mapsto \mathbb{T}\, U(\tilde g)$ for a strongly continuous unitary representation $U$ of $\widetilde{\mathcal{P}}_+^\uparrow$, where $\tilde g$ is any lift of $g$ and $\mathbb{T}$ is the circle of phases, so the list also classifies the irreducible projective positive-energy representations of $\mathcal{P}_+^\uparrow$.

## Depends on

- [Relativistic angular momentum tensor and the Poincaré Lie algebra](relativistic-angular-momentum-tensor.md)
- [Low-dimensional isomorphism Spin^+(1, 3) ≅ SL(2, C)](../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/pin-spin-and-spin-c-groups/low-dimensional-isomorphism-spin13-sl2c.md)

## Proof depends on

- [Relativistic angular momentum tensor and the Poincaré Lie algebra](relativistic-angular-momentum-tensor.md)
- [Low-dimensional isomorphism Spin^+(1, 3) ≅ SL(2, C)](../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/pin-spin-and-spin-c-groups/low-dimensional-isomorphism-spin13-sl2c.md)

## Expansion

A good breakdown separates:

- Bargmann's theorem that projective unitary representations of $\mathcal{P}_+^\uparrow$ lift to ordinary ones of $\widetilde{\mathcal{P}}_+^\uparrow$ (vanishing of the relevant second cohomology of the Lie algebra and simple connectivity of the cover);
- the classification of $\mathrm{SL}(2, \mathbb{C})$-orbits in $\mathbb{R}^{1,3}$ and their stabilizers, including the explicit little groups above;
- the Mackey imprimitivity theorem and the induced-representation construction for regular semidirect products $\mathbb{R}^n \rtimes H$;
- the unitary duals of $\mathrm{SU}(2)$ and of $\widetilde{E}(2)$ (itself an application of Mackey's method);
- the positive-energy condition selecting the orbits listed, and the computation of the Casimir values on each induced representation.

A good breakdown of this node includes pages for the Mackey machine for semidirect products, the unitary dual of $\widetilde{E}(2)$, and Bargmann's lifting theorem.

## Sources

- E. P. Wigner, "On unitary representations of the inhomogeneous Lorentz group", *Annals of Mathematics* 40 (1939), 149–204. https://doi.org/10.2307/1968551
- V. Bargmann, "On unitary ray representations of continuous groups", *Annals of Mathematics* 59 (1954), 1–46.
- G. W. Mackey, "Induced representations of locally compact groups I", *Annals of Mathematics* 55 (1952), 101–139.
- S. Weinberg, *The Quantum Theory of Fields, Vol. I: Foundations*, Cambridge University Press, 1995. https://doi.org/10.1017/CBO9781139644167, §2.5 (one-particle states and little groups) and §2.7 (projective representations).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, Chapter 22 (spin and the representations of the Poincaré group).
