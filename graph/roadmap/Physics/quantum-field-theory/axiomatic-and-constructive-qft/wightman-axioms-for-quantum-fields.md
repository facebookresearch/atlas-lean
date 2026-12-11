# Gårding–Wightman axioms for relativistic quantum fields

The Gårding–Wightman axioms define a relativistic quantum field theory as a family of Poincaré-covariant operator-valued tempered distributions on a Hilbert space with positive energy, a unique vacuum, and spacelike locality.

Work on $d$-dimensional Minkowski spacetime $\mathbb{R}^{1, d-1}$ ($d \ge 2$, standard case $d = 4$) with Lorentzian inner product $x \cdot y = x^0 y^0 - \sum_{j=1}^{d-1} x^j y^j$, forward light cone $\overline{V}_+ = \{p : p^0 \ge 0,\; p \cdot p \ge 0\}$, and universal cover $\widetilde{\mathcal{P}}_+^\uparrow$ of the restricted Poincaré group $\mathbb{R}^d \rtimes \mathrm{SO}_0(1, d-1)$ (for $d = 4$, $\widetilde{\mathrm{SO}}_0(1, 3) \cong \mathrm{SL}(2, \mathbb{C})$).

A **Wightman quantum field theory** consists of a separable complex Hilbert space $\mathcal{H}$, a strongly continuous unitary representation $U(a, A)$ of $\widetilde{\mathcal{P}}_+^\uparrow$ on $\mathcal{H}$, a unit vacuum vector $\Omega \in \mathcal{H}$, a dense linear subspace $\mathcal{D} \subset \mathcal{H}$ containing $\Omega$, and a finite family of field components $\phi_1, \dots, \phi_r$ (each mapping Schwartz test functions $f \in \mathcal{S}(\mathbb{R}^d)$ to linear operators $\phi_j(f)$ with domain containing $\mathcal{D}$) satisfying:

1. **Spectrum condition and vacuum uniqueness:** The joint energy-momentum spectrum of the translation generators $P^\mu$ (with $U(a, I) = e^{i P \cdot a}$) lies in $\overline{V}_+$, and $\mathbb{C}\Omega$ is the unique one-dimensional subspace fixed by all $U(a, I)$.
2. **Domain, adjoint closure, and temperedness:** $U(a, A)\mathcal{D} \subseteq \mathcal{D}$, $\phi_j(f)\mathcal{D} \subseteq \mathcal{D}$, the family $\{\phi_1, \dots, \phi_r\}$ is closed under Hermitian conjugation ($\phi_j^*(f) = \phi_j(\bar f)^*|_{\mathcal{D}}$ belongs to the family and maps $\mathcal{D}$ into $\mathcal{D}$), and $f \mapsto \langle \psi_1, \phi_j(f)\psi_2 \rangle$ is a tempered distribution in $\mathcal{S}'(\mathbb{R}^d)$ for all $\psi_1, \psi_2 \in \mathcal{D}$.
3. **Covariance:** There is a finite-dimensional representation $S$ of $\widetilde{\mathrm{SO}}_0(1, d-1)$ on $\mathbb{C}^r$ such that on $\mathcal{D}$,

$$
U(a, A) \phi_j(f) U(a, A)^{-1} = \sum_{k=1}^r S(A^{-1})_{jk}\, \phi_k(f_{(a, \Lambda(A))}),
$$

where $f_{(a, \Lambda)}(x) = f(\Lambda^{-1}(x - a))$.
4. **Microcausality (locality):** If $\operatorname{supp}(f)$ and $\operatorname{supp}(g)$ are spacelike separated ($(x - y)^2 < 0$ for all $x \in \operatorname{supp}(f)$, $y \in \operatorname{supp}(g)$), then either $[\phi_j(f), \phi_k(g)] = 0$ (bosonic) or $\{\phi_j(f), \phi_k(g)\} = 0$ (fermionic) on $\mathcal{D}$.
5. **Cyclicity:** The span of $\Omega$ and all monomials $\phi_{j_1}(f_1) \cdots \phi_{j_n}(f_n)\Omega$ is dense in $\mathcal{H}$.

## Depends on

- [Spacetime](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md)
- [Densely defined Hilbert operators and their adjoints](../../../Analysis/operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

None.

## Sources

- R. F. Streater and A. S. Wightman, *PCT, Spin and Statistics, and All That*, Princeton Landmarks in Mathematics, Princeton University Press, 2000 (orig. 1964). https://doi.org/10.1515/9781400884230, Chapter 3, §3.1 (the Gårding–Wightman axioms for relativistic quantum fields).
- R. Haag, *Local Quantum Physics: Fields, Particles, Algebras*, 2nd ed., Springer, 1996. https://doi.org/10.1007/978-3-642-61458-3, Chapter II, §2.1 (Wightman fields as operator-valued tempered distributions).
