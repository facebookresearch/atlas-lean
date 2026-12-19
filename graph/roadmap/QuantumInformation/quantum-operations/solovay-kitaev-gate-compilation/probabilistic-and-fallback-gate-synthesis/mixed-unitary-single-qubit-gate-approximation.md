# Mixed-unitary probabilistic single-qubit gate approximation

A mixed-unitary approximation to a target single-qubit unitary $U \in \mathrm{SU}(2)$ over a finite universal gate set $\mathcal{G}$ is a convex combination $\mathcal{E}(\rho) = \sum_j p_j V_j \rho V_j^\dagger$ of exact $\mathcal{G}$-circuits $V_j$ whose distance to $\mathcal{U}(\rho) = U\rho U^\dagger$ is measured in diamond norm.

Let $\mathcal{G} \subset \mathrm{SU}(2)$ be a finite universal single-qubit gate set (such as Clifford+$T$) and let $U \in \mathrm{SU}(2)$ be a target unitary with channel $\mathcal{U}(\rho) = U \rho U^\dagger$.

A **mixed-unitary (probabilistic) approximation** to $U$ is a probability distribution $\{(p_j, V_j)\}_{j=1}^m$ ($p_j \ge 0$, $\sum_{j=1}^m p_j = 1$) over exact circuits $V_j \in \langle \mathcal{G} \rangle$, implementing the mixed-unitary quantum channel

$$
\mathcal{E}(\rho) = \sum_{j=1}^{m} p_j\, V_j \rho V_j^\dagger.
$$

Its approximation error is measured by the **diamond-norm distance**

$$
\varepsilon_{\diamond}(\mathcal{E}, \mathcal{U}) = \frac{1}{2} \left\| \mathcal{E} - \mathcal{U} \right\|_{\diamond} = \frac{1}{2} \sup_{\|X\|_1 \le 1} \left\| \bigl((\mathcal{E} - \mathcal{U}) \otimes \mathrm{id}\bigr)(X) \right\|_1 \in [0, 1],
$$

and its resource cost is the expected (or worst-case) non-Clifford gate count $\sum_j p_j\, C_T(V_j)$ across the ensemble. Allowing classical randomness over exact unitaries strictly enlarges the achievable region to the convex hull of exact unitary channels in the Bloch/channel representation.

## Depends on

- [Solovay-Kitaev theorem](../solovay-kitaev-theorem.md)
- [Kliuchnikov-Maslov-Mosca: exact synthesis of single-qubit Clifford+T unitaries](../exact-synthesis-of-clifford-t-unitaries.md)

## Proof depends on

None.

## Sources

- E. Campbell, "Shorter gate sequences for quantum computing by mixing unitaries", *Physical Review A* **95** (2017), 042306, [doi:10.1103/PhysRevA.95.042306](https://doi.org/10.1103/PhysRevA.95.042306), Section II.
- M. B. Hastings, "Turning gate synthesis errors into incoherent errors", *Quantum Information & Computation* **17** (2017), 488–494, [doi:10.26421/QIC17.5-6-5](https://doi.org/10.26421/QIC17.5-6-5).
