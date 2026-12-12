# Initiator FCIQMC stochastic propagation rule and effective Hamiltonian perturbation

The initiator rule in full configuration-interaction QMC restricts signed walker spawning onto unoccupied determinants to walkers from sites above an occupancy threshold $n_{\mathrm{add}}$, modifying the propagator by a state-dependent Hamiltonian perturbation that trades sign blow-up for initiator bias.

Let $H$ be a real symmetric Hamiltonian on a finite determinant basis $\Omega$, and consider discrete-time Full Configuration Interaction Quantum Monte Carlo (FCIQMC) evolving a signed walker population $(c_i(\tau))_{i \in \Omega}$ (total walker number $N_w(\tau) = \sum_{i \in \Omega} |c_i(\tau)|$) under the stochastic propagator $I - \Delta\tau(H - E_S I)$ with time step $0 < \Delta\tau < 2 / (\|H\| + |E_S|)$ via off-diagonal spawning, diagonal death/cloning, and opposite-sign annihilation. Fix an **initiator threshold** $n_{\mathrm{add}} > 0$ and define at each time step the **initiator set**

$$
\mathcal{I}(\tau) := \bigl\{i \in \Omega : |c_i(\tau)| > n_{\mathrm{add}}\bigr\}.
$$

Under the **initiator FCIQMC (i-FCIQMC) rule** (Cleland, Booth, and Alavi 2010), a spawning attempt from determinant $i$ onto a currently unoccupied determinant $j$ ($c_j(\tau) = 0$) is aborted unless $i \in \mathcal{I}(\tau)$ (or multiple same-sign walkers spawn simultaneously onto $j$). As derived by Ghanem, Lozovoi, and Alavi (2019), aborting non-initiator spawns onto unoccupied states is equivalent at fixed instantaneous state $c(\tau)$ to replacing $H$ by a state-dependent **effective initiator Hamiltonian** $H_{\mathrm{init}}(c(\tau))$ whose off-diagonal entries $H_{ji}$ are zeroed whenever $c_j(\tau) = 0$ and $i \notin \mathcal{I}(\tau)$. Because $H_{\mathrm{init}}(c)$ is non-Hermitian and dynamically coupled to the walker population, the resulting projected energy carries a finite-$N_w$ **initiator bias** that is not guaranteed to be a variational upper bound on $E_0$ (unlike fixed-node DMC), and is controlled empirically and adaptively by increasing $N_w$ so that dominant determinants enter $\mathcal{I}(\tau)$.

## Depends on

- [Imaginary-time ground-state projection and spectral-gap convergence](../qmc-worldline-and-projector-algorithms/imaginary-time-projector-ground-state-convergence.md)
- [Mixed energy estimator exactness and population-control bias](../qmc-worldline-and-projector-algorithms/mixed-energy-and-population-control-estimators.md)
- [Fixed-node variational upper-bound theorem](fixed-node-variational-upper-bound.md)

## Proof depends on

- [Imaginary-time ground-state projection and spectral-gap convergence](../qmc-worldline-and-projector-algorithms/imaginary-time-projector-ground-state-convergence.md)
- [Mixed energy estimator exactness and population-control bias](../qmc-worldline-and-projector-algorithms/mixed-energy-and-population-control-estimators.md)
- [Exponential variance and sample-complexity blow-up from the sign problem](sign-problem-exponential-variance-blow-up.md)

## Sources

- D. Cleland, G. H. Booth, and A. Alavi, *Communications: Survival of the fittest: Accelerating convergence in full configuration-interaction quantum Monte Carlo*, Journal of Chemical Physics 132(4) (2010), 041103, [DOI:10.1063/1.3302277](https://doi.org/10.1063/1.3302277).
- K. Ghanem, A. Y. Lozovoi, and A. Alavi, *Unbiasing the initiator approximation in full configuration interaction quantum Monte Carlo*, Journal of Chemical Physics 151(22) (2019), 224108, §II, [DOI:10.1063/1.5134006](https://doi.org/10.1063/1.5134006).
