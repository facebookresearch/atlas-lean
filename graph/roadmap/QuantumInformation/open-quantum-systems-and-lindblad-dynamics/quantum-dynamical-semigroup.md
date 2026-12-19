# Quantum dynamical semigroup

On the finite-dimensional operator space $M_d(\mathbb{C})$ ($1 \le d < \infty$), a quantum dynamical semigroup is a continuous one-parameter semigroup $(\mathcal{E}_t)_{t \ge 0}$ of completely positive, trace-preserving linear maps $\mathcal{E}_t = e^{t\mathcal{L}}$ describing homogeneous Markovian open-system evolution.

Let $\mathcal{H} = \mathbb{C}^d$ ($1 \le d < \infty$) and let $M_d(\mathbb{C})$ be equipped with the trace norm $\|X\|_1 = \operatorname{Tr}\sqrt{X^\dagger X}$.

**(1) Finite-dimensional quantum dynamical semigroup.** (Rivas–Huelga 2012, Sections 2.4, 4.5 (Definition 4.1), and 5.2; Nigro 2019, Section 2.) A one-parameter family $(\mathcal{E}_t)_{t \ge 0}$ of linear maps $\mathcal{E}_t : M_d(\mathbb{C}) \to M_d(\mathbb{C})$ is a *quantum dynamical semigroup* (homogeneous quantum Markov evolution) if:

- $\mathcal{E}_0 = \mathrm{id}_{M_d(\mathbb{C})}$;
- $\mathcal{E}_{s + t} = \mathcal{E}_s \circ \mathcal{E}_t$ for all $s, t \ge 0$ (divisibility / semigroup composition law);
- each $\mathcal{E}_t$ is completely positive and trace preserving (a universal dynamical map, hence a trace-norm contraction);
- $t \mapsto \mathcal{E}_t$ is continuous on $[0, \infty)$ (automatically uniformly continuous on finite-dimensional $M_d(\mathbb{C})$).

**(2) Infinitesimal generator and master equation.** (Rivas–Huelga 2012, Sections 2.4 and 5.2.) By uniform continuity on finite-dimensional $M_d(\mathbb{C})$, $t \mapsto \mathcal{E}_t$ is differentiable and uniquely given by $\mathcal{E}_t = e^{t\mathcal{L}}$, where the *generator* (Liouvillian) is

$$
\mathcal{L} = \lim_{t \to 0^+} \frac{\mathcal{E}_t - \mathrm{id}}{t},
$$

and every state trajectory $\rho(t) = \mathcal{E}_t(\rho_0)$ obeys the Markovian master equation $\frac{d}{dt}\rho(t) = \mathcal{L}(\rho(t))$.

**(3) Dual Heisenberg semigroup.** (Nigro 2019, Section 2.) The Hilbert–Schmidt dual $\mathcal{E}_t^* : M_d(\mathbb{C}) \to M_d(\mathbb{C})$, defined by $\operatorname{Tr}(\mathcal{E}_t(\rho)\, A) = \operatorname{Tr}(\rho\, \mathcal{E}_t^*(A))$ for all $\rho, A \in M_d(\mathbb{C})$, forms a one-parameter semigroup of completely positive, unital ($\mathcal{E}_t^*(I) = I$) maps evolving observables in the Heisenberg picture.

## Depends on

- [Quantum channel](../quantum-operations/quantum-channel.md)

## Proof depends on

- [Quantum channel](../quantum-operations/quantum-channel.md)

## Sources

- Á. Rivas and S. F. Huelga, *Open Quantum Systems: An Introduction*, Springer, 2012 (`arXiv:1104.5242`), Sections 2.4, 4.5 (Definition 4.1) and 5.2. [https://doi.org/10.1007/978-3-642-23354-8](https://doi.org/10.1007/978-3-642-23354-8), [https://arxiv.org/abs/1104.5242](https://arxiv.org/abs/1104.5242)
- D. Nigro, *On the uniqueness of the steady-state solution of the Lindblad–Gorini–Kossakowski–Sudarshan equation*, J. Stat. Mech. (2019), 043202 (`arXiv:1803.06279`), Section 2. [https://doi.org/10.1088/1742-5468/ab0c1c](https://doi.org/10.1088/1742-5468/ab0c1c), [https://arxiv.org/abs/1803.06279](https://arxiv.org/abs/1803.06279)
