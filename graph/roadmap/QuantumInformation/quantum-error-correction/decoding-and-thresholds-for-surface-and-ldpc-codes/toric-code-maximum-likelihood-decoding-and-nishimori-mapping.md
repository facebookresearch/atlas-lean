# Toric code maximum-likelihood decoding and Nishimori statistical-mechanics mapping

For the $L \times L$ toric code under i.i.d. phase-flip ($Z$) noise of rate $p \in (0, 1/2)$, the probability of each logical error coset $[E]$ equals the partition function of a two-dimensional random-bond Ising model along the Nishimori line $e^{-2\beta J} = \frac{p}{1 - p}$, corresponding under the Dennis–Kitaev–Landahl–Preskill statistical-mechanics mapping to the Nishimori multicritical point.

Let $\mathcal{C}_L$ be the $L \times L$ toric code on a periodic square lattice $\Lambda_L$ with $2 L^2$ edge qubits, vertex star stabilizers $A_s = \prod_{e \ni s} X_e$ (whose syndromes detect $Z$ errors at endpoints $\partial E$) and plaquette stabilizers $B_p = \prod_{e \in \partial p} Z_e$ (generating the $Z$-stabilizer group $\mathcal{S}_Z$). Under independent $Z$-error rate $p \in (0, 1/2)$, each edge $e$ suffers $Z_e$ independently with probability $p$, producing a $1$-chain $E \in \mathbb{F}_2^{2 L^2}$ with probability $\Pr(E) = p^{|E|}(1 - p)^{2 L^2 - |E|}$.

**(1) Exact coset-probability partition-function identity.** (Dennis–Kitaev–Landahl–Preskill 2002, Section IV) Given an error chain $E$ with syndrome $\sigma = \partial E$, any equivalent error $E' = E + \partial \mathbf{s}$ differing by a product of plaquette stabilizers $B_p$ is parameterized by Ising spins $s_p \in \{-1, +1\}$ on the $L^2$ plaquettes (with $s_p = -1$ if $B_p$ is applied, $s_p = +1$ otherwise; two opposite global spin assignments $\pm \mathbf{s}$ give the same $Z$-stabilizer). Define bond couplings $\eta_e = (-1)^{E_e} \in \{-1, +1\}$ and inverse temperature $\beta J$ satisfying the *Nishimori condition*

$$
e^{-2 \beta J} = \frac{p}{1 - p}, \qquad \text{i.e.}\quad \beta J = \frac{1}{2} \ln\!\left(\frac{1 - p}{p}\right) > 0.
$$

Then the total probability of the logical homology coset $[E] = E + \mathcal{S}_Z$ equals

$$
\Pr\bigl([E]\bigr) = \frac{1}{2}\bigl(p(1 - p)\bigr)^{L^2}\, \sum_{\mathbf{s} \in \{-1, +1\}^{L^2}} \exp\!\left(\beta J \sum_{e = \langle p, q \rangle} \eta_e\, s_p s_q\right) = \frac{1}{2}\bigl(p(1 - p)\bigr)^{L^2}\, Z_{\mathrm{RBIM}}(\beta J, \boldsymbol{\eta}),
$$

where $Z_{\mathrm{RBIM}}(\beta J, \boldsymbol{\eta})$ is the partition function of the $2\mathrm{D}$ $\pm J$ random-bond Ising model with disorder distribution $\Pr(\eta_e = -1) = p$ along the Nishimori line.

**(2) Statistical-mechanics threshold correspondence.** For a nontrivial logical $Z$-loop $L_0$, comparing coset probabilities $\Pr([E + L_0]) / \Pr([E]) = Z_{\mathrm{RBIM}}(\beta J, \boldsymbol{\eta}') / Z_{\mathrm{RBIM}}(\beta J, \boldsymbol{\eta}) = e^{-\Delta F_L}$ defines the *domain-wall free-energy cost* $\Delta F_L = -\ln\bigl(\Pr([E + L_0])/\Pr([E])\bigr)$ of flipping couplings along $L_0$. Under the Dennis–Kitaev–Landahl–Preskill statistical-mechanics correspondence, maximum-likelihood decoding succeeds with probability $\to 1$ as $L \to \infty$ in the ferromagnetic phase where $\Delta F_L \to +\infty$ and fails in the paramagnetic phase, identifying the optimal threshold with the $2\mathrm{D}$ RBIM Nishimori multicritical point (estimated numerically at $p_c \approx 0.1094$ in Dennis–Kitaev–Landahl–Preskill 2002, Section IV).

## Proof sketch

For each edge $e$ separating adjacent plaquettes $p, q$, the error indicator on $E' = E + \partial \mathbf{s}$ is $E'_e = \frac{1 - \eta_e s_p s_q}{2} \in \{0, 1\}$, so $p^{E'_e}(1 - p)^{1 - E'_e} = \sqrt{p(1 - p)}\, e^{\beta J \eta_e s_p s_q}$ when $e^{-2\beta J} = \frac{p}{1 - p}$. Multiplying over all $2 L^2$ edges gives $\Pr(E + \partial\mathbf{s}) = (p(1 - p))^{L^2} \exp(\beta J \sum_e \eta_e s_p s_q)$. Because the global spin flip $\mathbf{s} \mapsto -\mathbf{s}$ leaves every product $s_p s_q$ unchanged (reflecting $\prod_p B_p = I$), summing over all $2^{L^2}$ spin configurations double-counts every element of $[E]$, yielding the factor $\frac{1}{2}$.

## Depends on

- [Toric code](../topological-codes/toric-code.md)

## Proof depends on

- [Toric code](../topological-codes/toric-code.md)

## Sources

- E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*, J. Math. Phys. 43 (2002), 4452–4505, Section IV. <https://doi.org/10.1063/1.1499754>
