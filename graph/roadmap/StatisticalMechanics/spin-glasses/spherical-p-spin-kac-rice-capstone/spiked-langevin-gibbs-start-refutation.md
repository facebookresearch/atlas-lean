# Stretched-exponential hitting times from the Gibbs start below the threshold (k − 2)/2

For $k > 2$, $\beta < \infty$ and $\lambda = N^\alpha$ with $\alpha < (k-2)/2$, Langevin dynamics for the spiked spherical Hamiltonian started from the pure-noise Gibbs measure on the upper hemisphere needs stretched-exponential time to reach correlation $2N^{-1/2 + \varepsilon}$, except with stretched-exponentially small probability, $\mathbb P$-almost surely.

**Theorem (Ben Arous–Gheissari–Jagannath, Theorem 2.10).** In the setting of [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md), fix $\xi$, $\beta \in (0, \infty)$ and an integer $k > 2$, and let $\lambda_N = N^\alpha$. Let $\pi_{0,\beta}$ be the probability measure on $\mathcal S^N$ with $d\pi_{0,\beta}(x) \propto \exp(-\beta H_0(x))\, dx$, let $\pi^+_{0,\beta} = \pi_{0,\beta}(\,\cdot \mid x_1 > 0)$, and for $\varepsilon > 0$ let $\tau_\varepsilon = \inf\{t > 0 : m_N(X_t) \ge \varepsilon\}$. If $\alpha < (k-2)/2$, there is a $c > 0$ such that for every sufficiently small $\varepsilon > 0$,

$$\limsup_{N\to\infty} \frac{1}{N^{2\varepsilon}} \log \int Q_x\Bigl(\tau_{2N^{-1/2+\varepsilon}} \le e^{cN^\varepsilon}\Bigr)\, d\pi^+_{0,\beta}(x) < -c \qquad \mathbb P\text{-almost surely}.$$

## Depends on

- [Langevin dynamics for a spiked isotropic spin-glass Hamiltonian on the sphere](spiked-spherical-langevin-dynamics.md)

## Proof depends on

- [Boundary of a manifold](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md)

## Expansion

- Define, for a smooth Hamiltonian $V_N$ on $\mathcal S^N$ with Gibbs measure $d\pi\propto e^{-\beta V_N}dx$ and a function $f:\mathcal S^N\to\mathbb R$, the rate function $I_f(a;\epsilon)=-\log\pi(\{x:f(x)\in B_\epsilon(a)\})$, and say that $f$ has an *$\epsilon$-free energy well of height $h$ in $[a,b]$* if there are $c\in(a,b)$ and $\eta>0$ such that $B_\epsilon(a)$, $B_\epsilon(b)$ and $B_\eta(c)$ are disjoint and $\min\{I_f(a;\epsilon),I_f(b;\epsilon)\}-I_f(c;\eta)\ge h$ (Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 7.1, Definition 7.2).
- Prove that if $f$ is smooth with no critical values in an open neighbourhood of $[a,b]$, then the Langevin dynamics for $V_N$ reflected at the [boundary](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md) of $f^{-1}([a,b])$ is well defined in the sense of the martingale problem (used without proof in Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 7.1, proof of Theorem 7.4, citing Guillemin and Pollack, 2010, and Stroock and Varadhan, 2006).
- Prove that this reflected dynamics is reversible with respect to $\pi(\,\cdot\mid f^{-1}([a,b]))$ (stated without proof in Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 7.1, proof of Theorem 7.4).
- Prove that there is a universal constant $C>0$ such that, if $f$ is smooth with no critical values in an open neighbourhood of $[a,b]$ and has an $\epsilon$-free energy well of height $h$ in $[a,b]$ with $\epsilon^2/h\le C\|\nabla f\|^2_{L^\infty(A_\epsilon)}\big/\bigl(N+\sqrt N\beta\|\nabla V_N\|_{L^\infty(A_\epsilon)}\bigr)$, where $A_\epsilon=f^{-1}([a,b])$, then the exit time $\tau_{A_\epsilon^c}$ of $A_\epsilon$ under the Langevin dynamics for $V_N$ satisfies $\int Q_x(\tau_{A_\epsilon^c}\le T)\,d\pi(x\mid A_\epsilon)\le C'\bigl(1+\epsilon^{-4}hT\|\nabla f\|^4_{L^\infty(A_\epsilon)}\bigr)e^{-h}$ for a universal constant $C'$ (Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 7.1, Theorem 7.4 and its proof).
- Define, for a Borel set $A\subset\mathcal S^N$, the restricted free energies $F_0(A)=\frac1N\log\int_Ae^{-\beta H_0(x)}dx$ and $F(A)=\frac1N\log\int_Ae^{-\beta H(x)}dx$, and the equatorial band $A_\delta=\{x:m_N(x)\in(-\delta,\delta)\}$ (Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 7.2).
- Prove that $\mathbb E[\pi_{0,\beta}(A)]=\int_Adx$ for every fixed Borel set $A\subset\mathcal S^N$ (stated without proof in Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 7.2, proof of Lemma 7.5).
- Prove that there is a universal constant $C>0$ such that $\int\mathbf 1\{|m_N(x)|>t\}\,dx\le Ce^{-t^2N/C}$ for every $t>0$ (stated without proof in Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 6.1, Lemma 6.1).
- Prove that for every $\xi$ and $\beta,\epsilon>0$, with $\delta_N=N^{-1/2+\epsilon}$, there is $C>0$ such that $F_0(A_{\delta_N/2})-F_0(A_{\delta_N}\setminus A_{\delta_N/2})\ge CN^{-1+2\epsilon}$ eventually $\mathbb P$-almost surely (Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 7.2, Lemma 7.5 and its proof).
- Prove that if $\alpha<(k-2)/2$, then for every sufficiently small $\epsilon\in(0,\tfrac12)$, eventually $\mathbb P$-almost surely, the function $f(x)=(x,e_1)$ has a $(\tfrac12N^\epsilon)$-free energy well of height $N^{2\epsilon}$ in $[-\tfrac32N^\epsilon,\tfrac32N^\epsilon]$ for the Gibbs measure $d\pi_\beta\propto e^{-\beta H}dx$ (Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 7.2, Proposition 7.1 and its proof).
- Prove that, under the same conditions, $\int Q_x(\tau\le T)\,d\pi_\beta(x\mid|x_1|\le\tfrac32N^\epsilon)\le C\,T e^{-N^{2\epsilon}}$ for a constant $C$, where $\tau$ is the first time $t$ with $|(X_t,e_1)|\ge2N^\epsilon$ (stated without proof in Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 7.3, display (7.5)).
- Prove that, for $\epsilon>0$ small enough and $N$ large enough, the measures $\nu=\pi_\beta(\,\cdot\mid|x_1|\le\tfrac32N^\epsilon)$ and $\nu_0=\pi_{0,\beta}(\,\cdot\mid|x_1|\le\tfrac32N^\epsilon)$ satisfy $\tfrac12\le d\nu/d\nu_0\le2$ (Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 7.3).
- Prove that there is a universal constant $C>0$ such that $\pi_{0,\beta}(|x_1|\ge\tfrac32N^\epsilon)\le Ce^{-N^{2\epsilon}/C}$ eventually $\mathbb P$-almost surely (stated without proof in Ben Arous, Gheissari and Jagannath, 2019, arXiv:1808.00921v2, Section 7.3).

## Remarks

The source's claims beyond the statement above. "For the refutation problem, the threshold $\alpha_c(\infty)$ also has a natural (heuristic) interpretation: if $\alpha<\alpha_c(\infty)$, then Langevin dynamics started uniformly at random would take exponential time to solve the recovery problem when given a pure signal, i.e., $H_0(x)=0$. We conjecture that this is also the case when $H_0$ is added back, so that $\alpha_c(\infty)$ is sharp for uniform at random initialization." (§1). "Motivated by the fact that in the limit as $\beta \to 0$, $\pi^+_{0,\beta}$ approximates the volume measure on $\mathcal S^N \cap \{x_1 > 0\}$, we believe that a similar refutation result also holds for initialization from the volume measure whenever $\alpha < \alpha_c(\infty)$; this would make the thresholds $\alpha_c(\infty)$ and $k_c(\infty)$ sharp for initialization from the volume measure." (§2.4).

## Sources

- G. Ben Arous, R. Gheissari and A. Jagannath, "Algorithmic thresholds for tensor PCA", *The Annals of Probability* 48 (2020), 2052–2087, [doi:10.1214/19-AOP1415](https://doi.org/10.1214/19-AOP1415); numbering of arXiv:1808.00921v2 ([arXiv](https://arxiv.org/abs/1808.00921v2)): §2.4, Theorem 2.10, with the outline in §2.5.2 and the proof in §7.
- arXiv:1808.00921v2 (2019), read; published as *The Annals of Probability* 48 (2020), 2052–2087.
