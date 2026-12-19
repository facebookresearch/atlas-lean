# Cardy's asymptotic formula for the growth of states

If a sequence of energies has a unique zero, and its shifted Boltzmann sum is invariant under $\beta\mapsto4\pi^2/\beta$, then the number of states up to energy $\Delta$ has logarithm asymptotic to $4\pi\sqrt{\kappa\Delta}$. For a modular-invariant unitary two-dimensional conformal field theory with $c_L=c_R=c>0$ this is $2\pi\sqrt{c\Delta/3}$.

**Theorem.** Let $\kappa>0$ and let $(\Delta_i)_{i\ge0}$ be a sequence of real numbers such that

1. $\Delta_0=0$ and $\Delta_i>0$ for every $i\ge1$ (a unique ground state, of energy $0$);
2. $Z(\beta)=\sum_{i\ge0}e^{-\beta(\Delta_i-\kappa)}$ converges for every $\beta>0$;
3. $Z(\beta)=Z(4\pi^2/\beta)$ for every $\beta>0$.

Let $\mathcal{N}(\Delta)=\#\{i:\Delta_i\le\Delta\}$, which is finite by hypothesis 2. Then $Z(\beta)=e^{4\pi^2\kappa/\beta}\,(1+o(1))$ as $\beta\to0^+$, and

$$
\log\mathcal{N}(\Delta)\sim4\pi\sqrt{\kappa\,\Delta}\qquad(\Delta\to\infty),
$$

that is, the ratio of the two sides tends to $1$. The statement is about the counting function, an average over states; it does not assert the corresponding asymptotics of the multiplicity of each individual energy, which needs further hypotheses.

**Conformal field theory.** Let the theory have Virasoro central charges $c_L=c_R=c>0$, with $L_0$ and $\bar L_0$ (the zero modes of the two commuting copies of the [Virasoro algebra](virasoro-lie-algebra.md)) diagonalizable with eigenvalues $h_i,\bar h_i\ge0$, finitely many states below each energy, and a unique state with $h=\bar h=0$.

- If the partition function $Z(\beta)=\mathrm{Tr}\,e^{-\beta(L_0+\bar L_0-c/12)}$ converges for $\beta>0$ and is invariant under the modular transformation $\beta\mapsto4\pi^2/\beta$, the theorem applies with $\Delta_i=h_i+\bar h_i$ and $\kappa=c/12$, giving $\log\mathcal{N}(\Delta)\sim2\pi\sqrt{c\Delta/3}$.
- If a chiral character $\chi(\beta)=\mathrm{Tr}\,e^{-\beta(L_0-c/24)}$ is invariant under $\beta\mapsto4\pi^2/\beta$, the theorem applies with $\Delta_i=h_i$ and $\kappa=c/24$, giving $\log\mathcal{N}(h)\sim2\pi\sqrt{ch/6}$.

Strominger and Vafa use the chiral form to count Bogomol'nyi–Prasad–Sommerfield states in a specific D-brane model and compare the count with the Bekenstein–Hawking entropy of a five-dimensional extremal black hole; that model-dependent count and comparison are not part of this statement.

## Depends on

- [Virasoro Lie algebra](virasoro-lie-algebra.md)

## Proof depends on

- [Virasoro Lie algebra](virasoro-lie-algebra.md)

## Sources

- B. Mukhametzhanov and A. Zhiboedov, "Modular invariance, tauberian theorems and microcanonical entropy", *Journal of High Energy Physics* 2019, no. 10, 261 ([arXiv:1904.06359v1](https://arxiv.org/abs/1904.06359v1)), §1, equation (1.1) and Theorem (equation (1.8)) (proves the modular-invariant $c/12$ case, from which the general $\kappa>0$ statement follows by rescaling $c=12\kappa$).
- A. Strominger and C. Vafa, "Microscopic origin of the Bekenstein–Hawking entropy", *Physics Letters B* 379 (1996), 99–104 ([arXiv:hep-th/9601029v2](https://arxiv.org/abs/hep-th/9601029v2)), §1, equations (1.1)–(1.2) and §3.
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.15 (not read; unverified).
