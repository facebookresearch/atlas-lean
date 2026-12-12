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

that is, the ratio of the two sides tends to $1$. The first claim holds because, as $\beta'=4\pi^2/\beta\to\infty$, the terms with $i\ge1$ of $e^{-\beta'\kappa}Z(\beta')$ tend to $0$; the second follows from it by the Tauberian theorem for logarithmic asymptotics of Laplace–Stieltjes transforms of nondecreasing functions. The statement is about the counting function, an average over states; it does not assert the corresponding asymptotics of the multiplicity of each individual energy, which needs further hypotheses.

**Conformal field theory.** Let the theory have Virasoro central charges $c_L=c_R=c>0$, with $L_0$ and $\bar L_0$ (the zero modes of the two commuting copies of the [Virasoro algebra](virasoro-algebra-universal-central-extension.md)) diagonalizable with eigenvalues $h_i,\bar h_i\ge0$, finitely many states below each energy, and a unique state with $h=\bar h=0$.

- If the partition function $Z(\beta)=\mathrm{Tr}\,e^{-\beta(L_0+\bar L_0-c/12)}$ converges for $\beta>0$ and is invariant under the modular transformation $\beta\mapsto4\pi^2/\beta$, the theorem applies with $\Delta_i=h_i+\bar h_i$ and $\kappa=c/12$, giving $\log\mathcal{N}(\Delta)\sim2\pi\sqrt{c\Delta/3}$.
- If a chiral character $\chi(\beta)=\mathrm{Tr}\,e^{-\beta(L_0-c/24)}$ is invariant under $\beta\mapsto4\pi^2/\beta$, the theorem applies with $\Delta_i=h_i$ and $\kappa=c/24$, giving $\log\mathcal{N}(h)\sim2\pi\sqrt{ch/6}$.

Strominger and Vafa use the chiral form to count Bogomol'nyi–Prasad–Sommerfield states in a specific D-brane model and compare the count with the Bekenstein–Hawking entropy of a five-dimensional extremal black hole; that model-dependent count and comparison are not part of this statement.

## Depends on

- [The Virasoro algebra is the universal central extension of the Witt algebra](virasoro-algebra-universal-central-extension.md)

## Proof depends on

- [The Virasoro algebra is the universal central extension of the Witt algebra](virasoro-algebra-universal-central-extension.md)

## Sources

- J. L. Cardy, "Operator content of two-dimensional conformally invariant theories", *Nuclear Physics B* 270 (1986), 186–204. [doi:10.1016/0550-3213(86)90552-3](https://doi.org/10.1016/0550-3213%2886%2990552-3)
- A. E. Ingham, "A Tauberian theorem for partitions", *Annals of Mathematics* (2) 42 (1941), 1075–1090.
- G. H. Hardy and S. Ramanujan, "Asymptotic formulae in combinatory analysis", *Proceedings of the London Mathematical Society* (2) 17 (1918), 75–115.
- B. Mukhametzhanov and A. Zhiboedov, "Modular invariance, tauberian theorems and microcanonical entropy", *Journal of High Energy Physics* 2019, no. 10, 261.
- A. Strominger and C. Vafa, "Microscopic origin of the Bekenstein–Hawking entropy", *Physics Letters B* 379 (1996), 99–104. [doi:10.1016/0370-2693(96)00345-0](https://doi.org/10.1016/0370-2693%2896%2900345-0)
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §31.15.
