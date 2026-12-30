# Energy-tail tests for the short-time survival probability

Let $A$ be a self-adjoint Hamiltonian on a separable complex Hilbert space, with projection-valued spectral measure $E_A$ (so $A=\int\lambda\,dE_A(\lambda)$), $\psi$ a unit vector, $\mu(B)=\|E_A(B)\psi\|^2$ for Borel $B\subset\mathbb R$ its energy distribution (a probability measure), and $p(t)=|\langle\psi,e^{-itA}\psi\rangle|^2$. No domain assumption on $\psi$ is made. The following extended limit always exists:

$$
 \lim_{t\to0}\frac{1-p(t)}{t^2}=
 \begin{cases}\|A\psi\|^2-|\langle\psi,A\psi\rangle|^2,&\psi\in D(A),\\ +\infty,&\psi\notin D(A).\end{cases}
$$

There is a weaker, exact criterion for a survival loss smaller than linear:

$$
 1-p(t)=o(|t|)\ (t\to0)\quad\Longleftrightarrow\quad R\,\mu(\{|\lambda|>R\})\to0\ (R\to\infty).
$$

Let $P_\psi$ be the orthogonal projection onto the initial line $\mathbb C\psi$. Under the latter condition, $n$ projections back onto that line, at equal time steps over any fixed time $T$, have total survival probability $\|(P_\psi e^{-iTA/n})^n\psi\|^2=p(T/n)^n\to1$ as $n\to\infty$. This sufficient condition for repeated survival does not even require a finite first absolute energy moment: it holds for some $A$ and $\psi$ with $\int|\lambda|\,d\mu(\lambda)=\infty$.

## Depends on

- [Spectral integration against a projection-valued measure](../../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Infinitesimal generator of a one-parameter unitary group](../../../../Analysis/operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/generator-of-a-one-parameter-unitary-group.md)
- [Orthogonal projection onto the line of a unit vector](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)

## Proof depends on

- [A tail criterion for sublinear loss of the cosine transform](cosine-loss-and-probability-tails.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)
- [Orthogonal projection onto the line of a unit vector](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)

## Expansion

Check the domain and transition probability conventions against the sources. The remaining steps are:

- The survival amplitude as a Fourier transform: $\langle\psi,e^{-itA}\psi\rangle=\int e^{-it\lambda}\,d\mu(\lambda)$.
- Domain and moments from the spectral measure: $\psi\in D(A)$ exactly when $\int\lambda^2\,d\mu<\infty$ (Teschl, §3.1, (3.26), pp. 103–104), and then $\|A\psi\|^2=\int\lambda^2\,d\mu$ and $\langle\psi,A\psi\rangle=\int\lambda\,d\mu$.
- The survival probability through the difference distribution: $p(t)=\int\cos(td)\,d\nu(d)$, where $\nu$ is the law of $\lambda-\lambda'$ under $\mu\otimes\mu$.
- Tails of the difference distribution: $R\,\mu(\{|\lambda|>R\})\to0$ exactly when $R\,\nu(\{|d|>R\})\to0$.
- The spectral measure of a multiplication operator: multiplication by $x$ on $L^2(\mathbb R,m)$ has spectral projections given by multiplication by indicator functions.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.11)–(5.12), printed p. 150, for transition probabilities; §3.1, (3.26), pp. 103–104, for the domain in terms of the spectral measure.

- P. Facchi and S. Pascazio, *Quantum Zeno dynamics: mathematical and physical aspects*, J. Phys. A 41 (2008), 493001, arXiv:0903.3297, §2.1, (3) and (8), pp. 9–10 of the arXiv version: the finite-moment quadratic survival law and the limit under repeated projections. In §7, (92)–(104), pp. 27–28, they justify the rank-one limit for a nonnegative Hamiltonian and a vector in its form domain. Their §§1 and 10 attribute the Zeno effect to Misra and Sudarshan.

Derived here are the rigorous two-branch variance limit for arbitrary self-adjoint generators (including infinite variance outside the operator domain), the tail criterion for sublinear loss, the projection limit under that criterion without semiboundedness, and the example with infinite first absolute moment.
