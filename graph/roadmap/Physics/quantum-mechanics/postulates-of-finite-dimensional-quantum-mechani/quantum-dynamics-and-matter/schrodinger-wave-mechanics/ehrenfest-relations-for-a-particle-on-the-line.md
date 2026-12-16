# Ehrenfest relations for a particle on the line

For a Schwartz-class solution of the one-dimensional Schrödinger equation with a smooth potential whose derivatives grow at most polynomially, the norm is conserved, the mean position moves with the mean momentum over the mass, and the mean momentum changes at the mean force $-V'$.

**Theorem.** Let $m,\hbar>0$ and let $V:\mathbb R\to\mathbb R$ be smooth with every derivative bounded by a polynomial. Let $\psi:\mathbb R\to\mathcal S(\mathbb R)$ be differentiable as a map into the Fréchet space $\mathcal S(\mathbb R)$ of Schwartz functions, with

$$
i\hbar\,\partial_t\psi(t)=-\frac{\hbar^2}{2m}\,\psi(t)''+V\,\psi(t)\qquad(t\in\mathbb R).
$$

Define

$$
N(t)=\int|\psi|^2\,dx,\qquad X(t)=\int x\,|\psi|^2\,dx,\qquad P(t)=\int\overline{\psi}\,(-i\hbar\,\psi')\,dx .
$$

Then $N$, $X$ and $P$ are real and differentiable, and

$$
N'(t)=0,\qquad X'(t)=\frac{P(t)}m,\qquad P'(t)=-\int V'(x)\,|\psi(t,x)|^2\,dx .
$$

These are the expectation values of the [position operator](../../position-operator.md) and of $\hbar$ times the [momentum operator](../../momentum-operator.md), which is written there with $\hbar=1$.

## Remarks

**The source's claims beyond the statement above.** The source obtains the time derivative of an average from the commutator with the Hamiltonian (Section 20-7, Eq. (20.82)):

$$\dot{\hat A}=\frac{i}{\hbar}\,(\hat H\hat A-\hat A\hat H).$$

It singles this out as a noteworthy result that holds for every operator $\hat A$. For the position it concludes, calling the result pretty, that when the mean of $x$ changes in time the centre of gravity drifts with velocity equal to the mean momentum over $m$, just as in classical mechanics; and for the momentum it again recovers what classical mechanics gives, the right-hand side being the force, so that Newton’s law follows, while warning that these laws hold for the *operators* that yield the *average* values and do not describe the detailed goings-on within an atom.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Section 20-7, with Section 7-4 ([official online edition](https://www.feynmanlectures.caltech.edu/III_20.html#Ch20-S7)); the source derives the time derivative of an average from the commutator with the Hamiltonian and obtains the classical equations for the averages of position and momentum.
