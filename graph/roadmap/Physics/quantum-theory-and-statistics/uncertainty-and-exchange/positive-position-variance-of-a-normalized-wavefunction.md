# Positive position variance of a normalized wavefunction

Let $\psi\in L^2(\mathbb R^3,dx;\mathbb C)$ satisfy $\int |\psi(x)|^2\,dx=1$ and $\int |x|^2|\psi(x)|^2\,dx<\infty$. Write $m=\int x|\psi(x)|^2\,dx$ for the mean position. Then the total mean-square deviation of position satisfies

$$\int_{\mathbb R^3}|x-m|^2|\psi(x)|^2\,dx>0.$$

Here the position distribution has density $|\psi|^2$ with respect to volume. The statement is about each individual normalized state with finite second moment, not a positive lower bound independent of the state.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the wavefunction is a square-integrable equivalence class, so concentrating at a single point cannot change that class.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): mean position is the integral of the position vector against the normalized density.
- [Probability density of a wavefunction](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/schrodinger-wave-mechanics/density.md): the mean and the mean-square deviation are the first and centered second moments of the position density at a fixed time.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): square integrability of $\psi$ and $|x|\psi$ makes $|x|\,|\psi|^2$ integrable, so the mean is defined; the second moment also bounds the centered second moment.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): if the displayed integral were zero, its nonnegative integrand would vanish almost everywhere. Outside the singleton $\{m\}$ its spatial factor is positive, forcing $\psi$ to vanish almost everywhere there. The singleton has zero volume (it lies in cubes of arbitrarily small volume), contradicting normalization.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, the position density, mean and region probabilities in (2.1)–(2.4), p. 63, and the observation on nonzero position variance at the start of p. 64. The centered-norm formula for an observable is (2.6), p. 64. The finite-second-moment condition spells out when the variance in the example is finite.
- Pinned Physlib: [`positionOperator`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/Position.lean#L349-L357) acts by coordinate multiplication. [`variance_eq_zero_iff_isEigenvector`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/StateObservables/Variance.lean#L100-L110) characterizes zero variance for one operator on a normalized domain vector; it does not state the three-dimensional position result.
