# Duhamel two-point function for finite quantum systems

The Duhamel two-point function averages an operator pair along imaginary-time Gibbs evolution.

Let $\mathcal{H}$ be a nonzero finite-dimensional Hilbert space, let $H = H^*$ be a Hamiltonian on $\mathcal{H}$, let $\beta > 0$, and set $Z_{\beta,H} = \operatorname{tr}(e^{-\beta H})$.

**Definition (in the normalization of Dyson–Lieb–Simon, 1978).** For $A, B \in \mathcal{B}(\mathcal{H})$, their *Duhamel two-point function* is the bilinear form

$$
(A,B)_{\beta,H}
=
\frac{1}{Z_{\beta,H}}
\int_0^1
\operatorname{tr}\!\left(e^{-s\beta H} A e^{-(1-s)\beta H} B\right)
\, ds.
$$

Thus the quadratic expression associated with an operator $A$ is $(A^*,A)_{\beta,H}$.

## Depends on

- [Finite-dimensional KMS states coincide with Gibbs states](finite-dimensional-kms-equals-gibbs.md): Gibbs partition function $Z_{\beta,H}$ and normalized trace state

## Proof depends on

- [Finite-dimensional KMS states coincide with Gibbs states](finite-dimensional-kms-equals-gibbs.md): finite-dimensional Gibbs functional calculus and trace

## Sources

- F. J. Dyson, E. H. Lieb, and B. Simon, "Phase transitions in quantum spin systems with isotropic and nonisotropic interactions", *Journal of Statistical Physics* 18 (1978), 335–383, §2, eq. (16), [doi:10.1007/BF01106729](https://doi.org/10.1007/BF01106729).
