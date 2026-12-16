# Ambartsumian–Chandrasekhar H-function invariance

Adding a thin layer to a semi-infinite homogeneous scattering atmosphere cannot change its reflection law. Ambartsumian's principle of invariance turns this into a nonlinear functional equation whose solution factors the reflection function through a single function of one variable, the H-function, which obeys Chandrasekhar's nonlinear integral equation and explicit moment identities.

Setting: plane-parallel semi-infinite homogeneous atmosphere with isotropic scattering and single-scattering albedo $0 < \varpi_0 \le 1$; characteristic function $\Psi(\mu) = \varpi_0/2$; a parallel beam of net flux $\pi F$ per unit area normal to itself incident at direction cosine $\mu_0 \in (0,1]$; diffusely reflected intensity written as $I(0,\mu) = \frac{F}{4\mu}\,\mathcal{S}(\mu,\mu_0)$ for $\mu \in (0,1]$.

**Theorem (Ambartsumian 1943; Chandrasekhar 1950).** The principle of invariance implies

$$
\left(\frac{1}{\mu} + \frac{1}{\mu_0}\right)\mathcal{S}(\mu,\mu_0) = \varpi_0\,H(\mu)\,H(\mu_0),
$$

where $H$ is continuous on $[0,1]$ and solves

$$
H(\mu) = 1 + \mu H(\mu)\int_0^1 \frac{\Psi(\mu')\,H(\mu')}{\mu + \mu'}\,d\mu' .
$$

Among the continuous solutions, the physical one is singled out by

$$
\int_0^1 \Psi(\mu)H(\mu)\,d\mu = 1 - \sqrt{1 - \varpi_0},
$$

and it is the unique solution with this property. In the conservative case $\varpi_0 = 1$ the moments are $\int_0^1 H(\mu)\,d\mu = 2$ and $\int_0^1 \mu H(\mu)\,d\mu = 2/\sqrt{3}$.

## Depends on

- [Well-posedness of radiative transfer in a scattering gray slab](../../../Analysis/partial-differential-equations/radiative-transfer-in-a-gray-slab/well-posedness-of-radiative-transfer-in-a-scattering-gray-slab.md)

## Proof depends on

- [Well-posedness of radiative transfer in a scattering gray slab](../../../Analysis/partial-differential-equations/radiative-transfer-in-a-gray-slab/well-posedness-of-radiative-transfer-in-a-scattering-gray-slab.md)

## Expansion

1. Define the transfer problem with an incident beam and the diffuse reflection function, and prove its existence via the slab well-posedness theory and the limit of infinite thickness.
2. Formulate the principle of invariance as an identity for the derivative of the reflected field under addition of a layer of optical thickness $d\tau$.
3. Derive the functional equation for $\mathcal{S}$ and show that it factors as stated, defining $H$.
4. Integrate the H-equation against $\Psi$ to obtain a quadratic equation for the zeroth moment and select the root $1 - \sqrt{1 - \varpi_0}$.
5. Prove the explicit representation below and deduce uniqueness of the physical solution:

    $$
    \ln H(\mu) = -\frac{\mu}{\pi}\int_0^\infty \frac{\ln\left(1 - \varpi_0\frac{\arctan t}{t}\right)}{1 + \mu^2 t^2}\,dt .
    $$

6. Compute the first moment in the conservative case from the second-moment identity of the H-equation.

## Sources

- V. A. Ambartsumian, "Diffuse reflection of light by a foggy medium", Comptes Rendus (Doklady) de l'Académie des Sciences de l'URSS 38 (1943), 229–232. Principle of invariance.
- S. Chandrasekhar, Radiative Transfer, Clarendon Press, Oxford, 1950; reprinted by Dover, New York, 1960. Principles of invariance, the H-functions, their integral equations, moment relations and explicit representation.
