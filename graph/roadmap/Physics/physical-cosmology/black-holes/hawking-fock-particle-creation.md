# Fock-space particle creation from a Hawking Bogoliubov mode

On the single-mode bosonic Fock domain, a canonical Bogoliubov transformation whose coefficients obey the Hawking Boltzmann ratio $|\beta|^2 = e^{-2\pi\omega/\kappa}|\alpha|^2$ produces a strictly positive expected outgoing particle number $(e^{2\pi\omega/\kappa} - 1)^{-1}$ in the in-vacuum.

Let $\omega > 0$ and $\kappa > 0$. On the finite-particle bosonic Fock domain $\mathbb{N} \to_0 \mathbb{C}$ with canonical operators $[a, a^\dagger] = 1$ and unit in-vacuum $|0_{\mathrm{in}}\rangle$ ($a|0_{\mathrm{in}}\rangle = 0$), let $\alpha, \beta \in \mathbb{C}$ define $b = \alpha a + \beta a^\dagger$ and $b^\dagger = \bar\alpha a^\dagger + \bar\beta a$. Assume that:

1. $b$ and $b^\dagger$ preserve the canonical commutation relation $[b, b^\dagger] = 1$;
2. the Bogoliubov weights satisfy the Boltzmann ratio $|\beta|^2 = e^{-2\pi\omega/\kappa}|\alpha|^2$.

Then the expected outgoing particle number in the in-vacuum is strictly positive and equals the Planck occupation number:

$$
\langle 0_{\mathrm{in}}|b^\dagger b|0_{\mathrm{in}}\rangle = \frac{1}{e^{2\pi\omega/\kappa} - 1} > 0 .
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Evaluating $[b, b^\dagger] = (|\alpha|^2 - |\beta|^2)\,1$ on the occupation basis shows that $[b, b^\dagger] = 1$ holds if and only if $|\alpha|^2 - |\beta|^2 = 1$, and direct computation on $|0_{\mathrm{in}}\rangle$ gives $b|0_{\mathrm{in}}\rangle = \beta|1\rangle$ and $\langle 0_{\mathrm{in}}|b^\dagger b|0_{\mathrm{in}}\rangle = |\beta|^2$. Combining $|\alpha|^2 - |\beta|^2 = 1$ with $|\beta|^2 = e^{-2\pi\omega/\kappa}|\alpha|^2$ yields $(e^{2\pi\omega/\kappa} - 1)|\beta|^2 = 1$, hence $|\beta|^2 = (e^{2\pi\omega/\kappa} - 1)^{-1} > 0$ since $e^{2\pi\omega/\kappa} > 1$.

## Sources

- S. W. Hawking, "Particle creation by black holes", *Communications in Mathematical Physics* 43 (1975), 199–220, §2. [doi:10.1007/BF02345020](https://doi.org/10.1007/BF02345020)
- R. M. Wald, "On particle creation by black holes", *Communications in Mathematical Physics* 45 (1975), 9–34. [doi:10.1007/BF01609863](https://doi.org/10.1007/BF01609863)
- D. Harlow, "Jerusalem lectures on black holes and quantum information", *Reviews of Modern Physics* 88 (2016), 015002; [arXiv:1409.1231v5](https://arxiv.org/abs/1409.1231v5), §§4.1–4.3. [doi:10.1103/RevModPhys.88.015002](https://doi.org/10.1103/RevModPhys.88.015002)
