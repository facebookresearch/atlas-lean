# Exact modular decoding of small GKP oscillator shifts

Let $n\ge 2$ be an integer and $\alpha>0$. On tempered distributions on $\mathbb R$, let $T_a$ and $M_b$ denote translation and modulation for real $a,b$. For a Schwartz test function $\varphi$, these act by $(T_a f)(\varphi)=f(\varphi(\cdot+a))$ and $(M_b f)(\varphi)=f(e^{ib(\cdot)}\varphi)$, with distributions taken to be complex-linear on test functions. Set $S_q=M_{2\pi/\alpha}$ and $S_p=T_{n\alpha}$, and let $f\ne 0$ be fixed by both. For real $u,v$ with $|u|<\alpha/2$ and $|v|<\pi/(n\alpha)$, the displaced distribution $g=T_uM_v f$ has joint eigenvalues

$$S_qg=e^{2\pi i u/\alpha}g,\qquad S_pg=e^{-in\alpha v}g.$$

The first eigenvalue determines $u$ modulo $\alpha$ and the second determines $v$ modulo $2\pi/(n\alpha)$. Each residue has exactly one representative in its stated open interval for these errors. Applying $M_{-v}T_{-u}$ with those representatives recovers $f$ exactly.

## Depends on

None.

## Proof depends on

- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)

## Sources

- D. Gottesman, A. Kitaev and J. Preskill, "Encoding a qubit in an oscillator", Phys. Rev. A 64 (2001), 012310, arXiv:quant-ph/0008040v3, Section IV, Eqs. (21)–(24), pp. 4–5; Section X, modular syndrome readout accompanying Eq. (105) and Fig. 4, p. 13.
