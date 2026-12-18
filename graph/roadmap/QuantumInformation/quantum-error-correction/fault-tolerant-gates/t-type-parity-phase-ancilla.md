# Two T-type magic states yield a phase ancilla

Use the computational basis $|0\rangle,|1\rangle$ of $\mathbb C^2$. Let $|T_{\mathrm{BK}}\rangle=\cos\beta\,|0\rangle+e^{i\pi/4}\sin\beta\,|1\rangle$, where $0<\beta<\pi/4$ and $\cos(2\beta)=1/\sqrt3$. Measuring $Z\otimes Z$, with $Z=\operatorname{diag}(1,-1)$, on $|T_{\mathrm{BK}}\rangle^{\otimes 2}$ gives eigenvalue $+1$ with probability $2/3$. Conditioned on that outcome, apply controlled-NOT from the first qubit to the second, discard the second qubit, and apply the Hadamard matrix $2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ to the first. The resulting state is $|A_{-\pi/6}\rangle=2^{-1/2}(|0\rangle+e^{-i\pi/6}|1\rangle)$ up to a global phase. Here controlled-NOT maps $|a,b\rangle$ to $|a,a+b\rangle$ for bits $a,b$, with addition modulo $2$.

## Depends on

- [Magic states](magic-state.md)

## Proof depends on

None.

## Sources

- S. Bravyi and A. Kitaev, "Universal quantum computation with ideal Clifford gates and noisy ancillas", Phys. Rev. A 71 (2005), 022316, arXiv:quant-ph/0403025v2, Section III, Eq. (4) and the subsequent parity calculation, p. 5.
