# One-sided voltage noise conventions

Use ordinary frequency $f$ in hertz. For a real, stationary, zero-mean voltage fluctuation $V$, the **one-sided voltage density** $S_{\mathrm{cl}}$ in square volts per hertz is normalized by

$$
\langle V_{[a,b]}^2\rangle=\int_a^b S_{\mathrm{cl}}(f)\,df,\qquad 0\le a\le b.
$$

Here $V_{[a,b]}$ is the output of an ideal unit-gain filter passing $a\le |f|\le b$, and the brackets denote ensemble mean. Assume a spectral density on the bands in use, with no spectral lines there. For ideal white noise only finite-band outputs are required.

For a stationary quantum voltage fluctuation $\hat V$, use the ordered spectrum

$$
C(f)=\int_{\mathbb R}e^{2\pi i f t}\langle\hat V(t)\hat V(0)\rangle\,dt,
$$

with quantum expectation in the stationary state and the Fourier transform understood in the spectral sense. Where this spectrum has a density, the one-sided **emission** and **symmetrized** conventions at $f>0$ are respectively

$$
S_{\mathrm{em}}(f)=2C(-f),\qquad S_{\mathrm{sym}}(f)=C(f)+C(-f).
$$

The positive argument of $S_{\mathrm{em}}$ labels the radiation frequency. With the Fourier sign above the source emits at negative argument of $C$.

## Depends on

None

## Proof depends on

None

## Sources

- A. A. Clerk et al., [*Introduction to quantum noise, measurement, and amplification*](https://arxiv.org/pdf/0810.4729v2#page=54), *Rev. Mod. Phys.* 82 (2010), 1155–1208, arXiv:0810.4729v2, Appendix A.1, (A1) and (A4)–(A7), and A.3, (A25)–(A27), for stationary noise, the ideal white spectrum and filter normalization.
- A. A. Clerk et al., [*Introduction to quantum noise, measurement, and amplification*](https://arxiv.org/pdf/0810.4729v2#page=6), *Rev. Mod. Phys.* 82 (2010), 1155–1208, arXiv:0810.4729v2, §II.A–B, (2.1), Fig. 1 and (2.6), and Appendix D.3, (D35)–(D40), for frequency sign and ordering. The one-sided emission convention doubles the emitting side, with the same classical normalization as footnote 25.
