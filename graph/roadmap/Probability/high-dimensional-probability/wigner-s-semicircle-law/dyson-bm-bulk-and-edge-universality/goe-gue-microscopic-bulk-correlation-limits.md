# GOE and GUE microscopic bulk correlation limits

Fix $\beta\in\{1,2\}$, with $\beta=1$ for the GOE and $\beta=2$ for the GUE, in the normalization whose limiting density is the semicircle law on $[-2,2]$. Let $\mu_{N,\beta}$ be the probability law of the ordered eigenvalues on the Weyl chamber, let $\widetilde\mu_{N,\beta}$ be its symmetrization over all $N!$ permutations, and define the probability-normalized $k$-point marginal by

$$
p_{N,\beta}^{(k)}(du_1\cdots du_k)
:=\int_{\mathbb R^{N-k}}\widetilde\mu_{N,\beta}(du_1\cdots du_N).
$$

For the Gaussian ensembles these measures have smooth densities, denoted by the same symbols. For the GUE, the point-process correlation density $R_{N,k,2}$ and its determinantal kernel $K_N$ satisfy

$$
R_{N,k,2}(u_1,\ldots,u_k)
=\det\!\left[K_N(u_i,u_j)\right]_{i,j=1}^k
=\frac{N!}{(N-k)!}\,p_{N,2}^{(k)}(u_1,\ldots,u_k).
$$

For every fixed integer $k\ge1$, there is a locally bounded function $\rho_{k,\beta}:\mathbb R^k\to[0,\infty)$ such that

$$
\frac{p_{N,\beta}^{(k)}\!\left(E+\frac{v_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{v_k}{N\rho_{\mathrm{sc}}(E)}\right)}{\rho_{\mathrm{sc}}(E)^k}
=\rho_{k,\beta}(\boldsymbol v)+O(N^{-1/2})
$$

uniformly for $(\boldsymbol v,E)$ in every compact subset of $\mathbb R^k\times(-2,2)$. In particular, the microscopic limit exists and is independent of the bulk energy $E$.

The limits have explicit sine-kernel formulas. Put

$$
S(r):=\frac{\sin(\pi r)}{\pi r},
\qquad S(0):=1.
$$

For the GUE,

$$
\rho_{k,2}(v_1,\ldots,v_k)
=\det\!\left[S(v_i-v_j)\right]_{i,j=1}^k.
$$

For the GOE, put

$$
D(r):=S'(r),
\qquad
I(r):=\int_0^r S(s)\,ds-\frac12\operatorname{sgn}(r),
\qquad \operatorname{sgn}(0):=0.
$$

Then

$$
\rho_{k,1}(v_1,\ldots,v_k)
=\operatorname{Pf}\!\left[
\begin{pmatrix}
I(v_i-v_j) & S(v_i-v_j)\\
-S(v_i-v_j) & -D(v_i-v_j)
\end{pmatrix}
\right]_{i,j=1}^k,
$$

where the right side is the Pfaffian of the displayed $2k\times2k$ antisymmetric block matrix.

## Depends on

- [Semicircle density](../semicircle-pdfreal.md)
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)

## Proof depends on

- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)

## Expansion

The GOE Pfaffian-kernel asymptotics and the uniform $O(N^{-1/2})$ estimates at arbitrary bulk energy still need their own proof pages. Lemma 4.3 is not proved in arXiv:1407.5606v3, which credits it to Shcherbina, *Comm. Math. Phys.* 307 (2011), Theorem 3, and to Deift–Gioev. The existing Gaudin–Mehta page covers only the GUE kernel at the origin.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624); exact locators in [arXiv:1407.5606v3](https://arxiv.org/abs/1407.5606v3), Section 2.1, equation (2.3), Section 4, Lemma 4.3 and equation (4.11).
- C. A. Tracy and H. Widom, *Correlation Functions, Cluster Functions, and Spacing Distributions for Random Matrices*, *J. Stat. Phys.* 92 (1998), 809–835, [published PDF](https://www.math.ucdavis.edu/~tracy/selectedPapers/1990s/CV59.pdf), Sections 1 and 3 for the point-process normalization and the quaternion-determinant representation of the $\beta=1$ correlation functions, and Sections 9–10 for the finite-$N$ GOE matrix kernel.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge University Press, 2010, Chapter 3: Lemmas 3.2.2 and 3.5.1 for the GUE determinant and sine kernel, and Section 3.9.3, equations (3.9.30)–(3.9.35) and Theorem 3.9.22 for the GOE/GUE bulk matrix-kernel limits. Combining Tracy–Widom's correlation-function representation with this matrix-kernel limit gives the displayed GOE Pfaffian. The formulas above rescale the kernels to unit intensity and use the standard equality between the quaternion determinant of a self-dual block kernel and the Pfaffian of its antisymmetric block form.
