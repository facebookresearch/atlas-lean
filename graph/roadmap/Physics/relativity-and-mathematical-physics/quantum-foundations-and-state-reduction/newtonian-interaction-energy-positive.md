# Positivity of the Newtonian interaction energy

**Theorem.** For every real function $f \in L^1 \cap L^2(\mathbb{R}^3)$ the Newtonian interaction energy $D(f, f) = \iint f(x) f(y)\, |x - y|^{-1}\, dx\, dy$ is finite and nonnegative, and it vanishes only when $f = 0$ almost everywhere. So the self-energy of a difference of two mass densities is a squared norm.

Precise statement. For real $f, g \in L^1 \cap L^2(\mathbb{R}^3)$ put

$$
D(f, g) = \int_{\mathbb{R}^3} \int_{\mathbb{R}^3} \frac{f(x)\, g(y)}{|x - y|}\, dx\, dy .
$$

1. The integral converges absolutely, and $|D(f, g)| \le \|f\|_1 \|g\|_1 + 2\pi \|f\|_2 \|g\|_2$.
2. $D(f, f) \ge 0$, with equality if and only if $f = 0$ almost everywhere.
3. With the unitary Fourier transform $\hat f(k) = (2\pi)^{-3/2} \int e^{-i k \cdot x} f(x)\, dx$, $D(f, f) = 4\pi \int_{\mathbb{R}^3} |\hat f(k)|^2\, |k|^{-2}\, dk$.

Hence $D$ is an inner product on $L^1 \cap L^2(\mathbb{R}^3)$, and $\sqrt{D(f, f)}$ is a norm.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 follows by splitting the kernel into $|x|^{-1} \mathbf{1}_{|x| < 1}$, whose $L^1$ norm is $2\pi$ (Young's inequality with the $L^2$ norms), and the rest, which is at most $1$. The kernel $|x|^{-1}$ has Fourier transform $\sqrt{2/\pi}\, |k|^{-2}$ in the unitary convention, which gives the constant $(2\pi)^{3/2} \sqrt{2/\pi} = 4\pi$ in part 3.

Parts 2 and 3 are the case of absolutely continuous measures of Capet and Friesecke's Appendix, Lemmas A2 and A3. For nonnegative finite Radon measures $\mu_1, \mu_2$ on $\mathbb{R}^3$ of finite Coulomb energy, they set $J(\mu_1 - \mu_2) = \tfrac12 \iint |x - y|^{-1}\, d(\mu_1 - \mu_2)(x)\, d(\mu_1 - \mu_2)(y)$, expanded into its three terms, and prove $J(\mu_1 - \mu_2) = \tfrac12 (2\pi)^{-3} \int 4\pi |k|^{-2} |\hat\mu_1(k) - \hat\mu_2(k)|^2\, dk$ with $\hat\mu(k) = \int e^{-i k \cdot x}\, d\mu(x)$ (their (49)), and $J(\mu_1 - \mu_2) \ge 0$ with equality if and only if $\mu_1 = \mu_2$. For real $f \in L^1 \cap L^2(\mathbb{R}^3)$ take $\mu_1 = f_+\, dx$ and $\mu_2 = f_-\, dx$. Part 1 shows that both have finite Coulomb energy and that $D(f, f) = 2 J(\mu_1 - \mu_2)$; since $\hat\mu_1 - \hat\mu_2 = (2\pi)^{3/2} \hat f$, this is part 3, and $\mu_1 = \mu_2$ forces $f_+ = f_-$ almost everywhere, hence $f = 0$ almost everywhere because $f_+ f_- = 0$.

By the Hardy–Littlewood–Sobolev inequality, $D(f, f)$ is also finite for real $f \in L^{6/5}(\mathbb{R}^3)$, the natural space for the Newton kernel; a version of parts 2 and 3 on that space needs a page for the inequality. For the original $L^1\cap L^2$ data, if $\Delta \Phi = 4\pi f$ with $\Phi \to 0$ at infinity, then $D(f, f) = \tfrac{1}{4\pi} \int |\nabla \Phi|^2$, the field-energy form of Newtonian gravity. This positivity is what makes the [Diósi–Penrose energy](diosi-penrose-gravitational-energy.md) a nonnegative quantity vanishing only when the two mass distributions agree, and the same functional appears in the [Choquard energy](choquard-ground-state.md).

## Sources

- S. Capet and G. Friesecke, "Minimum energy configurations of classical charges: large N asymptotics", Applied Mathematics Research eXpress (2009); arXiv:0907.5097v1, Appendix ("The Coulomb norm on Radon measures without a sign"), Lemmas A2 and A3 and equation (49). https://doi.org/10.1093/amrx/abp002
- V. Moroz and J. Van Schaftingen, "A guide to the Choquard equation", Journal of Fixed Point Theory and Applications 19 (2017), 773–813; arXiv:1606.02158v1, Appendix A, the Hardy–Littlewood–Sobolev inequality (A.2). https://doi.org/10.1007/s11784-016-0373-1
- E. H. Lieb and M. Loss, *Analysis*, 2nd edition, Graduate Studies in Mathematics 14, American Mathematical Society, 2001, Chapter 4 (Integral inequalities) and Chapter 9 (Potential theory and Coulomb energies). https://doi.org/10.1090/gsm/014
