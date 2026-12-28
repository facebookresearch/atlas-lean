# Fringe visibility of two partially coherent beams

Two beams of mean intensities $I_1,I_2>0$ with complex degree of coherence $\gamma$ superpose to $I(\varphi) = I_1+I_2+2\sqrt{I_1I_2}\,|\gamma|\cos(\varphi-\arg\gamma)$, so the fringe visibility is $V = 2\sqrt{I_1I_2}\,|\gamma|/(I_1+I_2)\le|\gamma|\le1$, with $V = |\gamma|$ iff $I_1 = I_2$ or $\gamma = 0$.

Let $E_1,E_2$ be complex random variables with finite second moments on a probability space, standing for the two beam amplitudes at one point; the expectation $\mathbb E$ is the ensemble average. Reading it as a time average along one realization needs an ergodicity assumption, which this statement does not make. Put $I_j = \mathbb E|E_j|^2>0$, the mutual coherence $\Gamma = \mathbb E[E_1\overline{E_2}]$ and $\gamma = \Gamma/\sqrt{I_1I_2}$. For a relative phase $\varphi\in\mathbb R$ let $I(\varphi) = \mathbb E|E_1+e^{i\varphi}E_2|^2$. Then:

1. $I(\varphi) = I_1+I_2+2\,\mathrm{Re}(e^{-i\varphi}\Gamma) = I_1+I_2+2\sqrt{I_1I_2}\,|\gamma|\cos(\varphi-\arg\gamma)$.
2. $|\gamma|\le1$, with equality iff $E_2 = cE_1$ almost surely for a constant $c$; $\gamma = 0$ exactly when $E_1,E_2$ are uncorrelated in the uncentred optical sense, $\mathbb E[E_1\overline{E_2}] = 0$, and then $I = I_1+I_2$ for every $\varphi$; if the statistical covariance vanishes, then $\gamma=0$ exactly when $\mathbb EE_1=0$ or $\mathbb EE_2=0$.
3. $\max_\varphi I = I_1+I_2+2\sqrt{I_1I_2}|\gamma|$ and $\min_\varphi I = I_1+I_2-2\sqrt{I_1I_2}|\gamma|$, so $V := (\max I-\min I)/(\max I+\min I) = 2\sqrt{I_1I_2}\,|\gamma|/(I_1+I_2)$.
4. $V\le|\gamma|$ and $V\le2\sqrt r/(1+r)$ with $r = I_2/I_1$; for fully coherent beams ($|\gamma| = 1$) $V=2\sqrt r/(1+r)$, which is $<1$ when $I_1\ne I_2$.

In a two-slit pattern $\varphi$ varies with position through the path difference; treating $\gamma$ as constant across the observed fringes assumes path differences much shorter than the coherence length and is an approximation.

## Remarks

The source's claims beyond the statement above. Feynman, Leighton and Sands discuss when interference goes unobserved: averaged over a region in which the relative phase varies rapidly with position, or, for two independent sources whose relative phase drifts with time, over a time much longer than the beats between them, the interference term averages out; in general, no interference is seen whenever the phase difference averages out (Vol. I, Sec. 32-4).

## Expansion

Expand $|E_1+e^{i\varphi}E_2|^2$ and take expectations for item 1. Item 2 is the Cauchy–Schwarz inequality in $L^2$ with its equality case. Item 3 maximises and minimises the cosine. Item 4 uses $2\sqrt{I_1I_2}\le I_1+I_2$, with equality iff $I_1 = I_2$. For the quantum two-path pattern with which-path markers, see [Path distinguishability and fringe visibility](../../quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/which-path-markers/path-distinguishability-and-fringe-visibility.md).

## Sources

- F. Zernike, The concept of degree of coherence and its application to optical problems, *Physica* 5 (1938) 785–795, [doi:10.1016/S0031-8914(38)80203-2](https://doi.org/10.1016/S0031-8914(38)80203-2).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Vol. I, Sec. 32-4: [chapter page](https://www.feynmanlectures.caltech.edu/I_32.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Vol. I, Sec. 29-5: [chapter page](https://www.feynmanlectures.caltech.edu/I_29.html).
