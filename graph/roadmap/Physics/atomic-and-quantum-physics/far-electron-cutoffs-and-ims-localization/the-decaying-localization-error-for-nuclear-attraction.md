# The decaying localization error for nuclear attraction

For $N$ electrons, let $V_j(x)=\gamma_{\rm ne}/|x_j|$ with $\gamma_{\rm ne}>0$, so that the attractive term in the Hamiltonian is $-V_j$. Let $x=(x_1,\ldots,x_N)\in\mathbb R^{3N}$ and use the smooth square cutoffs $0\le\phi_j\le1$ satisfying $|x_j|\ge C|x|$ on their supports outside the unit ball for some $0<C<1/\sqrt N$, with $|\nabla\phi_j(x)|\to0$ at infinity. In the decomposition (11.15), each localized Hamiltonian omits the selected electron’s nuclear attraction and its interactions with the other electrons. The latter interactions are added back separately; the multiplication term subtracted from this sum is

$$K(x)=\sum_{j=1}^N\left(\phi_j(x)^2 V_j(x)+|\nabla\phi_j(x)|^2\right).$$

For the multipliers use $\phi_j^2 V_j=0$ on $x_j=0$; values on this null set do not change the multiplication operator. The resulting $K(x)$ tends to zero as $|x|\to\infty$. Decay here makes no assertion that the nuclear terms are bounded near the origin.

## Depends on

- [Real cutoffs with sum of squares one](real-cutoffs-with-sum-of-squares-one.md)
- [Real $n$-space with the Euclidean norm](../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Square partition localizing a distant electron](square-partition-localizing-a-distant-electron.md): outside the unit ball, a nonzero cutoff in the $j$th term implies $1/|x_j|\le 1/(C|x|)$.
- [Decay of the far-electron cutoff gradients](decay-of-the-far-electron-cutoff-gradients.md)
- [IMS localization of the Laplacian](ims-localization-of-the-laplacian.md): the kinetic localization term appears with a minus sign for the negative Laplacian.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=292), AMS Graduate Studies in Mathematics 157, §11.1, p. 277, (11.6)–(11.7); §11.2, (11.14)–(11.16) and the sentence following (11.16) about $K$ vanishing at infinity, pp. 279–280.
