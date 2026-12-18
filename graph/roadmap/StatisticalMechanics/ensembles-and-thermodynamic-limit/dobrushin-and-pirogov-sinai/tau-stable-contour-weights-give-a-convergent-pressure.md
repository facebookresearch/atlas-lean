# Exponentially stable contour weights give a convergent pressure

For a translation-invariant subfamily of one Blume–Capel contour type, exponentially decaying activities and derivatives give an absolutely convergent pressure with a surface-order finite-volume error and an exponential large-cluster tail.

Use the Blume–Capel contour families $\mathcal C^q$ and fix $q\in\{+,0,-\}$. Let $\mathcal C\subset\mathcal C^q$ be a translation-invariant subfamily. The support together with its spin assignment is part of a contour, so the number of contours on a support is bounded by $3^{|\gamma|}$. Let $w_s(\gamma)\ge0$ be translation invariant. For finite $\Lambda\Subset\mathbb Z^d$, set

$$
\Xi_s(\Lambda)
 =\sum_{\substack{\mathcal A\subset\mathcal C\\
                   \mathcal A\text{ pairwise compatible}\\
                   \operatorname{supp}\gamma\subset\Lambda,\\
                   d_\infty(\operatorname{supp}\gamma,\Lambda^c)>1}}
   \prod_{\gamma\in\mathcal A}w_s(\gamma).
$$

Let $\ell_0=\min_{\gamma\in\mathcal C}|\gamma|$ and define

$$
\eta(\tau,\ell)=2e^{-\tau\ell/3}.
$$

There is $\tau_0<\infty$, independent of the subfamily $\mathcal C$, such that, for $\tau>\tau_0$, contour counting gives

$$
\sum_{\substack{\gamma\in\mathcal C\\0\in\operatorname{supp}\gamma}}
 |\gamma|^{d/(d-1)}
 e^{-(\tau/2-1)|\gamma|}e^{3^d|\gamma|}
 \le\eta(\tau,\ell_0)\le1.
$$

Suppose the weights are $C^1$ in $s\in(a,b)$ and, uniformly in $s$,

$$
w_s(\gamma)\le e^{-\tau|\gamma|},
\qquad
\left|\frac d{ds}w_s(\gamma)\right|
 \le D|\gamma|^{d/(d-1)}e^{-\tau|\gamma|}
$$

for some $D\ge1$.

**Theorem (stable-weight pressure expansion).** There is $\tau_1=\tau_1(D,d)$ such that, if $\tau>\tau_1$, then

$$
g(s)=\lim_{k\to\infty}\frac1{|B(k)|}\log\Xi_s(B(k))
    =\sum_{X:\,0\in\bigcup X}\frac1{|\bigcup X|}\Psi_s(X)
$$

converges absolutely. Here $X$ is a connected cluster in which a contour may occur more than once, and $\Psi_s(X)$ is its Ursell weight. One has

$$
|g(s)|\le\eta(\tau,\ell_0),
\qquad
\Xi_s(\Lambda)=\exp\bigl(g(s)|\Lambda|+\Delta_\Lambda(s)\bigr),
\qquad
|\Delta_\Lambda(s)|\le\eta(\tau,\ell_0)|\partial_{\mathrm{in}}\Lambda|.
$$

The function $g$ is $C^1$, its derivative is obtained by termwise differentiation of the absolutely convergent series, and

$$
|g'(s)|\le D\eta(\tau,\ell_0).
$$

Moreover, for every $L\ge\ell_0$,

$$
\sum_{\substack{X:\,0\in\bigcup X\\|\bigcup X|\ge L}}
 |\Psi_s(X)|
 \le e^{-\tau L/2}.
$$

## Depends on

- [Blume–Capel model, ground-state energies, and Peierls constant](blume-capel-model-ground-state-energies-and-peierls-constant.md): the finite three-state spin space
- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md): the Blume–Capel contour families, hard-core relation, and boundary margin
- [Polymer cluster expansion and Kotecký–Preiss convergence criterion](../../../Physics/quantum-field-theory/axiomatic-and-constructive-qft/polymer-cluster-expansion-convergence.md): absolute convergence of the Ursell cluster expansion

## Proof depends on

- [Polymer cluster expansion and Kotecký–Preiss convergence criterion](../../../Physics/quantum-field-theory/axiomatic-and-constructive-qft/polymer-cluster-expansion-convergence.md): pinned-cluster bounds and termwise differentiation
- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md): the finite contour count, translation invariance, inner-boundary convention, and geometric incompatibility

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 7, Definition 7.27, Theorem 7.29, Lemmas 7.30–7.31, and equations (7.48)–(7.60), [public Chapter 7 PDF](https://www.unige.ch/~velenik/smbook/Pirogov-Sinai_Theory.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
