# Finite scales below a percolating parameter

Fix either nearest-neighbor bond or site percolation on $\mathbb Z^3$. Suppose $0<p<1$ and the origin has an infinite cluster with positive probability at $p$. Write $\Lambda_a(u)$ for the lattice cube of sup-norm radius $a$ centered at $u$. A quarter-face of $\Lambda_n(u)$ fixes one coordinate relative to $u$ at $n$ or $-n$ and restricts each other coordinate to one of $[0,n]$ and $[-n,0]$. There are 24 choices, allowing overlaps. An internal bit of a cube is a site in the cube or a bond with both endpoints in it, according to the model.

Put $f=(1/100)^7/2$. There are $\delta,\eta,\tau,\gamma\in(0,1)$, positive integers $a,K,R,r$ and a parameter $p/2<q<p$ with $a<R$ and $100(R+1)<r$. With $M$ the number of bits internal to $\Lambda_a(0)$, $L=K(8a+5)^3$, $\rho_0=(p/2)^{M+1}$ and $\alpha=(1-p)^L$, they satisfy

$$
\delta+52\eta/\delta<f,\qquad \tau<\eta/4,\qquad
\gamma<\delta,\qquad 2\gamma/\tau<\eta/4,
$$

$$
4/(K\rho_0)<\eta/4,\qquad 1/(\alpha(R-a))<\eta/4.
$$

For each $n\in\{2r,2r+1,10r\}$, every lattice center $u$ and every quarter-face $F$ of $\Lambda_n(u)$, the parameter-$q$ probability of an open path from $\Lambda_a(u)$ to $F$ staying inside $\Lambda_n(u)$ is strictly greater than $1-\gamma$. The same single $q$ works for all these events.

## Depends on

- [Cubic bond and site percolation and their origin thresholds](cubic-bond-and-site-laws.md)

## Proof depends on

- [Harris inequality for finitely dependent increasing events](../../../correlation-inequalities/harris-fkg-bk/harris-inequality/ih-harris-of-finite-depends-on.md)
- [Kolmogorov's zero–one law for independent σ-algebras](../../../foundations/kolmogorov-s-zero-one-law/measure-zero-or-one-of-measurable-set-li.md)

## Sources

- [The error constant](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/Scales.lean#L10-L15), [the finite-radius parameter step](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/Scales.lean#L94-L107), and [the scale data and its existence](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/CriticalZ3/Scales.lean#L110-L183).
- [Public `CriticalZ3` verification record](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json), for the fixed Lean solution; run 38017370880 records acceptance by Lean and nanoda.
- [Critical bond and site percolation on the cubic lattice](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-bond-and-site-percolation-on-the-cubic-lattice-September-24-2026/paper.pdf) (September 24, 2026 preprint), §3.2, in particular (3.1) and Lemma 3.3; the Lean statement starts directly from positive origin survival at an interior parameter.
