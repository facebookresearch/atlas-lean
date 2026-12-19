# Sobolev quasicontinuity is continuity above the dimension

**Lemma (Kinnunen, §4.5, Remark 4.36, p. 117).** Let $n$ be a positive integer and let $n<p<\infty$. A function $v:\mathbb R^n\to[-\infty,\infty]$ is $p$-quasicontinuous if and only if it is finite everywhere and continuous as a real-valued function on $\mathbb R^n$.

Here $p$-quasicontinuity means that for every $\varepsilon>0$ there is an open set $G\subseteq\mathbb R^n$ with $\operatorname{cap}_p(G)<\varepsilon$ such that the restriction of $v$ to $\mathbb R^n\setminus G$ is finite and continuous in the subspace topology. For a set $E\subseteq\mathbb R^n$, the inhomogeneous Sobolev capacity $\operatorname{cap}_p(E)$ is the infimum of the full energies $\int_{\mathbb R^n} (|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ with $w\ge 1$ almost everywhere on an open neighborhood of $E$. The infimum is $+\infty$ if there is no such $w$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../Analysis/function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Positive point capacity for Sobolev exponents above the dimension](../../../../Analysis/potential-theory/capacity-and-asymmetry/inhomogeneous-sobolev-capacity-balls-and-points/positive-sobolev-capacity-of-a-point-above-the-dimension.md)

## Proof

By the positive point capacity lemma, $c:=\operatorname{cap}_p(\{0\})>0$. For each $x\in\mathbb R^n$, the translation $w\mapsto w(\cdot+x)$ is a bijection from admissible functions for $\{x\}$ to admissible functions for $\{0\}$ and preserves the full energy, so $\operatorname{cap}_p(\{x\})=\operatorname{cap}_p(\{0\})=c$.

If $v$ is $p$-quasicontinuous, take an open exceptional set $G$ for the finite positive threshold $\varepsilon=\min\{c,1\}$. If $G$ contained a point $x$, every admissible function for $G$ would also be admissible for $\{x\}$, giving $\operatorname{cap}_p(G)\ge\operatorname{cap}_p(\{x\})=c$, contrary to $\operatorname{cap}_p(G)<\varepsilon\le c$. Thus $G=\varnothing$, so $v$ is finite and continuous on the whole space. Conversely, if $v$ is finite and continuous, take $G=\varnothing$ for every $\varepsilon>0$: the empty set is open and has capacity zero because the zero function is admissible for it.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, Remark 4.36, p. 117](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=120) for the equivalence; [§4.5, proof of Theorem 4.34, step (2), p. 115](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=118) for the open exceptional sets in quasicontinuity.
- Kinnunen, *Sobolev Spaces*, [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95) for the full energy and admissibility used in the translation argument; [§4.1, Theorem 4.4(1)–(2), p. 94](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97) for the empty set and monotonicity; [§4.2, Lemma 4.14 and proof, pp. 100–101](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=103) for positive singleton capacity.
