# Weak-star closedness of a convex set in $L^\infty$ from its bounded parts

Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space and let $C$ be a convex subset of the real space $L^\infty=L^\infty(\Omega,\mathcal F,\mathbb P)$. Give $L^\infty$ the topology $\sigma(L^\infty,L^1)$, the coarsest topology for which $f\mapsto E[fg]$ is continuous for every $g\in L^1$; through the identification of $L^\infty$ with the dual of $L^1$, it is the weak-star topology. For $r>0$ put $C_r=\{f\in C:\lVert f\rVert_\infty\le r\}$.

Then $C$ is closed in $\sigma(L^\infty,L^1)$ if and only if every $C_r$, $r>0$, is closed under convergence in probability: whenever $f_n\in C_r$ and $f_n\to f$ in probability for a random variable $f$, that is $\mathbb P(|f_n-f|>\varepsilon)\to 0$ for every $\varepsilon>0$, the limit $f$ lies in $C_r$.

## Depends on

- [The dual of $L^1$ for a σ-finite measure](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md)
- [Weak-star topology on the continuous dual](../../../Topology/topological-modules/weak-star-topology.md)
- [Convergence in measure in the textbook ε-formulation](../../convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [Krein–Smulian theorem](../../../Analysis/banach-spaces/duality-and-weak-topologies/krein-smulian.md)
- [Strict separation of a point from a closed convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)
- [Convergence in probability via subsequential a.s. convergence](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- J. Teichmann, [*Mathematical Finance*](https://metaphor.ethz.ch/x/2019/hs/401-4889-00L/src/lecturenotesMF20180108.pdf), ETH Zürich lecture notes (PDF dated 8 January 2018), Chapter 1, §4, the facts from functional analysis recalled before Theorem 4.10 (the topology $\sigma(L^\infty,L^1)$ and its description as the weak-star topology).
- F. Delbaen and W. Schachermayer, “Non-arbitrage and the fundamental theorem of asset pricing: summary of main results,” in *Introduction to Mathematical Finance* (D. C. Heath and G. Swindle, eds.), Proceedings of Symposia in Applied Mathematics 57, American Mathematical Society, 1999, 49–58: §2, the paragraph after Lemma 5 (a convex subset of $L^\infty$ is weak-star closed exactly when its intersections with the balls of $L^\infty$ are closed for convergence in probability). Authors' copy: https://www.mat.univie.ac.at/~schachermayer/pubs/preprnts/prpr0094.pdf
