# Sheffield and Werner's Brownian loop-soup construction of simple CLE

Sample a Brownian loop soup in a proper simply connected planar domain at intensity $\alpha$ times the Brownian loop measure, with $0<\alpha\le1/2$. The outer boundaries of its outermost clusters form the simple, nonnested ensemble $\mathrm{CLE}_\kappa$, with $\kappa\in(8/3,4]$ determined by $2\alpha=(3\kappa-8)(6-\kappa)/(2\kappa)$. Every ensemble satisfying the nontrivial simple CLE axioms is obtained at a unique such intensity. The critical value $\alpha=1/2$ gives $\mathrm{CLE}_4$.

## Idea

The original Annals article prints $c$ as the multiplier of the loop measure. The formula above instead uses Lupu's correction: $\alpha$ multiplies the Lawler–Werner measure and the central charge is $c=2\alpha$.

Brownian loop traces can intersect, so it is their *clusters*, not individual loops, that give simple boundaries. First one finds a clustering transition without knowing its location. On the nonpercolating side the cluster boundaries satisfy restriction: clearing clusters that leave a smaller region leaves a fresh soup on what remains. The branching-SLE characterization and a comparison of pinned laws then identify the parameter. This identification is also used to establish the nonpercolating geometry at the critical intensity, before locating that intensity exactly.

## Statements

- [The outermost Brownian loop-soup boundaries have the simple CLE law](simple-cle-from-brownian-loop-soup.md)
- [Brownian loop-soup clusters and their outer boundaries](loop-soup-clusters-and-outer-boundaries.md)
- [The loop-soup clustering dichotomy before identifying the threshold](loop-soup-clustering-dichotomy.md)
- [The surviving loop soup after removing exterior clusters](loop-soup-restriction-after-cluster-removal.md)
- [The outermost cluster boundaries satisfy the simple CLE axioms](subcritical-loop-soup-boundaries.md)
- [The restriction axioms characterize the branching-SLE laws](simple-cle-markovian-characterization.md)
- [The rooted branching definition of $\mathrm{CLE}_\kappa$](branching-cle-law.md): fixes the exploration convention used in the identification.
- [The intensity and CLE parameter of a nonpercolating loop soup](loop-soup-cle-parameter-relation.md)
- [The exact Brownian loop-soup clustering transition](loop-soup-critical-intensity.md): includes the endpoint geometry and the single dense cluster above the threshold.
