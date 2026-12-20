# Conjecture holds

Resolved true: Chen-Jing-Zang prove chi'(G) <= max{Delta+1, ceil Gamma(G)}, Gamma = max
2|E(U)|/(|U|-1) over odd U, |U|>=3, for every (loopless) multigraph; published J. Comb. Optim.
50 (2025). The OPG overfull w(G) agrees: odd |V(H)|=2s+1 gives |E(H)|/s = 2|E(H)|/(|V(H)|-1),
maximized by induced U; even or 2-vertex H give <= Delta; |V(H)|<=1 gives 0 in Lean's Nat
ceiling. So max{Delta+1,w} = max{Delta+1, ceil Gamma}. Lean ceiling (a+b-1)/b is exact for b>=1;
degreeWithin counts incidences; chi' is the least proper coloring size. Polarity holds. This
records external mathematics; no external Lean proof was replayed or imported by this migration.

## Sources

- G. Chen, G. Jing, W. Zang, Proof of the Goldberg-Seymour Conjecture on Edge-Colorings of Multigraphs, arXiv:1901.10316v2, https://arxiv.org/abs/1901.10316; J. Comb. Optim. 50 (2025), no. 3 (RePEc listing), https://doi.org/10.1007/s10878-025-01348-6; Open Problem Garden, Goldberg's conjecture, https://www.openproblemgarden.org/op/goldbergs_conjecture. Moved from `OpenConjectures/GraphTheory/GoldbergConjecture`.
