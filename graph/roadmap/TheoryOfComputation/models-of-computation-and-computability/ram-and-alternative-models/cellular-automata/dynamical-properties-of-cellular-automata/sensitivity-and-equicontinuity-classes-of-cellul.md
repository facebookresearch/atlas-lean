# Sensitivity and equicontinuity classes of cellular automata are recursively inseparable in every dimension above one

In every dimension $d \ge 2$, the cellular automata that have equicontinuous points, those that are sensitive to initial conditions, and those that are neither are three classes none of which is recursively enumerable or co-recursively enumerable, and any two of which are recursively inseparable.

Let $\mathcal{E}_{qu}$, $\mathcal{S}_{ens}$ and $\mathcal{N}$ be the classes of $d$-dimensional cellular automata with an equicontinuous point, sensitive to initial conditions, and neither, as defined in [sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md). Automata are coded by natural numbers through their finite descriptions, so the classes are sets of numbers that may be [recursively enumerable](../../../computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md) or [co-recursively enumerable](../../../computability-theory/decidable-and-recognizable-predicates/tm2-co-recognizable.md). Two disjoint sets of automata are *recursively inseparable* if no decidable set contains one and is disjoint from the other.

**Theorem (Sablik and Theyssier).** For every dimension $d \ge 2$:

1. each of $\mathcal{E}_{qu}$, $\mathcal{S}_{ens}$ and $\mathcal{N}$ is neither recursively enumerable nor co-recursively enumerable;
2. any two of them are recursively inseparable.

For the complexity of sensitivity in dimensions one and three see the page on [sensitivity of three-dimensional cellular automata](sensitivity-of-three-dimensional-cellular-automa.md).

## Depends on

- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)
- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Recognizability by multi-stack machines](../../../computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../computability-theory/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Decidability by multi-stack machines](../../../computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../../undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)

## Remarks

The source's version.

Sablik and Theyssier, Section 5 ("Topological Classification Revisited"), Theorem 1: in every dimension above 1, none of the classes $E_{qu}$, $S_{ens}$ and $N$ is recursively enumerable or co-recursively enumerable, and every two of them are recursively inseparable. For $A = N$ and $B = S_{ens}$ its proof appeals to Berger's theorem [10], that the tile sets tiling the plane do not form a recursively enumerable set, together with Proposition 4.

Section 2 ("Definitions"), Proposition 1: for a CA $F$ of dimension $d$ with canonical lift $F^{\uparrow}$ to dimension $d+1$, $F$ has equicontinuous points exactly when $F^{\uparrow}$ does, and $F$ is sensitive to initial conditions exactly when $F^{\uparrow}$ is.

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: the definitions of the Definitions section, Theorem 1 of the section "Topological Classification Revisited" with its three-part proof, and Proposition 1 (the canonical lift, which raises the dimension).
