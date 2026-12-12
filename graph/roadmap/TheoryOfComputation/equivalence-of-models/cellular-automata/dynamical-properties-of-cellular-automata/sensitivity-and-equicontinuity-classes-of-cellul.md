# Sensitivity and equicontinuity classes of cellular automata are recursively inseparable in every dimension above one

In every dimension $d \ge 2$, the cellular automata that have equicontinuous points, those that are sensitive to initial conditions, and those that are neither are three classes none of which is recursively enumerable or co-recursively enumerable, and any two of which are recursively inseparable.

Let $\mathcal{E}_{qu}$, $\mathcal{S}_{ens}$ and $\mathcal{N}$ be the classes of $d$-dimensional cellular automata with an equicontinuous point, sensitive to initial conditions, and neither, as defined in [sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md). Automata are coded by natural numbers through their finite descriptions, so the classes are sets of numbers that may be [recursively enumerable](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md) or [co-recursively enumerable](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md). Two disjoint sets of automata are *recursively inseparable* if no decidable set contains one and is disjoint from the other.

**Theorem (Sablik and Theyssier).** For every dimension $d \ge 2$:

1. each of $\mathcal{E}_{qu}$, $\mathcal{S}_{ens}$ and $\mathcal{N}$ is neither recursively enumerable nor co-recursively enumerable;
2. any two of them are recursively inseparable.

For the one-dimensional upper bound see [sensitivity is a $\Pi^0_2$ property](one-dimensional-cellular-automata-sensitivity-is-pi02.md); for the three-dimensional lower bound see [sensitivity of three-dimensional cellular automata is $\Sigma^0_3$-hard](three-dimensional-cellular-automata-sensitivity-is-sigma03-hard.md).

## Depends on

- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)
- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)

## Remarks

The source's version.

Sablik and Theyssier, Section 5 ("Topological Classification Revisited"), Theorem 1: "For any dimension strictly greater than 1, we have the following: each of the classes $E_{qu}$, $S_{ens}$ and $N$ is neither recursively enumerable nor co-recursively enumerable; any pair of them is recursively inseparable." (list set inline) Its proof for $A = N$ and $B = S_{ens}$: "this follows by Berger's theorem [10] (the set of tile sets which can tile the plane is not recursively enumerable) and Proposition 4".

Section 2 ("Definitions"), Proposition 1: "Let $F$ be a CA of dimension $d$ and let $F^{\uparrow}$ be its canonical lift to dimension $d+1$. Then we have the following: $F$ has equicontinuous points if and only if $F^{\uparrow}$ has equicontinuous points; $F$ is sensitive to initial conditions if and only if $F^{\uparrow}$ is sensitive to initial conditions." (list set inline)

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: the definitions of the Definitions section, Theorem 1 of the section "Topological Classification Revisited" with its three-part proof, and Proposition 1 (the canonical lift, which raises the dimension).
