# Fuse circuits

A fuse circuit is a network of and gates and or gates, possibly with cycles, whose wires can only turn on; its final state consists of the wires that end up on.

**Definition.** Let $W$ be a set of *wires*, finite or countably infinite, and write $\mathcal{F}(W)$ for the family of all finite subsets of $W$. An *and gate* is a pair $a = (a_{\mathrm{in}}, a_{\mathrm{out}})$ with $a_{\mathrm{in}} \in \mathcal{F}(W)$ and $a_{\mathrm{out}} \subseteq W$, and an *or gate* is a pair $o = (o_{\mathrm{in}}, o_{\mathrm{out}})$ of arbitrary subsets of $W$; the elements of $a_{\mathrm{in}}$ and $o_{\mathrm{in}}$ are the gate's *input wires* and those of $a_{\mathrm{out}}$ and $o_{\mathrm{out}}$ its *output wires*. A *fuse circuit* on $W$ is a pair $(A, O)$ of a set $A$ of and gates and a set $O$ of or gates. For a set $S \subseteq W$ of wires, let $D(S) \subseteq W$ consist of the wires in $S$, the output wires of the and gates $a \in A$ with $a_{\mathrm{in}} \subseteq S$, and the output wires of the or gates $o \in O$ with $o_{\mathrm{in}} \cap S \ne \emptyset$. The map $D$ is monotone and satisfies $S \subseteq D(S)$. For an *initial condition* $S_0 \subseteq W$, the wires switched on at the beginning, the *final state* of the circuit is the smallest set $S_\infty$ with $S_0 \subseteq S_\infty$ and $D(S_\infty) = S_\infty$; it is the union $\bigcup_{i \ge 0} D^{(i)}(S_0)$ of the iterates of $D$ applied to $S_0$. A wire $w$ *is on in the final state* if $w \in S_\infty$.

An and gate with no input wires has its output wires on in every final state, and an or gate with no input wires never acts.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); read in arXiv:1508.00161v2: Section 2.1, pp. 7–8 (wires, the two kinds of gates, the map $D$, the initial condition, the final state as the smallest fixed point of $D$ containing $S_0$ and as the union of the iterates).
