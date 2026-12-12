# Stacked simulations have strictly increasing input lengths

Let $x$ be a purely solid configuration of the [three-dimensional automaton $I_i$](three-dimensional-stacked-simulation-cellular-automaton.md). Suppose that every horizontal plane contains exactly one $\alpha_i$, carries a valid $\tau_i$-tiling, and satisfies the local sign constraints of $I_i$. Then:

1. on each plane, every sign is $=$ except along one east-west line containing $\alpha_i$;
2. all occurrences of $\alpha_i$ lie in one top-bottom column;
3. the planes split into a top half containing a $+$ line and a bottom half containing a $-$ line;
4. if a plane in the top half simulates an input of length $n$, every plane $a>0$ levels above it simulates an input of length strictly greater than $n$;
5. if a plane in the bottom half simulates an input of length $n$, every plane $a>0$ levels below it simulates an input of length strictly greater than $n$.

## Depends on

- [The three-dimensional stacked-simulation automaton $I_i$](three-dimensional-stacked-simulation-cellular-automaton.md)

## Proof depends on

None beyond the local constraints in the construction.

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: Lemma 7 and Figure 6.
