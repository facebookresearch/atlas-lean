# Blocking words for one-dimensional cellular automata

Let $F$ be a one-dimensional cellular automaton of radius $r$. A finite word $u$ is a *blocking word* for $F$ if, whenever two configurations $x$ and $y$ both contain $u$ in the same centered position, then for every time $t \ge 0$ and every cell $z$ with $|z| \le r$,

$$
F^t(x)(z)=F^t(y)(z).
$$

Thus the occurrence of $u$ fixes the central $2r+1$ columns of the two space-time diagrams for all time. The source uses $2r+1$ columns to simplify the definition; its footnote notes that the standard $2r$-column version is equivalent for the characterization that uses blocking words.

## Depends on

- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)

## Proof depends on

None: this page states a definition.

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: Section 5, the paragraph defining blocking words and its footnote.
