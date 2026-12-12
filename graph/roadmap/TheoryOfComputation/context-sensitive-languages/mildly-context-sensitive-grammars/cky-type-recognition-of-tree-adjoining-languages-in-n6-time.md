# CKY-type recognition of tree-adjoining languages in O(n⁶) time

For a fixed tree-adjoining grammar without substitution whose elementary trees branch at most binarily, a CKY-type recognizer with a four-dimensional table decides membership in time $O(n^6)$.

**Theorem (Vijay-Shanker and Joshi).** Let $G = (\Sigma, NT, I, A, S)$ be a [tree-adjoining grammar](tree-adjoining-grammar.md) with adjoining constraints, and let $n$ be the length of the input word. For a fixed adjunction-only grammar in which every node of an elementary tree has at most two children, membership in $L(G)$ is decidable in time $O(n^6)$ by a CKY-type recognizer. It fills a four-dimensional table whose entry $(i, j, k, l)$, for positions $0 \le i \le j \le k \le l \le n$, holds the nodes of derived trees that span the input from $i$ to $l$ with the foot covering the gap from $j$ to $k$.

## Remarks

The source's claims beyond the statement above.

- "We shall assume that any node in the elementary trees in the grammar has atmost [sic] two children. This assumption can be made without any loss of generality, because it can be easily shown that for any TAG G there is an equivalent TAG G′ such that any node in any elementary tree in G′ has atmost [sic] two children." (Section 3.3, p. 86). The source gives no proof of this.

## Depends on

- [Tree-adjoining grammar](tree-adjoining-grammar.md)

## Expansion

Vijay-Shanker and Joshi (§3.3, steps 6–9) visit $(i,j,k,l)$ in four nested loops: $l$ from $0$ up to $n$, $i$ from $l$ down to $0$, $j$ from $i$ up to $l$, and $k$ from $l$ down to $j$. In the adjoining case, $A[m,j,k,p]$ is earlier because $p<l$ or $m>i$. The other entry, $A[i,m,p,l]$, has the same outer boundaries as $A[i,j,k,l]$; it is earlier because $m<j$ or $p>k$. Thus the directions of the two inner loops matter. Check the remaining cases in §3.5 in the same order. Each of the $O(n^4)$ entries takes at most two further loops over input positions, giving $O(n^6)$ time for a fixed grammar.

## Sources

- K. Vijay-Shanker and A. K. Joshi, "Some computational properties of tree adjoining grammars", in *Proceedings of the 23rd Annual Meeting of the Association for Computational Linguistics (ACL 1985)*, 1985, 82–93, [doi:10.3115/981210.981221](https://doi.org/10.3115/981210.981221), [ACL Anthology P85-1011](https://aclanthology.org/P85-1011/). Section 2, p. 84 (O(n⁶) parsing); Section 3.3 (the CKY-type algorithm, the four-dimensional array and the at-most-two-children assumption), pp. 86–88; Section 3.4 (complexity O(n⁶)) and Section 3.5 (correctness), p. 88.
