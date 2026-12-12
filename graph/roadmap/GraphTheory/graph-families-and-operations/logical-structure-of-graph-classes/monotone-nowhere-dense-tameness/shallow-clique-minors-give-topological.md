# Unbounded shallow clique minors yield shallow topological clique minors

If clique minors have unbounded order at one fixed depth throughout a graph class, then topological clique minors also have unbounded order at one fixed depth.

**Lemma.** Let $\mathcal C$ be any class of simple undirected graphs; its members need not be finite. Suppose there is an integer $d\ge 0$ such that, for every $m\ge 1$, the clique $K_m$ is a depth-$d$ minor of some graph in $\mathcal C$. Then there is an integer $e\ge 0$, independent of $m$, such that, for every $m\ge 1$, some graph in $\mathcal C$ contains a topological depth-$e$ model of $K_m$: its edges are represented by pairwise internally vertex-disjoint paths of length at most $2e+1$, and no path interior contains a branch vertex.

The conclusion is uniform in the clique order: the same $e$ works for every $m$. Nešetřil and Ossona de Mendez's Lemma 2.3 gives the explicit choice
\[
e=\frac54(9^d-1).
\]
Writing $f(p,0)=2p^2-6p+8$ and $f(p,r)=2f(p,r-1)^2-6f(p,r-1)+8$ for $r>0$, a depth-$d$ model of $K_m$ with $m\ge f(p,d)$ yields a topological depth-$e$ model of $K_p$. For finite hosts, the conclusion says that the cliques have unbounded order among the [shallow topological minors at depth $2e$](../flip-width-containments/shallow-topological-density.md).

**Derived here (extension to infinite hosts).** Fix $p$ and choose $m\ge f(p,d)$. A depth-$d$ model of $K_m$ in an infinite host can be trimmed to a finite subgraph: choose one joining edge for every clique edge and, inside each branch set, choose paths of length at most $d$ from its center to the finitely many chosen endpoints. Apply Lemma 2.3 to this finite subgraph to obtain a topological depth-$e$ model of $K_p$. That model remains in the original host, and $e$ depends only on $d$, not on $p$.

## Depends on

- [Nowhere dense graph classes](nowhere-dense-classes.md)

## Proof depends on

None.

## Sources

- J. Nešetřil and P. Ossona de Mendez, “On nowhere dense graphs”, *European Journal of Combinatorics* 32(4) (2011), 600–617, doi:[10.1016/j.ejc.2011.01.006](https://doi.org/10.1016/j.ejc.2011.01.006). [2009 preprint (CiteSeerX 10.1.1.157.5159)](https://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.157.5159&rep=rep1&type=pdf), §2.3, Lemma 2.3 (p. 5) and its proof (p. 6); page numbering of that copy.
- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, doi:[10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §2, Fact 1, last assertion (manuscript p. 4), which cites the preceding paper.
