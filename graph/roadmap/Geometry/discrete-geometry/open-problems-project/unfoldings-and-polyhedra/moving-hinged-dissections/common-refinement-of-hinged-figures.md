# A common refinement of tree-like hinged figures with the same pieces

For any finite collection $F_1,F_2,\dots,F_n$ of tree-like hinged figures using the same set of pieces there is a hinged figure $C$ with $C\prec F_i$ for every $i$.

The construction is by induction on $n$: given a common refinement $C'$ of $F_1,\dots,F_{n-1}$, a sequence of rooted subtree movements carries $F_1$ to $F_n$, and simulating those movements one at a time by refinements, starting from $C'\prec F_1$, produces a figure refining both $C'$ and $F_n$; transitivity of refinement then gives $C\prec F_i$ for every $i$.

## Depends on

- [Refinement of hinged figures](refinement-of-hinged-figures.md)
- [Tree-like and chain-like hinged figures, and their boundary](tree-like-and-chain-like-hinged-figures.md)

## Proof depends on

- [Transitivity of refinement of hinged figures](transitivity-of-hinged-refinement.md)
- [Rooted subtree movements rearrange a tree-like hinged figure](rooted-subtree-movements-rearrange-hinged-figures.md)
- [Simulating a rooted subtree movement by refinement](simulating-a-subtree-movement-by-refinement.md)

## Remarks

The source's claims beyond the statement above. "Theorem 6. For any finite collection of hinged figures $F_1, F_2, \ldots, F_n$ using the same set of pieces, there exists a hinged figure $C$ with $C \prec F_i$ for all $1 \le i \le n$." (§3.2.) The proof given there applies Lemma 4, which is about tree-like figures, so the statement above is the tree-like case.

## Sources

- Abbott, Abel, Charlton, Demaine, Demaine and Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version linked from that page, whose numbering these locators follow and whose published numbering and text were not checked: §3.2, Theorem 6 and its proof from Lemmas 3 to 5.
