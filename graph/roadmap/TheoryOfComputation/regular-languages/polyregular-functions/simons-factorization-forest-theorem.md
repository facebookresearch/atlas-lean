# Simon's factorization forest theorem

For every homomorphism from words to a finite monoid, the words can be factorized along the homomorphism into trees of bounded height.

Let $\Gamma$ be a finite alphabet, $S$ a finite monoid and $\varphi \colon \Gamma^+ \to S$ a homomorphism. An element $e \in S$ is *idempotent* if $e e = e$. A *factorization forest* of $\varphi$ is a function $d$ that maps every word $w \in \Gamma^+$ with $|w| \ge 2$ to a factorization $d(w) = (w_1, \dots, w_n)$ of $w = w_1 \cdots w_n$ with $n \ge 2$ and $w_i \in \Gamma^+$, such that $n \ge 3$ implies that $\varphi(w_1) = \cdots = \varphi(w_n)$ is idempotent in $S$. The *height* of a word $w$ is $0$ if $|w| \le 1$, and $1 + \max \{h(w_1), \dots, h(w_n)\}$ if $d(w) = (w_1, \dots, w_n)$, where $h$ denotes the height; it is the height of the factorization tree of $w$, the tree defined by the branching of $d$. The height of a factorization forest is the supremum of the heights of all words.

**Theorem (Simon).** For every finite monoid $S$, every homomorphism $\varphi \colon \Gamma^+ \to S$ has a factorization forest of finite height, bounded in terms of $|S|$ alone.

## Depends on

None.

## Proof depends on

- [Green's relation $\mathcal{J}$](../syntactic-monoids/green-s-relations/greens-j.md)
- [Green's relation $\mathcal{L}$](../syntactic-monoids/green-s-relations/greens-l.md)
- [Green's relation $\mathcal{R}$](../syntactic-monoids/green-s-relations/greens-r.md)
- [Green's relation $\mathcal{H}$](../syntactic-monoids/green-s-relations/greens-h.md)
- [The $\mathcal{H}$-class of an idempotent of a finite semigroup is a group](../syntactic-monoids/green-s-relations/greens-h-class-idempotent-is-group.md)

## Expansion

The page records the statement; it has no settling proof source with a theorem number yet. The theorem is due to I. Simon, "Factorization forests of finite height", *Theoretical Computer Science* 72(1), 1990, 65–94 (not opened here; the LICS paper below cites M. Bojańczyk, "Factorization forests", *Developments in Language Theory* 2009, LNCS 5583, 1–17, Theorem 1, for the theorem). A good expansion reads one refereed proof, for instance M. Kufleitner, "The height of factorization forests", *Mathematical Foundations of Computer Science* 2008, LNCS 5162, 443–454, or J. Chalopin and H. Leung, "On factorization forests of finite height", *Theoretical Computer Science* 310(1–3), 2004, 489–499 (neither opened here), cites its theorem number, and records what its proof uses. The proof read in the preprint below uses Green's relations of finite semigroups and basic results about them, as listed under "Proof depends on"; Simon's first proof, according to the preprint, also uses graph colorings and a decomposition technique inspired by the Rees–Suschkewitsch theorem.

## Sources

- M. Kufleitner, "A proof of the factorization forest theorem", [arXiv:0710.5130v1](https://arxiv.org/abs/0710.5130v1), an unrefereed preprint read for the formulation (Section 2, "Factorization Forest Theorem (Simon)") and for the proof sketched above; it settles nothing here.
- M. Bojańczyk, "On the growth rates of polyregular functions", LICS 2023, 1–13, [doi:10.1109/LICS56636.2023.10175808](https://doi.org/10.1109/LICS56636.2023.10175808); read in the author's version [arXiv:2212.11631v3](https://arxiv.org/abs/2212.11631v3), whose numbering is cited here: Section 2.2 and Appendix A, which use the theorem in a formulation with labeled factorization trees.
