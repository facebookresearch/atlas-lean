# Thin Lambek sequents admit bounded binary-cut derivations

For each primitive type $p_i$, let $\sigma_i$ count its occurrences in a type or finite sequence. Call a derivable sequent $\Gamma\to A$ *thin* when $\sigma_i(\Gamma A)=2$ for every primitive type occurring in it. Fix $m\in\mathbb{N}$ and let $L\mathrm{cut}_m$ be the calculus of [Type length and the bounded cut calculi](bounded-cut-calculi.md). If no type in a thin sequent $A_1\cdots A_n\to C$ has length greater than $m$, then that sequent is derivable in $L\mathrm{cut}_m$.

## Depends on

- [Type length and the bounded cut calculi](bounded-cut-calculi.md)
- [Types of the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/ltype.md)
- [Derivability in the Lambek calculus](../../../np-completeness/strings-and-puzzles/lambek-calculus-derivability/derivable.md)

## Proof depends on

- [A free-group identity has a nonexpanding adjacent pair](free-group-nonexpanding-adjacent-pair.md)
- [Exact-length interpolation for thin Lambek sequents](thin-sequent-interpolation.md)
- [Free-group interpretation preserves Lambek derivability](free-group-interpretation-preserves-derivability.md)

## Proof sketch

Induct on $n$. The case $n\leq 2$ is an axiom. For $n>2$, apply the free-group interpretation to
$A_1\cdots A_n\to C$. Pentus's Lemmas 6–8 give either an adjacent pair $A_k,A_{k+1}$ or the final split between $A_1\cdots A_{n-1}$ and $A_n\to C$ whose relevant reduced product has length at most $m$. Exact-length interpolation supplies a type $B$ of length at most $m$ and two thin sequents. One is an $L\mathrm{cut}_m$ axiom and the other has fewer antecedent types, so the induction hypothesis followed by cut gives the original sequent.

## Sources

- M. Pentus, "Lambek grammars are context free", in *Proceedings of the Eighth Annual IEEE Symposium on Logic in Computer Science (LICS 1993)*, IEEE, 1993, 429–433, [doi:10.1109/LICS.1993.287565](https://doi.org/10.1109/LICS.1993.287565). Section 3, Lemma 5 and its proof, pp. 432–433; Lemmas 6–8, p. 432.
