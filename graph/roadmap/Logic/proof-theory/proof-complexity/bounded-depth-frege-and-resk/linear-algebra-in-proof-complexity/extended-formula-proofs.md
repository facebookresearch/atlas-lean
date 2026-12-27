# Extended arithmetic formula proofs

Let $R$ be a semiring and $V$ any set of variables. Adjoin distinct extension variables $z_i$, indexed by $i\in\mathbb N$ and disjoint from $V$. An extended $\mathbb P_f(R)$ proof is a finite sequence of equations between [arithmetic formulas](formula-proofs.md) in this enlarged set of variables, subject to two conditions:

- Each line is an axiom A1–A10, follows by one of the four rules of $\mathbb P_f(R)$ from earlier equations, or is an extension axiom $z_i=F_i$. In an extension axiom, $z_i$ is a single leaf and must occur neither in $F_i$ nor on either side of any earlier line.
- If there is a last equation, neither side contains any extension variable.

The empty sequence satisfies both conditions. A proof of an equation over $V$ must end with that equation, with its variables read as ordinary variables in the enlarged set.

## Sources

Source: [P. Hrubeš and I. Tzameret, *Short Proofs for the Determinant Identities* (arXiv:1112.6265v2, §1.1, extension axioms) (not read; unverified)][hrubes2015short].

[hrubes2015short]: https://arxiv.org/abs/1112.6265v2
