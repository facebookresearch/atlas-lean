# Berman–Hartmanis P-isomorphism theorem for paddable NP-complete sets

All natural $\mathsf{NP}$-complete languages are not merely polynomial-time many-one inter-reducible; they are identical up to a polynomial-time computable and invertible bijection.

**Theorem (Berman and Hartmanis, 1977).** A language $A \subseteq \Sigma^*$ is *paddable* if there exist polynomial-time computable functions $\mathrm{pad}_A : \Sigma^* \times \Sigma^* \to \Sigma^*$ and $\mathrm{unpad}_A : \Sigma^* \to \Sigma^*$ such that for all $x, y \in \Sigma^*$: (i) $x \in A \iff \mathrm{pad}_A(x, y) \in A$, and (ii) $\mathrm{unpad}_A(\mathrm{pad}_A(x, y)) = y$. If $A$ and $B$ are two paddable languages that are polynomial-time many-one equivalent ($A \le_m^p B$ and $B \le_m^p A$), then $A$ and $B$ are *polynomial-time isomorphic*: there exists a bijection $f : \Sigma^* \to \Sigma^*$ such that $f$ and $f^{-1}$ are both computable in polynomial time and $x \in A \iff f(x) \in B$ for all $x \in \Sigma^*$.

In particular, every paddable $\mathsf{NP}$-complete language is polynomial-time isomorphic to $\mathsf{SAT}$.

## Depends on

- [Polynomial time on multi-tape machines](../time-and-space-classes-on-multi-tape-machines/p.md)
- [Cook–Levin theorem: SAT is NP-complete](../../np-completeness/cook-levin/cook-levin-sat-np-complete.md)

## Proof depends on

- [Polynomial time on multi-tape machines](../time-and-space-classes-on-multi-tape-machines/p.md)
- [Cook–Levin theorem: SAT is NP-complete](../../np-completeness/cook-levin/cook-levin-sat-np-complete.md)

## Expansion

Define polynomial-time computable bijections (p-isomorphisms), length-increasing invertible reductions, and paddable sets. Prove: (1) any reduction $g$ to a paddable set $B$ can be converted into a length-increasing, one-to-one, polynomial-time invertible reduction $g'$; and (2) the polynomial-time Cantor–Bernstein construction combining two length-increasing polynomial-time invertible reductions $f : A \le_m^p B$ and $g : B \le_m^p A$ yields a p-isomorphism between $A$ and $B$ (since every backward chain under $f^{-1}$ and $g^{-1}$ terminates in $O(|x|)$ steps by strict length decrease).

## Sources

- L. Berman and J. Hartmanis, "On isomorphisms and density of NP and other complete sets", *SIAM Journal on Computing* 6(2) (1977), 305–322.
