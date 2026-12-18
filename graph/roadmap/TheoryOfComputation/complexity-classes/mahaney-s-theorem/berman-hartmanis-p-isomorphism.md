# Berman–Hartmanis P-isomorphism theorem for paddable NP-complete sets

Any two paddable polynomial-time many-one equivalent languages are identical up to a polynomial-time computable and invertible bijection (Berman and Hartmanis conjectured that all $\mathsf{NP}$-complete languages are polynomial-time isomorphic).

**Theorem (Berman and Hartmanis, 1977).** A language $A \subseteq \Sigma^*$ is *paddable* if there exist polynomial-time computable functions $\mathrm{pad}_A : \Sigma^* \times \Sigma^* \to \Sigma^*$ and $\mathrm{unpad}_A : \Sigma^* \to \Sigma^*$ such that for all $x, y \in \Sigma^*$: (i) $x \in A \iff \mathrm{pad}_A(x, y) \in A$, and (ii) $\mathrm{unpad}_A(\mathrm{pad}_A(x, y)) = y$. If $A$ and $B$ are two paddable languages that are polynomial-time many-one equivalent ($A \le_m^p B$ and $B \le_m^p A$), then $A$ and $B$ are *polynomial-time isomorphic*: there exists a bijection $f : \Sigma^* \to \Sigma^*$ such that $f$ and $f^{-1}$ are both computable in polynomial time and $x \in A \iff f(x) \in B$ for all $x \in \Sigma^*$.

Since $\mathsf{SAT}$ is paddable (Berman and Hartmanis, 1977) and $\mathsf{NP}$-complete, every paddable $\mathsf{NP}$-complete language is polynomial-time isomorphic to $\mathsf{SAT}$.

## Depends on

- [Polynomial-time computable functions](../the-classes-p-np-and-conp/is-poly-time.md)
- [Polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [SAT as a decision problem](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/sat-dec.md)
- [NP-complete decision problems](npcomplete.md)

## Proof depends on

- [Cook–Levin theorem: SAT is NP-complete](../../np-completeness/cook-levin/cook-levin-sat-np-complete.md)

## Expansion

Add planned prerequisite pages for polynomial-time computable bijections (p-isomorphisms), paddable languages (distinct from length-padding for hierarchy theorems), and the lemma that $\mathsf{SAT}$ is paddable (Berman and Hartmanis, 1977). Prove: (1) any polynomial-time many-one reduction $g$ to a paddable set $B$ can be converted into a length-increasing, one-to-one, polynomial-time invertible reduction $g'$; and (2) the polynomial-time Cantor–Schröder–Bernstein construction combining two length-increasing polynomial-time invertible reductions $f : A \le_m^p B$ and $g : B \le_m^p A$ yields a p-isomorphism between $A$ and $B$ (every backward chain under $f^{-1}$ and $g^{-1}$ terminates in $O(|x|)$ steps by strict length decrease). Combine with [the Cook–Levin theorem](../../np-completeness/cook-levin/cook-levin-sat-np-complete.md) and paddability of $\mathsf{SAT}$ for the $\mathsf{NP}$-complete corollary.

## Sources

- L. Berman and J. Hartmanis, "On isomorphisms and density of NP and other complete sets", *SIAM Journal on Computing* 6(2) (1977), 305–322, Section 3 (Theorems 1–4).
