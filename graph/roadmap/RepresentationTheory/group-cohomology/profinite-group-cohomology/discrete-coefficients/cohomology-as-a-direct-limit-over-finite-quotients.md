# Cohomology as a direct limit over finite quotients

Let $G$ be a compact, zero-dimensional topological group (for example a profinite group), let $k$ be a commutative topological ring, and let $A$ be a discrete $G$-module over $k$ (a topological representation with the discrete topology whose stabilizers are open), with
[cohomology](cohomology-with-discrete-coefficients.md) $H^n(G, A)$. Let $U, V$ run through the open normal subgroups
of $G$. For $V \subseteq U$ the projections $G^{n+1} \to (G/V)^{n+1} \to (G/U)^{n+1}$ induce homomorphisms of
cochain complexes $C^\bullet(G/U, A^U) \to C^\bullet(G/V, A^V) \to C^\bullet(G, A)$, hence homomorphisms

$$
H^n(G/U, A^U) \longrightarrow H^n(G/V, A^V) \longrightarrow H^n(G, A),
$$

where the finite group $G/U$ acts on $A^U$. The groups $H^n(G/U, A^U)$ form a direct system, and for every
$n \ge 0$ the canonical homomorphism

$$
\varinjlim_U H^n(G/U, A^U) \longrightarrow H^n(G, A)
$$

is bijective. On cochains, the maps $C^\bullet(G/U, A^U) \to C^\bullet(G/V, A^V) \to C^\bullet(G, A)$ compose to the inflation map of $U$, every inflation map $C^n(G/U, A^U) \to C^n(G, A)$ is injective, and every homogeneous cochain of $A$ is the image of a cochain of some $G/U$ with values in $A^U$.

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §2, the construction before
  Proposition (1.2.5), p. 20, and Proposition (1.2.5) with its proof, p. 21, for profinite groups; the compact zero-dimensional setting and the elementwise cochain statement are derived here.
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Chapter II, Proposition 4.2, p. 87.
- R. Sharifi, *Group and Galois Cohomology*, lecture notes, <https://www.math.ucla.edu/~sharifi/groupcoh.pdf>:
  Proposition 2.2.16.
