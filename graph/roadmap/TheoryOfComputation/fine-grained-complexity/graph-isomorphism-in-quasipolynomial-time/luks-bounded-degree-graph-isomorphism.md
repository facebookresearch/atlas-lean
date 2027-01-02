# Luks's theorem: polynomial-time Graph Isomorphism for bounded-degree graphs

Isomorphism of graphs of bounded maximum degree is decidable in polynomial time via permutation-group divide-and-conquer, introducing the group-theoretic machinery underlying quasipolynomial-time Graph Isomorphism.

**Theorem (Luks, 1982).** For every fixed integer $d \ge 1$, there exists a deterministic polynomial-time algorithm (running in time $n^{f(d)}$ in Luks, 1982, and $n^{O(d)}$ via the order bound for primitive $\Gamma_d$-groups of Babai, Cameron, and Pálfy, 1982) that decides whether two $n$-vertex graphs $G_1, G_2$ of maximum degree at most $d$ are isomorphic, and computes a generating set for $\mathrm{Aut}(G_1)$ and the isomorphism coset $\mathrm{Iso}(G_1, G_2)$.

More generally, let $\Gamma_d$ be the class of finite groups all of whose composition factors are isomorphic to subgroups of the symmetric group $S_d$. Given a finite domain $\Omega$, a permutation group $G \le \mathrm{Sym}(\Omega)$ specified by generators with $G \in \Gamma_d$, and two strings $x, y : \Omega \to \Sigma$, the *String Isomorphism* problem asks for the coset $\mathrm{Iso}_G(x, y) = \{\sigma \in G : x \circ \sigma = y\}$; for every fixed $d$, String Isomorphism for $\Gamma_d$-groups is solvable in polynomial time.

## Depends on

- [Directed graph isomorphism as a decision problem](../../randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/graph-isomorphism-and-arthur-merlin-proofs/graph-iso-dec.md)

## Proof depends on

None.

## Expansion

Formalize the Sims–Furst–Hopcroft–Luks polynomial-time permutation-group toolkit (strong generating sets, membership testing, pointwise stabilizers, and normal closure in $\mathrm{Sym}(\Omega)$) and the String Isomorphism problem for permutation groups $G \le \mathrm{Sym}(\Omega)$. Prove: (1) testing isomorphism of connected graphs of maximum degree $d$ reduces in polynomial time to computing the automorphism group of a rooted connected graph edge-by-edge via BFS layers $X_k$: with the restriction map $\pi_k : \mathrm{Aut}(X_{k+1}) \to \mathrm{Aut}(X_k)$, the kernel $\ker(\pi_k)$ moves the new vertices only within the classes of vertices with the same neighbours in $X_k$, which have at most $d$ elements, and so embeds in a direct product of copies of $S_d$, while the quotient $\mathrm{Aut}(X_{k+1}) / \ker(\pi_k)$ embeds in $\mathrm{Aut}(X_k)$ (so $\mathrm{Aut}(X_k) \in \Gamma_d$ by induction, since $\Gamma_d$ is closed under subgroups and extensions); and (2) Luks's recursive reduction for String Isomorphism on $G \in \Gamma_d$: decompose into orbits (chain rule) and, for transitive $G$, pass to a minimal block system on which $G$ acts primitively on $m$ blocks, using the polynomial order bound $|\bar{G}| \le m^{f(d)}$ for primitive $\Gamma_d$-groups (Luks 1982; $|\bar{G}| \le m^{O(d)}$ by Babai–Cameron–Pálfy 1982) to recurse over at most $m^{f(d)}$ cosets of the kernel of the block action.

## Sources

- E. M. Luks, "Isomorphism of graphs of bounded valence can be tested in polynomial time", *Journal of Computer and System Sciences* 25(1) (1982), 42–65 (conference version: *FOCS 1980*, 42–49).
- L. Babai, P. J. Cameron, and P. P. Pálfy, "On the orders of primitive groups with restricted nonabelian composition factors", *Journal of Algebra* 79(1) (1982), 161–168.
