# Parabolic subgroups and the rational Bruhat decomposition of reductive groups

This node is still to be broken down. It covers the structure of parabolic subgroups of a connected
reductive group over a field, which the pages on automorphic forms, Eisenstein series, reduction theory
and $p$-adic groups use over number fields and local fields alike. Let $\mathbf{G}$ be a connected
reductive group over a field $k$.

- **Parabolic subgroups.** Parabolic $k$-subgroups $P$, $\mathbf{G}$ itself among them, and their Levi
  decompositions $P = M N$, with $N$ the unipotent radical, a $k$-split unipotent group, and $M$ a Levi
  $k$-subgroup; a minimal parabolic $k$-subgroup $P_0$ containing a maximal $k$-split torus $A_0$, which
  determines the set $\Delta_0$ of simple roots of the relative root system of $(\mathbf{G}, A_0)$; the standard
  parabolic subgroups, those containing $P_0$, which correspond to the subsets of $\Delta_0$ ($P_0$ to the empty
  set and $\mathbf{G}$ to $\Delta_0$), each with a unique Levi subgroup containing $A_0$; every parabolic $k$-subgroup
  is $\mathbf{G}(k)$-conjugate to exactly one standard parabolic subgroup, and every proper one is contained in a
  maximal proper parabolic $k$-subgroup ($\mathbf{G}$ itself lies in no proper one, and a torus has no proper
  parabolic subgroup); the relative Weyl group $W = N_{\mathbf{G}}(A_0)(k)/Z_{\mathbf{G}}(A_0)(k)$ and the Weyl groups $W_M$ of
  standard Levi subgroups.
- **Rational Bruhat decomposition.** For standard parabolic subgroups $P$ and $Q$ with standard Levi
  subgroups $M$ and $L$, $\mathbf{G}(k)$ is the disjoint union of the double cosets $P(k)\, w\, Q(k)$ for
  $w$ in a set of representatives of $W_M \backslash W / W_L$.
- **The general linear group.** For $\mathbf{G} = \mathrm{GL}_n$ the parabolic subgroups are the stabilizers
  of flags of subspaces of $k^n$; with $P_0$ the upper triangular group, the standard ones are the block
  upper triangular groups attached to the compositions $n = n_1 + \dots + n_r$, the maximal proper ones those of
  block sizes $(n_1, n_2)$, and $W$ is the symmetric group $S_n$.

## Expansion

Use the field-independent definitions of parabolic subgroups, Levi decompositions, and standard parabolic subgroups for both local and global applications. The remaining steps are:

- Construct the rational Tits system: choose a minimal parabolic $P_0$ containing a maximal $k$-split torus $A_0$, verify the Tits-system axioms for $P_0(k)$ and $N_{\mathbf{G}}(A_0)(k)$ in $\mathbf{G}(k)$, and identify their intersection with $Z_{\mathbf{G}}(A_0)(k)$ and the Coxeter generators with the simple relative reflections. The abstract Tits-system result does not establish this construction.
- Classify the standard parabolic $k$-subgroups by subsets of $\Delta_0$, with $P_0$ and $\mathbf{G}$ corresponding to the empty and full subsets. Prove that the unipotent radical of every parabolic $k$-subgroup is $k$-split, that every such subgroup admits a Levi decomposition over $k$, and that a standard parabolic has a unique Levi $k$-subgroup containing $A_0$.
- Prove that every parabolic $k$-subgroup is $\mathbf{G}(k)$-conjugate to exactly one standard parabolic. Prove that every proper parabolic lies in a maximal proper one; $\mathbf{G}$ itself lies in no proper parabolic, and a torus has no proper parabolic.
- Derive the rational Bruhat decomposition for two standard parabolics $P$ and $Q$: identify the Weyl groups of their standard Levi subgroups $M$ and $L$ inside $W$, and prove that lifts in $N_{\mathbf{G}}(A_0)(k)$ induce a bijection from $W_M\backslash W/W_L$ to $P(k)\backslash\mathbf{G}(k)/Q(k)$.
- For $\mathrm{GL}_n$, prove the description by flag stabilizers, identify the standard parabolics as block upper triangular groups indexed by compositions of $n$ and the maximal proper ones as the two-block cases, and identify the relative Weyl group with $S_n$.

## Depends on


- [Linear algebraic groups over local fields and their groups of rational points](../../RepresentationTheory/reductive-groups-over-local-fields/linear-algebraic-groups-over-local-fields.md), for linear algebraic groups, connected reductive groups, split tori and unipotent radicals
- [Relative roots, root space decompositions and root subgroups of reductive groups](relative-root-systems-and-root-subgroups.md), for the relative root system of $(\mathbf{G}, A_0)$, its simple roots and the relative Weyl group
- [Parabolic subgroups over a field](parabolic-k-subgroup.md)
- [Levi decompositions of parabolic subgroups](parabolic-levi-decomposition.md)
- [Standard parabolic subgroups](standard-parabolic-k-subgroup.md)
- [The set of two-sided translates of an element](../group-basics/coset-spaces-and-quotient-groups/double-cosets/the-set-of-two-sided-translates-of-an-element.md)

## Proof depends on


- [Relative roots, root space decompositions and root subgroups of reductive groups](relative-root-systems-and-root-subgroups.md), for the conjugacy of minimal parabolic subgroups and of maximal split tori, on which the Tits system rests
- [Tits systems (BN-pairs) and the Bruhat decomposition](../../Geometry/geometric-group-theory/cat-0-groups/coxeter-groups-and-buildings/tits-system-bn-pair-and-bruhat-decomposition.md)
- [Double cosets indexed by the quotient cover the group](../group-basics/coset-spaces-and-quotient-groups/double-cosets/double-cosets-cover-the-group.md)
- [Distinct quotient classes give disjoint double cosets](../group-basics/coset-spaces-and-quotient-groups/double-cosets/disjoint-double-cosets-of-distinct-classes.md)

## Sources

- A. Borel and J. Tits, "Groupes réductifs", Publ. Math. IHÉS 27 (1965), 55–150,
  <http://www.numdam.org/item?id=PMIHES_1965__27__55_0>: §§4–5, in particular 5.12, p. 99 (the standard parabolic
  $k$-subgroups attached to the subsets of the simple $k$-roots, minimal for the empty set and equal to $G$ for
  all of them), 5.15, p. 100 (the Bruhat decomposition) and 5.20, p. 102 (the bijection
  $W_M \backslash W / W_L \cong P \backslash G / Q$), also cited by Bernstein and Zelevinsky (1977), §6.4.
- I. N. Bernstein and A. V. Zelevinsky, "Induced representations of reductive p-adic groups. I",
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472,
  <http://www.numdam.org/item?id=ASENS_1977_4_10_4_441_0>: §2.1 (minimal parabolic subgroups, maximal
  split tori, standard parabolic and Levi subgroups, Levi decompositions) and §6.4 (the Bruhat
  decomposition, "see [4], 5.15, 5.20").
