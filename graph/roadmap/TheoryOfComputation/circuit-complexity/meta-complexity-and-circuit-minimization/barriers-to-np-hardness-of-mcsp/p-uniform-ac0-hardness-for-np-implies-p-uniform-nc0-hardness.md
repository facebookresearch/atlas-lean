# NP-hardness under P-uniform AC0 reductions implies NP-hardness under P-uniform NC0 reductions

A circuit family $\{C_n\}$ computes a function $f$ on binary strings if, for each input $x$ of length $n$, $C_n$ on $x$ outputs $f(x)$, under a fixed convention for outputs of varying length: $C_n$ has $n^k + k \log n$ output bits, for a constant $k$ fixed for the family, the last $k \log n$ of which give, in binary, the number $r$ of leading output bits that form $f(x)$. The function is computed by *$\mathsf{AC}^0$* circuits if the family has size $n^{O(1)}$ and depth $O(1)$ with unbounded fan-in AND and OR gates and NOT gates (compare the class [$\mathsf{AC}^0$](../../../complexity-classes/time-and-space-complexity-classes/ac0.md) of decision problems), and by *$\mathsf{NC}^0$* circuits if the family has size $n^{O(1)}$ and depth $O(1)$ with fan-in-two AND and OR gates and NOT gates, so that each output bit depends on at most a constant number of input bits. The family is *P-uniform* if $C_n$ can be computed from $1^n$ in time polynomial in $n$. A set $A$ is *hard for NP* under P-uniform $\mathsf{AC}^0$ (respectively $\mathsf{NC}^0$) reductions if for every set $B$ in [NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md) there is a function $f$ computed by a P-uniform family of $\mathsf{AC}^0$ (respectively $\mathsf{NC}^0$) circuits such that $x \in B$ if and only if $f(x) \in A$, for every string $x$.

**Theorem (Agrawal, Allender, Impagliazzo, Pitassi and Rudich).** Every set that is hard for NP under P-uniform $\mathsf{AC}^0$ reductions is hard for NP under P-uniform $\mathsf{NC}^0$ reductions.

## Depends on

- [$\mathsf{AC}^0$](../../../complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Expansion

This page becomes ready once:

- The non-uniform gap theorem of Agrawal, Allender and Rudich (1998), in the form the source's proof outlines: for a set $B$ in NP, a version $B'$ in NP in which the $i$-th bit of $x$ is the parity of the $i$-th block of a string $y$; a restriction turning an $\mathsf{AC}^0$ reduction $C_m$ of $B'$ to $A$ into an $\mathsf{NC}^0$ circuit that leaves at least three variables unset in each block; and the projection reducing $B$ to $B'$, composed with $C_m$ (proof prerequisite; not yet stated)
- Lemma 4.2 of the source: for any $\mathsf{AC}^0$ reduction computed by circuits $\{C_m\}$ there is $a \in \mathbb{N}$ such that, for all large $m$ of the form $r^{2a}$, some restriction $\tau_m$ turns $C_m$ into an $\mathsf{NC}^0$ circuit and leaves at least three variables unset in each block of length $r^{2a-1}$, and $\tau_m$ is computable in time polynomial in $m$ when $\{C_m\}$ is P-uniform; proved in Section 4.1 by derandomizing a block-aware version of the switching lemma of Furst, Saxe and Sipser (proof prerequisite; not yet stated)

## Sources

- M. Agrawal, E. Allender, R. Impagliazzo, T. Pitassi and S. Rudich, "Reducing the complexity of reductions", *Computational Complexity* 10(2) (2001), 117–138, doi:10.1007/s00037-001-8191-1, read in the published version posted by the first author, <https://www.cse.iitk.ac.in/users/manindra/isomorphism/puniform-ac0-iso.pdf>: Section 2 (circuit families, the output convention, $\mathsf{AC}^0$, $\mathsf{NC}^0$, P-uniformity and many-one reductions), and Section 4: "Theorem 4.1. All sets hard for NP under P-uniform AC0 reductions are hard for NP under P-uniform NC0 reductions.", proved from the non-uniform gap theorem of Agrawal et al. (1998) and Lemma 4.2, which finds the needed restriction in polynomial time by derandomizing the switching lemma (Section 4.1).
