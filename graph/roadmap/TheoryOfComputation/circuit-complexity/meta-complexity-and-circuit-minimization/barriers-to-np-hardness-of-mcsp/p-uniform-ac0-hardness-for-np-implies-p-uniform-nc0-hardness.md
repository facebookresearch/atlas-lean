# NP-hardness under P-uniform AC0 reductions implies NP-hardness under P-uniform NC0 reductions

A circuit family $\{C_n\}$ computes a function $f$ on binary strings if, for each input $x$ of length $n$, $C_n$ on $x$ outputs $f(x)$, under a fixed convention for outputs of varying length: $C_n$ has $n^k + k \log n$ output bits for some $k$, the last $k \log n$ of which give, in binary, the number $r$ of leading output bits that form $f(x)$. The function is computed by *$\mathrm{AC}^0$* circuits if the family has size $n^{O(1)}$ and depth $O(1)$ with unbounded fan-in AND and OR gates and NOT gates (compare the class [$\mathsf{AC}^0$](../../../complexity-classes/time-and-space-complexity-classes/ac0.md) of decision problems), and by *$\mathrm{NC}^0$* circuits if the family has size $n^{O(1)}$ and depth $O(1)$ with fan-in-two AND and OR gates and NOT gates, so that each output bit depends on at most a constant number of input bits. The family is *P-uniform* if $C_n$ can be computed from $1^n$ in time polynomial in $n$. A set $A$ is *hard for NP* under P-uniform $\mathrm{AC}^0$ (respectively $\mathrm{NC}^0$) reductions if for every set $B$ in [NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md) there is a function $f$ computed by a P-uniform family of $\mathrm{AC}^0$ (respectively $\mathrm{NC}^0$) circuits such that $x \in B$ if and only if $f(x) \in A$, for every string $x$.

**Theorem (Agrawal, Allender, Impagliazzo, Pitassi and Rudich).** Every set that is hard for NP under P-uniform $\mathrm{AC}^0$ reductions is hard for NP under P-uniform $\mathrm{NC}^0$ reductions.

## Depends on

- [$\mathsf{AC}^0$](../../../complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Sources

- M. Agrawal, E. Allender, R. Impagliazzo, T. Pitassi and S. Rudich, "Reducing the complexity of reductions", *Computational Complexity* 10 (2001), 117–138, doi:10.1007/s00037-001-8191-1, read in the published version posted by the first author, <https://www.cse.iitk.ac.in/users/manindra/isomorphism/puniform-ac0-iso.pdf>: Section 2 (circuit families, the output convention, $\mathrm{AC}^0$, $\mathrm{NC}^0$, P-uniformity and many-one reductions), and Section 4: "Theorem 4.1. All sets hard for NP under P-uniform AC0 reductions are hard for NP under P-uniform NC0 reductions.", proved from the non-uniform gap theorem of Agrawal et al. (1998) and Lemma 4.2, which finds the needed restriction in polynomial time by derandomizing the switching lemma (Section 4.1).
