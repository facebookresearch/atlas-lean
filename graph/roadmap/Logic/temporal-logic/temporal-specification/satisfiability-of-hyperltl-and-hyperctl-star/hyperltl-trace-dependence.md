# The HyperLTL trace-dependence predicate

Let $A$ and $C$ be disjoint subsets of a finite set $\mathrm{AP}$ of atomic propositions. For distinct trace variables $\pi$ and $\pi'$, define

$$
D_{A\to C}:=\forall\pi\,\forall\pi'.\left(\bigvee_{a\in A}\neg(a_\pi\leftrightarrow a_{\pi'})\right)\mathbin{\mathrm R}\left(\bigwedge_{c\in C}(c_\pi\leftrightarrow c_{\pi'})\right).
$$

Here $a_\pi$ tests whether $a$ holds at the current position of trace $\pi$, $\mathrm R$ is temporal release, and the empty disjunction and conjunction are false and true, respectively. Thus a trace set satisfies $D_{A\to C}$ when, for every two traces and every position $n\geq 0$, agreement on $A$ at all positions $0\leq j<n$ implies agreement on $C$ at position $n$. In particular, agreement on $C$ is required at the first position where the traces disagree on $A$.

## Depends on

- [HyperLTL](../hyperltl.md)

## Proof depends on

None.

## Sources

- Bernd Finkbeiner, Christopher Hahn, Philip Lukert, Marvin Stenger and Leander Tentrup, "Synthesizing Reactive Systems from Hyperproperties", Computer Aided Verification (CAV 2018), 2018, doi:10.1007/978-3-319-96145-3_16, arXiv:1905.13511v1, Section 2, equation (1), p. 4.
