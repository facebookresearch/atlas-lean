# Oracles of high KT complexity derandomize MA and BPP

A language $L$ has *polynomial density* when for some $k$ it contains at least a $1/n^k$ fraction of the strings of each length $n$. For an oracle $A$, $L \in \mathrm{P}^A/\mathrm{poly}$ when $L$ is decided by polynomial-size circuits with [oracle](../../hardness-magnification/oracle-circuits-and-local-circuit-classes.md) $A$.

**Theorem.** Let $A$ be an oracle and $L$ a set with $L \in \mathrm{P}^A/\mathrm{poly}$ such that for some constant $0 < \gamma < 1$ every $x \in L$ has [$\mathrm{KT}^A(x)$](kt-complexity-and-mktp.md) $> |x|^\gamma$.

1. If $L$ contains a string of every length, then $\mathrm{MA}^L \subseteq \mathrm{NP}^L$.
2. If $L$ has at least polynomial density, then $\mathrm{BPP}^L \subseteq \mathrm{ZPP}^L$.

## Remarks

The source's claims beyond the statement above. Allender et al. write: "Applying the previous lemma with oracles $A$ and $A'$, complete for E and DSPACE($n$) respectively, Theorem 4 yields the following corollary." and state "Corollary 21 1. $\mathrm{MA}^{R_{\mathrm{Kt}}} = \mathrm{NP}^{R_{\mathrm{Kt}}}$, 2. $\mathrm{BPP}^{R_{\mathrm{KS}}} = \mathrm{ZPP}^{R_{\mathrm{KS}}}$." (Section 4.2).

## Depends on

- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)
- [Oracle circuits and local circuit classes](../../hardness-magnification/oracle-circuits-and-local-circuit-classes.md)
- [Polynomial time with an oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)
- [Polynomial time with polynomial advice](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [The class MA (Merlin–Arthur)](../../../complexity-classes/time-and-space-complexity-classes/ma.md)
- [NP relative to an oracle](../../../complexity-classes/time-and-space-complexity-classes/npwith-oracle.md)
- [BPP](../../../complexity-classes/time-and-space-complexity-classes/bpp.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)

## Proof depends on

- [Relativized Impagliazzo–Wigderson generator from a hard function on logarithmically many bits](relativized-impagliazzo-wigderson-generator.md)

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994; read in ECCC TR02-028 revision 1 (May 16, 2002), <https://eccc.weizmann.ac.il/report/2002/028/revision/1/>, whose numbering the locators follow: Section 4.2, Lemma 20 and its proof, which guesses (for MA) or samples (for BPP) the truth table of a function in $L$, hard for small oracle circuits by Theorem 5, and derandomizes with the generator of Theorem 19; Section 3.1 for density ("We will refer to the density of language $L$ as the fraction of all strings of length $n$ that belong to $L$.").
