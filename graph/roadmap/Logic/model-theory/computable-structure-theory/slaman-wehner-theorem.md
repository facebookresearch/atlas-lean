# Slaman–Wehner theorem: a structure computable from exactly the non-computable sets

The degree spectrum of a structure need not have a least element: there is a structure that every non-computable oracle can present but that has no computable copy.

**Theorem (Slaman; Wehner).** There is a countable graph $\mathcal W$ whose degree spectrum is

$$
\operatorname{DgSp}(\mathcal W) = \{\, X \in 2^{\mathbb N} : X \text{ is not computable} \,\}.
$$

In words: $\mathcal W$ has no computable copy, and every non-computable $X$ computes a copy of $\mathcal W$.

**Coding families of sets.** Say that $X$ *can enumerate* a family $\mathcal S$ of subsets of $\mathbb N$ if there is an $X$-c.e. set $W \subseteq \mathbb N$ whose columns $W^{[n]} = \{ m : \langle n, m \rangle \in W \}$ satisfy $\mathcal S = \{ W^{[n]} : n \in \mathbb N \}$; columns may repeat. For every countable family $\mathcal S$ there is a graph $G^\infty_{\mathcal S}$ such that, for every oracle $X$, $X$ computes a copy of $G^\infty_{\mathcal S}$ if and only if $X$ can enumerate $\mathcal S$. One takes, for each $Y \in \mathcal S$, the flower graph $G_Y$ consisting of one cycle of length $n+3$ for each $n \in Y$, all cycles sharing one common vertex, and lets $G^\infty_{\mathcal S}$ be the disjoint union of infinitely many copies of each $G_Y$, $Y \in \mathcal S$.

**The family.** Let $(W_n)_{n \in \mathbb N}$ be the standard enumeration of the c.e. sets and $\oplus$ the join. Put

$$
\mathcal F = \{\, F \oplus \{n\} : n \in \mathbb N,\ F \subseteq \mathbb N \text{ finite},\ F \neq W_n \,\},
$$

and $\mathcal W = G^\infty_{\mathcal F}$. Then $\operatorname{DgSp}(\mathcal W)$ is the set of oracles that can enumerate $\mathcal F$, and the theorem reduces to: $X$ can enumerate $\mathcal F$ if and only if $X$ is not computable.

*No computable enumeration.* From a computable enumeration of $\mathcal F$ one computes, for each $n$, a c.e. index $g(n)$ of some finite $F$ with $F \oplus \{n\} \in \mathcal F$, so $W_{g(n)} \neq W_n$ for every $n$, contradicting the recursion theorem.

*Every non-computable oracle enumerates $\mathcal F$.* If $X$ is not computable then $Y = X \oplus (\mathbb N \setminus X)$ is not c.e. For fixed $n$, start a set at a finite $F$ and, whenever at a stage $t$ it equals the stage-$t$ approximation of $W_n$, add the least element of $Y$ not yet in it. This can happen only finitely often, since otherwise the set would be $W_n = F \cup Y$, which is not c.e.; so each such set is finite and differs from $W_n$, and every finite $F \neq W_n$ is reached from late enough starts. These sets are enumerated uniformly in $n$ and computably in $X$.

## Depends on

- [Degree spectrum of a countable structure](degree-spectrum-of-a-structure.md)

## Proof depends on

- [Degree spectrum of a countable structure](degree-spectrum-of-a-structure.md)

## Expansion

- Prove that for every total computable function $g$ there is $n$ with $W_{g(n)} = W_n$ (stated without proof in Montalbán, 2019, Notation and Conventions, p. xiv).
- Prove that if $X$ is not computable then $X \oplus (\mathbb N \setminus X)$ is not computably enumerable (stated without proof in Montalbán, 2019, proof of Theorem V.26).
- Prove that an oracle $X$ computes a copy of $G^\infty_{\mathcal S}$ if and only if $X$ can enumerate $\mathcal S$ (Montalbán, 2019, Observation V.25).
- Prove that a computable enumeration of $\mathcal F$ would yield a total computable $g$ with $W_{g(n)} \ne W_n$ for every $n$ (Montalbán, 2019, proof of Theorem V.26).
- Define $W_n[t]$ as the finite set of elements enumerated into $W_n$ by stage $t$ of the standard enumeration (Montalbán, 2019, proof of Theorem V.26).
- Define, for $n \in \mathbb N$, a finite set $F$, $s \in \mathbb N$ and $Y = X \oplus (\mathbb N \setminus X)$, the sets $R_{F,s}[t]$: $R_{F,s}[t] = F$ for $t \le s$, and for $t \ge s$, $R_{F,s}[t+1]$ adds to $R_{F,s}[t]$ the least element of $Y$ not in it when $R_{F,s}[t] = W_n[t]$, and equals $R_{F,s}[t]$ otherwise; $R_{F,s} = \bigcup_t R_{F,s}[t]$ (Montalbán, 2019, proof of Theorem V.26).
- Prove that if $Y$ is not c.e., each $R_{F,s}$ is finite and different from $W_n$ (Montalbán, 2019, proof of Theorem V.26).
- Prove that for every finite $F \ne W_n$ there is $s$ with $R_{F,s} = F$ (Montalbán, 2019, proof of Theorem V.26).
- Prove that every non-computable $X$ can enumerate $\mathcal F$ (Montalbán, 2019, proof of Theorem V.26).

## Sources

- [A. Montalbán, *Computable Structure Theory: Within the Arithmetic*, draft of Part 1 compiled June 25, 2019, posted by the author](https://math.berkeley.edu/~antonio/CSTpart1.pdf): Section V.4.1, Definition V.24, Observation V.25 and Theorem V.26 with its proof (pp. 77–78). Published edition: Perspectives in Logic, Cambridge University Press, 2021, [doi:10.1017/9781108525749](https://doi.org/10.1017/9781108525749); numbering and pages were checked in the posted draft only.
