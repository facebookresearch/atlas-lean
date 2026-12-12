# Hartmanis–Immerman–Sewelson: sparse sets in NP − P and EXP versus NEXP

Hartmanis, Immerman and Sewelson showed that sparse sets in NP minus P exist exactly when nondeterministic and deterministic exponential time with linear exponent differ, and the same holds for tally sets.

**Theorem (Hartmanis–Immerman–Sewelson, 1985).** Let $\mathrm{E} = \bigcup_{c} \mathrm{DTIME}(2^{cn})$ and $\mathrm{NE} = \bigcup_{c} \mathrm{NTIME}(2^{cn})$. A set $S \subseteq \{0,1\}^*$ is sparse if $|S \cap \{0,1\}^n| \le p(n)$ for some polynomial $p$ and all $n$, and tally if $S \subseteq \{1\}^*$. Then the following are equivalent: (i) $\mathrm{NE} \ne \mathrm{E}$; (ii) there is a sparse set in $\mathrm{NP} \setminus \mathrm{P}$; (iii) there is a tally set in $\mathrm{NP} \setminus \mathrm{P}$.

## Expansion

(i) $\Rightarrow$ (iii): for $L \in \mathrm{NE} \setminus \mathrm{E}$ over $\{0,1\}$, the tally set $\{1^m : \text{the binary expansion of } m \text{ is } 1x \text{ with } x \in L\}$ is in $\mathrm{NP} \setminus \mathrm{P}$, by the exponential relation between $|x|$ and $m$. (iii) $\Rightarrow$ (ii) is trivial. (ii) $\Rightarrow$ (i): suppose $\mathrm{NE} = \mathrm{E}$ and $S \in \mathrm{NP}$ is sparse with bound $p$. The census language $\{(n, c) : |S \cap \{0,1\}^n| \ge c\}$, with $n$ and $c$ in binary, is in $\mathrm{NE}$: guess $c$ distinct strings of length $n$ with $\mathrm{NP}$ witnesses, in time polynomial in $n$, hence exponential in the input length. Under $\mathrm{NE} = \mathrm{E}$ it is decidable in time polynomial in $n$, so binary search over $c \le p(n)$ computes the exact census $c_n$. The language $\{(n, c, i, j, b) : \text{there are } c \text{ distinct strings in } S \cap \{0,1\}^n \text{ with witnesses, and the } j\text{-th bit of the } i\text{-th in lexicographic order is } b\}$ is likewise in $\mathrm{NE} = \mathrm{E}$; with $c = c_n$ a valid guess must list all of $S \cap \{0,1\}^n$, so these bits are determined. Hence on input $x$ of length $n$ one can compute all of $S \cap \{0,1\}^n$ in polynomial time and test $x$, so $S \in \mathrm{P}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Census functions of sparse sets and their computation by binary search.
- Padding between $\mathrm{NP}$ on length-$n$ strings and $\mathrm{NE}$ on binary encodings of $n$.

## Depends on

- [Sparse decision problems](../../complexity-classes/mahaney-s-theorem/sparse.md)

## Proof depends on

- [Sparse decision problems](../../complexity-classes/mahaney-s-theorem/sparse.md)

## Sources

- J. Hartmanis, N. Immerman and V. Sewelson, "Sparse sets in NP−P: EXPTIME versus NEXPTIME", Information and Control 65(2–3) (1985), 158–181, [doi:10.1016/S0019-9958(85)80004-8](https://doi.org/10.1016/S0019-9958%2885%2980004-8) (main theorem).
