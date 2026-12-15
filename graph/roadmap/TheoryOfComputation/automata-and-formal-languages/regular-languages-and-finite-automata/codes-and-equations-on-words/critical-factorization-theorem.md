# Critical factorization theorem

Every word of length at least two has a cut point at which the local period, the shortest repetition visible around that point, equals the global period of the whole word; such a cut can be found from two lexicographically maximal suffixes.

**Theorem (Césari and Vincent, 1978; Duval, 1979).** Let $w = w_1 \cdots w_n$ be a word over an alphabet $\Sigma$ with $n \ge 2$, and let $p(w)$ be its least period, the least $q \ge 1$ with $w_i = w_{i+q}$ for all $1 \le i \le n - q$. For a factorization $w = uv$ with $u, v$ nonempty, the *local period* at $(u, v)$ is the least $q \ge 1$ for which some word $z$ of length $q$ satisfies: $z$ is a suffix of $u$ or $u$ is a suffix of $z$, and $z$ is a prefix of $v$ or $v$ is a prefix of $z$. The local period at every such factorization is at most $p(w)$, and $w$ has a factorization $w = uv$ with $u, v$ nonempty whose local period equals $p(w)$ (a *critical factorization*), with $|u| \le \max(1, p(w) - 1)$. One such factorization is obtained as follows (Crochemore and Perrin). If $w = a^n$ is a power of a single letter, then $p(w) = 1$ and every factorization, in particular $u = a$, is critical. Otherwise fix a linear order $\le$ on $\Sigma$ and let $\preceq$ be its reverse; let $v_1$ and $v_2$ be the lexicographically largest suffixes of $w$ for the lexicographic extensions of $\le$ and of $\preceq$ respectively (a proper prefix of a word counts as smaller than the word), and write $w = u_1 v_1 = u_2 v_2$. Take $(u, v) = (u_1, v_1)$ if $|v_1| \le |v_2|$ and $(u, v) = (u_2, v_2)$ otherwise, that is, the cut given by the *shorter* maximal suffix, equivalently the *longer* prefix. Then $u$ and $v$ are nonempty, $|u| < p(w)$, and $(u, v)$ is critical.

## Expansion

Nonemptiness: a maximal suffix is nonempty, so $v \ne \varepsilon$. If both maximal suffixes were the whole word $w$, then for both orders the first letter $w_1$ would be at least the first letter of every suffix, that is, at least every letter of $w$; for an order and its reverse this forces every letter of $w$ to equal $w_1$, so $w$ would be a power of one letter. Hence for a word with two distinct letters at least one maximal suffix is proper, and choosing the shorter one makes $u$ nonempty. For example, for $w = ba$ with $a < b$, the order $\le$ gives $v_1 = ba$ and the reverse order gives $v_2 = a$; the rule picks $(u, v) = (b, a)$, whose local period is $2 = p(ba)$, while choosing the longer suffix would give an empty first factor.

The bound $\le p(w)$ comes from the word $z$ formed by the $p(w)$ letters following (or preceding) the cut, which satisfies the defining conditions because $w$ has period $p(w)$. For criticality, Crochemore and Perrin argue as follows: if $z$ witnesses a local period $r$ at the chosen cut, then comparing $z$ with the beginning of $v$ and with the end of $u$, and using that $v_1$ is maximal for $\le$ while $v_2$ is maximal for $\preceq$ (with the shorter of the two chosen), shows that $r$ is a period of the whole word $w$; hence $r \ge p(w)$. The same comparison shows that $|u| < p(w)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Periods of words, the least period $p(w)$, and the inequality between local and global periods.
- Lexicographic order on words for an order on letters and for its reverse, and existence and uniqueness of the maximal suffix for each.
- The maximal-suffix lemma of Crochemore and Perrin: the cut at the shorter of the two maximal suffixes has local period equal to $p(w)$ and lies before position $p(w)$.

## Depends on

- [Borders and periods of words](../../../../ComputerScience/string-algorithms/palindromes-lcp-arrays-and-multipattern-matching/borders-and-periods.md)

## Proof depends on

- [Borders and periods of words](../../../../ComputerScience/string-algorithms/palindromes-lcp-arrays-and-multipattern-matching/borders-and-periods.md)

## Sources

- J.-P. Duval, "Périodes et répétitions des mots du monoïde libre", *Theoretical Computer Science* 9 (1979), 17–26, [https://doi.org/10.1016/0304-3975(79)90003-3](https://doi.org/10.1016/0304-3975(79)90003-3) (critical factorization theorem).
- Y. Césari and M. Vincent, "Une caractérisation des mots périodiques", *Comptes Rendus de l'Académie des Sciences de Paris, Série A* 286 (1978), 1175–1177 (existence of a critical factorization).
- M. Crochemore and D. Perrin, "Two-way string-matching", *Journal of the ACM* 38(3) (1991), 650–674, [https://doi.org/10.1145/116825.116845](https://doi.org/10.1145/116825.116845) (the construction of a critical factorization from the maximal suffixes for an order and its reverse, in the section on critical factorizations).
