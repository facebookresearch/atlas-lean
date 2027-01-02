# The six-by-six correspondence matrices are computable in polynomial time

**Lemma (Iván, §4.2, Theorem 2, opening of the proof, p. 308).** Given an explicitly written list of $k\ge 1$ pairs $(u_i,v_i)$, indexed by $1\le i\le k$, of nonempty words over $\{0,1\}$ with the first pair designated, the [six-by-six matrices](six-by-six-matrices-of-a-fixed-first-pair-instance.md) $A_1,\ldots,A_k,B,C$ can be computed in time polynomial in the total number of input digits $N=\sum_{i=1}^k (|u_i|+|v_i|)$, where $|w|$ denotes the length of a word $w$. Every matrix entry is written in binary. The output list represents the set of generators; repeated matrices need not be removed.

Iván's formulas use only $0$, $1$, powers $3^{|w|}$, and ternary values $\mathrm{int}(w)$ of input words $w$. For $w=a_{m-1}\cdots a_0$ of length $m$, read each digit $a_j\in\{0,1\}$ as an integer and define $\mathrm{int}(w)=\sum_{j=0}^{m-1}a_j3^j$. For the empty word $\varepsilon$, set $\mathrm{int}(\varepsilon)=0$. Appending a digit $a\in\{0,1\}$ shifts each existing digit up one ternary place and puts $a$ in the units place. Thus $\mathrm{int}(wa)=\sum_{j=0}^{m-1}a_j3^{j+1}+a=3\mathrm{int}(w)+a$, also for the empty prefix by the empty sum convention.

Scan each word from left to right, starting with ternary value $0$ and power $1$. At each digit, update the value by the recurrence and multiply the power by $3$. For every input word of length $1\le m\le N$, its ternary value is less than $3^m<2^{2m}$, and the running powers are at most $3^m$. Hence each update uses at most $2N$ bits and can be performed by binary shifts and additions. The scans process $N$ digits in total. There are $k+2$ output matrices, each with $36$ entries of at most $2N$ bits. Since each pair contributes at least two digits, $2k\le N$, so both the scans and the writing of the matrices take polynomial time in $N$. This establishes the running time of the construction, not whether its output is synchronizable exactly when the input has a solution.

## Depends on

- [The six-by-six matrices of a correspondence instance with a fixed first pair](six-by-six-matrices-of-a-fixed-first-pair-instance.md)

## Sources

- S. Iván, “Synchronizing weighted automata,” in Z. Ésik and Z. Fülöp (eds.), *Proceedings 14th International Conference on Automata and Formal Languages (AFL 2014)*, Electronic Proceedings in Theoretical Computer Science 151, 2014, pp. 301–313, doi:[10.4204/EPTCS.151.21](https://doi.org/10.4204/EPTCS.151.21); [arXiv:1403.5729v3](https://arxiv.org/pdf/1403.5729v3), §4.2, Theorem 2, p. 308: opening running-time claim, ternary value formula, and definitions of $A_i$, $B$, and $C$.
