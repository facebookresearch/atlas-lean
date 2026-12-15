# One-shot local decoding guarantee

Let $c$ be a degree-$r$ Reed–Muller evaluation
table on $F^m$ for a finite field of size $q$, and let $w$ disagree with $c$ at $e$ points.
For $r\lt s(q-1)$ and any target $x$, sample the $s$ columns of $A$ independently and uniformly
in $F^m$. The decoder succeeds with probability at least $1-(q^s-1)e/q^m$, hence at least
$2/3$ if $3eq^s\le q^m$. The fractions are uniform counts on all matrices, without a rank
condition. One may take $s=\lceil(r+1)/(q-1)\rceil$.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §13.1, Lemma 13.1.5 and (13.1), pp. 276–277, bound bad-query probability by $(q^s-1)e/q^m$ and give success at least $2/3$ for $s=\lceil(r+1)/(q-1)\rceil$ and $3eq^s\le q^m$. Here the bound is proved for the negative-sum decoder for every $s$ with $r<s(q-1)$, without assuming full rank.
