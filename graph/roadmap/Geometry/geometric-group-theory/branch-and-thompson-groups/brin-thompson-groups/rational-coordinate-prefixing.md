# A transducer for prefixing the coordinates of a paired stream

Set $B=\{0,1\}$, $C=B^{\mathbb N}$ and $A=B\times B$. Let $\pi:A^{\mathbb N}\to C\times C$ be the bijection that splits each stream of pairs into its two coordinate streams. For any finite binary words $\alpha,\beta$, either of which may be empty, set $\mu_{\alpha,\beta}(x,y)=(\alpha x,\beta y)$ for $x,y\in C$, with juxtaposition denoting concatenation. A single table construction realizes $\pi^{-1}\circ\mu_{\alpha,\beta}\circ\pi$ for every pair of prefixes: the states are pairs of binary words of lengths $|\alpha|$ and $|\beta|$, with initial state $(\alpha,\beta)$. On reading $(a,b)\in A$ in state $(u,v)$, form $ua$ and $vb$, emit the pair of their first letters as one output symbol, and use the two suffixes left after deleting those letters as the next state. This transducer is nondegenerate and has the stated output map.

## Depends on

- [Asynchronous transducers and their rational maps](asynchronous-transducer.md)

## Proof depends on

None.

## Sources

- J. Belk and C. Bleak, "Some undecidability results for asynchronous transducers and the Brin–Thompson group 2V", Transactions of the American Mathematical Society 369 (2017), 3157–3172, doi:10.1090/tran/6963; arXiv:1405.0982v1, Proposition 5.4, p. 11.
