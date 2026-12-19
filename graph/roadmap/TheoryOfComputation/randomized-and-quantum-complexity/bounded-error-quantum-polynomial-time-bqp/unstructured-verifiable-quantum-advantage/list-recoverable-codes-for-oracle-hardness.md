# List-recoverable codes

Let $\Sigma$ be an alphabet and $[n]$ a finite set of coordinates. A finite code $C \subseteq \Sigma^n$ is *$(\zeta, \ell, L)$-list recoverable* if for all sets $S_1, \dots, S_n \subseteq \Sigma$ with $|S_i| \le \ell$, at most $L$ codewords $c \in C$ satisfy $c_i \in S_i$ for at least $(1 - \zeta)n$ indices $i$. The integer number of agreeing indices is compared with the real threshold $(1 - \zeta)n$; the usual error fraction $\zeta$ lies in $[0, 1]$, but the definition applies to every real $\zeta$, and for $n = 0$ every codeword qualifies. For $\zeta = 0$ the condition reads $|\{c \in C : c_i \in S_i \ \forall i\}| \le L$, *zero-error list recovery*.

## Sources

- Takashi Yamakawa, Mark Zhandry, "Verifiable quantum advantage without structure", FOCS (2022), Journal of the ACM 71(3) (2024), Section 4.1 ("List recovery"), the information-theoretic definition; arXiv:2204.02063.
- Venkatesan Guruswami, Atri Rudra, "Explicit codes achieving list decoding capacity: error-correction with optimal redundancy", IEEE Transactions on Information Theory 54(1) (2008).
