# The padded halting problem

Fix a universal single-tape Turing machine $M$ with a finite tape alphabet $\Gamma$, a distinguished blank symbol, a finite set of states, and a designated initial state. Identify the binary symbols $0$ and $1$ with distinct nonblank symbols of $\Gamma$. Here universality for halting means that there is a computable map $e$ from pairs $(c,n)$ of partial recursive program codes and natural numbers to finite binary strings such that $M$ halts on $e(c,n)$ if and only if program $c$ halts on $n$. The halting problem is the language $\mathrm{HALTING}$ of all strings $x\in\{0,1\}^\ast$ such that $M$ halts on input $x$, where $\{0,1\}^\ast$ is the set of all finite binary strings, including the empty string. For a function $f:\mathbb{N}\to\mathbb{N}$ such that $f(n)\ge n$ for every $n$, the $f$-padded halting problem is the language $\mathrm{PADDEDHALTING}_f=\{x0^{f(|x|)-|x|} \mid x\in\mathrm{HALTING}\}$, where $|x|$ is the length of $x$ and $x0^{k}$ is $x$ followed by $k$ zeros; $f(n)=n$ is allowed and gives no padding.

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71: Definition 17 (p. 71:16).
