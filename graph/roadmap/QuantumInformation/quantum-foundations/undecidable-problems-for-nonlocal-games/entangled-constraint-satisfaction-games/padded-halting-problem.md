# The padded halting problem

Fix a universal Turing machine $M$. The halting problem is the language $\mathrm{HALTING}$ of all strings $x\in\{0,1\}^\ast$ such that $M$ halts on input $x$, where $\{0,1\}^\ast$ is the set of all finite binary strings, including the empty string. For a function $f:\mathbb{N}\to\mathbb{N}$ such that $f(n)\ge n$ for every $n$, the $f$-padded halting problem is the language $\mathrm{PADDEDHALTING}_f=\{x0^{f(|x|)-|x|} \mid x\in\mathrm{HALTING}\}$, where $|x|$ is the length of $x$ and $x0^{k}$ is $x$ followed by $k$ zeros; $f(n)=n$ is allowed and gives no padding.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71: Definition 17 (p. 71:16).
