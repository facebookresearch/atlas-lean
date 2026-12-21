# Isolation probability for a specified affine candidate

Take $V$ of dimension at most $s$ in a length-$N$ word space over a field with finite-dimensional
symbols, where $N>0$, $0\le s\le t$, and the distance between distinct members is at least $d\le
N$. For $c$ in the translate $a+V$, the chance that $t$ iid uniform checks against $y$ leave
exactly $c$ is at least its all-draw agreement probability minus $\binom{t}{k}(1-d/N)^k$, with
$k=\max\{t-s,0\}+1$ (no truncation under $s\le t$). This is a lower bound even when its value is
negative.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §17.5, Exercise 17.4(2), eq. (17.20), p. 368, asks for isolation of a word within (δ−ε)N of the target. Here a single candidate in any translate has its exact agreement probability minus the part-(1) binomial bound, rather than the coarser expression in (17.20); no runtime or whole-list claim.
