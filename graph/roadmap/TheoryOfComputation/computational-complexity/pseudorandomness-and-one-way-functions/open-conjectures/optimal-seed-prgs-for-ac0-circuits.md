# Optimal-Seed Pseudorandom Generators for AC0 Circuits

For each fixed depth $d$, is there an explicit pseudorandom generator that $\varepsilon$-fools every depth-$d$ circuit of size $s$ with seed length $O(\log(s/\varepsilon))$? Known explicit generators for constant-depth circuits use seed length polylogarithmic in $s/\varepsilon$, with an exponent that grows with $d$.

Circuits here have $n$ input variables, unbounded fan-in AND and OR gates, and negations applied only to input variables; the size $s$ counts the AND and OR gates, and the depth $d$ is the largest number of AND and OR gates on a path from an input to the output. A function $G : \{0,1\}^{\ell} \to \{0,1\}^n$ $\varepsilon$-fools a set $\mathcal{F}$ of Boolean functions on $\{0,1\}^n$ when

$$\bigl|\Pr[f(G(U_\ell)) = 1] - \Pr[f(U_n) = 1]\bigr| \le \varepsilon$$

holds for every $f \in \mathcal{F}$, where $U_r$ is uniform on $\{0,1\}^r$; the number $\ell$ is the seed length.

**Question.** For every integer $d \ge 2$, is there a constant $c_d$ and generators $G_{n,s,b} : \{0,1\}^{\ell} \to \{0,1\}^n$, one for all integers $1 \le n \le s$ and $b \ge 1$, with error $\varepsilon = 2^{-b}$ and seed length $\ell \le \lceil c_d (\log_2 s + b) \rceil$, such that $G_{n,s,b}$ $\varepsilon$-fools all depth-$d$ circuits of size at most $s$ on $n$ inputs, and an algorithm that, given $n$, $s$, $b$ in binary and a seed, outputs $G_{n,s,b}(\text{seed})$ in time polynomial in $s \cdot 2^{b}$?

Depth $d = 2$ (DNF and CNF formulas) is included, the integer accuracy parameter $b$ gives the error a finite description and covers every $\varepsilon \le 1/2$ up to a factor of $2$, and the requirement is uniform in $b$: generators that reach seed $O(\log s)$ only for constant $\varepsilon$ do not answer the question. The constant $c_d$ may depend on $d$ but not on $n$, $s$ or $\varepsilon$.

## Depends on

- [The class $\mathsf{AC}^0$](../../../complexity-classes/time-and-space-complexity-classes/ac0.md)
- [Pseudorandom generators against circuits](../derandomization/pseudorandom-generators-against-circuits.md)

## Proof depends on

- [Håstad's switching lemma](../../../circuit-complexity/lower-bounds-for-restricted-circuits/lower-bounds-for-ac0-circuits/hastad-s-switching-lemma.md)
- [Nisan–Wigderson generator](../derandomization/nisanwigderson-generator.md)

## What would settle it

A positive answer is, for every fixed $d$, an explicit generator family with seed length $\lceil c_d (\log_2 s + b) \rceil$ meeting the fooling and running-time requirements above. A negative answer is a depth $d$ for which no generator computable in time polynomial in $s \cdot 2^{b}$ achieves seed length $O(\log s + b)$. Improvements that lower the exponent of $\log(s/\varepsilon)$ but keep it above one, or that treat only depth $2$, are progress but do not settle it.

## Status

As of 2026-12-12, the cited sources pose the construction of optimal-seed generators for constant-depth circuits as open in the versions cited; this page does not certify its present status. Nisan's generator, built from the hardness of parity for constant-depth circuits, fools them with polylogarithmic seed length, and later work surveyed by Hatami and Hoza lowers the exponent but keeps it dependent on $d$.

## Sources

- N. Nisan, "Pseudorandom bits for constant depth circuits", *Combinatorica* 11(1), 1991, doi:10.1007/BF01375474.
- P. Hatami and W. Hoza, "Paradigms for unconditional pseudorandom generators", *Foundations and Trends in Theoretical Computer Science*, 2024, doi:10.1561/0400000109.
