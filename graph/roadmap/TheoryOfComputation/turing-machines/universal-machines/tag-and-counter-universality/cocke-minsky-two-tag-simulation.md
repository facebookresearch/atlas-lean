# Cocke–Minsky 2-tag universality and deletion-number optimality

Every deterministic single-tape Turing machine is simulated by a Post tag system with deletion number $d = 2$ (Cocke–Minsky 1964), whereas every tag system with deletion number $d = 1$ has a decidable halting problem, making $d = 2$ strictly minimal for universality.

Recall that a *Post $d$-tag system* ($d \ge 1$) over a finite alphabet $\Gamma$ assigns an appendant word $\alpha(a) \in \Gamma^*$ to each non-halting symbol $a \in \Gamma \setminus H$ (where $H \subseteq \Gamma$ is the set of halting symbols) and updates any word $w = w_0 w_1 \cdots w_{r-1}$ with $r \ge d$ and $w_0 \notin H$ by deleting the prefix $w_0 \cdots w_{d-1}$ of length $d$ and appending $\alpha(w_0)$ at the right end, halting when $|w| < d$ or $w_0 \in H$.

**Theorem (Minsky; Cocke–Minsky; Wang).**

1. *Universality at $d = 2$ (Cocke–Minsky 1964):* For every deterministic single-tape Turing machine $M$ with $m$ states over a binary alphabet $\{0, 1\}$, there exists an explicit $2$-tag system $T_M$ (deletion number $d = 2$) and computable configuration encoding such that $T_M$ halts on the encoding of an input tape $x$ if and only if $M$ halts on $x$ (encoding the left and right tape halves as integers $T_L, T_R$ in unary symbol-count multiplicities of length $\Theta(2^{|x|})$).
2. *Decidability at $d = 1$ (Wang 1963):* Every $1$-tag system (deletion number $d = 1$) acts as a deterministic context-free / DOL rewriting system whose halting problem (whether the word ever empties or reaches a leading halting symbol in $H$) is decidable. Consequently, deletion number $d = 2$ is strictly minimal for Turing-universal Post tag systems.

**Proof sketch.** For (1), Cocke and Minsky first convert a single-tape Turing machine into a $2$-tape binary-counter / unary-encoded machine whose tape halves are updated by doubling, halving, and testing parity; a $2$-tag system halves a unary block $a^{2k}$ in a single pass by alternating symbols (deleting every second letter) and doubles a block by appending two letters per read symbol, switching states according to the parity remainder. For (2), when $d = 1$, each symbol $a$ evolves independently into the sequence of words $\alpha^k(a)$ obtained by iterating the homomorphism $\alpha$ (with halting symbols $h \in H$ kept fixed). The computation empties if and only if every symbol of the initial word $w$ is *mortal* ($\alpha^k(a) = \varepsilon$ for some $k \le |\Gamma|$), and it halts on a halting symbol if and only if some symbol of $w$ generates a halting symbol in $\alpha^k(w)$ for some $k \le |\Gamma|$; both conditions are decidable by finite reachability in the symbol dependency graph on $\Gamma$.

## Depends on

- [Tag systems and cyclic tag systems](../../../equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)
- [Tag systems emulate Turing machines](../../../equivalence-of-models/tag-systems/tag-systems-emulate-turing-machines.md)
- [Halting of a single-tape machine](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [Tag systems emulate Turing machines](../../../equivalence-of-models/tag-systems/tag-systems-emulate-turing-machines.md)
- [Halting is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- J. Cocke and M. Minsky, "Universality of tag systems with $P = 2$", *Journal of the ACM* 11(1):15–20, 1964, [doi:10.1145/321203.321206](https://doi.org/10.1145/321203.321206) (Theorem: $2$-tag systems simulate arbitrary Turing machines).
- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics* 74(3):437–455, 1961, [doi:10.2307/1970290](https://doi.org/10.2307/1970290) (Section 2: universality of tag systems).
- H. Wang, "Tag systems and lag systems", *Mathematische Annalen* 152(1):65–74, 1963, [doi:10.1007/BF01343730](https://doi.org/10.1007/BF01343730) (Section 2: decidability of $1$-tag systems).
