# Ranked tree terms and their ports

Let $\Sigma$ be a finite ranked alphabet. For $n\ge 0$, an $n$-ary term over $\Sigma$ is a finite ordered tree over $\Sigma\cup\{*\}$ in which the fresh nullary letter $*$ occurs exactly $n$ times. These occurrences are the *ports*, numbered from left to right. A term of arity zero is an ordinary tree over $\Sigma$; the tree consisting just of $*$ is a unary term.

For an $n$-ary term $t$ and terms $u_1,\ldots,u_n$, write $t(u_1,\ldots,u_n)$ for the term obtained by replacing port $i$ with $u_i$. Each argument is used exactly once, in order. The arity of the result is the sum of the arities of the arguments.

## Depends on

- [Ranked alphabets and their finite trees](../bottom-up-finite-tree-automata.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), §2, “Trees and terms.”
