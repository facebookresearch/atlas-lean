# Finite traces of a one-counter net process

A one-counter net has a finite set $Q$ of control states, a finite action alphabet $S$, and rules $(p,a,e,q)$ with $p,q\in Q$, $a\in S$ and $e\in\{-1,0,1\}$. A process is a configuration $(p,m)$ with $m\in\mathbb N$. The rule gives a step from $(p,m)$ to $(q,m+e)$ labeled $a$ exactly when $m+e\ge 0$. There are no rules enabled only at zero.

The *finite trace set* $T_N(p,m)$ of a process in a net $N$ consists of the words $a_1\cdots a_k\in S^*$ labeling paths of $k$ steps from $(p,m)$. The path may end in **any** configuration. The empty path contributes the empty word, and every step contributes its label; no silent labels are erased.

## Depends on

- [One-counter automata and one-counter nets](../../extended-finite-automata/regular-separability-of-one-counter-automata/one-counter-automata-and-one-counter-nets.md)
- [Traces from an initial set in a labeled transition system](../../../../ComputerScience/program-logics-and-verification/refinement/traces-from.md)

## Proof depends on

None.

## Sources

- P. Hofman, R. Mayr and P. Totzke, [“Decidability of weak simulation on one-counter nets”](https://doi.org/10.1109/LICS.2013.26), LICS 2013, pp. 203–212; [extended version](https://arxiv.org/abs/1304.4104v2), §2, Definition 1, and the opening of §7.
- P. Hofman and P. Totzke, [“Trace inclusion for one-counter nets revisited”](https://doi.org/10.1016/j.tcs.2017.05.009), *Theoretical Computer Science* 735 (2018), 50–63; [authors’ version](https://arxiv.org/abs/1404.5157v2), §2, Definitions 1–2.
