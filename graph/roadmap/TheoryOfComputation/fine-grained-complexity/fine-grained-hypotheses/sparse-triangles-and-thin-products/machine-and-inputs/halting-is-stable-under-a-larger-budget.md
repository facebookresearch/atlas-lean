# A larger step budget preserves a halted run

Fix a restricted word-RAM program, a word width, an initial instruction position and an initial memory. If execution with budget $t\in\mathbb N$ returns a verdict $v$ and final memory $m$, execution from the same configuration with any budget $t'\ge t$ returns the same pair $(v,m)$.

## Depends on

- [Bounded execution of a restricted word-RAM program](bounded-word-ram-execution.md)

## Proof depends on

None.

## Proof sketch

The source proves this by induction on $t$. Zero budget cannot give a verdict. For positive budget, a halting first step returns immediately with either budget; a continuing step reduces both budgets by one.

## Sources

- anthropics/formal-math, [`exec_mono`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/Machine/Steps.lean#L173-L184).
- [Verification of this project tree](https://github.com/anthropics/formal-math/actions/runs/37411656515/job/112101231128).
