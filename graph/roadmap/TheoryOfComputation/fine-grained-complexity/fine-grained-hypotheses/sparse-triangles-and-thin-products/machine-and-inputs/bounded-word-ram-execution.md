# Bounded execution of a restricted word-RAM program

Given a program, an initial position, a memory of $W$-bit words, and a budget $t\in\mathbb N$, bounded execution returns either no result or a pair consisting of a verdict and a final memory. With zero steps available it returns no result, even if the current instruction is accept or reject. With $t+1$ steps available, take one instruction step. If it gives a verdict, return that verdict and the current memory; otherwise continue from the next configuration with $t$ steps. Thus an explicit halt or a rejection past the end of the program costs one step.

## Depends on

- [One step of the restricted integer word RAM](restricted-word-ram-step.md)

## Proof depends on

None.

## Sources

- anthropics/formal-math, [`exec`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L27-L42).
- anthropics/formal-math, [`exec_zero, exec_succ`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/ThreeSumApsp/Machine/Steps.lean#L143-L151).
