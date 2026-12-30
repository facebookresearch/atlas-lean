# Repeated visits after an almost-sure return

Let $(Y_n)_{n\ge 0}$ be a time-homogeneous discrete-time Markov chain on a countable set $I$
with the discrete $\sigma$-algebra. Write $\mathbb P_i$ for its law starting at $i\in I$.
If $\mathbb P_i(\exists n\ge 1 : Y_n=i)=1$, then

$$\mathbb P_i(\{n\ge 1:Y_n=i\}\text{ is infinite})=1.$$

## Depends on

- [Markov chain path measure](../../../construction-of-markov-chains/markov-chain-path-measure.md): the law starting at a given state.
- [Return paths](../../../foster-lyapunov-criteria/return-paths.md): the positive-time return event.

## Proof depends on

- [Markov property in set-integral form](../../../markov-and-strong-markov-properties/markov-set-integral-shift.md): the law of the future on events determined by a finite history.

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §1.5, definition of recurrence and Theorem 1.5.3(i).
