# Acceptance of a given input by a Turing machine is undecidable

Let $A_{\rm TM}$ be the language of encoded pairs $\langle M,w\rangle$ where $M$ is a Turing machine and $M$ reaches its accept state on input $w$. No Turing machine halts on every input and decides membership in $A_{\rm TM}$. Both a rejecting computation and a computation that runs forever fail to accept.

## Proof idea

In Sipser's diagonal argument, a supposed decider for $A_{\rm TM}$ is used to construct a machine $D$ that, on a machine description $\langle M\rangle$, returns the opposite of the decider's answer about $M$ on $\langle M\rangle$. On $\langle D\rangle$, this forces $D$ to accept exactly when it does not accept.

## Depends on

- [The single-tape Turing machine for computation histories](computation-history-machine.md)
- [Accepting computation histories and legal steps](accepting-computation-history.md)

## Proof depends on

None.

## Sources

- M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage, 2013, §4.2, Theorem 4.11 and its proof under “An Undecidable Language.”
