# Stationary moves can be removed without changing whether a machine has finite order

Let $T$ be a reversible classical machine with finite nonempty alphabet $\Sigma$ and state set $Q$. Write its step as a state-symbol permutation $P$ followed by displacement $v(r)$ in the updated state $r$. For each $r\in Q$ with $v(r)=0$, adjoin a fresh state $r^*$, distinct from every state of $Q$ and every other newly adjoined state. On inputs in $\Sigma\times Q$, use $P$ but replace each zero-displacement output state $r$ by $r^*$. On input $(a,r^*)$, leave $a$ unchanged and output state $r$. In the subsequent displacement step, move right in $r^*$, left in its corresponding $r$, and use $v$ in all other states. The resulting machine is reversible, moves by $-1$ or $1$ at every step, and has a positive iterate equal to the identity on its entire configuration space if and only if $T$ does.

## Depends on

- [A reversible classical machine is a state-symbol permutation followed by a shift](classical-reversible-machine-factorization.md)

## Proof depends on

None.

## Sources

- Sebastián Barbieri, Jarkko Kari and Ville Salo, "The group of reversible Turing machines: subgroups, generators, and computability", Forum of Mathematics, Sigma 13 (2025), e176, doi:10.1017/fms.2025.10118, Section 4.2, proof of Theorem 1.2, p. 31.
