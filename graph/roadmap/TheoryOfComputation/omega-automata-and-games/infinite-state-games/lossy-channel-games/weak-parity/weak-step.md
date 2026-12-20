# Weak steps of a partially specified channel system

Fix a partially specified lossy channel system. In a strong step labeled $a\in\Sigma_p$, process $p$ takes a rule with that label from its current location to the rule's target; the other process keeps its location. All channel guards must hold before the step. A send of $m$ appends $m$ to the word, a receive of $m$ requires first letter $m$ and removes it, and a no-change operation keeps the word.

Write $v\preceq w$ if, in every channel, the word in $v$ can be obtained from the word in $w$ by deleting zero or more letters without reordering the rest. There is a *weak* step labeled $a$ from $(q_0,q_1,w)$ to $(q'_0,q'_1,w')$ precisely when there are channel valuations $u,v$ with $u\preceq w$ and $w'\preceq v$ such that there is a strong step with that same label from $(q_0,q_1,u)$ to $(q'_0,q'_1,v)$. Losses may thus occur on either side of the rule, including before its guards are tested.

## Depends on

- [Partially specified lossy channel systems](partially-specified-system.md)

## Proof depends on

None.

## Sources

- R. Dimitrova and B. Finkbeiner, [“Lossy Channel Games under Incomplete Information”](https://eprints.whiterose.ac.uk/id/eprint/156438/7/sr13.pdf), *EPTCS* 112 (2013), §2, p. 45, strong and weak labeled transition relations before Definition 2.
