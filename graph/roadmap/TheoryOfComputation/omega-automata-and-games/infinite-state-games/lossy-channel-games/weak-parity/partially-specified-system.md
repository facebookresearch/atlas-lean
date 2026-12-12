# Partially specified lossy channel systems

A partially specified lossy channel system consists of two finite-state processes $A_0,A_1$, a finite set $C$ of unbounded FIFO channels, a finite message alphabet $M$, disjoint finite action alphabets $\Sigma_0,\Sigma_1$, and a set of controllable labels $\Sigma_\exists\subseteq\Sigma_0$. Only process $0$ has choices left to the controller.

For $p\in\{0,1\}$, process $A_p$ has a finite set $Q_p$ of locations, an initial location $q_p^0$, and finitely many rules $(q,a,g,u,q')$ with $q,q'\in Q_p$ and $a\in\Sigma_p$. For each channel, $g$ specifies either no test, an emptiness test, or a test for a specified first letter; $u$ specifies either no change, a send of one specified message, or a receive of one specified message.

A configuration is $(q_0,q_1,w)$, where $q_p\in Q_p$ and $w:C\to M^*$ gives the channel words. Initially both processes are at their initial locations and every channel is empty.

## Depends on

- [Lossy channel systems](../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/lossy-channel-systems.md)

## Proof depends on

None.

## Sources

- R. Dimitrova and B. Finkbeiner, [“Lossy Channel Games under Incomplete Information”](https://eprints.whiterose.ac.uk/id/eprint/156438/7/sr13.pdf), *EPTCS* 112 (2013), Definition 1, p. 44, and configurations, p. 45.
