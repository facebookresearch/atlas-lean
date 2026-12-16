# When a Wheatstone bridge balances

Consider a DC bridge with four nodes, ground $0$, top rail $1$, left midpoint $2$ and right midpoint $3$, and five branches, each oriented from a tail node to a head node: arm $0$ from $1$ to $2$ with resistance $A$, arm $1$ from $2$ to $0$ with resistance $B$, arm $2$ from $1$ to $3$ with resistance $C$, arm $3$ from $3$ to $0$ with resistance $D$, and branch $4$, an ideal voltage source, from $1$ to $0$; there is no detector branch. Let $A, B, C, D > 0$ and $E \ne 0$ be real numbers. Suppose real node potentials $v_0, \dots, v_3$, branch voltages $v^b_0, \dots, v^b_4$ and branch currents $i_0, \dots, i_4$ satisfy: $v_0 = 0$; $v^b_e$ is the potential of the tail of branch $e$ minus that of its head; at every node, the currents of the branches with that node as tail sum to the currents of the branches with it as head; $v^b_e = R_e i_e$ for the arms $e = 0, 1, 2, 3$, where $(R_0, R_1, R_2, R_3) = (A, B, C, D)$; and $v^b_4 = E$. Then $v_2 - v_3 = 0$ if and only if $BC = AD$; moreover, $BC = AD$ if and only if $A/B = C/D$; and $v_2 - v_3 = 0$ implies $B = AD/C$.

## Sources

- Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8, [Bridge Circuits](https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/bridge-circuits/), the standard Wheatstone bridge and its null detector.
- Bryan Lizon and Joseph Wu, [*A Basic Guide to Bridge Measurements*](https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf), rev. A (March 2024), §1, figure 1-3, for the two resistive branches. The general ratio criterion is given by Kuphaldt and Kester.
- Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning* (Analog Devices, 1999), §2, figure 2.3.
