# Wheatstone bridge and its oriented output voltage

A Wheatstone bridge compares the midpoints of two voltage dividers driven by the same source. The ordered pair of detector terminals matters: exchanging those terminals reverses the sign of the reading.

The circuit has four nodes, the bottom rail, the top rail and the midpoints $L$ and $M$, and five branches. Each branch carries a current from its first node to its second, and its voltage is the potential at its first node minus the potential at its second. The left leg runs from the top rail through resistor $A$ to midpoint $L$, then through $B$ to the bottom rail. The right leg runs through $C$, midpoint $M$, and $D$ in that order. An ideal DC voltage source of value $E\in\mathbb R$ runs from the top rail to the bottom rail. All four resistances are positive. The data are constant in time, and the potentials and currents satisfy: the bottom rail is at potential zero; at each node the currents leaving it and the currents entering it balance, with no external injection; each resistor's voltage is its resistance times its current; the source's voltage is $E$. There is no capacitor, no inductor and no detector branch, so no detector current couples the legs. Define the output as the potential at $L$ minus the potential at $M$.

Then the top rail is at potential $E$. The current in $A$ and in $B$ is $E/(A+B)$, and the current in $C$ and in $D$ is $E/(C+D)$. The midpoint potentials are the drops across the two bottom resistors, $B$ times its current at $L$ and $D$ times its current at $M$, that is, $EB/(A+B)$ at $L$ and $ED/(C+D)$ at $M$. The output is

$$
V_{\rm out}=E\left(\frac{B}{A+B}-\frac{D}{C+D}\right),
$$

and the reading with the terminals exchanged is $-V_{\rm out}$. If all four resistances are equal, both midpoints are at potential $E/2$ and the output is zero.

## Sources

- Bryan Lizon and Joseph Wu, [*A Basic Guide to Bridge Measurements*](https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf), rev. A (March 2024), §1, figures 1-2 and 1-3, for the progression from a single divider to two branches read differentially.
- Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning* (Analog Devices, 1999), §2, figure 2.3.
- Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8, [Bridge Circuits](https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/bridge-circuits/), the standard Wheatstone bridge and its null detector.
