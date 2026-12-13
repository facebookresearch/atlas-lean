# When a Wheatstone bridge balances

A null reading determines a resistance ratio without requiring the magnitude of the supply voltage.

Take an open-detector DC bridge with strictly positive real ohmic arms $A,B$ (left, top to bottom) and $C,D$ (right, top to bottom). Let the common real top-to-bottom excitation be $E\ne0$.

Nodes $0,1,2,3$ are ground, top rail, left midpoint and right midpoint. Branches $0,1,2,3$ are respectively the arms $A,B,C,D$, oriented from top to midpoint and midpoint to ground; branch $4$ is the ideal voltage source, oriented from top to ground. There is no detector, capacitor or inductor branch.

Let $v:\{0,1,2,3\}\to\mathbb R$ be the node potentials and $v_b,i:\{0,1,2,3,4\}\to\mathbb R$ the branch voltages and currents, with constant DC data. The ground potential is zero. Each branch voltage is its tail potential minus its head potential, the currents satisfy Kirchhoff's current law at every node with zero external nodal injection, the resistor branches obey Ohm's law with their respective resistances, and the source branch voltage is $E$.

With output measured left minus right, $v(2)-v(3)$, the detector reads zero if and only if

$$
BC=AD.
$$

This resistance equality holds if and only if

$$
\frac{A}{B}=\frac{C}{D}.
$$

If $B$ is unknown and the other three arms are known, a null therefore identifies $B=AD/C$.

## Sources

- Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8, [Bridge Circuits](https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/bridge-circuits/), the standard Wheatstone bridge and its null detector.
- Bryan Lizon and Joseph Wu, [*A Basic Guide to Bridge Measurements*](https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf), rev. A (March 2024), §1, figure 1-3, for the two resistive branches. The general ratio criterion is given by Kuphaldt and Kester.
- Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning* (Analog Devices, 1999), §2, figure 2.3.
