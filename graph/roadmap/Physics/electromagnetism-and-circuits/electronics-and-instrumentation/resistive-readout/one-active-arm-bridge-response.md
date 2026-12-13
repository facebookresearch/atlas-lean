# Exact response and local slope of a one-active-arm bridge

For nonzero excitation $E$, a bridge with one variable resistor has a linear response only to first order about balance, and the slope depends both on which arm varies and on which detector terminal is taken as positive.

Use a constant ideal DC excitation $E\in\mathbb R$ from top to bottom and an open-circuit detector reading the left midpoint minus the right. Let three arms have resistance $R>0$. Only the lower left arm changes, from $R$ to $R+d$, where $d>-R$ is a change in resistance, not a strain.

Nodes $0,1,2,3$ are ground, top, left midpoint and right midpoint. Branches $0,1,2,3$ are respectively the upper-left, lower-left, upper-right and lower-right arms, oriented from top to midpoint and midpoint to ground. Branch $4$ is the ideal voltage source, oriented from top to ground. Let the node potentials, branch voltages and branch currents be families indexed by real $d$ whose constant DC values satisfy the grounded branch equations for every $d>-R$, with zero external nodal injections and no capacitor, inductor or detector branch.

Write $v(d)$ for the output. Then

$$
v(d)=E\frac{d}{4R+2d},\qquad v(0)=0,\qquad v'(0)=\frac{E}{4R}.
$$

The right midpoint remains at $E/2$. The left is at $E(R+d)/(2R+d)$. Subtracting yields the exact expression with a positive denominator. For $d\ne0$, the difference quotient $[v(d)-v(0)]/d$ is $E/(4R+2d)$; its limit gives the local slope. For $E\ne0$, $Ed/(4R)$ is the tangent approximation, not the exact bridge law. For $E=0$, both the response and its tangent vanish for every admissible $d$. For positive $E$ and positive $d$ the tangent overestimates the output.

As a numerical check, $E=10$ volts, $R=100$ ohms and $d=0.1$ ohm give about $2.49875$ millivolts, versus $2.5$ millivolts from the tangent. Interchanging the detector leads negates both readings.

## Sources

- Bryan Lizon and Joseph Wu, [*A Basic Guide to Bridge Measurements*](https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf), rev. A (March 2024), §2.1.1, figure 2-1 and equations (3)–(4). The active lower arm is drawn on the right there; mirroring both the legs and the detector polarity gives the convention here.
- Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning* (Analog Devices, 1999), §2, figure 2.4(A) and the worked single-element example on pp. 2.4–2.5.
