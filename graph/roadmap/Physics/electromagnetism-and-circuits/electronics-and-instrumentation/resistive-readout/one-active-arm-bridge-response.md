# Exact response and local slope of a one-active-arm bridge

Use a constant ideal DC excitation $E\in\mathbb R$ from top to bottom and an open-circuit detector reading the left midpoint minus the right. Let three arms have resistance $R>0$. Only the lower left arm changes, from $R$ to $R+d$, where $d>-R$ is a change in resistance, not a strain.

Nodes $0,1,2,3$ are ground, top, left midpoint and right midpoint. Branches $0,1,2,3$ are respectively the upper-left, lower-left, upper-right and lower-right arms, oriented from top to midpoint and midpoint to ground. Branch $4$ is the ideal voltage source, oriented from top to ground. Let the node potentials, branch voltages and branch currents be families indexed by real $d$ whose constant DC values satisfy the grounded branch equations for every $d>-R$, with zero external nodal injections and no capacitor, inductor or detector branch.

Write $v(d)$ for the left midpoint potential minus the right. For every $d>-R$, both $2R+d$ and $4R+2d$ are positive, the right midpoint is at $E/2$, the left is at $E(R+d)/(2R+d)$, and

$$
v(d)=E\frac{d}{4R+2d}.
$$

At balance,

$$
v(0)=0,\qquad v'(0)=\frac{E}{4R}.
$$

For nonzero $d>-R$, the difference quotient $[v(d)-v(0)]/d$ is $E/(4R+2d)$, and

$$
\lim_{\substack{d\to0\\d\ne0}}\frac{v(d)-v(0)}{d}=\frac{E}{4R}.
$$

The tangent approximation is $Ed/(4R)$, with

$$
\lim_{\substack{d\to0\\d\ne0}}\frac{v(d)-Ed/(4R)}{d}=0.
$$

For positive $E$ and positive $d$, the tangent strictly overestimates the output:

$$
v(d)<\frac{Ed}{4R}.
$$

Interchanging the detector leads gives the right-minus-left reading $v_{\rm rev}(d)$. For every $d>-R$,

$$
v_{\rm rev}(d)=-v(d),\qquad v_{\rm rev}'(0)=-\frac{E}{4R}.
$$

## Sources

- Bryan Lizon and Joseph Wu, [*A Basic Guide to Bridge Measurements*](https://www.ti.com/lit/an/sbaa532a/sbaa532a.pdf), rev. A (March 2024), §2.1.1, figure 2-1 and equations (3)–(4). The active lower arm is drawn on the right there; mirroring both the legs and the detector polarity gives the convention here.
- Walt Kester (ed.), *Practical Design Techniques for Sensor Signal Conditioning* (Analog Devices, 1999), §2, figure 2.4(A) and the worked single-element example on pp. 2.4–2.5.
