# Finite voltmeter resistance loads a voltage divider

A voltmeter with finite input resistance does not just report the voltage across a divider: its input draws current and changes that voltage. The fractional loss is set by the meter resistance relative to the resistance seen looking back into the divider.

An ideal DC source holds the upper terminal at $E>0$ and the lower terminal at zero. An ohmic resistor $R_1>0$ joins the upper terminal to the midpoint, and $R_2>0$ joins the midpoint to ground. With no other load the midpoint voltage is $V_0=E R_2/(R_1+R_2)$. Connect a meter modeled as a finite resistor $R_m>0$ from the midpoint to ground. Let $R_t=R_1R_2/(R_1+R_2)$, the resistance seen from the midpoint with the ideal voltage source set to zero.

**Reading and loading error.** If $V_m$ is the measured midpoint voltage, then

$$
V_m=V_0\frac{R_m}{R_t+R_m},\qquad
\frac{V_0-V_m}{V_0}=\frac{R_t}{R_t+R_m}.
$$

To see this, write current balance at the midpoint: $(E-V_m)/R_1=V_m/R_2+V_m/R_m$. Collecting the terms in $V_m$ gives $V_m=E R_2R_m/(R_1R_2+R_1R_m+R_2R_m)$, the stated loaded-port formula. Positivity of the resistances and of $E$ makes the relative error well-defined and puts $V_m$ strictly between zero and $V_0$.

In Kuphaldt's example both divider resistors are $250$ megohms, the meter is $10$ megohms and the supply is $24$ volts. The unloaded midpoint is at $12$ volts, but the meter reads $12(10/135)=8/9$ volt. That is the actual voltage across the meter after connection, not a calibration fault.

## Expansion

Statement prerequisites:

- [Branch equations of a linear network](../../circuit-theory/modified-nodal-analysis/satisfies-branch-equations.md)
- [Voltage and current at a resistively loaded port](../../circuit-theory/kron-reduction-and-thevenin-norton-equivalents/one-port-resistive-load.md)

Proof prerequisites:

- [Branch equations of a linear network](../../circuit-theory/modified-nodal-analysis/satisfies-branch-equations.md)
- [Voltage and current at a resistively loaded port](../../circuit-theory/kron-reduction-and-thevenin-norton-equivalents/one-port-resistive-load.md)

## Sources

- Tony R. Kuphaldt, *Lessons in Electric Circuits*, vol. I, ch. 8, [Voltmeter Impact on Measured Circuit](https://www.allaboutcircuits.com/textbook/direct-current/chpt-8/voltmeter-impact-measured-circuit/), “Voltage Divider Circuit” and “Measured Voltage Divider.”
