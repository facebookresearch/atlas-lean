# Ideal incompressible Pitot-static speed

Two pressure readings determine a speed, not a velocity direction. In a steady, inviscid flow of constant density, a Pitot-static measurement compares the stream's static pressure with the pressure where the same stream is brought to rest.

Let the density be $\rho>0$, the undisturbed speed be $V\ge 0$, and the static reading be $p$. Suppose Bernoulli head is conserved along the approach streamline, the stagnation pressure $p_0$ is its limiting pressure as the speed goes to zero, and the gravitational potential is the same at the reference and stagnation points. Both pressure readings use the same reference. Then

$$
p_0-p=\tfrac12\rho V^2,\qquad V=\sqrt{\frac{2(p_0-p)}{\rho}}.
$$

The first equality follows by comparing Bernoulli head at the two points (taking the limit at stagnation). The nonnegative square root gives the unique speed, including zero at equal pressures. A negative measured difference is inconsistent with these ideal hypotheses; taking an absolute value does not repair the measurement. Unequal elevations require a potential correction, and an appreciable change of density calls for a compressible model.

## Expansion

Statement prerequisites:

- [Bernoulli head along a streamline](bernoulli-along-streamline.md)

Proof prerequisites:

- [Bernoulli head along a streamline](bernoulli-along-streamline.md)

## Sources

- MIT OpenCourseWare, *Unified Engineering*, [Fluids Lab 1 lecture notes](https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/122da0ffdc4a15d958685358dde118f3_sp7_notes.pdf), “Bernoulli Equation,” “Pitot-Static Tube” and “Airspeed Measurement.”
