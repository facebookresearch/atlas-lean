# Energy of damped and undamped oscillators

Take time $t$ in seconds and signed displacement $x(t)$ in metres from the spring's equilibrium in an inertial frame. For constant mass $m>0$ (kg) and stiffness $k>0$ (N/m), define the [mechanical energy](../harmonic-oscillators-equilibrium-and-spring-netw/oscillator-energy.md), in joules, by

$$
E(t)=\tfrac12 m x'(t)^2+\tfrac12 k x(t)^2.
$$

## Undamped motion: conservation

Let $I$ be an open interval and $x:I\to\mathbb R$ twice differentiable. **Assume** the undriven Hooke model $m x''(t)+kx(t)=0$ for every $t\in I$. Then $E'(t)=x'(t)(m x''(t)+kx(t))=0$. By the mean value theorem, $E(t_1)=E(t_2)$ for every $t_1,t_2\in I$. The initial position and velocity select the value of the energy, not whether it is constant. See the [pointwise derivative](../harmonic-oscillators-equilibrium-and-spring-netw/has-deriv-at-oscillator-energy.md) and the [all-time conservation statement](../harmonic-oscillators-equilibrium-and-spring-netw/oscillator-energy-const.md).

## Viscous damping: loss of mechanical energy

On the same interval, replace the model by $m x''(t)+c x'(t)+kx(t)=0$, where $c>0$ (kg/s). The same derivative calculation now gives

$$
E'(t)=-c x'(t)^2.
$$

The right side is power in watts. Energy cannot increase; its derivative is negative wherever the velocity is nonzero, but vanishes at a turning point. For a smooth solution on all of time this is the [energy-dissipation statement](../forced-damped-oscillator-and-resonance/energy-dissipation.md) of the mass–spring–damper. The damped results listed below use energy per unit mass, $E/m$, with $2\gamma=c/m$ and $\omega_0^2=k/m$; multiplying their derivative identity by $m$ restores watts. No assumption of weak damping or periodic motion is needed.

These are consequences of two different force models, not evidence that either one fits a measured spring. A displacement record can test a model over the measured interval; a plot of nearly constant energy does not prove conservation. [FLAP, *Energy, damping and resonance in harmonic motion*](https://www.physics.brocku.ca/PPLATO/h-flap/phys5_2.html), §2.4, Eq. (11), defines the total energy, and Eqs. (20a–b) give its constant value on $x=A\cos(\omega t+\phi)$; §3.2, Eq. (23), gives the instantaneous damping power, writing $b$ for $c$. Its §3.3, Eq. (24), uses a light-damping average instead, with $\gamma=b/m$, twice the $\gamma$ of the results listed below.

## Damped oscillator results

- [Rate of change of the damped-oscillator energy](damped-oscillator-energy-has-deriv-at.md)
- [For γ ≥ 0, the damped-oscillator energy is nonincreasing](damped-oscillator-energy-antitone.md)

## Undamped oscillator results

- [At a time where x'' = −ω₀² x, the oscillator energy is stationary](oscillator-energy-has-deriv-at.md)
- [The undamped-oscillator energy is conserved](oscillator-energy-const.md)
- [The energy of A cos(ω₀ t) is ω₀² A² / 2](oscillator-energy-harmonic.md)

## Nonlinear oscillator: the pendulum

- [Energy levels of the pendulum on the cylinder](energy-levels-of-the-pendulum-on-the-cylinder/README.md)
