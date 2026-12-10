# Voltage-to-speed transfer of an armature-controlled motor

The armature voltage and shaft speed of a rigid motor are linked by a second-order transfer function.

## Model

Let $R,L,J>0$, $b\geq0$ and $K>0$ be constant. Model a rigid rotor with viscous drag, no external load torque and a constant magnetic field. In coherent SI units assume the same $K$ for torque per ampere and back electromotive force per unit angular speed. For armature voltage $u$, current $i$ and shaft angular speed $\omega$, the model is

$$
L\dot i+Ri+K\omega=u,\qquad J\dot\omega+b\omega=Ki.
$$

For the geared stage take $\omega=\omega_m$, the **motor-shaft** speed, with $J=J_m+J_L/G^2$ and $b=b_m+b_L/G^2$ referred to that shaft. The load speed is $\omega_m/G$, not the output of the same transfer function with $J$ and $b$ referred to the load.

With zero initial current and speed, its voltage-to-**speed** transfer function is the rational function

$$
P(s)=\frac{K}{(Js+b)(Ls+R)+K^2}.
$$

That is, $\Omega(s)=P(s)U(s)$ where the one-sided transforms and derivative rules apply and the denominator is nonzero. This formulation does not require dividing by the input transform. Position is a different output and, for zero initial position, has an additional integrator.

**Derivation.** In the transformed rotor equation, $(Js+b)\Omega=KI$. Substitute it into $K(Ls+R)I+K^2\Omega=KU$. The positive sign of $K^2$ comes from a back voltage opposing the applied voltage, not from an added viscous drag term.

## Depends on

- [Geared stage model](benchtop-positioning-stage-model.md)
- [Inertia referred to either shaft](reflected-inertia-through-a-rigid-gear.md). Viscous drag is referred to that coordinate by the same squared speed ratio.
- [Armature voltage equation](../../electromagnetism-and-circuits/circuit-theory/energy-balance-of-a-dc-motor/motor-inductor-law-iff.md)
- [One-sided Laplace transform](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace.md)

## Proof depends on

- [Geared stage model](benchtop-positioning-stage-model.md), for the rotor and armature balances.
- [Laplace transform of a derivative](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md), applied to current and speed with zero initial values.

## Sources

- University of Michigan and Carnegie Mellon University, *Control Tutorials for MATLAB and Simulink*, [DC Motor Speed: System Modeling](https://ctms.engin.umich.edu/CTMS/index.php?example=MotorSpeed&section=SystemModeling), “System equations” and “Transfer Function,” equations (3)–(7).
