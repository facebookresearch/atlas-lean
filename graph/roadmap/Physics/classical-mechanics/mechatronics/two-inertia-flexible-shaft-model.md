# Two-inertia flexible-shaft model of the stage

This variant of the [benchtop stage](benchtop-positioning-stage-model.md) replaces its rigid transmission by a compliant shaft at unit gear ratio. The motor and load are two rigid rotors joined by a massless torsional spring and damper, with both angles measured in one physical shaft coordinate.

## Setting

The educational benchtop positioning stage has a DC motor that drives the load (coupling hub, lead screw and carriage, lumped as one rotor) through a compliant shaft or coupling. There is no gearbox, which corresponds to gear ratio $G=1$. Both rotor angles are therefore measured about the same shaft axis, in the same units, with no scaling between motor side and load side.

## Sign conventions

- **Angles.** $\theta_m(t)$ is the motor rotor angle and $\theta_l(t)$ is the load rotor angle, in radians. Both are positive in the same rotational direction about the shaft axis, and both are zero at a reference configuration in which the shaft is untwisted.
- **Speeds.** $\omega_m=\dot\theta_m$ and $\omega_l=\dot\theta_l$, in rad/s.
- **Twist.** The shaft twist is $\varphi=\theta_m-\theta_l$. It is positive when the motor end leads the load end.
- **Motor input torque.** $T_m(t)$ is the electromagnetic torque applied to the motor rotor. A positive value contributes torque in the positive direction; the net torque determines acceleration. It is the control input.
- **Load torque.** $T_L(t)$ is the external torque on the load rotor from friction, process forces or other disturbances. A positive value *opposes* positive load motion, so it acts on the load rotor in the negative direction.
- **Shaft torque.** $T_s(t)$ is the internal torque transmitted by the shaft. A positive value acts on the load rotor in the positive direction. By action and reaction, it acts on the motor rotor in the negative direction.

These three torques are distinct quantities. $T_m$ is a prescribed input, $T_L$ is a prescribed external torque, and $T_s$ is determined by the state through the constitutive law below.

## Definition

Fix the following parameters:

- motor inertia $J_m>0$;
- load inertia $J_l>0$;
- torsional stiffness $k>0$;
- internal torsional damping coefficient $c\ge 0$.

Let $T_m,T_L:[0,\infty)\to\mathbb{R}$ be piecewise continuous. The **two-inertia flexible-shaft model** is the system of equations for $t\ge 0$ consisting of a shaft constitutive law and two rotor balances.

The shaft constitutive law (Kelvin–Voigt spring and damper) is

$$
T_s=k\,(\theta_m-\theta_l)+c\,(\omega_m-\omega_l).
$$

The motor rotor balance and the load rotor balance are

$$
J_m\,\dot\omega_m=T_m-T_s,\qquad J_l\,\dot\omega_l=T_s-T_L.
$$

The initial data are $\theta_m(0),\ \omega_m(0),\ \theta_l(0),\ \omega_l(0)\in\mathbb{R}$. The case $c=0$ is the **undamped** two-inertia model.

### State-space form

Take the state $x=(\theta_m,\omega_m,\theta_l,\omega_l)^{\mathsf T}\in\mathbb{R}^4$ and the input $u=(T_m,T_L)^{\mathsf T}$. Then $\dot x=Ax+Bu$, with

$$
A=\begin{pmatrix}
0 & 1 & 0 & 0\\
-\dfrac{k}{J_m} & -\dfrac{c}{J_m} & \dfrac{k}{J_m} & \dfrac{c}{J_m}\\
0 & 0 & 0 & 1\\
\dfrac{k}{J_l} & \dfrac{c}{J_l} & -\dfrac{k}{J_l} & -\dfrac{c}{J_l}
\end{pmatrix},\qquad
B=\begin{pmatrix}
0 & 0\\
\dfrac{1}{J_m} & 0\\
0 & 0\\
0 & -\dfrac{1}{J_l}
\end{pmatrix}.
$$

The denominators are the two positive inertias. Interpret the differential balances between input discontinuities, keeping angles and speeds continuous across a jump. The damper reacts to **relative** speed, not either shaft’s absolute speed.

## Depends on

None. The constitutive law and both balances are specified above.

## Proof depends on

None.

## Sources

- G. Shahgholian, [“Modeling and Simulation of a Two-Mass Resonant System with Speed Controller”](https://ijiee.org/index.php/ijiee/article/download/723/705/1427), *International Journal of Information and Electronics Engineering* 3 (2013), §II. The frame-referenced viscous losses are set to zero; the internal shaft damper is retained.
