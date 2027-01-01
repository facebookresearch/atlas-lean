# Extremal spin projections of a single-gimbal rotor

Fix a rotor $i$ in a cluster of $m\ge 3$ single-gimbal control moment gyroscopes with common rotor momentum magnitude $h_0>0$. Its unit spin axis $\hat h_i(\varphi)$ rotates in the plane perpendicular to the fixed unit gimbal axis $g_i$. For a unit vector $u\in\mathbb R^3$ let $p_i(u)=\sqrt{1-(u^\top g_i)^2}$. Over all gimbal angles modulo $2\pi$,

$$
\max_{\varphi\in\mathbb R}\left|u^\top\hat h_i(\varphi)\right|=p_i(u).
$$

Both signed projections $+p_i(u)$ and $-p_i(u)$ are attained. If $u=\pm g_i$, they coincide at zero and every angle attains them.

## Depends on

- [Projection deficit of a CMG cluster](cmg-projection-deficit.md)
- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)

## Proof depends on

- [Deficit in the squared projection of a rotor](squared-projection-deficit-of-a-rotor.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [A phase chosen in one turn](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-argument-of-a-complex-number/a-phase-chosen-in-one-turn.md)
- [Complex exponential in real coordinates](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)

## Expansion

Check the projection bound and construct an angle for each sign when $p_i(u)>0$. Check all angles separately when the direction is axial.

## Sources

The extrema are derived here using the single-gimbal rotation convention.
