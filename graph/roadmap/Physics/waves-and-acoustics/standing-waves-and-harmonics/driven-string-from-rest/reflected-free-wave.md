# Free wave on the smooth pieces of the reflected correction

Let $X(x)=\cos x+B\sin x-1$ with $B=(1-\cos 1)/\sin 1$. Let $F$ be the odd $2$-periodic extension of $-X$ from $[0,1]$. On the unit string the reflected wave

$$
w(x,t)=\tfrac12\bigl(F(x+t)+F(x-t)\bigr),\qquad 0\le x\le 1,\quad t\ge 0,
$$

has fixed ends and the following initial data:

$$
w(0,t)=w(1,t)=0\quad(t\ge 0),\qquad
w(x,0)=-X(x),\quad w_t(x,0)=0\quad(0\le x\le 1).
$$

The initial derivative is from the right. For $0<x<1$ and $t>0$ with both $x+t\notin\mathbb Z$ and $x-t\notin\mathbb Z$, the classical second partial derivatives exist and satisfy

$$
w_{tt}(x,t)=w_{xx}(x,t).
$$

The exclusions concern only the differential equation. Each argument then lies inside one reflected or translated piece of $F$; the endpoint and initial values do not require second derivatives at the joins.

## Depends on

- [Reflected correction for the unit string](unit-string-reflection.md): specifies the branches and the endpoint convention for $F$.
- [Fixed-end string problem with prescribed displacement and velocity](../fixed-end-string-problem.md): take length and wave speed one.
- [Partial derivative along a coordinate axis](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): hold position or time fixed and require the indicated derivatives to exist.

## Proof depends on

- [Cosine response profile of a uniformly driven string](../uniform-harmonic-forcing/cosine-response-profile.md): the profile vanishes at both ends. Oddness cancels the two samples at the left end, and oddness together with period $2$ cancels them at the right end.
- [Oscillatory modal response](../../../classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-of-pos.md) and [its differential equation and initial data](../../../classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-solves.md): the twice differentiable profile $X+1$ is the mode with $\mu=1$, $q_0=1$ and $v_0=B$.
- [Chain rule in one variable](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): apply it to each translated or reflected branch. In the interior at $t=0$ the time derivatives of the two samples have opposite signs. Differentiating $F(x-t)$ twice in time gives two minus signs.
- [Derivative of a sum](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md) and [derivative under a constant scalar action](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/constant-action.md): differentiate the average term by term.

## Related topics

- [Normal modes of a string with fixed ends](../normal-modes-of-a-string-with-fixed-ends.md): the global classical formula there requires the initial displacement's second derivative to vanish at the endpoints. No such compatibility is assumed here.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=288), sixth edition, version 6.12, §5.3.1, Example 5.3.1, pp. 288–289 (the problem for $w$ and its reflected solution); [§§4.8.1–4.8.2, pp. 252–254](https://www.jirka.org/diffyqs/diffyqs.pdf#page=252) (characteristic derivatives, (4.17) and the checks of the data and ends); [§4.8.4, p. 256](https://www.jirka.org/diffyqs/diffyqs.pdf#page=256) (need for two derivatives). The open pieces here are those of the [odd extension in §4.4.1, p. 218](https://www.jirka.org/diffyqs/diffyqs.pdf#page=218) with length one.
