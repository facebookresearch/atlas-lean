# Energy fractions at a two-speed wave interface

A string has wave speed $c_1>0$ on $I_1=(0,\infty)$ and $c_2>0$ on $I_2=(-\infty,0)$. Its real displacement solves $u_{tt}=c_j^2u_{xx}$ on each side, with $u(0+,t)=\alpha u(0-,t)$ and $u_x(0+,t)=\beta u_x(0-,t)$, where $\alpha,\beta$ are real and $\alpha\beta>0$. Both spatial derivatives use the increasing $x$ direction. Give each side the energy

$$
E_j(t)=\frac{m_j}{2}\int_{I_j}(u_t^2+c_j^2u_x^2)\,dx,\qquad m_j>0.
$$

For piecewise classical waves with compact spatial support on finite time intervals, $E_1+E_2$ is conserved for every wave satisfying the interface laws if and only if $m_2c_2^2=m_1c_1^2\alpha\beta$.

Under this balance, consider a nonzero incident pulse with initial displacement $\phi\in C_c^2(0,L)$, velocity $c_1\phi'$ on the right, and zero initial data on the left. For $t>L/c_1$ the right and left fractions of the initial energy $E(0)$ are

$$
\frac{E_1(t)}{E(0)}=\frac{(1-q)^2}{(1+q)^2},\qquad
\frac{E_2(t)}{E(0)}=\frac{4q}{(1+q)^2},\qquad q=\frac{\beta c_1}{\alpha c_2}.
$$

These sum to one. The pulse is reflectionless exactly when $q=1$; the transmitted displacement amplitude need not then equal the incident amplitude.

## Depends on

- [Wave Energy](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-energy.md): the one-dimensional quadratic energy density uses the squared time derivative and $c_j^2$ times the squared spatial derivative, here integrated over each entire half-line.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](../../../Analysis/partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md): use the characteristic profiles, rescaling by the speed on each side. Extend $\phi$ by zero and set $F(s)=\phi(c_1s)$. On the right take $F(t+x/c_1)+R F(t-x/c_1)$; on the left take $D F(t+x/c_2)$. The trace equations are $1+R=\alpha D$ and $(1-R)/c_1=\beta D/c_2$. They uniquely determine $R=(1-q)/(1+q)$, $D=2/[\alpha(1+q)]$; conversely substitution gives the waves with the stated initial data. The same linear equations at each incident time determine the outgoing profiles, with integration constants fixed by the zero data before impact.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrate $\partial_t[(u_t^2+c_j^2u_x^2)/2]=c_j^2\partial_x(u_tu_x)$ on each side. Only the two opposite endpoint terms remain. After differentiating the displacement trace in time, $E^\prime=(m_2c_2^2-m_1c_1^2\alpha\beta)u_t(0-,t)u_x(0-,t)$. This proves sufficiency. For the pulse above the last product is $D^2 F^\prime(t)^2/c_2$, nonzero at some time, proving necessity.
- [The effective coefficient is transmitted over incident power](effective-power-transmission-eq.md): energy transmission is the outgoing energy divided by the incident energy, not just the squared displacement coefficient. For a single travelling pulse $C F(t\pm x/c_j)$ fully on one side, the change of variable in the energy integral gives $m_j c_j C^2\int |F^\prime(s)|^2\,ds$. The incident pulse is gone for $t>L/c_1$ and both outgoing pulses then lie wholly on their respective sides. Dividing gives $R^2$ and $(m_2c_2)/(m_1c_1)\,D^2$; insertion of the balance condition gives the two fractions.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=101), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The balance of the two energy weights and the eventual energy fractions are posed as an exercise in the Problems to §2.7, Problem 5, printed pp. 91–92; compare the displacement matching in §2.6.1, Example 2.6.5, p. 71. The same-sign trace factors and smooth, compactly supported incident pulse are explicit working hypotheses here.
