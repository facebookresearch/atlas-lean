# Rabi formula for a rotating two-level drive

For a two-level system whose off-diagonal coupling rotates at a fixed angular frequency, the probability of a transition from the first to the second base state is exactly Rabi's formula: a Lorentzian factor in the detuning times a squared sine at the generalized Rabi frequency.

**Theorem.** Let $\hbar>0$, $\omega_0,\omega\in\mathbb R$, $\Omega\in\mathbb C$ with $\Omega\ne0$, and

$$
H(t)=\frac\hbar2\begin{pmatrix}\omega_0&\Omega e^{-i\omega t}\\ \overline{\Omega}e^{i\omega t}&-\omega_0\end{pmatrix}\qquad(t\in\mathbb R).
$$

Let $c:\mathbb R\to\mathbb C^2$ be the unique continuously differentiable solution of $i\hbar\,\dot c(t)=H(t)c(t)$ with $c(0)=e_1$. Put $\Delta=\omega-\omega_0$ and $\Omega_R=\sqrt{|\Omega|^2+\Delta^2}>0$. Then for every $t\in\mathbb R$

$$
|c_2(t)|^2=\frac{|\Omega|^2}{\Omega_R^2}\,\sin^2\!\Big(\frac{\Omega_R t}{2}\Big).
$$

In particular, at resonance ($\Delta=0$) the transition probability is $\sin^2(|\Omega|t/2)$ and equals $1$ at $t=\pi/|\Omega|$; away from resonance it never exceeds $|\Omega|^2/(|\Omega|^2+\Delta^2)$.

The formula is exact for this Hamiltonian. Feynman's ammonia maser is driven by a linearly oscillating field, whose coupling $\cos\omega t=\tfrac12(e^{i\omega t}+e^{-i\omega t})$ contains a counter-rotating part as well; he drops the rapidly oscillating terms near resonance, which turns his equations into the ones above, so for that physical system the formula is an approximation valid near resonance for weak fields.

## Depends on

None.

## Proof depends on

- [Transition probability in a time-independent two-state system](transition-probability-in-a-static-two-state-system.md)

## Expansion

Pass to the rotating frame: with $R(t)=\operatorname{diag}(e^{-i\omega t/2},e^{i\omega t/2})$ write $c(t)=R(t)d(t)$. A direct computation gives $R(t)^{-1}H(t)R(t)=\frac\hbar2\begin{pmatrix}\omega_0&\Omega\\ \overline\Omega&-\omega_0\end{pmatrix}$ and $-i\hbar R^{-1}\dot R=\frac\hbar2\operatorname{diag}(-\omega,\omega)$, so $d$ solves $i\hbar\dot d=H_Rd$ with $d(0)=e_1$ and the constant Hermitian matrix

$$
H_R=\frac\hbar2\begin{pmatrix}-\Delta&\Omega\\ \overline\Omega&\Delta\end{pmatrix}.
$$

Since $|c_2|=|d_2|$, the static two-state result applies with $H_{11}-H_{22}=-\hbar\Delta$ and $|H_{12}|=\hbar|\Omega|/2$, so $D=\hbar\Omega_R$, $4|H_{12}|^2/D^2=|\Omega|^2/\Omega_R^2$ and $Dt/2\hbar=\Omega_Rt/2$. Uniqueness of the solution is that of a linear differential equation with continuous coefficients.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 9-3, 9-4 and 9-5 ([official online edition](https://www.feynmanlectures.caltech.edu/III_09.html#Ch9-S3)); the source derives the resonant and off-resonant transition probabilities of the ammonia molecule after neglecting the rapidly oscillating terms.
