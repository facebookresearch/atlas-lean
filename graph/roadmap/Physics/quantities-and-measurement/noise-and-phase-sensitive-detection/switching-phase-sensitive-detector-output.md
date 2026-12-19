# Output of a switching phase-sensitive detector

Let $\omega > 0$, $T = 2\pi/\omega$ and let $N \ge 1$ be an integer. For real $t$, let $s(t) = 1$ when the fractional part of $t/T$ is less than $1/2$ and $s(t) = -1$ otherwise; thus $s(t) = 1$ for $kT \le t < kT + T/2$ and $s(t) = -1$ for $kT + T/2 \le t < (k + 1)T$, for every integer $k$. For real functions $r$ (a reference) and $V$ (an input), write

$$
D_r[V] = \frac{1}{NT}\int_0^{NT} r(t)\, V(t)\, dt,
$$

let $D = D_s$ be the switching detector and $D_q$ its quadrature channel, whose reference is $q(t) = s(t + T/4)$. For all real amplitudes $V_0, V_m$ and phases $\phi, \psi$:

1. $D[V_0\sin(\omega t + \phi)] = \dfrac{2V_0}{\pi}\cos\phi$;
2. for every integer $m \ge 1$, $D[V_m\sin(m\omega t + \psi)] = \dfrac{(1 - (-1)^m)\,V_m\cos\psi}{m\pi}$, which is $\dfrac{2V_m\cos\psi}{m\pi}$ for odd $m$ and $0$ for even $m$;
3. $D[c] = 0$ for every real constant $c$;
4. $D[aV + bW] = aD[V] + bD[W]$ for all real $a, b$ and all inputs $V, W$ integrable on $[0, NT]$, and $D\big[\sum_i V_i\big] = \sum_i D[V_i]$ for every finite family $(V_i)$ of such inputs. The quadrature channel gives $D_q[V_0\sin(\omega t + \phi)] = \dfrac{2V_0}{\pi}\sin\phi$. For amplitudes $V_0, V_0' > 0$ and phases $\phi, \phi'$, the inputs $V_0\sin(\omega t + \phi)$ and $V_0'\sin(\omega t + \phi')$ give the same outputs on both channels exactly when $V_0 = V_0'$ and $\phi' - \phi$ is an integer multiple of $2\pi$. For $V_0 = 0$ both outputs vanish for every $\phi$;
5. with the reference $r(t) = 2\sin(\omega t)$ in place of $s$, $D_r[V_0\sin(\omega t + \phi)] = V_0\cos\phi$, and $D_r[V_m\sin(m\omega t + \psi)] = 0$ for every integer $m \ge 0$ with $m \ne 1$.

## Sources

- J. Stoltenberg and O. E. Vilches, *Appendix D: The Phase Sensitive (Lock-In) Detector*, prepared at the University of Washington (1995) and revised for the Physics 111 laboratory of the University of California, Berkeley (1997), [lab page](https://experimentationlab.berkeley.edu/appendices/LLS-Appendix-D-the-Phase-Sensitive-Lock-In-Detector/): the switching detector and its output $(2V_0/\pi)\cos\phi$, averaged over one reference period ($N = 1$); the other parts are derived here.
