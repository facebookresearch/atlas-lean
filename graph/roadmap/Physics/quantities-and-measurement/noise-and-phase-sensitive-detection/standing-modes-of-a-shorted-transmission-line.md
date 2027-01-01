# Standing modes of a shorted transmission line

Consider a uniform lossless nondispersive line of length $\ell>0$ and wave speed $v>0$, with one transverse electromagnetic mode. Short circuits impose zero voltage at $x=0$ and $x=\ell$.

A nonzero standing voltage wave of frequency $f>0$ exists exactly for

$$
f=f_j=\frac{jv}{2\ell},\qquad j=1,2,\ldots.
$$

Its voltage phasor is a nonzero constant multiple of $\sin(j\pi x/\ell)$. Counting each positive resonance once, the mode density in the long-line limit is $2/v$ per unit length per hertz: for fixed $0\le a<b$ the count in $[a,b]$ is $2\ell(b-a)/v+O(1)$ as $\ell\to\infty$.

## Depends on

- [Wave speed of a lossless line](../../electromagnetism-and-circuits/circuit-theory/transmission-line-waves-termination-and-reflecti/wave-speed.md)
- [Voltage phasor of forward and backward waves](../../electromagnetism-and-circuits/circuit-theory/transmission-line-waves-termination-and-reflecti/voltage-phasor.md)

## Proof depends on

- [The phase constant is the frequency over the wave speed](../../electromagnetism-and-circuits/circuit-theory/transmission-line-waves-termination-and-reflecti/phase-constant-eq-div-wave-speed.md)
- [Zero voltage at the load plane gives backward amplitude −A₊](../../electromagnetism-and-circuits/circuit-theory/transmission-line-waves-termination-and-reflecti/short-circuit-reflection.md)
- [Zeros of the complex sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/zeros-of-the-complex-sine.md)

## Sources

- D. Staelin, [*Receivers, Antennas, and Signals*, Ch. 2, Detection](https://ocw.mit.edu/courses/6-661-receivers-antennas-and-signals-spring-2003/1c0d07428cff75eda2f1599e8368fd53_ch2new.pdf#page=3), MIT OpenCourseWare 6.661, Spring 2003, §2.1.1, p. 11, Fig. 2.1-3 and (2.1.2)–(2.1.3), for the shorted boundaries, harmonics and mode density. The bounded endpoint error expresses the spacing in (2.1.2) for a finite band.
