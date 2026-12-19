# Reflection of a triangular pulse on a fixed unit string

Take a fixed string of length $1$ and wave speed $1$, released from rest. The initial displacement $f$ vanishes outside $[0.45,0.55]$ and is linear on either side of the crest, joining $(0.45,0)$ to $(0.5,1)$ to $(0.55,0)$. Let $F$ be its odd $2$-periodic extension. The d’Alembert displacement profile for these data is

$$u(x,t)=\tfrac12\bigl(F(x-t)+F(x+t)\bigr).$$

At position $0.1$ and time $0.6$ the two arguments are $-0.5$ and $0.7$. The reflected crest contributes $F(-0.5)=-1$, while $F(0.7)=0$, so $u(0.1,0.6)=-1/2$.

## Depends on

- [Fixed-end string problem with prescribed displacement and velocity](fixed-end-string-problem.md)
- [Odd periodic extension of fixed-end string data](odd-periodic-extension-of-fixed-end-data.md)

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](../../../Analysis/partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md)
- [Normal modes of a string with fixed ends](normal-modes-of-a-string-with-fixed-ends.md)
- [Zero initial velocity away from the triangular pulse corners](triangular-pulse-zero-initial-velocity-away-from-corners.md)
- [The reflected triangular pulse satisfies the wave equation away from corner characteristics](reflected-triangular-pulse-wave-equation-away-from-corners.md)

## Expansion

The initial time derivative vanishes away from the corners of the initial displacement, and the classical wave equation holds wherever neither characteristic argument is a corner of the extension. It remains to verify continuity, the fixed-end values $u(0,t)=u(1,t)=0$ for $t\ge 0$, and the initial displacement $u(x,0)=f(x)$ for $x\in[0,1]$ by specializing the extension and side-condition checks of Lebl, §4.8.2, pp. 253–254.

## Related topics

- [Normal modes of a string with fixed ends](normal-modes-of-a-string-with-fixed-ends.md): the general reflected formula there gives a classical solution for smooth compatible data; the triangular profile here has corners.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.8.2, equation (4.17), p. 253, and Example 4.8.1, pp. 254–255 (triangular initial data, the reflected profile and the value on p. 254); §4.8.4, p. 256, on the corners of this example.
