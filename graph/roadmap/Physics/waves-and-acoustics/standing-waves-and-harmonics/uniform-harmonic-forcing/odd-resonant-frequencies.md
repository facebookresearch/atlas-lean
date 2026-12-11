# Odd resonant frequencies of a uniformly driven string

Let a fixed string of length $L>0$ and wave speed $a>0$ be driven by a spatially uniform force per unit mass $F_0\cos(\omega t)$, where $F_0\ne0$ and $\omega>0$. The natural angular frequencies are $\omega_n=n\pi a/L$ for integers $n\ge1$. Only the odd-indexed natural frequencies are resonant for this drive:

For even $n$, the following bounded particular response satisfies the forced equation at $\omega=\omega_n$:

$$y_p(x,t)=\frac{F_0}{\omega_n^2}\bigl(\cos(\omega_n x/a)-1\bigr)\cos(\omega_n t).$$

For odd $n$, the magnitude of the spatial sine coefficient of the cosine particular response tends to infinity as $\omega$ approaches $\omega_n$ through frequencies with $\sin(\omega L/a)\ne0$.

## Depends on

- [Fixed string under a spatially uniform cosine force](uniformly-driven-string.md): the response profile is the coefficient of $\cos(\omega t)$; its spatial sine coefficient multiplies $\sin(\omega x/a)$.
- [Angular frequency ω = 2πν of a frequency ν](../../frequency-wavenumber-and-wavelength/angular-frequency.md)

## Proof depends on

- [Normal modes of a string with fixed ends](../normal-modes-of-a-string-with-fixed-ends.md): the unforced mode frequencies identify the values at which the endpoint sine vanishes.
- [Cosine response profile of a uniformly driven string](cosine-response-profile.md): the endpoint equation uses $\cos(n\pi)=1$ for even $n$ and $\cos(n\pi)=-1$ for odd $n$. In the even case it permits $B=0$. In the odd case its right-hand side tends to $2F_0/\omega_n^2\ne0$ while the sine factor tends to zero.

## Related topics

- [Sine coefficients of a uniform profile](../../../../Analysis/partial-differential-equations/heat-equation/fick-diffusion/fourier-coeff-formula.md): the spatial Fourier coefficients of a constant input also distinguish even and odd indices.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §5.3.1, pp. 286–288: natural frequencies after (5.6), coefficient (5.9), and the even- and odd-index discussion on p. 288 immediately after Exercise 5.3.2.
