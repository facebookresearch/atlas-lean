# Radiative transfer coefficient between two surfaces

Let two surfaces at the absolute temperatures $T_1,T_2>0$ exchange the net radiative flux

$$
q=\kappa\,(T_1^4-T_2^4)
$$

from the first to the second, with a constant $\kappa>0$. For infinite parallel gray plates with emissivities $\varepsilon_1,\varepsilon_2\in(0,1]$ this is the [law](../enclosure-radiation/parallel-plate-power-div-area.md) with $\kappa=\sigma/(1/\varepsilon_1+1/\varepsilon_2-1)$, where $\sigma$ is the Stefan–Boltzmann constant. Let $T_m=\frac12(T_1+T_2)$. Then

$$
q=h_r\,(T_1-T_2),\qquad h_r=\kappa\,(T_1^2+T_2^2)(T_1+T_2)=4\kappa T_m^3\Bigl(1+\Bigl(\frac{T_1-T_2}{T_1+T_2}\Bigr)^2\Bigr).
$$

So the linear law $q\approx4\kappa T_m^3(T_1-T_2)$ always underestimates the size of the exchange if $T_1\ne T_2$, and its error relative to the approximation is exactly $\bigl((T_1-T_2)/(T_1+T_2)\bigr)^2$. For the temperatures $293\,\mathrm K$ and $273\,\mathrm K$ this is less than $0.13$ percent.

## Depends on

- [Net radiative flux between parallel gray plates](../enclosure-radiation/parallel-plate-power-div-area.md)

## Proof depends on

None; the proof is an identity of polynomials.

## Expansion

A source check compares the definition of the radiative coefficient with the cited book. An expansion adds the convective flux at the same surface, which gives a total surface resistance.

## Sources

- T. L. Bergman, A. S. Lavine, F. P. Incropera and D. P. DeWitt, *Fundamentals of Heat and Mass Transfer*, 7th edition, Wiley, 2011, for the radiation heat transfer coefficient, as background (not read; unverified).

The exact form of the error is derived here.
