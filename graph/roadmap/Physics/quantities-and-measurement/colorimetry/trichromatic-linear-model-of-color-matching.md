# Trichromatic linear model of color matching

In the trichromatic model, a light with spectral power density $I$ produces the response vector $r(I) = (\int I\bar l, \int I\bar m, \int I\bar s)$ for three fixed nonnegative sensitivity functions; two lights match exactly when their responses agree, and chromaticity is the response up to positive scaling.

**Definition.** Fix a compact interval $\Lambda$ of wavelengths and three nonnegative, linearly independent functions $\bar l,\bar m,\bar s\in L^\infty(\Lambda)$. A light is a nonnegative $I\in L^1(\Lambda)$; its response is $r(I) = \left(\int_\Lambda I\bar l,\ \int_\Lambda I\bar m,\ \int_\Lambda I\bar s\right)\in[0,\infty)^3$. Lights $I,J$ match if $r(I) = r(J)$. For $r(I)\ne0$ the chromaticity is $\chi(I) = r(I)/(r_1+r_2+r_3)$.

**Properties.**

1. (Grassmann additivity) $r(I+J) = r(I)+r(J)$ and $r(cI) = c\,r(I)$ for $c\ge0$; matches are preserved by adding a common light and by scaling.
2. (Metamerism) $r$ extends linearly to signed spectra with a kernel of infinite dimension, so distinct spectra can match.
3. (Centre of gravity) If $r(I)\ne0$ and $r(J)\ne0$, then $\chi(I+J)$ is defined and is the convex combination of $\chi(I)$ and $\chi(J)$ with weights proportional to the sums of components of $r(I)$ and $r(J)$.
4. (Primaries) If three lights have linearly independent responses, every response vector is a unique real combination of theirs; the coefficients can be negative.

## Depends on

None.

## Proof depends on

None.

## Expansion

Items 1 to 4 are linear algebra of the integral map. An invertible linear change of response coordinates $r\mapsto Tr$, such as to standardised tristimulus coordinates, preserves items 1, 2 and 4. Write $s(r)=r_1+r_2+r_3$. In the new coordinates $y=Tr$, the same normalisation uses $s_T(y)=s(T^{-1}y)$, so that $y/s_T(y)=T\chi(I)$ for $y=Tr(I)\ne0$. The mixture weights in item 3 are therefore unchanged. Taking the sum of the new components instead would in general give a different chromaticity chart.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 35-3 and 35-4: [Chapter 35](https://www.feynmanlectures.caltech.edu/I_35.html).
- H. Grassmann, Zur Theorie der Farbenmischung, *Annalen der Physik* 165 (1853) 69–84, [doi:10.1002/andp.18531650505](https://doi.org/10.1002/andp.18531650505).
