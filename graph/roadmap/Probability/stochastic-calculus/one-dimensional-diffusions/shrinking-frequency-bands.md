# Sojourn density from shrinking frequency bands

Let $X$ be a regular diffusion on $(a,b)$ without interior killing, started
at $p\in(a,b)$, with continuous drift and continuous positive infinitesimal
variance in the interior. Assume finite scale limits and accessible endpoints.
Let $T^*$ be the first exit time and $A_{[y,d]}$ the time spent in $[y,d]$
before $T^*$. For every $a<y<b$, including $y=p$,

$$\lim_{d\downarrow y}\frac{\mathbb E_p A_{[y,d]}}{d-y}=G_{a,b}(p,y).$$

In frequency units with $M$ gene copies, a class has width $1/M$. If one
unit of diffusion time represents $M$ generations, the mean time in that
class, in generations, satisfies

$$\lim_{M\to\infty} M\,\mathbb E_p A_{[y,y+1/M]}=G_{a,b}(p,y),$$

where $M$ ranges over positive integers with $y+1/M<b$. At a grid point
$y=i/M$ this is the diffusion interpretation of the count for class $i$,
not the time spent at the singleton $\{y\}$.

## Depends on

- [Green density on a stopping interval](interval-green-density.md)
- [Scale and first exit from an interval](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md)

## Proof depends on

- [Mean occupation time of a frequency band](mean-band-occupation.md)

## Expansion

- Continuity of $G_{a,b}(p,\cdot)$ at every interior point, including $p$.
- The right-hand limit of the mean occupation per unit band width.
- The limiting mean in generations for classes of width $1/M$.

## Sources

The shrinking-band limit is derived here using the frequency-class convention.

- W. J. Ewens, *Mathematical Population Genetics I. Theoretical Introduction*, 2nd ed., Springer, New York, 2004, Chapter 4 (sojourn-time densities and mean times spent at a frequency).
