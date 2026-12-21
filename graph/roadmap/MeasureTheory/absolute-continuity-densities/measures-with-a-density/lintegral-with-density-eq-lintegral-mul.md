# Integrating against a measure with a density

Let $\mu$ be a measure on a measurable space $\alpha$ and let $f : \alpha \to [0, \infty]$ be a measurable function.
Write $f \cdot \mu$ for the measure on $\alpha$ with density $f$ with respect to $\mu$, the measure with
$(f \cdot \mu)(s) = \int_s f \, d\mu$ for every measurable set $s \subseteq \alpha$. Then for every measurable function
$g : \alpha \to [0, \infty]$,

$$
\int_\alpha g \, d(f \cdot \mu) = \int_\alpha f \, g \, d\mu,
$$

where the integrals are integrals of functions with values in $[0, \infty]$ and $0 \cdot \infty = 0$.
