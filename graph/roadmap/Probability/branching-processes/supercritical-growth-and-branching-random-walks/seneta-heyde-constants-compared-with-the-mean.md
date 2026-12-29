# Seneta–Heyde constants compared with the mean

Let $\nu$ be an offspring law whose [mean offspring number](../galton-watson-process/mean.md)
$m$ satisfies $1<m<\infty$, and let
$c_0,c_1,\ldots\in(0,\infty)$ be constants with the three properties of the
[Seneta–Heyde theorem](seneta-heyde-theorem.md) for the Galton–Watson process
with offspring law $\nu$ started from one individual. If
$\sum_{k\ge1}k\log k\,\nu(\{k\})<\infty$, then $c_n/m^n$ converges to a limit
$c\in(0,\infty)$; otherwise $c_n/m^n\to0$.

## Expansion

Find a settled source that states this comparison, or derive it on a page of
its own from the [Seneta–Heyde theorem](seneta-heyde-theorem.md) and the
[Kesten–Stigum theorem](../galton-watson-process/kesten-stigum-theorem.md). A
good expansion shows that when $\sum_{k\ge1}k\log k\,\nu(\{k\})<\infty$,
both $Z_n/c_n$ and $Z_n/m^n$ converge almost surely on survival to limits in
$(0,\infty)$, so that the deterministic ratio $c_n/m^n$ has a limit in
$(0,\infty)$; and that otherwise $Z_n/m^n\to0$ almost surely while $Z_n/c_n$
has a positive limit on survival, so that $c_n/m^n\to0$.

## Depends on

- [The Seneta–Heyde theorem](seneta-heyde-theorem.md)
- [Mean offspring number](../galton-watson-process/mean.md)

## Proof depends on

- [The Kesten–Stigum theorem](../galton-watson-process/kesten-stigum-theorem.md)
- [Normalized Galton–Watson martingale](../galton-watson-process/galton-watson-martingale/normalized-galton-watson-martingale.md)

## Sources

- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), Chapter I, Section 10, <https://doi.org/10.1007/978-3-642-65371-1> (not read; unverified).
- C. C. Heyde, "Extension of a result of Seneta for the super-critical Galton–Watson process", Annals of Mathematical Statistics 41 (1970), 739–742, <https://doi.org/10.1214/aoms/1177697127> (not read; unverified).
