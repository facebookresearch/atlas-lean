# Normalized common eigenfunctions of the $T_n$

A cusp form $f$ of weight $k$ for $\Gamma$,
$\Gamma_1(N) \le \Gamma \le \mathrm{SL}_2(\mathbb{Z})$ (Shimura takes $\Gamma \le \Gamma_0(N)$),
with $q$-expansion $f(z) = \sum_n a_n e^{2 \pi i n z}$ (`UpperHalfPlane.qExpansion 1`, of period
$1$), is a normalized common eigenfunction of the $T_n$ if $a_1 = 1$ and $f \mid T_n = a_n f$ for
all $n \ge 1$.

The operators $T_n$ are those of `CuspForm.heckeT`, in Mathlib's normalization of the slash action.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc. Japan 25 (1973), 523–544, p. 526 (common eigenfunctions with $a_1 = 1$ and $f \mid T_n = a_n f$, in weight two).
