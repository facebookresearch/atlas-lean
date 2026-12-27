# Coincidences among Fermat residues

Write $F_n = 2^{2^n} + 1$. Let $p \in \mathbb{N}$ (no primality assumption is needed; at $p = 0$, congruence modulo $0$ is equality, so the strict growth of $F_n$ makes the positive-period hypothesis vacuous), and let
$h$ and $k$ be the preperiod and the period of $n \mapsto F_n \bmod p$ in the following sense:
$k > 0$, the sequence $n \mapsto F_{h+n} \bmod p$ is periodic with period $k$, every positive
period of it is a multiple of $k$, and for no $h' < h$ is the sequence $n \mapsto F_{h'+n} \bmod p$
periodic with a positive period. Then for all natural numbers $i < j$, $F_i \equiv F_j \pmod p$
if and only if $i \ge h$ and $i \equiv j \pmod k$.

## Sources

- Jiří Klaška, *Fermat Numbers Modulo a Prime*, Journal of Integer Sequences 28 (2025), Article 25.8.7, Lemma 6 (`jis-2025-25.8.7-lem-6`).
