# Smolensky's theorem: MOD_q is not in AC0[p]

For a natural number $m \ge 2$, the function $\mathrm{MOD}_m$ on $n$ bits is $0$ exactly when the number of ones is divisible by $m$. $\mathsf{ACC}^0(m)$, also written
$\mathsf{AC}^0[m]$, is the class of Boolean functions computed by families of circuits of constant depth and polynomial size with unbounded fan-in
AND, OR, NOT and $\mathrm{MOD}_m$ gates.

**Theorem (Razborov, Smolensky).** For distinct primes $p$ and $q$, $\mathrm{MOD}_p \notin \mathsf{ACC}^0(q)$.

## Remarks

The source's claims beyond the statement above. For parity versus $\mathsf{AC}^0[3]$, the [polynomial approximation bound](razborovsmolensky-polynomial-approximation-of.md) gives a polynomial of degree at most $(2\ell)^d$ with disagreement at most $S2^{-\ell}$ for a circuit of depth $d$ and size $S$. For sufficiently large $n$, degree at most $\sqrt n$ forces disagreement with parity on at least $1/50$ of the $n$-bit inputs. With $\ell=\lfloor n^{1/(2d)}/2\rfloor$, any depth-$d$ circuit computing parity therefore needs $2^{\Omega(n^{1/(2d)})}$ gates for fixed $d$ (Arora and Barak, Section 13.2, proof of Theorem 13.5).

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 2007-01-08, Section 13.2: Theorem 13.5 and its proof for parity versus $\mathsf{ACC}^0(3)$ (Steps 1 and 2).
