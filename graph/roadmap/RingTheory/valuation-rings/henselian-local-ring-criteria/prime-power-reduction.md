# Reduction of p-adic integers modulo a prime power

Let $p$ be prime and $n\in\mathbb N$, including $n=0$. The reduction map is the ring homomorphism

$$
\rho_n:\mathbb Z_p\longrightarrow\mathbb Z/p^n\mathbb Z
$$

sending $x$ to the class of the unique integer $r$ with $0\le r<p^n$ and $x-r\in p^n\mathbb Z_p$.

## Sources

- Mathlib, [`PadicInt.toZModPow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/RingHoms.lean#L445-L456), `Mathlib.NumberTheory.Padics.RingHoms`, revision `fc4f59e577fe`.
