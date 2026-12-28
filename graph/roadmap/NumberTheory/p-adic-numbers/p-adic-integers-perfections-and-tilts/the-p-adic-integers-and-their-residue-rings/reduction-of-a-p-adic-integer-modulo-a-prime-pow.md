# Reduction of a p-adic integer modulo a prime power

Let $p$ be prime, let $\mathbb Z_p$ be the ring of $p$-adic integers, and let $n\ge0$ be an integer. Reduction modulo $p^n$ is the ring homomorphism $\mathbb Z_p\to\mathbb Z/p^n\mathbb Z$ sending $x$ to the class of its integer approximation $a$ with $0\le a<p^n$ and $x-a\in p^n\mathbb Z_p$. When $n=0$ the target is the zero ring.

Source: Mathlib, [`PadicInt.toZModPow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/RingHoms.lean#L446 "PadicInt.toZModPow").
