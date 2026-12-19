# Detecting a prime factor in the numerator block

Let $p$ be a prime and $n,k\in\mathbb N$ with $n<p$ and $n\le k$. Then $p\mid\binom{k}{n}$ if and only if there is an integer $i$ with $0\le i<n$ and $p\mid k-i$. For $n=0$ there is no such $i$.

Source: Mathlib, [Consecutive, line 35](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Consecutive.lean#L35 "Nat.Prime.dvd_choose_iff").
