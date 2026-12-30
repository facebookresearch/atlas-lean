# Unique square–cube factorization of powerful numbers

Call a positive integer $n$ powerful if $p^2\mid n$ for every prime $p$ dividing $n$. Call a positive integer $b$ squarefree if $p^2\nmid b$ for every prime $p$. The map $(a,b)\mapsto a^2b^3$ is a bijection from the pairs of positive integers $(a,b)$ with $b$ squarefree onto the powerful positive integers. No coprimality condition is imposed on $a$ and $b$. The integer $1$ corresponds to $(1,1)$.

## Depends on

- [$k$-full numbers](../../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/powerful-and-k-full-numbers/is-kfull.md), with $k=2$.

## Proof depends on

- Unique prime factorization and parity of prime exponents. For each prime $p$, its exponent $e$ in a powerful integer is either zero or at least two. The exponent $\varepsilon$ of $p$ in $b$ must belong to $\{0,1\}$ and have the same parity as $e$. Then the exponent of $p$ in $a$ is forced to be $(e-3\varepsilon)/2$, a nonnegative integer because an allowed odd $e$ is at least three. Conversely, every exponent in $a^2b^3$ has the form $2u+3\varepsilon$, with $u$ a nonnegative integer and $\varepsilon\in\{0,1\}$, so it cannot equal one.

## Sources

- Hugh L. Montgomery and Robert C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (Cambridge University Press, online 2010), §2.4, p. 67, observation in the proof of Theorem 2.16 that each powerful integer has a unique representation $a^2b^3$ with $b$ squarefree. [Author-hosted chapter PDF](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/06.0_pp_35_75_The_elementary_theory_of_arithmetic_functions.pdf).
