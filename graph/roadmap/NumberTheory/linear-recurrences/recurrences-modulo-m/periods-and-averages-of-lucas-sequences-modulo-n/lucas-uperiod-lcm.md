# Periods of Lucas sequences modulo a least common multiple

Let $U$ be the Lucas sequence
with integer parameters $P$ and $Q \neq 0$, and write $\pi(m)$ and $\rho(m)$ for its period and
restricted period modulo $m$.
For each natural modulus $k$, $\pi(k)$ is the least positive $t$ with $k\mid U_t$ and
$k\mid(U_{t+1}-1)$, and $\rho(k)$ is the least positive $t$ with $k\mid U_t$ and
$\gcd(U_{t+1},k)=1$. Each map returns $0$ if no such $t$ exists; at $k=0$, $0\mid z$ means $z=0$.
Let $m$ and $n$ be positive integers (Křížek and Somer assume $\gcd(mn, Q) = 1$; dropping coprimality with $Q$ is derived here). Then
$\pi(\operatorname{lcm}(m, n)) = \operatorname{lcm}(\pi(m), \pi(n))$ and
$\rho(\operatorname{lcm}(m, n)) = \operatorname{lcm}(\rho(m), \rho(n))$, and for every $i \ge 1$
the $i$-fold iterates $\pi^i$ and $\rho^i$ of the maps $k \mapsto \pi(k)$ and $k \mapsto \rho(k)$
satisfy $\pi^i(\operatorname{lcm}(m, n)) = \operatorname{lcm}(\pi^i(m), \pi^i(n))$ and
$\rho^i(\operatorname{lcm}(m, n)) = \operatorname{lcm}(\rho^i(m), \rho^i(n))$.

## Sources

- Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 1.2 (`integers-2024-A36-thm-1-2`).
