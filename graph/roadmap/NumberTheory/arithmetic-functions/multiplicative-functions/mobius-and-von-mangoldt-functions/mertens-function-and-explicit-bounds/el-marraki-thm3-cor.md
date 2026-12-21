# El Marraki's $O(x / (\log x)^2)$ explicit Mertens bound

Let
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ (`M`) and
$\rho(v) = \psi(v) - \max(0, \lfloor v \rfloor)$ (`rho`, equal to
$\psi(v) - \lfloor v \rfloor$ for $v \ge 0$). Assuming $|M(u)| \le u / 4345$ for
$u \ge 2160535$, $|M(u)| \le 0.10917\, u / \log u$ for $685 \le u < 2160535$,
$|\rho(v)| \le 0.00776291\, v / \log v$ for $v > e^{22}$,
$|\rho(v)| \le 8.072\, v / (\log v)^2$ for $v > 1$, and
$|\rho(v)| \le 10644\, v / (\log v)^3$ for $v > 1$, we have
$|M(x)| \le 362.7\, x / (\log x)^2$ for every real $x > 1$.

## Sources

- M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Theorem 3 corollary, pp. 421–422.
