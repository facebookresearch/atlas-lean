# Regular recurrences with the same parameters share their periods

Let $a, b$ be integers and $w, w'$ integer sequences with $w_{n+2} = aw_{n+1} + bw_n$ and $w'_{n+2} = aw'_{n+1} + bw'_n$. If $p$ is a prime and both $w$ and $w'$ are $p$-regular, then for every natural number $e$, $\lambda_w(p^e) = \lambda_{w'}(p^e)$ and $h_w(p^e) = h_{w'}(p^e)$. Here $w$ is $p$-regular when $w_0 w_2 - w_1^2 \not\equiv 0 \pmod p$, $\lambda_w(m)$ is the least $\ell > 0$ with $w_{n+\ell} \equiv w_n \pmod m$ for all $n$ ($0$ if none), and $h_w(m)$ is the least $f > 0$ such that, for some fixed integer $M$ coprime to $m$, $w_{n+f} \equiv M w_n \pmod m$ for all $n$ ($0$ if none).

## Sources

- L. Somer and M. Křížek, Generalization of a theorem of Vélez on uniform distribution in second-order linear recurrences, Integers 25 (2025), Article A1, Lemma 2.2 (vii) (not read; unverified), for $e \ge 1$ and $p \nmid b$ (whose $\lambda$ and $h$ parts are extended here to $e = 0$ and $p \mid b$, returning $0$ when no positive period or restricted period exists; the lemma also gives $M_w(p^e) \equiv M_{w'}(p^e) \pmod{p^e}$ for the multipliers and $E_w(p^e) = E_{w'}(p^e)$).
