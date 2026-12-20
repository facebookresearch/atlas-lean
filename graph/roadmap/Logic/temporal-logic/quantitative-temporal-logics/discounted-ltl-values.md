# Satisfaction values of discounted LTL

Fix a set $AP$ of atomic propositions, a set $\mathcal{D}$ of
[discounting functions](discounting-functions.md) and an infinite computation
$\pi = (\pi_i)_{i \in \mathbb{N}}$ with $\pi_i \subseteq AP$.
For each position $i \in \mathbb{N}$, starting at $0$, write $V_i(\varphi)$ for
the satisfaction value $V_i^\pi(\varphi) \in [0,1]$. It is defined recursively
as follows, where $\varphi$ and $\psi$ range over
[discounted LTL formulas](discounted-ltl-formulas.md) over $AP$ and $\mathcal{D}$.

- $V_i(\top) = 1$. For $p \in AP$, $V_i(p) = 1$ if $p \in \pi_i$ and $0$ otherwise.
- $V_i(\neg\varphi) = 1 - V_i(\varphi)$.
- $V_i(\varphi \vee \psi) = \max(V_i(\varphi), V_i(\psi))$.
- $V_i(X\varphi) = V_{i+1}(\varphi)$.
- $V_i(\varphi \oplus \psi) = (V_i(\varphi) + V_i(\psi))/2$.

For ordinary until take $T = U$ and $w(n) = 1$ for every delay $n \in \mathbb{N}$.
For discounted until take $T = U_\eta$ and $w(n) = \eta(n)$, where
$\eta \in \mathcal{D}$. In both cases,

$$
V_i(\varphi \mathbin{T} \psi) = \sup_{n \in \mathbb{N}}
\min\Bigl(w(n) V_{i+n}(\psi),\; \min_{0 \le j < n} w(j) V_{i+j}(\varphi)\Bigr).
$$

The inner minimum ranges over integer delays and is $1$ for the empty prefix
$n = 0$. Each weight uses the delay from $i$, not the absolute position in $\pi$.
