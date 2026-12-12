# The odd primes where $(2p, q)_\ell = -1$, in explicit form

Let $p, q$ be nonzero
rationals with $\mathbb{P}(p) \subseteq \mathbb{P}^{[1]}(p)$ and
$\mathbb{P}(q) \subseteq \mathbb{P}^{[1]}(q) \cup \mathbb{P}^{[3]}(q)$, where $\mathbb{P}(x)$
(`Rat.oddValuationPrimes`) is the set of primes $r$ with $v_r(x)$ odd and $\mathbb{P}^{[k]}(x)$
(`Rat.oddValuationPrimesMod`) its subset of primes $r \equiv k \pmod 8$, and with
$p = 2 x^2 (1 + j)$ for some $x \in \mathbb{Q}$ and
$j \in \bigcap_{r \in \mathbb{P}^{[3]}(q)} r\,\mathbb{Z}_{(r)}$ (`Rat.idealAtPrimes`). If $\ell$ is
an odd prime with $(2p, q)_\ell = -1$, then $\ell \equiv 1$ or $3 \pmod 8$ and
$\ell \notin \mathbb{P}^{[3]}(q)$.

These hypotheses are the consequences of $(p, q) \in \Psi$ used in the source; the set $\Psi$ of
Corollary 15 is not yet formalized. That $x \ne 0$ follows from $p \ne 0$, so it is not a
hypothesis.

The proof: if $\ell \equiv 3 \pmod 8$ and $v_\ell(q)$ is odd, then $|j|_\ell < 1$ and
$2p = (2x)^2 (1 + j)$ with $1 + j \equiv 1 \pmod \ell$ a unit, so
$(2p, q)_\ell = (1 + j, q)_\ell = 1$ by `padicHilbertSymbol.eq_formula_of_ne_two`. Otherwise, if
$v_\ell(p) = v_\ell(2p)$ and $v_\ell(q)$ were both even, the same formula would give
$(2p, q)_\ell = 1$; so one of them is odd, and the hypotheses give $\ell \equiv 1$ or $3 \pmod 8$.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2, p. 13, Corollary 15: "$\Phi_k := \{p \in \mathbb{Q}^{>0} \mid p \equiv k \pmod{8\mathbb{Z}_{(2)}}$ and $\mathbb{P}(p) \subseteq \mathbb{P}^{[1]} \cup \mathbb{P}^{[k]}\}$, $\Psi := \{(p, q) \in \Phi_1 \times \Phi_3 \mid p \in 2 \cdot (\mathbb{Q}^\times)^2 \cdot (1 + J(R^{[3]}_q))\}$", with $\mathbb{P}(p) := \{l \in \mathbb{P} \mid v_l(p)$ is odd$\}$ and $\mathbb{P}^{[k]}(p) := \mathbb{P}(p) \cap \mathbb{P}^{[k]}$, $\mathbb{P}^{[k]} := \{l \in \mathbb{P} \mid l \equiv k \bmod 8\}$ (Definition 9, p. 9), and $J(R^{[3]}_q) = \bigcap_{l \in \mathbb{P}^{[3]}(q)} l\,\mathbb{Z}_{(l)}$ for $q \in \Phi_3$ (proof of Corollary 15(b), p. 14); and pp. 14–15, proof of Proposition 16(a): "there must also be an odd prime $l$ such that $(2p, q)_l = -1$. By definition of $\Psi$ and, again, by Observation 5, this implies that $l \in \{1, 3\} + 8\mathbb{Z}_{(2)}$ and $l \notin \mathbb{P}^{[3]}(q)$."
