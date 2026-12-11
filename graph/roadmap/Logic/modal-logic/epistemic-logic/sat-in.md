# Satisfaction of PPAL* formulas

**Satisfaction of PPAL* formulas.** Let $M$ be a parameterized Kripke structure with states
$S$, let $P \subseteq S$ be the states of a substructure, $s$ a state and $\mu$ a valuation of the
index variables in $\mathbb{N}$. Satisfaction of a PPAL* formula at $s$ in the substructure on
$P$ is defined by recursion on the formula: $\top$ holds; $\varphi \wedge \psi$ when both hold;
$\neg\varphi$ when $\varphi$ does not; $\exists i\, \varphi$ when $\varphi$ holds with $i$ valued
at some $n < |s|$; $i = 0$, $i \bmod k = 0$ and $i = j + k$ when $\mu(i) = 0$,
$\mu(i) \bmod k = 0$ and $\mu(i) = \mu(j) + k$, with $n \bmod 0 = n$, so that $i \bmod 0 = 0$
holds when $\mu(i) = 0$; $p_i$ when $p \in L_{\mu(i)}(s)$;
$\langle i \rangle \varphi$ when some state $t \in P$ with $s \to_{\mu(i)} t$ satisfies
$\varphi$; $\{\varphi!\}\psi$ when, if $\varphi$ holds at $s$, then $\psi$ holds at $s$ in the
substructure on the states of $P$ that satisfy $\varphi$ with the valuation $\mu$;
$\{\varphi!\}^0 \psi$ when $\psi$ holds, and $\{\varphi!\}^{k+1}\psi$ when, if $\varphi$ holds at
$s$, then $\{\varphi!\}^k \psi$ holds in that substructure; and $\{\varphi!\}^* \psi$ when
$\{\varphi!\}^k \psi$ holds for some $k \in \mathbb{N}$.

## Sources

- introduced here, for the satisfaction relation of D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262, Definitions 3.4 and 4.4 (numbering of arXiv:2102.04361v3, the version read), which is defined there for valuations of the free index variables below $|s|$.
