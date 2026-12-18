# Kannan's theorem: Σ₂ᵖ ∩ Π₂ᵖ lacks fixed-polynomial-size circuits

Kannan's theorem gives fixed-polynomial circuit lower bounds inside the second level of the polynomial hierarchy: for each fixed exponent, some language in both Sigma-2 and Pi-2 has no circuits of that polynomial size.

**Theorem (Kannan, 1982).** For every integer $k \ge 1$ there is a language $L_k \in \Sigma_2^p \cap \Pi_2^p$ such that for no constant $a$ is there a family of Boolean circuits $(C_n)_{n \ge 1}$ over the basis $\{\wedge, \vee, \neg\}$ of fan-in at most two with $|C_n| \le a n^k$ for all $n$ deciding $L_k$; that is, $L_k \notin \mathrm{SIZE}(O(n^k))$.

## Expansion

Fix $k$ and let $m(n) = \lceil (k+2)\log_2 n \rceil$. By counting, for all large $n$ there is a Boolean function of $m(n)$ variables that has no circuit of size $n^{k+1}$, since there are $2^{2^{m}} \ge 2^{n^{k+2}}$ such functions but only $2^{O(n^{k+1}\log n)}$ circuits of size $n^{k+1}$. Let $A$ be the language of strings $x$ of length $n$ such that the lexicographically first truth table $T$ of length $2^{m(n)}$ (polynomial in $n$) with no circuit of size $n^{k+1}$ satisfies $T(x_1 \cdots x_{m(n)}) = 1$. Since $T$ has polynomial length, $A \in \Sigma_4^p$ by quantifying over $T$, over circuits of size $n^{k+1}$, over smaller tables and over their circuits; and $A \notin \mathrm{SIZE}(O(n^k))$, because any circuit for $A$ restricted to the first $m(n)$ inputs computes $T$. Case split: if $\mathrm{SAT}$ has polynomial-size circuits, the Karp–Lipton theorem gives $\mathrm{PH} = \Sigma_2^p \cap \Pi_2^p$, so $L_k = A$ works; otherwise $\mathrm{SAT} \notin \mathrm{SIZE}(O(n^k))$ and $L_k = \mathrm{SAT} \in \mathrm{NP} \subseteq \Sigma_2^p \cap \Pi_2^p$.

Key unstated prerequisites needed before this node is ready for formalization:

- Counting circuits of a given size versus Boolean functions on few variables.
- Defining the lexicographically first hard polynomial-length truth table with a bounded number of quantifier alternations.
- The Karp–Lipton collapse used in the case split.

## Depends on

- [The first level of the polynomial hierarchy is NP, and each level lies in the next universal level](../../complexity-classes/polynomial-hierarchy/sigma-one-is-np-and-alternation-levels.md)
- [Polynomial time with polynomial advice](../../complexity-classes/time-and-space-complexity-classes/ppoly.md)

## Proof depends on

- [The first level of the polynomial hierarchy is NP, and each level lies in the next universal level](../../complexity-classes/polynomial-hierarchy/sigma-one-is-np-and-alternation-levels.md)
- [Polynomial time with polynomial advice](../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [Karp-Lipton theorem: NP in P/poly collapses PH](../../complexity-classes/karp-lipton.md)

## Sources

- R. Kannan, "Circuit-size lower bounds and non-reducibility to sparse sets", Information and Control 55(1–3) (1982), 40–56, [doi:10.1016/S0019-9958(82)90382-5](https://doi.org/10.1016/S0019-9958%2882%2990382-5) (main theorem).
