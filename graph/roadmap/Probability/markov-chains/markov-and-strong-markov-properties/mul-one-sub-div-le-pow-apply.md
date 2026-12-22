# Entering a set from outside under a drift condition

Let $\kappa$ be a Markov kernel on
$S$, let $A \subseteq S$ be measurable, and let $V : S \to \mathbb R$ be nonnegative with
$\int V \, d\kappa(x) \le V(x) - \delta$ (and $V$ integrable against $\kappa(x)$) for every
$x \notin A$, where $\delta > 0$, and with $V(x) > L$ for every $x \notin A$, where $L > 0$. If
the chain started anywhere in $A$ is in $A$ at every time with probability at least
$\varepsilon \ge 0$, then for $x \notin A$ and every $n$,

$$\varepsilon \Bigl(1 - \frac{V(x)}{L + n \delta}\Bigr) \le P_x(S_n \in A) = \kappa^n(x, A).$$

## Sources

- derived here, by induction on $n$. The bound has the form of the second part of Lemma 2 of S. Fischer, S. Bernard, G. Beslon and C. Knibbe, Bull. Math. Biol. 76(9) (2014) 2249–2291, PMC4153982 (not read; unverified), which is stated there for their genome-size chain, with $V = \log$ and $A = \{s \le \tilde s\}$.
