# Kučera–Slaman theorem on left-c.e. random reals

Every left-computably-enumerable Martin-Löf random real is Solovay complete: it approximates at least as well as any other left-c.e. real, up to a constant factor.

**Theorem (Kučera and Slaman, 2001).** A real $\alpha \in (0,1)$ is *left-c.e.* if $\{q \in \mathbb{Q} : q < \alpha\}$ is computably enumerable. For left-c.e. reals $\beta, \alpha$, write $\beta \le_S \alpha$ (*Solovay reducibility*) if there are a constant $c > 0$ and a partial computable $f : \mathbb{Q} \rightharpoonup \mathbb{Q}$ such that for every rational $q < \alpha$, $f(q)$ is defined, $f(q) < \beta$, and $\beta - f(q) < c\,(\alpha - q)$. If $\alpha$ is left-c.e. and its binary expansion is Martin-Löf random, then $\beta \le_S \alpha$ for every left-c.e. real $\beta$.

## Expansion

Fix computable increasing rational approximations $\alpha_s \to \alpha$ and $\beta_s \to \beta$. Build a Martin-Löf test: whenever $\beta$ increases by $\beta_{s+1} - \beta_s$ at a stage where the current $\alpha$-approximation has not moved by a proportional amount, enumerate into $U_c$ an interval of length proportional to $2^{-c}(\beta_{s+1} - \beta_s)$ just to the right of $\alpha_s$. The total measure enumerated into $U_c$ is bounded by $2^{-c}\beta$, so $(U_c)$ is a test; since $\alpha$ is random it avoids some $U_c$, which forces $\alpha$ to keep pace with $\beta$ and yields the reduction $f$ with constant about $2^c$.

Key unstated prerequisites needed before this node is ready for formalization:

- Left-c.e. reals and their computable approximations from below
- Solovay reducibility
- Martin-Löf tests built from intervals of the unit interval

## Depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Σ₁ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Martin-Löf tests](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md)

## Proof depends on

- [Martin-Löf random binary sequences](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-random.md)
- [Σ₁ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Martin-Löf tests](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/normal-numbers/is-martin-lof-test.md)

## Sources

- A. Kučera and T. A. Slaman, "Randomness and recursive enumerability", *SIAM Journal on Computing* 31 (2001), 199–211, [https://doi.org/10.1137/S0097539799357441](https://doi.org/10.1137/S0097539799357441) (main theorem).
