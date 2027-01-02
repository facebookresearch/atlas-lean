# Young's axiomatization of scoring rules

Over variable electorates, the anonymous and neutral social choice correspondences that are consistent under merging electorates are exactly the composite scoring rules; adding continuity leaves exactly the single-vector scoring rules.

**Setting.** Let $A$ be finite with $m=|A|\ge 2$. Profiles are anonymous vectors $\mathbf{n}\in\mathbb{Z}_{\ge 0}^{\mathcal{L}(A)}\setminus\{0\}$ (so anonymity is built in), and a social choice correspondence $f$ assigns to each profile a nonempty subset of $A$. Profiles add coordinatewise, modeling the union of disjoint electorates.

- Neutrality: $f(\pi\mathbf{n})=\pi(f(\mathbf{n}))$ for every permutation $\pi$ of $A$, acting on profiles by relabeling.
- Consistency: if $f(\mathbf{n})\cap f(\mathbf{n}')\neq\emptyset$ then $f(\mathbf{n}+\mathbf{n}')=f(\mathbf{n})\cap f(\mathbf{n}')$.
- Continuity: for all profiles $\mathbf{n},\mathbf{n}'$ there is an integer $k\ge 1$ with $f(k\mathbf{n}+\mathbf{n}')\subseteq f(\mathbf{n})$.

**Theorem (Young 1975).** A correspondence $f$ is neutral and consistent if and only if it is a composite scoring rule for some finite sequence of real score vectors $s^1,\dots,s^k\in\mathbb{R}^m$. It is neutral, consistent and continuous if and only if it is a scoring rule

$$
f(\mathbf{n})=\arg\max_{a\in A}\sum_{\sigma\in\mathcal{L}(A)} n_\sigma\, s_{\mathrm{pos}_\sigma(a)}
$$

for a single vector $s\in\mathbb{R}^m$.

**Conventions.** The vectors need not be monotone; the constant vector, which yields $f\equiv A$, is allowed. Monotone vectors $s_1\ge\dots\ge s_m$ as in the companion definition arise when a monotonicity requirement is added. The Pareto requirement alone does not force them: for $m=3$ the vector $(1,0,\tfrac14)$ never elects an alternative that another one beats on every ballot.

## Depends on

- [Positional scoring rule](positional-scoring-rule.md)

## Proof depends on

- [Positional scoring rule](positional-scoring-rule.md)

## Expansion

- Use consistency to extend $f$ to rational profiles, and show that each set $\{\mathbf{n}: a\in f(\mathbf{n})\}$ is a convex cone.
- Separate these cones by hyperplanes to obtain a linear score functional; neutrality forces it to depend only on rank positions.
- Recurse on ties to obtain a lexicographic sequence of vectors, giving the composite form.
- Show that continuity rules out any nontrivial tie-breaking vector beyond the first.

## Sources

- Young, H. P. (1975). [Social Choice Scoring Functions](https://doi.org/10.1137/0128067). SIAM Journal on Applied Mathematics 28, 824-838.
