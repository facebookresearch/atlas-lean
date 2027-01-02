# Serre–Cartan admissible basis of the Steenrod algebra

The admissible monomials form an $\mathbb{F}_p$-vector space basis of the mod-$p$ Steenrod algebra $\mathcal{A}_p$, and the canonical evaluation map identifies $\mathcal{A}_p$ with the full algebra $H^*(H\mathbb{F}_p; \mathbb{F}_p) = [H\mathbb{F}_p, H\mathbb{F}_p]^*$ of all stable mod-$p$ cohomology operations.

Fix a prime $p$.

1. For $p = 2$, call a finite sequence $I = (i_1, i_2, \dots, i_r)$ of positive integers **admissible** if $i_k \ge 2 i_{k+1}$ for every $1 \le k < r$ (including the empty sequence representing $1 = \operatorname{Sq}^0$). The monomials

$$
\operatorname{Sq}^I = \operatorname{Sq}^{i_1} \operatorname{Sq}^{i_2} \cdots \operatorname{Sq}^{i_r}
$$

indexed by all admissible sequences $I$ form an $\mathbb{F}_2$-basis of $\mathcal{A}_2$. Writing $|I| = \sum_{k=1}^r i_k$ for the total degree of $I$, define the **excess** of $I$ by $e(I) = \sum_{k=1}^{r-1} (i_k - 2 i_{k+1}) + i_r = 2 i_1 - |I|$ (with $e(\varnothing) = 0$). For every $n \ge 1$, Serre's theorem gives $H^*(K(\mathbb{F}_2, n); \mathbb{F}_2) \cong \mathbb{F}_2[\operatorname{Sq}^I \iota_n : I \text{ admissible}, \, e(I) < n]$.
2. For an odd prime $p$, call $I = (\varepsilon_0, s_1, \varepsilon_1, \dots, s_r, \varepsilon_r)$ with $\varepsilon_k \in \{0, 1\}$ and $s_k \ge 1$ **admissible** if $s_k \ge p s_{k+1} + \varepsilon_k$ for all $1 \le k < r$. The monomials $\beta^{\varepsilon_0} P^{s_1} \beta^{\varepsilon_1} \cdots P^{s_r} \beta^{\varepsilon_r}$ form an $\mathbb{F}_p$-basis of $\mathcal{A}_p$.
3. Every stable mod-$p$ cohomology operation is a unique $\mathbb{F}_p$-linear combination of admissible monomials; equivalently, evaluation on the fundamental class $\iota \in H^0(H\mathbb{F}_p; \mathbb{F}_p)$ defines a graded algebra isomorphism

$$
\mathcal{A}_p \xrightarrow{\;\sim\;} H^*(H\mathbb{F}_p; \mathbb{F}_p) = [H\mathbb{F}_p, H\mathbb{F}_p]^*,
$$

and the Adem relations form a complete set of defining relations for $\mathcal{A}_p$.

## Expansion

Break the proof into: (1) inductive Serre spectral sequence computation of $H^*(K(\mathbb{F}_2, n); \mathbb{F}_2)$ (Serre 1953) and $H^*(K(\mathbb{F}_p, n); \mathbb{F}_p)$ (Cartan 1954) via Borel's transgression theorem on the path-loop fibrations $K(\mathbb{F}_p, n-1) \to PK(\mathbb{F}_p, n) \to K(\mathbb{F}_p, n)$; (2) spanning of $\mathcal{A}_p$ by admissible monomials through iterative reduction via the Adem relations; and (3) linear independence of admissible monomials by evaluating on $H^*((\mathbb{RP}^\infty)^m; \mathbb{F}_2)$ (or $H^*(B(\mathbb{Z}/p)^m; \mathbb{F}_p)$) for $m \gg 0$ and passing to the inverse limit $n \to \infty$.

## Depends on

- [The mod-p Steenrod algebra](steenrod-algebra.md)
- [Eilenberg–MacLane spectra](../spectra-and-framed-bordism/eilenberg-maclane-spectrum.md)
- [Classification of unstable cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operations-classification.md)

## Proof depends on

- [The mod-p Steenrod algebra](steenrod-algebra.md)
- [Mod-2 Adem relations](adem-relations-mod-two.md)
- [Odd-prime Steenrod reduced powers and Adem relations](steenrod-reduced-powers-odd-prime.md)
- [Cohomological Serre spectral sequence](../../spectral-sequences/cohomological-serre-spectral-sequence.md)
- [Linear independence detected by a linear map](../../../../LinearAlgebra/bases-and-dimension/linear-independence/independence-from-a-linear-image.md), for the evaluation maps in step (3).
- [Linear independence on finite subfamilies](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/finite-subfamily-test.md), for the finite families in step (3).

## Sources

- J.-P. Serre, [“Cohomologie modulo 2 des complexes d'Eilenberg–MacLane”](https://doi.org/10.1007/BF02564562), *Commentarii Mathematici Helvetici* **27** (1953), 198–232, Theorem 2 and Proposition 1.
- H. Cartan, [“Sur les groupes d'Eilenberg–MacLane II”](https://doi.org/10.1073/pnas.40.8.704), *Proceedings of the National Academy of Sciences* **40** (1954), 704–707.
- N. E. Steenrod and D. B. A. Epstein, [*Cohomology Operations*](https://doi.org/10.1515/9781400881734), Annals of Mathematics Studies **50**, Princeton University Press, 1962, Chapter II, Theorem 3.1, and Chapter VI, Theorem 2.5.
