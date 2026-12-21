# Combinatorial slice-Bennequin inequality via Rasmussen's s-invariant

For any $n$-strand braid $\beta$ ($n \ge 1$) of writhe $w(\beta)$ whose closure $\widehat{\beta}$ is a knot, Rasmussen's $s$-invariant refines Rudolph's slice-Bennequin inequality: $w(\beta) - n \le s(\widehat{\beta}) - 1 \le 2 g_4(\widehat{\beta}) - 1$.

**Theorem (Rudolph 1993; Shumakovitch 2007, Theorem 1.B; Plamenevskaya 2006, Proposition 4).** Let $n \ge 1$ and let $\beta = \sigma_{i_1}^{\epsilon_1} \cdots \sigma_{i_m}^{\epsilon_m} \in B_n$ ($\epsilon_k \in \{+1, -1\}$) be an $n$-strand braid with exponent sum (algebraic writhe) $w(\beta) = \sum_{k=1}^m \epsilon_k = n_+(\beta) - n_-(\beta)$ whose braid closure $\widehat{\beta}$ is a single-component smooth knot. Then:

$$
w(\beta) - n + 1 \le s(\widehat{\beta}) \le 2 g_4(\widehat{\beta}),
$$

or equivalently, in terms of the combinatorial braid self-linking number $\mathrm{sl}(\beta) = w(\beta) - n$,

$$
\mathrm{sl}(\beta) = w(\beta) - n \le s(\widehat{\beta}) - 1 \le 2 g_4(\widehat{\beta}) - 1.
$$

Moreover, if $\beta$ is a positive braid ($n_-(\beta) = 0$) or more generally a quasipositive braid (a product of conjugates of positive Artin generators $\sigma_i$), then equality holds in $w(\beta) - n + 1 = s(\widehat{\beta}) = 2 g_4(\widehat{\beta})$. Changing the $n_-(\beta)$ negative crossings of $\beta$ to positive crossings yields a positive braid $\beta_+$ with $c(\beta_+) = n_+(\beta) + n_-(\beta)$ crossings and $n$ Seifert circles, giving $s(\widehat{\beta_+}) = c(\beta_+) - n + 1$, and applying the crossing-change bound $s(\widehat{\beta_+}) - s(\widehat{\beta}) \le 2 n_-(\beta)$ immediately yields $s(\widehat{\beta}) \ge n_+(\beta) - n_-(\beta) - n + 1 = w(\beta) - n + 1$.

## Depends on

- [Polyline closure of a braid word](../knots-links-and-ambient-isotopy/braid-closure.md)
- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)

## Proof depends on

- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [Rasmussen's s-invariant for positive knot diagrams](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-positive-diagrams.md)
- [Crossing-change inequality for Rasmussen's s-invariant](../lee-deformation-and-rasmussen-invariant/rasmussen-s-invariant-crossing-change-bound.md)
- [Filtration shift of a Lee movie](../lee-deformation-and-rasmussen-invariant/filtration-shift-of-a-lee-movie.md)
- [Lee isomorphism for a connected knot cobordism](../lee-deformation-and-rasmussen-invariant/lee-isomorphism-for-a-connected-knot-cobordism.md)

## Sources

- L. Rudolph, *Quasipositivity as an obstruction to sliceness*, Bull. Amer. Math. Soc. (N.S.) 29 (1993), no. 1, 51-59, [doi:10.1090/S0273-0979-1993-00397-5](https://doi.org/10.1090/S0273-0979-1993-00397-5).
- A. Shumakovitch, *Rasmussen invariant, slice-Bennequin inequality, and sliceness of knots*, J. Knot Theory Ramifications 16 (2007), no. 10, 1403-1412, Theorem 1.B, [doi:10.1142/S0218216507005889](https://doi.org/10.1142/S0218216507005889).
- O. Plamenevskaya, *Transverse knots and Khovanov homology*, Math. Res. Lett. 13 (2006), no. 4, 571-586, Proposition 4, [doi:10.4310/MRL.2006.v13.n4.a7](https://doi.org/10.4310/MRL.2006.v13.n4.a7).
