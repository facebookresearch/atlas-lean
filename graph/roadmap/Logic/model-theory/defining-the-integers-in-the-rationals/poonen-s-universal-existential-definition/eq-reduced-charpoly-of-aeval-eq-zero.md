# For $\alpha \notin K$, a monic quadratic vanishing at $\alpha$ is its reduced characteristic polynomial

**For $\alpha \notin K$, a monic quadratic vanishing at $\alpha$ is its reduced characteristic
polynomial.** Let $a, b$ be elements of a field $K$ and let $\alpha \in$ `ℍ[K,a,b]` not lie in
$K$. If $g \in K[x]$ is monic of degree $2$ with $g(\alpha) = 0$, then
$g = x^2 - \operatorname{trd}(\alpha)\, x + \operatorname{nrd}(\alpha)$, with
$\operatorname{trd}(\alpha) = 2x_1$ and
$\operatorname{nrd}(\alpha) = x_1^2 - a x_2^2 - b x_3^2 + ab x_4^2$ for
$\alpha = x_1 + x_2 i + x_3 j + x_4 ij$.

The proof: $g$ minus the reduced characteristic polynomial has degree at most $1$ and vanishes at
$\alpha$, so it is $0$ as $\alpha \notin K$.

## Sources

- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021, <https://doi.org/10.1007/978-3-030-56694-4>, 3.3.9, p. 39: for an algebra with a standard involution over a field $F$, "When $\alpha \notin F$, the reduced characteristic polynomial of $\alpha$ is its minimal polynomial, since if $\alpha$ satisfies a polynomial of degree 1 then $\alpha \in F$." B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.1, p. 2 of the author's version with the corrections of April 15, 2019, applies reduced characteristic polynomials in the local algebra $H_{a,b} \otimes \mathbb{Q}_p$.
