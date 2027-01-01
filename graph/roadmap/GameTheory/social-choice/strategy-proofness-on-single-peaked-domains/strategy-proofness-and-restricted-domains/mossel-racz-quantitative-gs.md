# Mossel-Racz quantitative Gibbard-Satterthwaite

A voting rule on at least three alternatives that is far from every non-manipulable rule can be manipulated at a random profile with probability bounded below by a polynomial in the distance, the inverse number of voters and the inverse number of alternatives.

**Setting.** Let $n\ge 1$ voters rank $q\ge 3$ alternatives by linear orders, with the profile $\sigma$ uniformly random. A social choice function $f$ maps profiles to alternatives. It is *manipulable at* $\sigma$ if some voter $i$ and order $\sigma'_i$ give $f(\sigma'_i,\sigma_{-i})$ strictly above $f(\sigma)$ in $\sigma_i$. Let $\mathrm{NONMANIP}$ be the set of non-manipulable functions: those in which a fixed voter's favourite among a fixed nonempty set is chosen (constant functions included), and those with a two-element range $\{a,b\}$ in which the outcome depends only on which voters prefer $a$ to $b$ and stays $a$ when more voters prefer $a$. A two-element range alone is not enough: choosing the one of $a,b$ that voter 1 ranks lower is manipulable. Let

$$
D(f)=\min_{g\in\mathrm{NONMANIP}}\Pr[f(\sigma)\ne g(\sigma)].
$$

**Theorem (Mossel-Rácz 2015).** There is a polynomial $p$ with positive values on positive arguments such that for all $n\ge 1$, $q\ge 3$, $\varepsilon>0$ and every $f$ with $D(f)\ge\varepsilon$,

$$
\Pr[f \text{ is manipulable at } \sigma]\ \ge\ p\bigl(\varepsilon,\tfrac1n,\tfrac1q\bigr).
$$

No neutrality assumption is needed.

## Expansion

- Reduce manipulation probability to boundaries between outcome regions in the space of rankings, refined by adjacent transpositions.
- Use isoperimetric and reverse hypercontractive inequalities on the product of permutation spaces to show large boundaries unless the function is close to a nonmanipulable one.
- Handle the absence of neutrality by a careful analysis of local dictators and of functions with small range, giving polynomial bounds.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Mossel and Rácz (2015), A quantitative Gibbard-Satterthwaite theorem without neutrality, Combinatorica 35, 317-387](https://doi.org/10.1007/s00493-014-2979-5)
