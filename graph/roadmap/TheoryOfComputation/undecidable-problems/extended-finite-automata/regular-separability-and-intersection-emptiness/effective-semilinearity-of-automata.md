# Effective semilinearity of finite-automaton Parikh images

Given a nondeterministic finite automaton $A$ over a finite alphabet of $k\ge 1$ letters, one can
compute a finite union of linear sets in $\mathbb N^k$ equal to the Parikh image of $L(A)$. Each
word contributes the vector of its letter counts. For each linear set the output gives an offset
$b$ and a finite list of periods $p_1,\ldots,p_j$, representing exactly the vectors

$$
b+\lambda_1p_1+\cdots+\lambda_jp_j,\qquad \lambda_1,\ldots,\lambda_j\in\mathbb N.
$$

## Proof idea

One route starts with a regular expression for the automaton's language. Badban and Torabi
Dashti give a terminating reduction on regular expressions whose reduced form yields the
semilinear representation. To expand this route, specify the reduction, its termination argument,
and how the offsets and periods are read from the reduced expression.

## Depends on

- [Parikh image of a language](../../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/parikh-image.md)
- [Semilinear sets of vectors](../../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

- [Kleene's theorem: NFA languages are regex-denoted](../../../regular-languages/automata-and-expressions/kleene-s-theorem/exists-regex-of-na.md)

## Sources

- E. Kopczyński and A. W. To, [“Parikh Images of Grammars”](https://doi.org/10.1109/LICS.2010.21), LICS 2010, abstract (effective semilinear representations for NFA languages).
- J. Esparza, P. Ganty, S. Kiefer and M. Luttenberger, [“Parikh’s theorem: A simple and direct automaton construction”](https://www.sciencedirect.com/science/article/pii/S0020019011000822), *Information Processing Letters* 111 (2011); [full version, arXiv:1006.3825v3](https://arxiv.org/abs/1006.3825v3), §3, opening paragraph (algorithms from regular expressions or automata).
- B. Badban and M. Torabi Dashti, [“Semi-linear Parikh Images of Regular Expressions via Reduction”](https://doi.org/10.1007/978-3-642-15155-2_57), MFCS 2010, pp. 653–664, abstract (the regular-expression reduction).
