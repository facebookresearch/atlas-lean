# Codes of words

A subset $Z$ of $\Gamma^*$ is a *code* if its elements satisfy no nontrivial relation: for all $x_1, \dots, x_m, y_1, \dots, y_n \in Z$, the equality $x_1 \cdots x_m = y_1 \cdots y_n$ implies $m = n$ and $x_i = y_i$ for every $i \in \{1, \dots, m\}$.

Equivalently, a code is a basis of the submonoid it generates: a set of nonempty words whose finite sequences represent each element of $Z^*$ exactly once. So $Z^*$ is a free monoid, and if $\Delta$ is an alphabet of the same size as $Z$, then the free monoids $Z^*$ and $\Delta^*$ are isomorphic.

## Depends on

- [Is Submonoid Basis](../../word-equation-algorithms/is-submonoid-basis.md)
- [Is Free Submonoid](../../word-equation-algorithms/is-free-submonoid.md)

## Proof depends on

None.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Section 6 (codes), which cites Berstel, Perrin and Reutenauer.
- Jean Berstel, Dominique Perrin and Christophe Reutenauer, *Codes and Automata*, Cambridge University Press, 2009, <https://doi.org/10.1017/CBO9781139195768>, as the source cites it for codes.
