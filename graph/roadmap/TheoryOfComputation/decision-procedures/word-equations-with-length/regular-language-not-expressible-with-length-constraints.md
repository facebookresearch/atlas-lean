# A regular language not expressible by word equations with length constraints

Length constraints do not let word equations express the regular language of words over two letters followed by a third letter.

There is a constant $N$ such that the following holds for every finite alphabet $\Sigma$ with more than $N$ letters, that is, every "sufficiently large" finite alphabet. Let $a, b, c$ be three distinct letters of $\Sigma$. The language

$$\{vc : v \in \{a, b\}^*\}$$

is not expressible in WE + LEN over $\Sigma$: there is no formula $\psi$ of WE + LEN with a variable $x$ such that $\{h(x) : h \text{ an assignment satisfying } \psi\} = \{vc : v \in \{a, b\}^*\}$.

## Depends on

- [Languages expressible by word equations with length and regular constraints](expressible-languages-of-word-equation-logics.md)

## Proof depends on

None.

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Remark 1 (a sufficiently large alphabet), Lemma 6 and its proof, and Section 2.2 (synchronising factorisation schemes and Lemma 5, which the proof uses, adapted from Karhumäki, Mignosi and Plandowski).
