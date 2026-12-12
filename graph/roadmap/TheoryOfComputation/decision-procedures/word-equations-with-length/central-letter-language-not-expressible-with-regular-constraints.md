# A language with a central letter not expressible by word equations with regular constraints

Regular constraints do not let word equations express the language of words in which a given letter sits exactly in the middle.

There is a constant $N$ such that the following holds for every finite alphabet $\Sigma$ with more than $N$ letters, that is, every "sufficiently large" finite alphabet. Let $c \in \Sigma$. The language

$$\{ucv : u, v \in \Sigma^*,\ |u| = |v|\}$$

is not expressible in WE + REG over $\Sigma$: there is no formula $\psi$ of WE + REG with a variable $x$ such that $\{h(x) : h \text{ an assignment satisfying } \psi\} = \{ucv : u, v \in \Sigma^*,\ |u| = |v|\}$.

## Depends on

- [Languages expressible by word equations with length and regular constraints](expressible-languages-of-word-equation-logics.md)

## Proof depends on

None.

## Sources

- Joel D. Day, Vijay Ganesh, Nathan Grewal, Matthew Konefal and Florin Manea, "A Closer Look at the Expressive Power of Logics Based on Word Equations", *Theory of Computing Systems* 68:322–379, 2024, <https://doi.org/10.1007/s00224-023-10154-8>, Remark 1 (a sufficiently large alphabet), Lemma 8 and its proof, Lemma 7 and its proof, Lemma 4, and Section 2.2 (synchronising factorisation schemes and Lemma 5, adapted from Karhumäki, Mignosi and Plandowski).
