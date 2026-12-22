# Evaluate the same seeded functional at every label

Given a binary coordinate bijection $\phi$ of a field $E$ of dimension $m$, use $s$ blocks of
$m$ seed bits as the coefficients of a binary linear functional on the odd-power features.
At label $x\in E$, return that functional plus a common shift bit $b$. Setting $b=0$ gives the
even-strength sampler; drawing $b$ independently gives its odd-strength extension.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §5.4, Exercises 5.11(5), p. 105, and 5.15, p. 107; the latter asks for a shorter k-wise-independent bit sampler using the BCH redundancy bound; here the same seeded binary functional is used at all labels; the odd-strength variant adds one shared independent fair bit.
