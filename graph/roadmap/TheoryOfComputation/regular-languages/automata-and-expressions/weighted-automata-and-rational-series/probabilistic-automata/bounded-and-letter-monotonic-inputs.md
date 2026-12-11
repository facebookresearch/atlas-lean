# Bounded and letter monotonic input languages

Let $\Sigma$ be a finite nonempty alphabet. A language $L\subseteq\Sigma^*$ is *bounded* if there are nonempty words $u_1,\ldots,u_m\in\Sigma^+$ such that

$$
L\subseteq u_1^*u_2^*\cdots u_m^*.
$$

Here a word in the product has the form $u_1^{k_1}\cdots u_m^{k_m}$ with each $k_i\ge 0$. The language is *letter monotonic* if the $u_i$ can be chosen to be single letters. Both definitions require containment, not equality with the product.

## Depends on

- [The Kleene star of a one-letter word](../../../../context-free-languages/closure-and-pumping/non-closure-of-context-free-languages/mem-kstar-singleton.md)

## Proof depends on

This is a definition.

## Sources

- Paul C. Bell, [“Polynomially ambiguous probabilistic automata on restricted languages”](https://doi.org/10.1016/j.jcss.2022.02.002), *Journal of Computer and System Sciences* 127 (2022), 53–65, §2.2, definitions of bounded and letter monotonic languages. [Author’s manuscript](https://researchonline.ljmu.ac.uk/id/eprint/16436/1/BellJCSS.pdf).
