# Level-1 inequality for Boolean functions

There is a universal constant $c$ such that every non-constant $f : \{-1, 1\}^n \to \{-1, 1\}$ has [level-1 weight](noise-sensitivity-and-influences-on-the-boolean-cube.md)

$$\mathrm{W}^1[f] \le c \cdot \operatorname{Var}[f]^2 \log\bigl(2 / \operatorname{Var}[f]\bigr),$$

that is, $\mathrm{W}^1[f] \le \operatorname{Var}[f]^2 \cdot O(\log(2/\operatorname{Var}[f]))$. The same bound holds for $f + a$ for every constant $a$, since adding a constant changes neither $\mathrm{W}^1$ nor the variance.

## Remarks

The source's claims beyond the statement above. Kindler and O'Donnell write: "The Level 1 Inequality has a 5-line proof using nothing more than the Chernoff bound; see, e.g., [22, Proposition 2.2]. One may check that the constant in the $O(\cdot)$ may be taken to be 9." (Section 3.3), where [22] is M. Talagrand, "How much are increasing sets positively correlated?", *Combinatorica* 16(2):243–258, 1996.

## Depends on

- [Noise sensitivity, Fourier weights and influences on the Boolean cube](noise-sensitivity-and-influences-on-the-boolean-cube.md)

## Sources

- G. Kindler and R. O'Donnell, "Gaussian noise sensitivity and Fourier tails", *Proceedings of the 27th IEEE Conference on Computational Complexity (CCC 2012)*, pp. 137–147, <https://doi.org/10.1109/CCC.2012.35>; read in the authors' version dated December 8, 2011, <https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf>, whose numbering the locators follow: the Level 1 Inequality and Remark 3.3 (Section 3.3).
