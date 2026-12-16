# Spectral norm of planted-clique noise is O(sqrt n)

There is an absolute constant $C>0$ such that for every $n \ge 1$, every planted set $S$ and every $t > 0$, the noise matrix $W$ of $G(n,1/2,S)$ satisfies

$$
\Pr\bigl[\|W\|_{2 \to 2} > C(\sqrt n + t)\bigr] \le 4e^{-t^2};
$$

in particular $\Pr\bigl[\|W\|_{2 \to 2} > 2C\sqrt n\bigr] \le 4e^{-n}$.

## Sources

- Noga Alon, Michael Krivelevich and Benny Sudakov, "Finding a large hidden clique in a random graph", Random Structures & Algorithms 13(3-4), 1998.
- R. Vershynin, "High-Dimensional Probability: An Introduction with Applications in Data Science", Cambridge University Press, 2018, Corollary 4.4.8 (with Theorem 4.4.5 and Example 2.5.8(c)).
