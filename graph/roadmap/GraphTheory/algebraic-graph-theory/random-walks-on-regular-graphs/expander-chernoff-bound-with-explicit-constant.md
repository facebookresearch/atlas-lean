# Expander Chernoff bound with gap-dependent exponent and constant 36

Let $G$ be a regular multigraph on a finite nonempty set $V$ with a finite nonempty label set $L$, given by its rotation map: an involution of $V \times L$ that sends $(v, i)$ to $(w, j)$ when the $i$-th edge at $v$ is the $j$-th edge at $w$. Its spectral expansion $\lambda$ is the absolute one, the infimum of the $c \ge 0$ with $\mathbb E_v (Wf)(v)^2 \le c^2\, \mathbb E_v f(v)^2$ for every $f : V \to \mathbb R$ of mean zero, where $(Wf)(v)$ is the average of $f$ over the endpoints of the $|L|$ edges at $v$. Let $B \subseteq V$ have density $\beta = |B|/|V|$. For a walk with $t \ge 0$ steps from a uniform start, visiting $w_0, \dots, w_t$, each step following a uniformly random label, and every $\delta > 0$,

$$\Pr\Bigl[\Bigl|\frac{|\{i \le t : w_i \in B\}|}{t + 1} - \beta\Bigr| > \delta\Bigr] \le 2\exp\Bigl(-\frac{(1 - \lambda)\,\delta^2\,(t + 1)}{36}\Bigr).$$

## Sources

- S. Arora, B. Barak, "Computational Complexity: A Modern Approach", web draft of 2007-01-08, 2007.
- S. P. Vadhan, "Pseudorandomness", Foundations and Trends in Theoretical Computer Science, 2012.
