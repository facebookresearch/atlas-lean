# The $2$-adic Hilbert symbol of two rationals

For $a, b \in \mathbb{Q}^\times$, write
$\alpha = v_2(a)$, $\beta = v_2(b)$, and let $\bar u, \bar v \in \{0, \dots, 7\}$ be the
representatives of `residueUnitPartModEight a` and `residueUnitPartModEight b`, the odd parts of
$a$ and $b$ modulo $8$. Then the $2$-adic Hilbert symbol of the images of $a, b$ in $\mathbb{Q}_2$
is

$$(a, b)_2 = (-1)^{\varepsilon(\bar u)\varepsilon(\bar v) + |\alpha|\omega(\bar v) +
  |\beta|\omega(\bar u)},$$

with $\varepsilon(\bar u) = (\bar u - 1)/2$ and $\omega(\bar u) = (\bar u^2 - 1)/8$ computed in
$\mathbb{N}$. Taking $|\alpha|, |\beta|$ leaves the sign unchanged. This is
`padicHilbertSymbol.eq_formula_two` for $a = 2^{v_2(a)} u$.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Observation 5, p. 5: "For $p = 2$, the formula is $(a, b)_2 = (-1)^{\epsilon(u)\epsilon(v) + \alpha\omega(v) + \beta\omega(u)}$, where $\omega(u) := \frac{u^2 - 1}{8} \bmod 2$", from Theorem 1 of Chapter III of Serre's *A Course in Arithmetic*.
