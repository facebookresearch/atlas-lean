# Induced class function by right coset representatives

Let $G$ be a finite group, $H$ a
subgroup, $k$ a field in which the order of $H$ is invertible, and $\psi : H \to k$ a class
function on $H$. Extend $\psi$ by zero to $\varphi : G \to k$. For every choice of
representatives $s_\sigma \in \sigma$ of the right cosets $\sigma = Hx$ of $H$ in $G$ and every
$g \in G$, the induced class function, the normalized sum
$\mathrm{Ind}_H^G \varphi(g) = |H|^{-1} \sum_{x \in G} \varphi(x^{-1} g x)$, takes at $g$ the
value $\sum_\sigma \psi(s_\sigma g s_\sigma^{-1})$, the sum over the cosets $\sigma$ with
$s_\sigma g s_\sigma^{-1} \in H$.

## Remarks

Etingof et al., Theorem 4.32 (the Mackey formula), state the character form: for a representation $V$ of $H$, choose a representative $x_\sigma$ in each right coset $\sigma \in H\backslash G$; then

$$\chi_{\mathrm{Ind}_H^G V}(g) = \sum_{\sigma \in H\backslash G :\ x_\sigma g x_\sigma^{-1} \in H} \chi_V(x_\sigma g x_\sigma^{-1}),$$

with no division by the order of $H$. The Remark after it averages over the whole group, under the condition that the characteristic of the ground field is prime to $|H|$:

$$\chi_{\mathrm{Ind}_H^G V}(g) = \frac{1}{|H|} \sum_{x \in G :\ x g x^{-1} \in H} \chi_V(x g x^{-1}).$$

Serganova, Lemma 2.2, gives the induced character in left-coset notation, for a set $S$ of representatives of the left cosets $sH$:

$$\mathrm{Ind}_H^G \chi(t) = \sum_{s \in S :\ s^{-1} t s \in H} \chi(s^{-1} t s) = \frac{1}{|H|} \sum_{s \in G :\ s^{-1} t s \in H} \chi(s^{-1} t s), \qquad (2.3)$$

and the paragraph after Theorem 2.4 uses (2.3) to define $\mathrm{Ind}_H^G$ on class functions of $H$. If $r$ represents the left coset $rH$, then $s = r^{-1}$ represents the right coset $Hr^{-1}$ and $r^{-1} t r = s t s^{-1}$, so the two orientations sum exactly the same terms.

## Sources

- P. Etingof et al., Introduction to representation theory, January 10, 2011, https://math.mit.edu/~etingof/replect.pdf, Theorem 4.32 and the Remark after it, p. 55, for characters; V. Serganova, Representation theory lecture notes, week 4 (September 27, 2005), https://math.berkeley.edu/~serganov/math252/notes4.pdf, Lemma 2.2 and the definition of $\mathrm{Ind}_H^G$ on class functions after Theorem 2.4, for class functions, with representatives `r` of the left cosets `r H` (so `r⁻¹` represents the right coset `H r⁻¹`).
