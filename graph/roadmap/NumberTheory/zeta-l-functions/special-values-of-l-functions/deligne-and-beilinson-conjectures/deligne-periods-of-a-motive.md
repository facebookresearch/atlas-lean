# Deligne periods of a pure motive

For a critical pure motive $M$ over $\mathbb{Q}$ with coefficients in $E$, the Betti–de Rham comparison isomorphism restricts to two canonical isomorphisms $I^\pm$ whose determinants define Deligne's periods $c^+(M)$ and $c^-(M)$ in $(E \otimes_{\mathbb{Q}} \mathbb{C})^\times / E^\times$.

**Definition (Deligne periods $c^\pm(M)$).** Let $M$ be a pure motive over $\mathbb{Q}$ of weight $w \in \mathbb{Z}$ with coefficients in a number field $E$, Betti realization $H_B(M)$ (a finite-dimensional $E$-vector space with involution $F_\infty$), and de Rham realization $H_{\mathrm{dR}}(M)$ (a finite-dimensional filtered $E$-vector space with decreasing Hodge filtration $F^\bullet H_{\mathrm{dR}}(M)$), equipped with the $E \otimes_{\mathbb{Q}} \mathbb{C}$-linear comparison isomorphism

$$
I_\infty \colon H_B(M) \otimes_{\mathbb{Q}} \mathbb{C} \xrightarrow{\;\sim\;} H_{\mathrm{dR}}(M) \otimes_{\mathbb{Q}} \mathbb{C}.
$$

Decompose $H_B(M) = H_B^+(M) \oplus H_B^-(M)$ into the $+1$ and $-1$ eigenspaces of $F_\infty$, of $E$-dimensions $d^+(M)$ and $d^-(M)$. Suppose $M$ is critical (so in particular, when $w = 2p_0$ is even and $H^{p_0, p_0}(M) \ne 0$, $F_\infty$ acts on $H^{p_0, p_0}(M)$ by a single scalar $\varepsilon \in \{+1, -1\}$). Define the Hodge filtration steps $F^+ H_{\mathrm{dR}}(M)$ and $F^- H_{\mathrm{dR}}(M)$ following Deligne (§1.7):

- if $w = 2p_0 + 1$ is **odd**, set $F^+ H_{\mathrm{dR}}(M) = F^- H_{\mathrm{dR}}(M) := F^{p_0 + 1} H_{\mathrm{dR}}(M)$;
- if $w = 2p_0$ is **even**, set $F^\varepsilon H_{\mathrm{dR}}(M) := F^{p_0} H_{\mathrm{dR}}(M)$ and $F^{-\varepsilon} H_{\mathrm{dR}}(M) := F^{p_0 + 1} H_{\mathrm{dR}}(M)$ (when $H^{p_0, p_0}(M) = 0$, these coincide).

Then $\dim_E(H_{\mathrm{dR}}(M)/F^\mp H_{\mathrm{dR}}(M)) = d^\pm(M)$, and the $E \otimes_{\mathbb{Q}} \mathbb{C}$-linear maps

$$
I^\pm(M) \colon H_B^\pm(M) \otimes_{\mathbb{Q}} \mathbb{C} \longrightarrow \bigl(H_{\mathrm{dR}}(M) / F^\mp H_{\mathrm{dR}}(M)\bigr) \otimes_{\mathbb{Q}} \mathbb{C}
$$

obtained by restricting $I_\infty$ and projecting modulo $F^\mp H_{\mathrm{dR}}(M) \otimes \mathbb{C}$ are isomorphisms. The **Deligne periods** are their determinants in $E$-rational bases of $H_B^\pm(M)$ and $H_{\mathrm{dR}}(M)/F^\mp H_{\mathrm{dR}}(M)$:

$$
c^+(M) = \det\bigl(I^+(M)\bigr), \qquad c^-(M) = \det\bigl(I^-(M)\bigr) \;\in\; (E \otimes_{\mathbb{Q}} \mathbb{C})^\times / E^\times.
$$

Under a Tate twist by $m \in \mathbb{Z}$ whenever both $M$ and $M(m)$ are critical, $H_B(M(m)) = (2\pi i)^m H_B(M)$ with $F_\infty$ twisted by $(-1)^m$, yielding

$$
c^\pm(M(m)) \equiv (2\pi i)^{m\,d^\pm(M(m))}\,c^{\pm (-1)^m}(M) \pmod{E^\times}.
$$

## Depends on

- [Critical integers of a pure motive](critical-integers-of-a-motive.md)

## Proof depends on

- [Critical integers of a pure motive](critical-integers-of-a-motive.md)

## Sources

- Pierre Deligne, *Valeurs de fonctions $L$ et périodes d'intégrales*, in *Automorphic Forms, Representations and $L$-Functions*, Proceedings of Symposia in Pure Mathematics 33, Part 2, American Mathematical Society, 1979, §1.5–§1.8 and Proposition 5.1, pp. 316–321 and 336–337, <https://doi.org/10.1090/pspum/033.2/546622>.
