# Squashed entanglement: additivity, monogamy and faithfulness

Squashed entanglement $E_{\mathrm{sq}}(\rho_{AB}) = \frac{1}{2} \inf_{\rho_{ABE}} I(A:B|E)_\rho$ (infimum over finite-dimensional extensions of $\rho_{AB}$) is a faithful, convex, normalized, asymptotically continuous entanglement monotone that is strictly additive on tensor products and satisfies Koashi–Winter monogamy $E_{\mathrm{sq}}(A:BC) \ge E_{\mathrm{sq}}(A:B) + E_{\mathrm{sq}}(A:C)$.

Let $\mathcal{H}_A, \mathcal{H}_B$ be finite-dimensional complex Hilbert spaces of positive dimensions and let $\rho_{AB}$ be a density operator on $\mathcal{H}_A \otimes \mathcal{H}_B$. Using von Neumann entropy in bits, the *squashed entanglement* (Christandl–Winter 2004, Definition 1) is

$$
E_{\mathrm{sq}}(\rho_{AB}) = \frac{1}{2}\, \inf\Bigl\{ I(A : B | E)_{\rho_{ABE}} : \dim \mathcal{H}_E < \infty,\; \operatorname{Tr}_E(\rho_{ABE}) = \rho_{AB} \Bigr\},
$$

where $I(A:B|E) = S(\rho_{AE}) + S(\rho_{BE}) - S(\rho_E) - S(\rho_{ABE})$.

(Christandl–Winter 2004, Propositions 2–5 and 10; Koashi–Winter 2004; Alicki–Fannes 2004; Brandão–Christandl–Yard 2011, Corollary 1) Squashed entanglement satisfies:

**(1) Convexity, normalization and asymptotic continuity.** $E_{\mathrm{sq}}$ is convex, equals $S(\rho_A)$ on every pure state $|\psi_{AB}\rangle\langle\psi_{AB}|$ (in particular $E_{\mathrm{sq}}(|\Phi_d\rangle\langle\Phi_d|) = \log_2 d$), and is asymptotically continuous via the Alicki–Fannes–Winter continuity bound.

**(2) LOCC monotonicity, superadditivity and monogamy.** $E_{\mathrm{sq}}$ is an entanglement monotone; it is superadditive, $E_{\mathrm{sq}}(\rho_{AA':BB'}) \ge E_{\mathrm{sq}}(\rho_{AB}) + E_{\mathrm{sq}}(\rho_{A'B'})$ for every state $\rho_{AA'BB'}$ (Christandl–Winter 2004, Proposition 4), with equality on product states, $E_{\mathrm{sq}}(\rho_{A_1 B_1} \otimes \sigma_{A_2 B_2}) = E_{\mathrm{sq}}(\rho_{A_1 B_1}) + E_{\mathrm{sq}}(\sigma_{A_2 B_2})$; and obeys exact monogamy $E_{\mathrm{sq}}(\rho_{A:BC}) \ge E_{\mathrm{sq}}(\rho_{AB}) + E_{\mathrm{sq}}(\rho_{AC})$ for every tripartite state $\rho_{ABC}$.

**(3) Faithfulness.** (Brandão–Christandl–Yard 2011, Corollary 1) $E_{\mathrm{sq}}(\rho_{AB}) = 0$ if and only if $\rho_{AB}$ is separable.

## Proof sketch

Nonnegativity follows from strong subadditivity $I(A:B|E) \ge 0$, and pure-state normalization holds because any extension of a pure state $|\psi_{AB}\rangle$ factors as $|\psi_{AB}\rangle\langle\psi_{AB}| \otimes \sigma_E$, giving $\frac{1}{2}I(A:B) = S(\rho_A)$. Monogamy $E_{\mathrm{sq}}(A:BC) \ge E_{\mathrm{sq}}(A:B) + E_{\mathrm{sq}}(A:C)$ follows directly from the chain rule $I(A:BC|E) = I(A:B|E) + I(A:C|BE)$ by treating $BE$ as an extension for $AC$; subadditivity on tensor products uses product extensions while superadditivity follows from the same chain rule. Convexity uses classical-flag extensions $\sum_x p_x \rho_{ABE}^{(x)} \otimes |x\rangle\langle x|_X$, and asymptotic continuity follows from Alicki–Fannes–Winter. Faithfulness (Brandão–Christandl–Yard 2011) uses the quantum de Finetti / Pinsker-type bound relating $I(A:B|E)$ to 1-LOCC distance to separable states.

## Depends on

- [Separable states: convexity, entangled mixed states and Schmidt rank one](../../quantum-states-distances-and-entropy/remaining-clauses-of-separable-states.md)
- [Entanglement monotones, LOCC monotonicity and asymptotic continuity](entanglement-monotones-and-locc-monotonicity.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Monotonicity of quantum relative entropy under partial trace](../../quantum-states-distances-and-entropy/quantum-relative-entropy/relative-entropy-partial-trace-monotonicity.md)
- [Alicki–Fannes–Winter tight continuity bound for conditional entropy](../entropic-inequalities-and-recovery/alicki-fannes-winter-continuity-bound.md)

## Sources

- M. Christandl and A. Winter, *"Squashed entanglement": an additive entanglement measure*, J. Math. Phys. 45 (2004), 829–840, Definition 1 and Propositions 2–5 and 10. <https://doi.org/10.1063/1.1643788>
- F. G. S. L. Brandão, M. Christandl and J. Yard, *Faithful squashed entanglement*, Commun. Math. Phys. 306 (2011), 805–830, Corollary 1. <https://doi.org/10.1007/s00220-011-1302-1>
- M. Koashi and A. Winter, *Monogamy of quantum entanglement and other correlations*, Phys. Rev. A 69 (2004), 022309, Section III. <https://doi.org/10.1103/PhysRevA.69.022309>
- R. Alicki and M. Fannes, *Continuity of quantum conditional information*, J. Phys. A: Math. Gen. 37 (2004), L55–L57. <https://doi.org/10.1088/0305-4470/37/5/L01>
