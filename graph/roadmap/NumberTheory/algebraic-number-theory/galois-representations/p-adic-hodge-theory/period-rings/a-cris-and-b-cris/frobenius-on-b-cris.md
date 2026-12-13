# The Frobenius endomorphism of A_cris, B_cris^+ and B_cris

Let $A_{\mathrm{cris}}$, $B_{\mathrm{cris}}^+$ and $B_{\mathrm{cris}}$ be as in [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md), and let $\varphi$ be the Witt vector Frobenius of $W(R)$, $\varphi(a_0, a_1, \dots) = (a_0^p, a_1^p, \dots)$, extended $K_0$-semilinearly to $W(R)[1/p]$. Write $\varphi(\xi) = \xi^p + p\eta$ with $\eta \in W(R)$. Then $\varphi$ extends uniquely to a continuous ring endomorphism of $A_{\mathrm{cris}}$ with

$$\varphi(\gamma_m(\xi)) = \frac{p^m}{m!}\bigl(\eta + (p-1)!\,\gamma_p(\xi)\bigr)^m,$$

hence to $B_{\mathrm{cris}}^+$; it satisfies $\varphi(t) = pt$, so it extends to $B_{\mathrm{cris}}$ by $\varphi(1/t) = 1/(pt)$; and $\varphi(gb) = g(\varphi b)$ for all $g \in G_K$ and $b \in B_{\mathrm{cris}}$.

## Depends on

- [The element t lies in A_cris, and the ring B_cris](t-in-a-cris.md)

## Proof depends on

- [Teichmüller expansion of Witt vectors over a perfect ring](../ring-r-and-b-dr/witt-vectors-of-a-perfect-ring.md), for $\varphi(b) \equiv b^p \bmod p$ on $W(R)$ (as $W(R)/p = R$), which gives $\varphi(\xi) = p(\eta + (p-1)!\gamma_p(\xi))$, and $p^m/m! \in \mathbb{Z}_p$, so that $\varphi(A_{\mathrm{cris}}^0) \subset A_{\mathrm{cris}}^0$; continuity extends $\varphi$ to the $p$-adic completion ([The ring A_cris and its embedding in B_dR^+](a-cris.md)).
- [The element t = log[ε] of B_dR^+](../ring-r-and-b-dr/the-element-t.md), for $t = \log[\varepsilon]$: $\varphi([\varepsilon]) = [\varepsilon^p] = [\varepsilon]^p$, with continuity of $\varphi$ on $A_{\mathrm{cris}}$ and $\log(x^p) = p\log x$ for the logarithm series, give $\varphi(t) = pt$.
- [Fontaine's ring R and its valuation](../ring-r-and-b-dr/the-ring-r.md), for the action of $G_K$ on $R$ by ring automorphisms, which commute with $x \mapsto x^p$, so the actions commute on $W(R)$ and, by continuity, on $A_{\mathrm{cris}}$ and $B_{\mathrm{cris}}$.

## Remarks

- See also on main: [Frobenius Crystalline Completion of Witt Vector](../../../fontaine-s-crystalline-and-semistable-period-rin/frobenius-crystalline-completion-of-witt.md).
- See also on main: [`φ(log (ε)) = p log (ε)`](../../../fontaine-s-crystalline-and-semistable-period-rin/frobenius-crystalline-completion-log-tei-2.md).

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §9.1, Lemma 9.1.7 with its proof ($\varphi(\xi) = \xi^p + pw = p(w + (p-1)!\,\xi^p/p!)$ and $p^m/m! \in \mathbb{Z}_p$ make $A_{\mathrm{cris}}^0$ stable under $\varphi$) and the paragraph after it (the continuous extension to $A_{\mathrm{cris}}$ and $B_{\mathrm{cris}}^+$, and $\varphi(t) = pt$, which extends $\varphi$ to $B_{\mathrm{cris}}$) (p. 132).
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.1.3 (p. 157).
