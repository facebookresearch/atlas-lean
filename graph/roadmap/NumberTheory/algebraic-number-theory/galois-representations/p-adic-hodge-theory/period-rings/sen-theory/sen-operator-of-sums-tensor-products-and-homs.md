# Sen's operator of direct sums, tensor products, Hom and subrepresentations

Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $C$ the completion of $\bar K$, $G = G_K$, $K_\infty/K$ a fixed totally ramified $\mathbb{Z}_p$-extension, and, for a $C$-representation $W$ of $G$, $\Theta_W$ its Sen operator, as on [Sen's operator of a C-representation](sen-operator.md). Let $W$ and $W'$ be $C$-representations of $G$, with $G$ acting diagonally on $W \oplus W'$ and on $W \otimes_C W'$, and on $\operatorname{Hom}_C(W, W')$ by $(\sigma f)(\omega) = \sigma\bigl(f(\sigma^{-1}\omega)\bigr)$. Then:

1. $\Theta_{W \oplus W'} = \Theta_W \oplus \Theta_{W'}$;
2. $\Theta_{W \otimes W'} = \Theta_W \otimes 1 + 1 \otimes \Theta_{W'}$;
3. $\Theta_{\operatorname{Hom}(W, W')}(f) = \Theta_{W'} \circ f - f \circ \Theta_W$;
4. if $W'$ is a subrepresentation of $W$, then $\Theta_{W'} = \Theta_W|_{W'}$.

Fontaine–Ouyang print the opposite sign in (3); their proof, as read on p. 103, gives this one.

## Depends on

- [Sen's operator of a C-representation](sen-operator.md), for $\Theta_W$

## Proof depends on

- [Sen's operator of a C-representation](sen-operator.md), for the definition of $\Theta_W$ by its matrix and for (4.17), from which (1), (2) and (4) follow
- [Sen's operator as the derivative of the Γ-action](sen-operator-as-a-derivative.md), for (4.18), which also gives (1), (2) and (4), and gives (3) with the first-order expansion at $t = 0$ of $\sigma^t f(\sigma^{-t}\omega) - f(\omega)$, which by (4.17) is $t \log(\sigma)\bigl(\Theta_{W'}(f(\omega)) - f(\Theta_W(\omega))\bigr) + O(t^2)$

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: §15.1, Lemma 15.1.11 with its proof (the Sen operators of direct sums, tensor products and Hom spaces, and of duals, p. 264), and Corollary 15.1.10(1) (functoriality, p. 263), which gives the statement for subrepresentations. Brinon–Conrad normalize the operator by $\log\psi(\gamma)$ for the character $\psi$ that cuts out $K_\infty$ ((15.1.2), (15.1.3)); theirs is the operator here divided by the nonzero constant $\log\psi(\gamma)$, with $\gamma$ the fixed generator of $\Gamma$ (derived here), the kind of constant rescaling they note after (15.1.3) when $\psi$ changes; this does not change the statement here.
- For comparison, J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §4.3.4, Corollary 4.36 with its proof ("(1), (2) and (4) could be easily seen from definition or by (4.18)"; for (3), "the Taylor expansion at t = 0" of $\sigma^t f(\sigma^{-t}\omega) - f(\omega)$, then (4.18)), p. 103; the usual action of $G$ on $\operatorname{Hom}_C(W^1, W^2)$, in the proof of Theorem 4.42, p. 104.
