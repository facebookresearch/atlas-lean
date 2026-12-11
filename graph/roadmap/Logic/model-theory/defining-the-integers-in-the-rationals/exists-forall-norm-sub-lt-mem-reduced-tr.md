# $\mathbb{Z}_p \subseteq V_p + V_p$ with $V_p \subseteq S_{a,b}(\mathbb{Q}_p)$ open

Let
$a, b \in \mathbb{Q}^\times$, let $p \in \Delta_{a,b}$ and let $t \in \mathbb{Z}_p$. Then there is
$s_0 \in \mathbb{Q}_p$ such that every $s \in \mathbb{Q}_p$ with $\lVert s - s_0 \rVert < 1/16$
satisfies $s \in S_{a,b}(\mathbb{Q}_p)$ and $t - s \in S_{a,b}(\mathbb{Q}_p)$. The radius $1/16$
serves every prime.

The proof follows the source's sets $V_p$:

* for $p > 11$, $\mathbb{F}_p = U_p + U_p$
  (`FiniteField.tracesOfIrreducibleQuadratics_nonempty_and_add_self`, Fact (d)) and
  $\operatorname{red}_p^{-1}(U_p) \subseteq S_{a,b}(\mathbb{Q}_p)$
  (`Rat.image_coe_preimage_toZMod_subset_reducedTraceSet`, Fact (b)), so $s_0$ is any lift of a
  $u \in U_p$ with $\operatorname{red}_p(t) - u \in U_p$;
* for $3 \le p \le 11$, the residues $\sigma$ with $\sigma^2 - 4$ a non-square in $\mathbb{F}_p$
  (these make up $U_p$) and the classes $\pm(2 + p) + p^2 \mathbb{Z}_p \subseteq (\pm 2 +
  p\mathbb{Z}_p) \setminus (\pm 2 + p^2 \mathbb{Z}_p)$, on which $s^2 - 4$ has valuation $1$,
  cover every residue of $t$, which `decide` checks;
* for $p = 2$, the odd $s$, with $s^2 - 4 \equiv 5 \pmod 8$, and the classes
  $\pm 10 + 16\mathbb{Z}_2$, on which $s^2 - 4$ has valuation $5$, do the same. The source uses
  $4 + 8\mathbb{Z}_2$ instead of $\pm 10 + 16\mathbb{Z}_2$, checked against its table of the
  sixteen pairs; the classes used here need only the valuation.

Every $s$ with $s^2 - 4$ not a square lies in $S_{a,b}(\mathbb{Q}_p)$
(`Rat.mem_reducedTraceSet_of_not_isSquare`).

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, pp. 6–7: "For each $p \in \mathbb{P} \cup \{\infty\}$ define $V_p \subseteq \mathbb{Z}_p$ as follows: $\varphi_2^{-1}(U_2) \cup (4 + 8\mathbb{Z}_2)$ for $p = 2$, $\varphi_p^{-1}(U_p) \cup [(\pm 2 + p\mathbb{Z}_p) \setminus (\pm 2 + p^2 \mathbb{Z}_p)]$ for $3 \le p \le 11$, $\varphi_p^{-1}(U_p)$ for $11 < p \in \mathbb{P}$", "one always has $V_p \subseteq S_{a,b}(\mathbb{Q}_p)$ and, for $p \neq \infty$, $V_p$ is open", and "Fact (d) and another elementary case-by-case-check for $p \le 11$ shows that for any $p \in \mathbb{P} \cup \{\infty\}$ $\mathbb{Z}_p = V_p + V_p$."
