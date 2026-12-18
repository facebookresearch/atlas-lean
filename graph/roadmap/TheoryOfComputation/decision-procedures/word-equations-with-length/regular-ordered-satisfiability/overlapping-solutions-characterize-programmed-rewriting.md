# Overlapping solutions characterize programmed rewriting

The word equation associated to a programmed rewriting instance has an overlapping solution if and only if the instance reaches its target.

For any REP instance $\mu$ with endpoints $u_{\mathrm{start}},u_{\mathrm{end}}$ and ordered rules $w_i\to w'_i$, form the [equation with a fresh marker](overlapping-equation-of-programmed-rewriting.md). There exists a substitution satisfying that equation and every overlap condition exactly when the entire list of replacements can take the start word to the target.

## Depends on

- [Reachability with programmed rewriting rules](programmed-rewriting-reachability.md)
- [The overlapping equation of a programmed rewriting instance](overlapping-equation-of-programmed-rewriting.md)

## Proof depends on

None.

## Proof outline

Given an overlapping solution, put $H_i=h(x_i)$, $v_1=\#u_{\mathrm{start}}$, and $v_{i+1}=z_iw'_i$, where $z_i$ is the overlap word for rule $i$. Cancellation of the common prefixes from the overlap equalities gives $v_iH_i=H_iw_i z_i$ for each rule. The equality of the full sides gives $v_{r+1}H_{r+1}=H_{r+1}\#u_{\mathrm{end}}$. In a word equality $vH=HT$ with $v$ nonempty, $T$ is a cyclic rotation of $v$: strip whole copies of $v$ from the beginning of $H$ until only a prefix of $v$ remains. Here $v_1$ contains exactly one marker. Since the rule words have no marker, each $z_i$ and then each $v_{i+1}$ also has exactly one. Rotate each $v_i$ to begin with its marker and read the unmarked part as the current word. Replacing the prefix $w_i$ in the rotation $w_iz_i$ by $w'_i$ gives $w'_iz_i$, a rotation of $v_{i+1}$. This never crosses the marker, so it is precisely one allowed replacement. The terminal equality forces the last unmarked word to be $u_{\mathrm{end}}$.

Conversely, for a run whose $i$-th step is $p_iw_iq_i\longmapsto p_iw'_iq_i$, take $z_i=q_i\#p_i$ and the same $v_1,v_{i+1}$ as above. Now $w_iz_i$ is a rotation of $v_i$. For a rotation $v_i=ab$, $w_i z_i=ba$, choosing $H_i=a(ba)$ gives $v_iH_i=H_iw_i z_i$ with the required suffix. The terminal step uses that $\#u_{\mathrm{end}}$ is a rotation of $v_{r+1}$, giving $v_{r+1}H_{r+1}=H_{r+1}\#u_{\mathrm{end}}$. Concatenating the equalities recovers the overlaps and the full equation. With no rules, only the terminal equality is needed, which is possible exactly when the endpoints agree.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, “The Hardness of Solving Simple Word Equations,” MFCS 2017, LIPIcs 83, Article 18, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Definition 8, Lemmas 10–11, Figure 1 and Claims 12–13, pp. 18:6–18:7.
