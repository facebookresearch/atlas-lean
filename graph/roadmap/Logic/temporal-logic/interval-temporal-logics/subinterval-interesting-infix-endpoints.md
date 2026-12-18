# Endpoint-marking characterization of interesting infixes

**Lemma (Marcinkowski and Michaliszyn).** Let $A$ be a two-counter automaton, let $w \in L_A$ be a word in its [computation-encoding language](subinterval-two-counter-language.md), and let $v$ be a subword of $w$. Then $v$ is an interesting infix of $w$ if and only if $v$ contains exactly one $X$-symbol and one of the following [endpoint-marking](subinterval-length-orientation-formulas.md) conditions holds:

1. one endpoint of $v$ is marked by $Q$ and the other endpoint of $v$ is marked by $Q'$;
2. the left endpoint of $v$ is marked by $\{l \in \Sigma \mid f \in l\}$ (respectively, $\{l \in \Sigma \mid f' \in l\}$, $\{l \in \Sigma \mid s \in l\}$, $\{l \in \Sigma \mid s' \in l\}$) and the right endpoint of $v$ is marked by $\{l \in \Sigma \mid f'_r \in l\}$ (respectively, $\{l \in \Sigma \mid f_r \in l\}$, $\{l \in \Sigma \mid s'_r \in l\}$, $\{l \in \Sigma \mid s_r \in l\}$).

Moreover, for $w \in L_A$, each of the endpoint-marking conditions (1) and (2) already implies that $v$ contains exactly one $X$-symbol.

## Depends on

- [Computation-encoding language and interesting infixes for a two-counter automaton](subinterval-two-counter-language.md)
- [Length and orientation formulas in the logic of subintervals](subinterval-length-orientation-formulas.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Translating clauses (1) and (2) via $\mathrm{mle}$ and $\mathrm{mre}$ yields the formula $\Phi_{\mathrm{interesting}}$ labeling all interesting intervals with a variable $\mathit{interesting}$, and $\Phi_{\mathrm{length}} = \Phi_{\mathrm{interesting}} \wedge [G]\,(\mathit{interesting} \Rightarrow p)$ forces every interesting interval to lie on the cloud (Fundamenta Informaticae 2014, Section 3.5.2, pp. 13–14; LICS 2011, Section III-E, p. 7). In the infinite-order proof, the source reuses $\Phi_{\mathrm{length}}$ verbatim as $\Phi_{\mathrm{length}}^d$ for infinite words in $L_A^d$ (Fundamenta Informaticae 2014, Section 4.2, p. 18).

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose page numbers are used: Section 3.5.2, Lemma 3.7, pp. 13–14, and Section 4.2, p. 18. Lemma 3.7 is printed with *if* and introduced on p. 13 as a restatement of Definition 3.1; Section 3.5.2 uses both directions to define $\Phi_{\mathrm{interesting}}$ and $\Phi_{\mathrm{length}}$ and states on p. 14 that the single-$X$-symbol condition follows from the definition of $L_A$ and the marking property.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>), whose page numbers are used: Section III-E, Lemma 5, p. 7.
