# Length and orientation formulas in the logic of subintervals

In the [logic of subintervals](logic-of-subintervals.md), Boolean connectives $\vee$, $\Rightarrow$, and $\Leftrightarrow$ and the constants $\top$ and $\bot$ are defined as usual, $[D]\varphi$ abbreviates $\neg\langle D\rangle\neg\varphi$, and $[G]\varphi$ abbreviates $\varphi \wedge [D]\varphi$.

**Length formulas.** Iterated $\langle D\rangle$-modalities are defined inductively by $\langle D^0\rangle\varphi = \varphi$ and $\langle D^k\rangle\varphi = \langle D\rangle\langle D^{k-1}\rangle\varphi$ for $k > 0$. For each $i \in \mathbb{N}$, define

$$
\lambda_i = \langle D^i\rangle\top \wedge \neg\langle D^{i+1}\rangle\top.
$$

An interval $[a, b]$ is called a *point interval* (or *leaf*) if it has no proper subintervals, that is, $a = b$. Over a discrete linear order, a finite interval $[a, b]$ containing $k + 1$ points has *length* $k$.

**Unique-choice abbreviation.** For a finite set $Y$ of propositional variables, define

$$
\mathrm{exactly\_one\_of}(Y) = \bigvee_{y \in Y}\Big(y \wedge \bigwedge_{y' \in Y \setminus \{y\}} \neg y'\Big).
$$

**Orientation formula $\Phi_{\mathrm{orient}}$.** Using five propositional variables $L, R, s_0, s_1, s_2$, define $\Phi_{\mathrm{orient}}$ as the conjunction of the following eight formulas:

1. $\langle D\rangle\langle D\rangle\langle D\rangle\top$;
2. the point-interval coloring clause

    $$
    [G]\,\big((\lambda_0 \Rightarrow \mathrm{exactly\_one\_of}(\{s_0, s_1, s_2\})) \wedge (s_0 \vee s_1 \vee s_2 \Rightarrow \lambda_0)\big);
    $$

3. $[G]\,(\lambda_2 \Rightarrow \langle D\rangle s_0 \wedge \langle D\rangle s_1 \wedge \langle D\rangle s_2)$;
4. $[G]\,(L \vee R \Rightarrow s_0 \vee s_1 \vee s_2)$;
5. $\langle D\rangle R \wedge \langle D\rangle L$;
6. $[G]\,(L \Rightarrow \neg R)$;
7. the left-endpoint orientation clause

    $$
    \bigvee_{i \in \{0, 1, 2\}} \big(\langle D\rangle(L \wedge s_i) \wedge [D]\,(\lambda_1 \wedge \langle D\rangle L \Rightarrow \neg\langle D\rangle s_{(i-1) \bmod 3})\big);
    $$

8. the right-endpoint orientation clause

    $$
    \bigvee_{i \in \{0, 1, 2\}} \big(\langle D\rangle(R \wedge s_i) \wedge [D]\,(\lambda_1 \wedge \langle D\rangle R \Rightarrow \neg\langle D\rangle s_{(i+1) \bmod 3})\big).
    $$

**Endpoint marking.** In a model $M = (I(D), \gamma)$ with an orientation (treating the point interval labeled $L$ as the leftmost element), a set $U$ of propositional variables *marks the left endpoint* of an interval $[c, d]$ if some $u \in U$ holds in $[c, c]$ and no $u' \in U$ holds in any other subinterval of $[c, d]$. Symmetrically, $U$ *marks the right endpoint* of $[c, d]$ if some $u \in U$ holds in $[d, d]$ and no $u' \in U$ holds in any other subinterval of $[c, d]$. For a subword $v$ of a word $w$ over an alphabet $\Sigma$ and a subset $U \subseteq \Sigma$, $U$ marks the left (respectively, right) endpoint of $v$ when the first (respectively, last) letter of $v$ lies in $U$ and no other position of $v$ has a letter in $U$.

**Discrete-infinity orientation formula $\Phi_{\mathrm{orient}}^d$.** Using an additional propositional variable $\mathit{nat}$, define $\Phi_{\mathrm{nat}}$ as the conjunction of the four formulas:

1. $[G]\,(\mathit{nat} \Rightarrow \lambda_0)$;
2. $[G]\,(L \Rightarrow \mathit{nat})$;
3. $[G]\,(\lambda_1 \wedge \langle D\rangle\mathit{nat} \Rightarrow [D]\mathit{nat})$;
4. $\langle D\rangle(\lambda_0 \wedge \neg\mathit{nat})$.

Define $\Phi_{\mathrm{orient}}^d = \Phi_{\mathrm{orient}} \wedge \Phi_{\mathrm{nat}}$.

## Depends on

- [Logic of subintervals](logic-of-subintervals.md)

## Proof depends on

None.

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose page numbers are used: Section 2, pp. 4–5 ($[G]$, point intervals, $\langle D^k\rangle$, $\lambda_i$); Section 3.2, pp. 8–9 ($\mathrm{exactly\_one\_of}$, $\Phi_{\mathrm{orient}}$ items (i)–(viii), endpoint marking); Section 4.1, pp. 14–15 ($\Phi_{\mathrm{nat}}$ and $\Phi_{\mathrm{orient}}^d$). The subword wording of endpoint marking reflects its use in Section 3.5.2, Lemma 3.7, p. 13.
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>), whose page numbers are used: Section II, p. 3 (leaves, $[G]$); Section III-B, p. 5 ($\Phi_{\mathrm{orient}}$ written with $[D]\bot$, $[D][D]\bot$, and $\langle D\rangle\langle D\rangle\top$ in place of $\lambda_0$, $\lambda_1$, and $\lambda_2$); Section IV-A, p. 7 ($\Phi_{\mathrm{nat}}$ and $\Phi_{\mathrm{orient}}^d$).
